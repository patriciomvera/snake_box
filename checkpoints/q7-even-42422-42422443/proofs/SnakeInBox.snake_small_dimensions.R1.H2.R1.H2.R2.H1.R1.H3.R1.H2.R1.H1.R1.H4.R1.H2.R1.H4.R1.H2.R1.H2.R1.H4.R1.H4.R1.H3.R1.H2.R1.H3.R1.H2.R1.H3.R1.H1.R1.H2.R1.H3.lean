import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s35678 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 9002812830075578630164) (lf 57349)) (node (lf 6509830173) (lf 107214598209590) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 918834384642424876) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1099000914557960212) (lf 1957999) (lf 1957999))) (node (node (lf 2885787659) (lf 3277139) (lf 1062957275205697604) (lf 2885787659)) (node (lf 11745419407) (lf 117653516222531) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 1080977167783411764) (lf 135804250415315) (lf 135804250415315)) (node (lf 112434676557187076642734132) (lf 882803388063408178) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10805715085) (lf 3506557) (lf 7969885253729721565240) (lf 10805715085)) (node (lf 35737953542185) (lf 138548129792016) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 16643981396) (lf 1827031) (lf 1827031)) (node (lf 9445854496202495295672) (lf 1062968266563772504) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 117660831105064) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 819750793317302312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 1004400582565707784) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1958111) (lf 828752500785348620) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3309875) (lf 9002920916466635718676) (lf 1335435)) (node (lf 1466531) (lf 1080971125435793466) (lf 1466531) (lf 1466531)) (node (lf 15101190289) (lf 16107044908) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946281) (lf 111061681037386) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740152582155) (lf 3318163) (lf 1098997067341004888) (lf 24740152582155)) (node (lf 1466419) (lf 1117015865977405536) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 12214501430) (lf 66526963769429) (lf 66526963769429)) (node (lf 113038991888536552793096246) (lf 972882535221231672) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161240211) (lf 89619861766160) (lf 8560199085085080240196) (lf 14161240211)) (node (lf 12550758555) (lf 85767544438812) (lf 12550758555) (lf 12550758555)) (node (lf 1892581) (lf 927853679062138956) (lf 1892581) (lf 1892581)) (node (lf 16846250203) (lf 6789068426640514777096) (lf 16846250203) (lf 16846250203))) (node (node (lf 18143888187405) (lf 113260637044780) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023109831) (lf 12482723880) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 1099000913752653832) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 17249050817) (lf 7231952416195958210572) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 972868789983707174) (lf 10000375941)) (node (lf 31338833174537) (lf 1335380) (lf 31338833174537) (lf 31338833174537)) (node (lf 63228026216531) (lf 11677630510) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 1004396186532397094) (lf 17248952557) (lf 17248952557))) (node (node (lf 918813498284261508) (lf 3309929) (lf 9002956955159259398182) (lf 918813498284261508)) (node (lf 64324987412501) (lf 918813493921382416) (lf 64324987412501) (lf 64324987412501)) (node (lf 16846119123) (lf 113262583201856) (lf 16846119123) (lf 16846119123)) (node (lf 70926621122617) (lf 1044942872669577284) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838921751) (lf 1116999919636250640) (lf 9002956974950468698186) (lf 5838921751)) (node (lf 16912957596) (lf 113260167282716) (lf 16912957596) (lf 16912957596)) (node (lf 7315726437) (lf 1080977167783460942) (lf 7315726437) (lf 7315726437)) (node (lf 16980599021) (lf 6272640657369000624136) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319069) (lf 13087653934) (lf 1319069) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 112155823800360) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1004418175020449804) (lf 16040943819) (lf 16040943819)) (node (lf 3326211) (lf 7748542315054057996300) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3293511) (lf 972875387053473842) (lf 13355835527)) (node (lf 1053937981793255562) (lf 981896882039767116) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 1135012667535654964) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880243) (lf 1044957720237375526) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3309941) (lf 7748515314347014651954) (lf 11745222791)) (node (lf 135802102669479) (lf 1008885487811067920) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101173917) (lf 119860458373196) (lf 15101173917) (lf 15101173917)) (node (lf 136905775325369) (lf 945866978798223434) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805747849) (lf 107212853379100) (lf 10805747849) (lf 10805747849)) (node (lf 1581217) (lf 8265123215508996046876) (lf 1581217) (lf 1581217)) (node (lf 9003074085041038983332) (lf 9298276029010826690656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1007727) (lf 7748515291257270468616) (lf 1007727) (lf 1007727))) (node (node (lf 1319063) (lf 113262784528436) (lf 1319063) (lf 1319063)) (node (lf 1679563) (lf 1135030259721961512) (lf 1679563) (lf 1679563)) (node (lf 110016824881924623630630956) (lf 828743699524943892) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3522833) (lf 882795696850763796) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 8560117993903508357140) (lf 286739)) (node (lf 1319069) (lf 1008913531129298998) (lf 1319069) (lf 1319069)) (node (lf 13893198023) (lf 12482723884) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 122606956347434) (lf 7449731119) (lf 7449731119))) (node (node (lf 80396297311661228071944203) (lf 3359063) (lf 972886382169751622) (lf 80396297311661228071944203)) (node (lf 131403384971407) (lf 123158389325908) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804116164807) (lf 131948912214068) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1004411580500721714) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 3408255) (lf 7969939296925250109496) (lf 1204243)) (node (lf 12953526455) (lf 927820693713305616) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457315872) (lf 131955757547606) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 8389615707) (lf 1062977070374420584) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 123158389325864) (lf 6107389979) (lf 6107389979)) (node (lf 112163408068740) (lf 105557411659816) (lf 112163408068740) (lf 112163408068740)) (node (lf 66527500754985) (lf 1004410478170505224) (lf 66527500754985) (lf 66527500754985)) (node (lf 8658067569) (lf 945846091097194508) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 9002956945263654748180) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 12886237248) (lf 125355399856260) (lf 125355399856260)) (node (lf 16174915729) (lf 963882476215304236) (lf 16174915729) (lf 16174915729)) (node (lf 1657386792662171752) (lf 122609640702034) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3473761) (lf 6789167522324991524902) (lf 42333143965709)) (node (lf 63225610002451) (lf 1135043458626453624) (lf 63225610002451) (lf 63225610002451)) (node (lf 1549304248956297300) (lf 138550679928886) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 16712130743) (lf 1099000916973879352) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122323) (lf 878304191582781456) (lf 8707809066472044118084) (lf 46732801122323)) (node (lf 138001260109995) (lf 837755296490618908) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 981896874993287244) (lf 1876131) (lf 1876131)) (node (lf 2072701) (lf 747687707224096776) (lf 2072701) (lf 2072701))) (node (node (lf 1279038238836817932) (lf 117660831105068) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1035941177349128326) (lf 105558753935400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 90169349496844) (lf 136355549880548) (lf 136355549880548)) (node (lf 17248952545) (lf 8560117989505461846028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 801734203166572586) (lf 13221666949)) (node (lf 1333122668064743462) (lf 15033172003) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 102158438020456222141603906) (lf 138550143057966) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105585) (lf 1004403883113906214) (lf 2105585) (lf 2105585))) (node (node (lf 1171471) (lf 3309933) (lf 7231925411090868355114) (lf 1171471)) (node (lf 1387172460663054356) (lf 9664036880) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 16846119067) (lf 123158187999296) (lf 16846119067) (lf 16846119067)) (node (lf 66527500640313) (lf 1062972120760156228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1761431) (lf 107212853051420) (lf 9003074068540780544074) (lf 1761431)) (node (lf 516151) (lf 123155772080156) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 9298167932724164952142) (lf 7315693637) (lf 7315693637)) (node (lf 17249050861) (lf 8560054936911655288840) (lf 17249050861) (lf 17249050861))) (node (node (lf 1286285) (lf 963877534318641198) (lf 1286285) (lf 1286285)) (node (lf 120410416439435) (lf 1117004865827602472) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 1044957718492545036) (lf 15772246187) (lf 15772246187)) (node (lf 3227913) (lf 9002920912068589207564) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7305658333200028598407) (lf 3244363) (lf 882806693040783416) (lf 7305658333200028598407)) (node (lf 164933992292394) (lf 1117004865827602467) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327403610181) (lf 14362001460) (lf 64327403610181) (lf 64327403610181)) (node (lf 9224480056519836713138) (lf 1099000915765919782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 3375481) (lf 9002893911361545863218) (lf 1187857)) (node (lf 7010591510958326464662) (lf 837748701165731856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159933714588) (lf 138552156323916) (lf 123159933714588) (lf 123159933714588)) (node (lf 136905641238745) (lf 1062960575552520266) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14563844233) (lf 1008913529384468508) (lf 14563844233) (lf 14563844233)) (node (lf 565315) (lf 105557411594280) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 122606687084582) (lf 7047274567) (lf 7047274567)) (node (lf 115457138689183988937637950) (lf 9002956938666584981512) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 123156241842228) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 11677319212) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623227781164) (lf 891794096455729172) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293461) (lf 972867689398337556) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 7748515297854340235284) (lf 1204357)) (node (lf 1843361) (lf 13087752250) (lf 1843361) (lf 1843361)) (node (lf 13893165199) (lf 963875879145439276) (lf 13893165199) (lf 13893165199)) (node (lf 16175194287) (lf 122607895871544) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624254603) (lf 3211609) (lf 1044946175231066186) (lf 13624254603)) (node (lf 16174817455) (lf 981902379597906006) (lf 16174817455) (lf 16174817455)) (node (lf 8191327264458147414166) (lf 1135026961187029044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138555110105316) (lf 1062947375842844722) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5570453523) (lf 13086588963) (lf 9002983986652628320312) (lf 5570453523)) (node (lf 136352328261814) (lf 1134986279256752144) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843417) (lf 131956025983066) (lf 1843417) (lf 1843417)) (node (lf 8255266875) (lf 738667313829609480) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698127515) (lf 10939170860) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 119852807651368) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 945830694914506760) (lf 66528037642281) (lf 66528037642281)) (node (lf 8658034785) (lf 1098968478428069900) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 9003074038853966594068) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 927847087293972544) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131955221430416) (lf 123151745450028) (lf 131955221430416) (lf 131955221430416)) (node (lf 132507192107241) (lf 127554355527775) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000833945388945089052676) (lf 3162467) (lf 9002812839971183280166) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 85771570872336) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950553) (lf 113262180548666) (lf 16711950553) (lf 16711950553)) (node (lf 16577781943) (lf 909834889686761540) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981059645083369476) (lf 927831143100301328) (lf 8707908145663846449220) (lf 10182981059645083369476)) (node (lf 12953542813) (lf 981870486713958428) (lf 12953542813) (lf 12953542813)) (node (lf 1892515) (lf 8043744298613848326220) (lf 1892515) (lf 1892515)) (node (lf 1711438235534573684) (lf 882795696045457416) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 10537361557) (lf 123158389325868) (lf 10537361557) (lf 10537361557)) (node (lf 50033081294923) (lf 13825065000) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 1004403881369075724) (lf 7315742795) (lf 7315742795)) (node (lf 3187075) (lf 7453367388276404027404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 972870989006962730) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 16107724912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020456222074355730) (lf 100061195714612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896979) (lf 1004411579695415334) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 3408241) (lf 8560118005998136262698) (lf 5301723143)) (node (lf 65424633258007) (lf 783705503489703952) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 918839882737614912) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643491687329514818043960) (lf 1004418178912763974) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642887) (lf 819744752848519196) (lf 9003074072938827055186) (lf 14429642887)) (node (lf 1564855) (lf 918820091528314908) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1008926169741606996) (lf 15638241477) (lf 15638241477)) (node (lf 16980549869) (lf 7231952413996934955016) (lf 16980549869) (lf 16980549869))) (node (node (lf 778273) (lf 107214597963828) (lf 778273) (lf 778273)) (node (lf 8634058123378647646346) (lf 1117005965339246632) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129722712109) (lf 105014367518740) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457291) (lf 9002983962463372509196) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1188959098322862084) (lf 3359055) (lf 972878685588357176) (lf 1188959098322862084)) (node (lf 25841409253391) (lf 981897979403911246) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308436063486509076) (lf 16643981364) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 68727597867093) (lf 882798991828877354) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1224996691971768328) (lf 3539321) (lf 9003056040948131495986) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 112159850332176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553499156636) (lf 123159127523406) (lf 138553499156636) (lf 138553499156636)) (node (lf 141303956185273) (lf 972892974609006674) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14564139169) (lf 107214061027368) (lf 14564139169) (lf 14564139169)) (node (lf 1614019) (lf 5637505064) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 860264503768612872) (lf 16577798375) (lf 16577798375)) (node (lf 2105567) (lf 6789068428839538032652) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 138546787147828) (lf 1237135) (lf 1237135)) (node (lf 15906480325) (lf 426028) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091597) (lf 945837291984273428) (lf 139104396091597) (lf 139104396091597)) (node (lf 3473693) (lf 6789149498030877360148) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 9002893894868871446548) (lf 1204359)) (node (lf 417827) (lf 107214866645050) (lf 417827) (lf 417827)) (node (lf 15101190349) (lf 688172) (lf 15101190349) (lf 15101190349)) (node (lf 16040911023) (lf 108864470286406) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 3391835) (lf 1044950573277577298) (lf 13624369291)) (node (lf 16107700398) (lf 1008926176385433690) (lf 16107700398) (lf 16107700398)) (node (lf 1777753) (lf 7527109351664846848054) (lf 1777753) (lf 1777753)) (node (lf 8121147479) (lf 1004410481391730744) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 89619861667856) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 11585104751532957843482) (lf 85765396955164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 876645) (lf 138553498501216) (lf 876645) (lf 876645)) (node (lf 16980599003) (lf 7453115184498247565320) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111115) (lf 105564055535660) (lf 14698111115) (lf 14698111115)) (node (lf 12027664488512300269574) (lf 12214255656) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196226605860044840) (lf 1044957718224109576) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 8657838145) (lf 6789203536828359393292) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 882796797436133414) (lf 9463472261)) (node (lf 1035927981531652258) (lf 13691543628) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728595) (lf 1117010363385823276) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 129757338697836) (lf 16175194345) (lf 16175194345))) (node (node (lf 112710479093899) (lf 3309923) (lf 7969822193439333613606) (lf 112710479093899)) (node (lf 1089973376418857106) (lf 79167790317584) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12765570287405265141786) (lf 138550948364346) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 66528440393833) (lf 1004418178778546244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537312389) (lf 981891930814890000) (lf 7969939304621831503942) (lf 10537312389)) (node (lf 12886425756) (lf 837755298235498524) (lf 12886425756) (lf 12886425756)) (node (lf 1990851) (lf 9150593979034708475980) (lf 1990851) (lf 1990851)) (node (lf 139105067245805) (lf 972867688593031176) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88521223348365) (lf 107214061076526) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233317385855918146) (lf 15033172008) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040960235) (lf 891789698409218060) (lf 16040960235) (lf 16040960235)) (node (lf 3260675) (lf 8707745985290935238668) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 882803394505900082) (lf 10134560903)) (node (lf 129204361715851) (lf 927853686511222860) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970752647314) (lf 12885426228) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16846332147) (lf 972868785353195558) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745239183) (lf 3506545) (lf 8707691962986127622194) (lf 11745239183)) (node (lf 101717107957927) (lf 918813493921480720) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980336845) (lf 1116998268757901376) (lf 16980336845) (lf 16980336845)) (node (lf 136905775554777) (lf 1044957722384859206) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14563860629) (lf 13087506460) (lf 14563860629) (lf 14563860629)) (node (lf 1441222253865320504) (lf 963856087936303132) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906676901) (lf 8265123247394833252438) (lf 15906676901) (lf 15906676901)) (node (lf 1056887) (lf 8560117987306438590472) (lf 1056887) (lf 1056887))) (node (node (lf 188431) (lf 426019) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 138546787287080) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 747678908379611156) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375377) (lf 747687708029403156) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188972292932182020) (lf 3539279) (lf 909834887874822212) (lf 1188972292932182020)) (node (lf 11142328850567594819598) (lf 1080977173353726030) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 47834326425623) (lf 1080976068271767604) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 1044957720505810986) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417976457) (lf 3391869) (lf 7969876246530466807864) (lf 88520417976457)) (node (lf 66524279136309) (lf 119856431841296) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 14362001492) (lf 778327) (lf 778327)) (node (lf 9445854497302812360888) (lf 1062964968028889170) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 972878685320429716) (lf 1335336) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1613893) (lf 131948911886376) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 105014367420424) (lf 16040911015) (lf 16040911015)) (node (lf 2056383) (lf 9002677717688710758412) (lf 2056383) (lf 2056383))) (node (node (lf 1826959) (lf 13087719478) (lf 1826959) (lf 1826959)) (node (lf 15906480269) (lf 123151745187884) (lf 15906480269) (lf 15906480269)) (node (lf 1080994218402152652) (lf 1044916484390510612) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3490079) (lf 6789167512429386874900) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 7231952420594004721684) (lf 90117)) (node (lf 4362346513) (lf 981884785264377910) (lf 4362346513) (lf 4362346513)) (node (lf 61028197556295) (lf 100061195714604) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211023) (lf 105014501867558) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3293523) (lf 1098986072224727108) (lf 5033271307)) (node (lf 16040452263) (lf 117660831105108) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 1135020364117164084) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028083) (lf 882810542271004722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187981) (lf 3539325) (lf 7969903268128231079992) (lf 1187981)) (node (lf 66524816023605) (lf 918813494458548240) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 16912449620) (lf 1827023) (lf 1827023)) (node (lf 2056315) (lf 1098997064119550015) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 119857706909736) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 837765192095219752) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908841) (lf 1004403881100640264) (lf 1908841) (lf 1908841)) (node (lf 1958079) (lf 882795696313892876) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3326259) (lf 7969939277134040809492) (lf 1597579)) (node (lf 11074289796) (lf 1116994973108994106) (lf 11074289796) (lf 11074289796)) (node (lf 16174932113) (lf 16643981356) (lf 16174932113) (lf 16174932113)) (node (lf 70926084186217) (lf 122609103831114) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143932939) (lf 3375457) (lf 1062977066414997608) (lf 42333143932939)) (node (lf 32439284441139) (lf 1135030262339436640) (lf 32439284441139) (lf 32439284441139)) (node (lf 12691900407449987498068) (lf 123157516910646) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16712130803) (lf 1004421476508172344) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 107212047810576) (lf 9002920942854914785348) (lf 14161436819)) (node (lf 16845856939) (lf 1008892084880736284) (lf 16845856939) (lf 16845856939)) (node (lf 1925349) (lf 7896134317226884448332) (lf 1925349) (lf 1925349)) (node (lf 16846250171) (lf 7231790284410349322248) (lf 16846250171) (lf 16846250171))) (node (node (lf 10477894764999764770828) (lf 113262784528428) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 118211393151111) (lf 1008908577555300392) (lf 118211393151111) (lf 118211393151111)) (node (lf 131957033582820) (lf 666609717040283660) (lf 131957033582820) (lf 131957033582820)) (node (lf 17249018097) (lf 7305739392490930634764) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 1044926384021766182) (lf 11074117765)) (node (lf 57728185999399) (lf 1597524) (lf 57728185999399) (lf 57728185999399)) (node (lf 50033618214931) (lf 117659421818926) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952557) (lf 860285396503117862) (lf 17248952557) (lf 17248952557))) (node (node (lf 918820095555379338) (lf 3342697) (lf 9002983976757023670310) (lf 918820095555379338)) (node (lf 64325255864341) (lf 79170474672144) (lf 64325255864341) (lf 64325255864341)) (node (lf 14698569883) (lf 12885590080) (lf 14698569883) (lf 14698569883)) (node (lf 66528306077785) (lf 1044957722250641476) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1237139) (lf 1135014318145765392) (lf 8707836091368343273546) (lf 1237139)) (node (lf 16913006748) (lf 10469670940) (lf 16913006748) (lf 16913006748)) (node (lf 7852597349) (lf 1135020364117213262) (lf 7852597349) (lf 7852597349)) (node (lf 2072827) (lf 8707610875103090622472) (lf 2072827) (lf 2072827))) (node (node (lf 10537312397) (lf 918841538044854318) (lf 10537312397) (lf 10537312397)) (node (lf 120410416455883) (lf 963882476215304232) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943787) (lf 972854491702034444) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3342663) (lf 1044932981091532850) (lf 11208417415)) (node (lf 1053944578863022218) (lf 1008918473160097827) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 13690830900) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1062940778773078054) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3342709) (lf 7969876243231931924530) (lf 13892706439)) (node (lf 135802102669463) (lf 1080943082922737680) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980385949) (lf 123158993305676) (lf 16980385949) (lf 16980385949)) (node (lf 141303956283625) (lf 1004418179181199434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416458901) (lf 963877533110681628) (lf 12416458901) (lf 12416458901)) (node (lf 2105537) (lf 3490021416) (lf 2105537) (lf 2105537)) (node (lf 1892455) (lf 9298276037806919712880) (lf 1892455) (lf 1892455)) (node (lf 1007711) (lf 8707745983091911983112) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 13086916660) (lf 1319055) (lf 1319055)) (node (lf 15906480331) (lf 1117024657037197352) (lf 15906480331) (lf 15906480331)) (node (lf 110016382146554406048989228) (lf 1004403881905946644) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3178773) (lf 891802896105521172) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 8707691946493453205524) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1080971125167358006) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 12885426220) (lf 16040714443) (lf 16040714443)) (node (lf 16175194347) (lf 105015307173938) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 3408215) (lf 1062958374717325382) (lf 9597722763)) (node (lf 131403384938639) (lf 131954482479188) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 138546787287092) (lf 135804116164759) (lf 135804116164759)) (node (lf 138555110105330) (lf 1004418177570586674) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1543675923) (lf 3441023) (lf 9002956965054864048184) (lf 1543675923)) (node (lf 136902151184567) (lf 8043708236831480463376) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450662432) (lf 136353804124246) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8389615675) (lf 1099005867393450088) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 131954482479144) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878448541828) (lf 426024) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642341) (lf 1004411577682149384) (lf 66528037642341) (lf 66528037642341)) (node (lf 8658067553) (lf 972867688861466636) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1089541) (lf 3424567) (lf 8707836061681529323540) (lf 1089541)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 16175079569) (lf 1117004865827602476) (lf 16175079569) (lf 16175079569)) (node (lf 1657395039200723052) (lf 118758262431832) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42334217707533) (lf 3490145) (lf 8560054953404329705510) (lf 42334217707533)) (node (lf 63225878437907) (lf 702640709391581200) (lf 63225878437907) (lf 63225878437907)) (node (lf 136904298930391) (lf 9150503894947532996662) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577880279) (lf 891820491177246788) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 10939924496) (lf 9002956971651933814852) (lf 46732801187861)) (node (lf 138001260109979) (lf 10469408796) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 1008918473160163404) (lf 1925351) (lf 1925351)) (node (lf 68727732084845) (lf 765702105733611528) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1279039888305586188) (lf 119857706909740) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1035945575395639430) (lf 1008911876090232872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 122606553497612) (lf 1925227) (lf 1925227)) (node (lf 17248952513) (lf 8707691942095406694412) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 828755800930844714) (lf 13221798021)) (node (lf 1400875) (lf 15033172035) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 7896125293534955274286) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 882810541465698342) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3342701) (lf 9002812842170206535722) (lf 1140973579)) (node (lf 1499191) (lf 79170474704912) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 131954281152576) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943320) (lf 1098986069003329604) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159251) (lf 878297595318222876) (lf 8707836095766389784658) (lf 12282159251)) (node (lf 516143) (lf 131951865233436) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 981902372551442516) (lf 7852564549) (lf 7852564549)) (node (lf 17249050861) (lf 6789203534629336137736) (lf 17249050861) (lf 17249050861))) (node (node (lf 270363) (lf 981891932828155950) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 1135019264605519912) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9224444023324234301610) (lf 1062926485121916940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260681) (lf 8707809035685718540300) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1122313) (lf 3260747) (lf 891813892295540792) (lf 1122313)) (node (lf 1351139264859291660) (lf 1135019269370642508) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 14630469684) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007157) (lf 1004400584847409194) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 3408249) (lf 9002902918560800620594) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 105562780467216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499271324) (lf 13825114190) (lf 138553499271324) (lf 138553499271324)) (node (lf 136905641238713) (lf 1062960569982378058) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14564139157) (lf 1116999920441557020) (lf 14564139157) (lf 14564139157)) (node (lf 581699) (lf 360488) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 122607895044152) (lf 7047274535) (lf 7047274535)) (node (lf 2105595) (lf 9002983960264349253640) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 123158389325876) (lf 1269903) (lf 1269903)) (node (lf 15906480331) (lf 963865983540641836) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 1004411578487455764) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326229) (lf 1044925283436396564) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 7969876226739257507860) (lf 1335429)) (node (lf 15101075617) (lf 918841538850160698) (lf 15101075617) (lf 15101075617)) (node (lf 16040714383) (lf 1116998268757737516) (lf 16040714383) (lf 16040714383)) (node (lf 16040943823) (lf 107764958658628) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476787339) (lf 3277145) (lf 1062960573740580938) (lf 11476787339)) (node (lf 16174669969) (lf 1008923977362178134) (lf 16174669969) (lf 16174669969)) (node (lf 9076798002144061571222) (lf 1135030259721961524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 1062972119552196658) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 117660831105059) (lf 8707908139066776682552) (lf 10134659219)) (node (lf 1531963) (lf 8043744265628499492880) (lf 1531963) (lf 1531963)) (node (lf 2105569) (lf 136354072559706) (lf 2105569) (lf 2105569)) (node (lf 8255135803) (lf 6124949611188743929864) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 13086654508) (lf 12550627475) (lf 12550627475)) (node (lf 56630687948871) (lf 123151745187880) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044900) (lf 1004418174752014344) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 8658034753) (lf 6567788564747913576460) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 765703207124287526) (lf 1409392645)) (node (lf 100617059360903) (lf 105558753935395) (lf 100617059360903) (lf 100617059360903)) (node (lf 1080987069697327248) (lf 138546787287084) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16175194349) (lf 127558315442280) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017446539126980612) (lf 3195235) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 837769598262853778) (lf 702640712344371216) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354476007638) (lf 12482936890) (lf 136354476007638) (lf 136354476007638)) (node (lf 16577650871) (lf 909834883244310596) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371454885892) (lf 927848735286345744) (lf 9003056050843736145988) (lf 83418980840616371454885892)) (node (lf 16980123835) (lf 1080949679992504348) (lf 16980123835) (lf 16980123835)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 1711438235534573676) (lf 891802895300214792) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 10537361549) (lf 131954482479148) (lf 10537361549) (lf 10537361549)) (node (lf 58829979623499) (lf 688168) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742763) (lf 882810539720867852) (lf 7315742763) (lf 7315742763)) (node (lf 3195139) (lf 7748515293456293724172) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 1044928583045021738) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 16644595832) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113218) (lf 12482723892) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896947) (lf 909818390569893926) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 3441009) (lf 9002839863767970807850) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 837748699420852240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101288653) (lf 7896125303430559924288) (lf 15101288653) (lf 15101288653)) (node (lf 113643749955258445145505848) (lf 972886377539240006) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429905047) (lf 878301993364799516) (lf 9003056061838852423768) (lf 14429905047)) (node (lf 1564847) (lf 7896125283639350624284) (lf 1564847) (lf 1564847)) (node (lf 15638241445) (lf 1080987063388209236) (lf 15638241445) (lf 15638241445)) (node (lf 2072821) (lf 7453313342881852227592) (lf 2072821) (lf 2072821))) (node (node (lf 221207) (lf 102265520603188) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 123151745450024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 90169886367764) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178765) (lf 8707908114877520871436) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3408207) (lf 1044936279626416184) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 981897981551394894) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 16912449588) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1004410480452206634) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 79724190736521) (lf 3187075) (lf 9003074055346641010738) (lf 79724190736521)) (node (lf 1515577) (lf 113259361976336) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 131955220676686) (lf 1826911) (lf 1826911)) (node (lf 141303956054201) (lf 1004421478253002834) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14564139145) (lf 13086654504) (lf 14564139145) (lf 14564139145)) (node (lf 1630403) (lf 117653515894824) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 630578720997998600) (lf 15638257863) (lf 15638257863)) (node (lf 2105535) (lf 7231790286609372577804) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 138551552344116) (lf 1564823) (lf 1564823)) (node (lf 13758931085) (lf 112155286732844) (lf 13758931085) (lf 13758931085)) (node (lf 139104127590605) (lf 1004418175557320724) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490077) (lf 7231871355800711905300) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 9002902902068126203924) (lf 1335431)) (node (lf 1351843) (lf 963872585778118714) (lf 1351843) (lf 1351843)) (node (lf 16174932173) (lf 14362001452) (lf 16174932173) (lf 16174932173)) (node (lf 16040714415) (lf 108862657781830) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3473755) (lf 1098993768806121554) (lf 13624500363)) (node (lf 16107552912) (lf 1080983770423492698) (lf 16107552912) (lf 16107552912)) (node (lf 53332287348821) (lf 105565330604086) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147447) (lf 1004411580903374904) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 107212047712272) (lf 8707755023276515573828) (lf 12013723795)) (node (lf 12550824107) (lf 819740897712603164) (lf 12550824107) (lf 12550824107)) (node (lf 942181) (lf 136355548954736) (lf 942181) (lf 942181)) (node (lf 16980598971) (lf 8559919828922833928200) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698373275) (lf 1335340) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 918834384642424872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 1062924286098661384) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 17249050873) (lf 7231925394598193938444) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 891803996690890790) (lf 10000343173)) (node (lf 1035923583015338118) (lf 13691805772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 50033618231379) (lf 11677368366) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974511) (lf 134153237725300) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720901) (lf 3342691) (lf 8707691956389057855526) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 79168327188496) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696389844703002650) (lf 1008908577555513402) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 66528440295513) (lf 972885278027612228) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 9002956972751445442630) (lf 85771907383428)) (node (lf 16913006778) (lf 105563585773596) (lf 16913006778) (lf 16913006778)) (node (lf 1990819) (lf 963883575726997582) (lf 1990819) (lf 1990819)) (node (lf 16980599029) (lf 1044925282631090184) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813397) (lf 878301994572759086) (lf 10805813397) (lf 10805813397)) (node (lf 99739700883462732043010058) (lf 16107044904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846266603) (lf 1004411577950584844) (lf 16846266603) (lf 16846266603)) (node (lf 3285391) (lf 9002893890470824935436) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 891810593760657458) (lf 11208302727)) (node (lf 129205167022219) (lf 112155823800355) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 918839882200645684) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 1004421475300212774) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892722831) (lf 3539313) (lf 9002839868166017318962) (lf 13892722831)) (node (lf 101717107957911) (lf 927820693310439440) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698520733) (lf 113263388508236) (lf 14698520733) (lf 14698520733)) (node (lf 136905775554745) (lf 1062972120894373958) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416376969) (lf 918820090991108124) (lf 12416376969) (lf 12416376969)) (node (lf 11806492703664705568800) (lf 1008892084881096732) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 9298167937122211463254) (lf 16443547845) (lf 16443547845)) (node (lf 1056879) (lf 8707691939896383438856) (lf 1056879) (lf 1056879))) (node (node (lf 778255) (lf 1597492) (lf 778255) (lf 778255)) (node (lf 59928551710733) (lf 1008923970718318632) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1004393986301149204) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408145) (lf 765702106538917908) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9731907719) (lf 3162451) (lf 945863684893851716) (lf 9731907719)) (node (lf 11745452199) (lf 1117005968225271886) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 113255335444532) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676557187077582389332) (lf 1062942977796333610) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731940489) (lf 3416479) (lf 8560172056890246201400) (lf 9731940489)) (node (lf 35737953558569) (lf 123154966773776) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 14630469716) (lf 778319) (lf 778319)) (node (lf 9445854497302812229816) (lf 1099000918718709842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 972878684649324680) (lf 1597480) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11953940565911115702338) (lf 136347495268392) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16577781959) (lf 122606553464840) (lf 16577781959) (lf 16577781959)) (node (lf 2023663) (lf 747687707492532236) (lf 2023663) (lf 2023663))) (node (node (lf 8191210140627507527822) (lf 918841538581725238) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906480325) (lf 138546787024940) (lf 15906480325) (lf 15906480325)) (node (lf 1135039063399416012) (lf 1044957719029415956) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522847) (lf 9002776801278559600660) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 7748461254658811691028) (lf 155653)) (node (lf 6509830161) (lf 981891933365026870) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 963870381587218476) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584210991) (lf 122606687911974) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3342675) (lf 909835987386449990) (lf 2885902347)) (node (lf 16040452239) (lf 119859854393428) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 119852807913524) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 882803389875388466) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1187977) (lf 3359103) (lf 8560199078488010473528) (lf 1187977)) (node (lf 66524279119913) (lf 8265060158517142978576) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 119861129461846) (lf 1843297) (lf 1843297)) (node (lf 8389615731) (lf 1099000919121363032) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107144219) (lf 119859854393384) (lf 6107144219) (lf 6107144219)) (node (lf 125907840311429) (lf 11677319208) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642343) (lf 882810539452432392) (lf 66528037642343) (lf 66528037642343)) (node (lf 9445859000902036996286) (lf 891802895568650252) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3424565) (lf 8560235087493820203028) (lf 1335443)) (node (lf 15302172834) (lf 1135014320964337722) (lf 15302172834) (lf 15302172834)) (node (lf 16175079629) (lf 16912449580) (lf 16175079629) (lf 16175079629)) (node (lf 13577380161132323242088) (lf 115461540053074) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626565) (lf 3408225) (lf 1099005863434027112) (lf 42332338626565)) (node (lf 32439150206995) (lf 1135030264486920288) (lf 32439150206995) (lf 32439150206995)) (node (lf 1549291054346977364) (lf 131953610063926) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16712130791) (lf 1044957721445335096) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 819744752043212816) (lf 7969939303522319876164) (lf 7748434236364146507923)) (node (lf 16845856923) (lf 1116978477548240924) (lf 16845856923) (lf 16845856923)) (node (lf 1990885) (lf 8043708269816829296716) (lf 1990885) (lf 1990885)) (node (lf 16846119099) (lf 7748299118475156291592) (lf 16846119099) (lf 16846119099))) (node (node (lf 1279039888305635348) (lf 10939433004) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1035945575865442498) (lf 12885426216) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 1004384090159480844) (lf 136355080093924) (lf 136355080093924)) (node (lf 17249018081) (lf 7453313345080875483148) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 1062940782531280934) (lf 13221601413)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 63227757748243) (lf 123156980039726) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974509) (lf 1004400584578973734) (lf 1974509) (lf 1974509))) (node (node (lf 918820095354028164) (lf 3178861) (lf 8707908129171172032550) (lf 918820095354028164)) (node (lf 1387139475112869908) (lf 1116971880478474256) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16846119115) (lf 117660629778496) (lf 16846119115) (lf 16846119115)) (node (lf 66528306077753) (lf 1062957277017636932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237127) (lf 107212853018652) (lf 9002983996548232970314) (lf 1237127)) (node (lf 532543) (lf 117658213859356) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 8043744299713359953998) (lf 7047258181) (lf 7047258181)) (node (lf 17249050869) (lf 9002758780282980319240) (lf 17249050869) (lf 17249050869))) (node (node (lf 10537312397) (lf 927848737299611694) (lf 10537312397) (lf 10537312397)) (node (lf 120410282221707) (lf 1008918473160097832) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846250187) (lf 1004421473555382284) (lf 16846250187) (lf 16846250187)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 1062947379601047602) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 1008918479804039244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 13825065012) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1062972118746890278) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3252619) (lf 8560172053591711318066) (lf 13892968591)) (node (lf 100617327796375) (lf 1134986279256490000) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980222109) (lf 131955086458956) (lf 16980222109) (lf 16980222109)) (node (lf 141303956283609) (lf 972888576562495562) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14563942549) (lf 981891931620196380) (lf 14563942549) (lf 14563942549)) (node (lf 12953526433) (lf 100059182366760) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 122605479125012) (lf 7449944167) (lf 7449944167)) (node (lf 974959) (lf 9002893888271801679880) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 117660831105076) (lf 1564833) (lf 1564833)) (node (lf 13758980237) (lf 1135039055815114792) (lf 13758980237) (lf 13758980237)) (node (lf 110016824881924623630434348) (lf 882786897200971796) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3195157) (lf 909817294615035924) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 9002839851673342902292) (lf 1106053)) (node (lf 1319057) (lf 1135014320695902262) (lf 1319057) (lf 1319057)) (node (lf 13893197967) (lf 918839882200645676) (lf 13893197967) (lf 13893197967)) (node (lf 16175194343) (lf 122607493218354) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403029131) (lf 3424599) (lf 1098987171736354886) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 136352529055828) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116066455) (lf 1008926169741606964) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355885498596) (lf 1004421476105519154) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 3506559) (lf 8560262128882793775160) (lf 3422724115)) (node (lf 16711622839) (lf 963849490866536464) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 138552827412566) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8255332443) (lf 1099008059235991647) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 138549404860456) (lf 10537361547) (lf 10537361547)) (node (lf 125357547602052) (lf 112155286732840) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227497) (lf 909801897895477256) (lf 62129454227497) (lf 62129454227497)) (node (lf 8658067521) (lf 1044925282899525644) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3473719) (lf 9002983966861419020308) (lf 872488965)) (node (lf 30239724216359) (lf 13087801408) (lf 30239724216359) (lf 30239724216359)) (node (lf 131956429406412) (lf 1135019264605519916) (lf 131956429406412) (lf 131956429406412)) (node (lf 1657395039200723048) (lf 122610043355224) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 42334217805837) (lf 3514795) (lf 7231925408891845099558) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 702640710196887568) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 9298167919530025418806) (lf 15101272279) (lf 15101272279)) (node (lf 16577880247) (lf 891820484734795844) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046450943836164) (lf 13087408144) (lf 8707836088069808390212) (lf 10182981046450943836164)) (node (lf 138001260044443) (lf 927827290380206108) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 1080976068271833164) (lf 1990887) (lf 1990887)) (node (lf 14020102025499227619436) (lf 801730902752641032) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 86322065875085) (lf 119859854393388) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 1080969471201902632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 1004393985764278284) (lf 7449976939) (lf 7449976939)) (node (lf 17248821441) (lf 9002839847275296391180) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 882798996459388970) (lf 7231862348606289805445)) (node (lf 32438747504683) (lf 15033983072) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 12214255668) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 882796792805621798) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 3285391) (lf 7231952432688632627242) (lf 3154255887)) (node (lf 31339772796967) (lf 963849490866208784) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 136352327729216) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950943288) (lf 1099000917779185732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429642899) (lf 89620667072540) (lf 9002984000946279481426) (lf 14429642899)) (node (lf 1581247) (lf 136349911810076) (lf 1581247) (lf 1581247)) (node (lf 15906709733) (lf 1008923970718318676) (lf 15906709733) (lf 15906709733)) (node (lf 2105597) (lf 7231925392399170682888) (lf 2105597) (lf 2105597))) (node (node (lf 270359) (lf 1008913530592428078) (lf 270359) (lf 270359)) (node (lf 8043708269824413548682) (lf 113255335444520) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1098955282677751820) (lf 1941613) (lf 1941613)) (node (lf 3293449) (lf 8560262104693537964044) (lf 3293449) (lf 3293449)))) (node (node (node (lf 22541129293831) (lf 3293515) (lf 909828290805055544) (lf 22541129293831)) (node (lf 164933992292364) (lf 113262784577614) (lf 164933992292364) (lf 164933992292364)) (node (lf 64327403610133) (lf 15033172020) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867123) (lf 1004403883382341674) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 3424633) (lf 9002920932959310135346) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 7527136352371890192400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135030266031079580) (lf 117661569302606) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 136905641107641) (lf 1098989367538212938) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416458889) (lf 10939105320) (lf 12416458889) (lf 12416458889)) (node (lf 614467) (lf 112155286667304) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 122608834625599) (lf 6912794663) (lf 6912794663)) (node (lf 2105591) (lf 8707908112678497615880) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 131954482479156) (lf 1564827) (lf 1564827)) (node (lf 13758980237) (lf 100059182432300) (lf 13758980237) (lf 13758980237)) (node (lf 139104127639757) (lf 909808494965243924) (lf 139104127639757) (lf 139104127639757)) (node (lf 3375389) (lf 1062939681945911316) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 8560172037099036901396) (lf 1597573)) (node (lf 319523) (lf 927843788759089210) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 13690830892) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 107763146154052) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624270987) (lf 3293529) (lf 1098989370759610442) (lf 13624270987)) (node (lf 16174817425) (lf 1080981571400237142) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061472918) (lf 1135039055815114804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147507) (lf 1099000916571226162) (lf 8121147507) (lf 8121147507))) (node (node (lf 10403094675) (lf 119859854393379) (lf 9003074058645175894072) (lf 10403094675)) (node (lf 11584834533905444192282) (lf 8265123208911926280208) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843361) (lf 131956428636256) (lf 1843361) (lf 1843361)) (node (lf 16980599027) (lf 6789032397843495747592) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 100066497314860) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 138546787024936) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282160193960349040680) (lf 972852292678778888) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 8657969249) (lf 6789149493632830849036) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 801732004143317030) (lf 4630618117)) (node (lf 127005875364007) (lf 1008911880586788928) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429406352) (lf 1008923970718318636) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 129755191214188) (lf 16175194349) (lf 16175194349))) (node (node (lf 81000834017453136196747268) (lf 3228003) (lf 7305739406784581795878) (lf 81000834017453136196747268)) (node (lf 1089973376620322978) (lf 8264843985735028801552) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1794139) (lf 123157785346106) (lf 1794139) (lf 1794139)) (node (lf 9150697582724241866934) (lf 1004413780731969604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182981059645553156100) (lf 107212048072720) (lf 9003074065242245660740) (lf 10182981059645553156100)) (node (lf 16980074653) (lf 1134992876326256668) (lf 16980074653) (lf 16980074653)) (node (lf 1925315) (lf 9298122895628379537484) (lf 1925315) (lf 1925315)) (node (lf 1711436586065756268) (lf 909817293809729544) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10537361549) (lf 136350381572140) (lf 10537361549) (lf 10537361549)) (node (lf 58829979639883) (lf 14362001448) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 882782499154460684) (lf 8255266891) (lf 8255266891)) (node (lf 3219847) (lf 7969876222341210996748) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 1098971778573565994) (lf 4765048839)) (node (lf 102816082649227) (lf 16913031292) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 1080966172666970164) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 1004413778718703654) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956875) (lf 3457393) (lf 7231952437086679138354) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 864770297587728400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386011) (lf 9150503900445091135552) (lf 16980386011) (lf 16980386011)) (node (lf 113643749955257345633878072) (lf 1004421477447696454) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10134659209) (lf 878304192388087836) (lf 9003074076237361938520) (lf 10134659209)) (node (lf 1581121) (lf 927827290783072284) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1117015860944044116) (lf 16443613413) (lf 16443613413)) (node (lf 2072813) (lf 7748461248061741924360) (lf 2072813) (lf 2072813))) (node (node (lf 221199) (lf 107214866432052) (lf 221199) (lf 221199)) (node (lf 1679437) (lf 131948912214056) (lf 1679437) (lf 1679437)) (node (lf 62129722662957) (lf 122606553563156) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244301) (lf 9003056020057410568204) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292462395396) (lf 3457359) (lf 1062950678135930936) (lf 1188972292462395396)) (node (lf 11142328850567594852390) (lf 1008919577168183374) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48934106587207) (lf 112155823800372) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528306044981) (lf 1004411579963850794) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9731956877) (lf 3219847) (lf 7453367412465659838520) (lf 9731956877)) (node (lf 35737953558581) (lf 9664364560) (lf 35737953558581) (lf 35737953558581)) (node (lf 794719) (lf 136353267253326) (lf 794719) (lf 794719)) (node (lf 136904835801273) (lf 1044950569250971730) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 828750302433935496) (lf 107214597963816) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1663171) (lf 119852807585832) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 666607518017028104) (lf 15638257831) (lf 15638257831)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 837769597188259894) (lf 1826967) (lf 1826967)) (node (lf 1941709) (lf 113254932578348) (lf 1941709) (lf 1941709)) (node (lf 9298240007368016167116) (lf 972858889748545556) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522845) (lf 7748380189865518874644) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 7748542319452104507412) (lf 1597575)) (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 13893214353) (lf 14630469676) (lf 13893214353) (lf 13893214353)) (node (lf 8855513644349823500462) (lf 122608835395654) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 3490139) (lf 1044953871812460632) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 1080987066810892384) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 7527136373262611120182) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986896983) (lf 1004413779926663224) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161207443) (lf 89619861700624) (lf 7748542345840383574084) (lf 14161207443)) (node (lf 12550824091) (lf 10469310492) (lf 12550824091) (lf 12550824091)) (node (lf 942183) (lf 138554572243056) (lf 942183) (lf 942183)) (node (lf 16846315739) (lf 8707493781512778776584) (lf 16846315739) (lf 16846315739))) (node (node (lf 8043618171440365453450) (lf 1597484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 100061195714600) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 1062972116733624328) (lf 136905372803303) (lf 136905372803303)) (node (lf 17249050865) (lf 8707664920497642422284) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 909818395200405542) (lf 11074084997)) (node (lf 1035927981061849222) (lf 13826023502) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 63228026200147) (lf 102266258800686) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175177961) (lf 134151425392735) (lf 16175177961) (lf 16175177961))) (node (node (lf 702640716170477700) (lf 3178857) (lf 7748515307749944885286) (lf 702640716170477700)) (node (lf 31339638579221) (lf 819734300642836496) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844702937114) (lf 1135009369000935482) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 66528440295481) (lf 1004421477313478724) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1237015) (lf 1008913528579162128) (lf 9002983994349209714758) (lf 1237015)) (node (lf 138551351525532) (lf 8265006121918684200988) (lf 138551351525532) (lf 138551351525532)) (node (lf 8929278100447367282850) (lf 981897974504915022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980599029) (lf 1062939681140604936) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813389) (lf 878304193596047406) (lf 10805813389) (lf 10805813389)) (node (lf 99740291179273090748661770) (lf 16643981352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726091) (lf 909804096918732812) (lf 15906726091) (lf 15906726091)) (node (lf 3293443) (lf 7453376395475658784780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3227975) (lf 909824992270172210) (lf 13355786375)) (node (lf 837765199679471754) (lf 112163272949836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369477) (lf 105558753935412) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662515) (lf 1044940128051331110) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3178869) (lf 7305793456577180106802) (lf 11745222795)) (node (lf 135802102669491) (lf 79170474770448) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980336797) (lf 13690896460) (lf 16980336797) (lf 16980336797)) (node (lf 136905775456473) (lf 1098987168514957382) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14563860617) (lf 918841536836894748) (lf 14563860617) (lf 14563860617)) (node (lf 1441222253865320480) (lf 1134992876326518812) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547813) (lf 8855446081551400173658) (lf 16443547813) (lf 16443547813)) (node (lf 1056863) (lf 9002839845076273135624) (lf 1056863) (lf 1056863))) (node (node (lf 86441664369572614215221262) (lf 112163272884276) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551661581) (lf 1080987063388209192) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1004396185324437524) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457297) (lf 801730903557947412) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79174032212100) (lf 3195219) (lf 972885282658123844) (lf 79174032212100)) (node (lf 11745452175) (lf 1135020366734786638) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 963883575726948404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434528969722038816768052) (lf 1099000916034355242) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731940489) (lf 3441021) (lf 8707746009480191049784) (lf 9731940489)) (node (lf 66524816023607) (lf 131951059927056) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 15033172052) (lf 1843423) (lf 1843423)) (node (lf 9187586568371679461560) (lf 1044953867785855064) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878685320429704) (lf 112163272884264) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11953868503918561476612) (lf 138546786959400) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 747672311309844488) (lf 16577781927) (lf 16577781927)) (node (lf 2023647) (lf 765702106002046988) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 927841589735833654) (lf 2214830097) (lf 2214830097)) (node (lf 13758931085) (lf 864791188308672556) (lf 13758931085) (lf 13758931085)) (node (lf 1135037413930598604) (lf 1062930883168428052) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162407) (lf 7231925398996240449556) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155655) (lf 3309867) (lf 7969822183543728963604) (lf 155655)) (node (lf 6510092321) (lf 1008906383028650038) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 1116992771199516716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449960495) (lf 105014770303018) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033517067) (lf 3391829) (lf 945864784405479494) (lf 5033517067)) (node (lf 96218744414351) (lf 123151745450019) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441649815) (lf 123151745450036) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 1004410480989077554) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1319057) (lf 3383707) (lf 8707773031077955321912) (lf 1319057)) (node (lf 66524816023593) (lf 9150503874056812068880) (lf 66524816023593) (lf 66524816023593)) (node (lf 1585337444088922200) (lf 123159664394326) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 8389615723) (lf 1062977062656868447) (lf 8389615723) (lf 8389615723))) (node (node (lf 3959644179) (lf 123156241842216) (lf 3959644179) (lf 3959644179)) (node (lf 125358017388738) (lf 100059182432296) (lf 125358017388738) (lf 125358017388738)) (node (lf 62129454243881) (lf 882780300131205128) (lf 62129454243881) (lf 62129454243881)) (node (lf 8658067577) (lf 909817294078165004) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1597587) (lf 3506485) (lf 8707809040083765051412) (lf 1597587)) (node (lf 125355399856260) (lf 12885426211) (lf 125355399856260) (lf 125355399856260)) (node (lf 15101173905) (lf 112155823800364) (lf 15101173905) (lf 15101173905)) (node (lf 13577380161132323242088) (lf 115459727548498) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 3440993) (lf 1099008062457282668) (lf 24740957921293)) (node (lf 63225878454323) (lf 1117024662070427760) (lf 63225878454323) (lf 63225878454323)) (node (lf 1549304248956297302) (lf 136351656640566) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712130775) (lf 1062972119954849848) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 878301992559493136) (lf 8560235113882099269700) (lf 1220629)) (node (lf 102816351084699) (lf 10469343260) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 963882476215369804) (lf 1876163) (lf 1876163)) (node (lf 9298289549712696230074) (lf 9002677715489687502856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1279039888305635340) (lf 13086916652) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 963883583311200390) (lf 918839882200645672) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 105014367453196) (lf 136355549880550) (lf 136355549880550)) (node (lf 17249018049) (lf 7969822179145682452492) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 1098969579550310438) (lf 11074183301)) (node (lf 57728185999369) (lf 14631329882) (lf 57728185999369) (lf 57728185999369)) (node (lf 63228026183699) (lf 136351119769646) (lf 63228026183699) (lf 63228026183699)) (node (lf 1974505) (lf 860288695038050342) (lf 1974505) (lf 1974505))) (node (node (lf 918820095555379332) (lf 3244397) (lf 6789203553321033809962) (lf 918820095555379332)) (node (lf 1387172460663054386) (lf 79168327221264) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14698504347) (lf 119859653066816) (lf 14698504347) (lf 14698504347)) (node (lf 66528305946681) (lf 1062957271447494724) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1499287) (lf 89620667007004) (lf 8707908148962381332554) (lf 1499287)) (node (lf 516155) (lf 119857237147676) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 8265123242996786741326) (lf 7852630117) (lf 7852630117)) (node (lf 17249050869) (lf 6789167505832317108232) (lf 17249050869) (lf 17249050869))) (node (node (lf 1286293) (lf 107214061338670) (lf 1286293) (lf 1286293)) (node (lf 129207314800843) (lf 1080976068271767592) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 1044912086343999500) (lf 16846250155) (lf 16846250155)) (node (lf 3211529) (lf 8707773006888699510796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 1098976176620077106) (lf 13356032135)) (node (lf 59926403964941) (lf 1080976073842098252) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327135158293) (lf 688180) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 1098983323579875366) (lf 16309182643) (lf 16309182643))) (node (node (lf 7600842263877932630150) (lf 3277175) (lf 8707746006181656166450) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 102264245534736) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499271372) (lf 136353133035596) (lf 138553499271372) (lf 138553499271372)) (node (lf 141303956283577) (lf 1044957722653294666) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12416360585) (lf 1008895937198424092) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 102258474057768) (lf 1597507) (lf 1597507)) (node (lf 7986815079) (lf 14966620223) (lf 7986815079) (lf 7986815079)) (node (lf 909407) (lf 8707773004689676255240) (lf 909407) (lf 909407))) (node (node (lf 1826977) (lf 119859854393396) (lf 1826977) (lf 1826977)) (node (lf 13758980293) (lf 1135043453861691432) (lf 13758980293) (lf 13758980293)) (node (lf 110016824868412175078228012) (lf 1004410478975811604) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3277077) (lf 945846091634065428) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3522861) (lf 7453367392674450538516) (lf 1138821)) (node (lf 1581217) (lf 864793393975787578) (lf 1581217) (lf 1581217)) (node (lf 16040714439) (lf 105558753935404) (lf 16040714439) (lf 16040714439)) (node (lf 16175194319) (lf 105015709827128) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476770955) (lf 3178841) (lf 972888581193007178) (lf 11476770955)) (node (lf 12953444497) (lf 138551552344148) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571270) (lf 1080983764853276724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138554908754148) (lf 1044957721042681906) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 3539327) (lf 8707836081472738623544) (lf 5570207763)) (node (lf 16711688377) (lf 1008885487811330064) (lf 16711688377) (lf 16711688377)) (node (lf 12987084341976450662432) (lf 123159932829786) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8255332411) (lf 1099008066416705644) (lf 8255332411) (lf 8255332411))) (node (node (lf 12550643867) (lf 138551552344104) (lf 12550643867) (lf 12550643867)) (node (lf 1026932878448541828) (lf 5637570600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738601) (lf 1004413776705437704) (lf 66527500738601) (lf 66527500738601)) (node (lf 8658034801) (lf 1062939681409040396) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 9003056024455457079316) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 918841539252813888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159128408208) (lf 963883575726948396) (lf 123159128408208) (lf 123159128408208)) (node (lf 1657395039200706664) (lf 127556167958632) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 80999653353768227677749252) (lf 3539297) (lf 8707664934791293583398) (lf 80999653353768227677749252)) (node (lf 92487031319406406267060242) (lf 7084252365015470014480) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16711885015) (lf 105565599039546) (lf 16711885015) (lf 16711885015)) (node (lf 16577781975) (lf 1004411581708681284) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645553156114) (lf 918841536031588368) (lf 9002983993249698086980) (lf 10182981059645553156114)) (node (lf 9224227823600260169882) (lf 85767544537116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 1135019264605585484) (lf 1892547) (lf 1892547)) (node (lf 14020102025499227619436) (lf 828752500516913160) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10537361557) (lf 123156241842220) (lf 10537361557) (lf 10537361557)) (node (lf 1663051) (lf 13690830888) (lf 1663051) (lf 1663051)) (node (lf 8255283307) (lf 1004400582834143244) (lf 8255283307) (lf 8255283307)) (node (lf 3162371) (lf 7305793435686459179020) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3195205) (lf 891806195714146346) (lf 1105927)) (node (lf 58827026554891) (lf 16107462768) (lf 58827026554891) (lf 58827026554891)) (node (lf 102158438020455122562727954) (lf 918834384642424884) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 1004410480183771174) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 3375473) (lf 7969822195638356869162) (lf 5301739535)) (node (lf 31339772796951) (lf 1116971880478507024) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003407790235) (lf 138551351017536) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950812216) (lf 945864779774967878) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159239) (lf 107212853116956) (lf 9003056058540317540434) (lf 12282159239)) (node (lf 1564859) (lf 138548935098396) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 1080981565829988436) (lf 16443580645) (lf 16443580645)) (node (lf 16980549869) (lf 9002812823478508863496) (lf 16980549869) (lf 16980549869))) (node (node (lf 270351) (lf 1080971124630487086) (lf 270351) (lf 270351)) (node (lf 8634004080183119200394) (lf 1008919572671741992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930667) (lf 1099000914021089292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326217) (lf 8707836057283482812428) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061023700435124228) (lf 3342667) (lf 945857087824085048) (lf 9740061023700435124228)) (node (lf 1433647) (lf 963883583041880142) (lf 1433647) (lf 1433647)) (node (lf 64327135043605) (lf 16107044916) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415221) (lf 882810541734133802) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1224996691971784712) (lf 3449251) (lf 9002956961756329164850) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 8265006115321614434320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553096503452) (lf 119860592590926) (lf 138553096503452) (lf 138553096503452)) (node (lf 141303956185305) (lf 1099000918181838922) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14563942537) (lf 13086588968) (lf 14563942537) (lf 14563942537)) (node (lf 680003) (lf 113254932512808) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 127558314950719) (lf 16040927463) (lf 16040927463)) (node (lf 2105583) (lf 738671712144621580) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 138546787024931) (lf 1826971) (lf 1826971)) (node (lf 1679557) (lf 105557411659820) (lf 1679557) (lf 1679557)) (node (lf 139104396091621) (lf 1004413777510744084) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391773) (lf 1098968478964940820) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 8707745989688981749780) (lf 1138823)) (node (lf 352291) (lf 927848738104918074) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 13825065004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 122608701177924) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 3359067) (lf 972892979239518290) (lf 11476885643)) (node (lf 12886327440) (lf 1008926169741606947) (lf 12886327440) (lf 12886327440)) (node (lf 9076798001593970114710) (lf 102266795671606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147495) (lf 882810542673657912) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 7453376426261984362564) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 85764860084252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 843877) (lf 136354475212896) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 7231754255613330292744) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 107214866432044) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504854511682) (lf 837769590141796392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196222757368004648) (lf 1044909887320743944) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 8657969217) (lf 8560036924712169029644) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 828753601907589158) (lf 4630683653)) (node (lf 819750800901554310) (lf 13690830883) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131956429389968) (lf 1080981565829988396) (lf 131956429389968) (lf 131956429389968)) (node (lf 16175194345) (lf 129753378816095) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720907) (lf 3260771) (lf 7453313359374526644262) (lf 86321394720907)) (node (lf 1089971177395601554) (lf 9150287701274697891856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626072694859) (lf 131953878499386) (lf 67626072694859) (lf 67626072694859)) (node (lf 2039929) (lf 945863680263340100) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 963877532305375248) (lf 8707773038774536716358) (lf 10537312403)) (node (lf 16980123805) (lf 819740899725983772) (lf 16980123805) (lf 16980123805)) (node (lf 1925283) (lf 8265123241897275113548) (lf 1925283) (lf 1925283)) (node (lf 1711438235534524524) (lf 945846090828759048) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 1286299) (lf 138551552344108) (lf 1286299) (lf 1286299)) (node (lf 50033081278475) (lf 14630469672) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 1004410478438940684) (lf 7181262891) (lf 7181262891)) (node (lf 3252619) (lf 8560172032700990390284) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 828760198977355826) (lf 9597689991)) (node (lf 129205167055019) (lf 927853678659469347) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 1135009369000722484) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896691) (lf 1004418176765280294) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956871) (lf 3482023) (lf 7969822200036403380274) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 9664102416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101288605) (lf 963875879145603136) (lf 15101288605) (lf 15101288605)) (node (lf 136905775554793) (lf 1044943972181205062) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12416376981) (lf 10940022812) (lf 9003074085033454960744) (lf 12416376981)) (node (lf 1441187619047669792) (lf 8043708243428550230044) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906676933) (lf 1135030259721961556) (lf 15906676933) (lf 15906676933)) (node (lf 1056891) (lf 7969822176946659196936) (lf 1056891) (lf 1056891))) (node (node (lf 778267) (lf 105564055535668) (lf 778267) (lf 778267)) (node (lf 59928551710789) (lf 136347495596072) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 860278798225293332) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326221) (lf 9003074034455920082956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972292932182022) (lf 3490127) (lf 1098979475154960440) (lf 1188972292932182022)) (node (lf 11142328850567594852366) (lf 1008919579315667022) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254343) (lf 1008918473160097844) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528305913909) (lf 972870984376451114) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187983) (lf 3375485) (lf 7748515317645549535288) (lf 1187983)) (node (lf 31339772813353) (lf 117657408552976) (lf 31339772813353) (lf 31339772813353)) (node (lf 778331) (lf 138552290541646) (lf 778331) (lf 778331)) (node (lf 9445854497302812360920) (lf 1044957723190165586) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 972865490509791368) (lf 105564055535656) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1728707) (lf 123151745122344) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1004384089891045384) (lf 16040911047) (lf 16040911047)) (node (lf 2056431) (lf 8707529812508821061644) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 878304194132918326) (lf 1564815) (lf 1564815)) (node (lf 1679501) (lf 5637570604) (lf 1679501) (lf 1679501)) (node (lf 1135039063399416036) (lf 1004421474092253204) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473695) (lf 9002758786880050085908) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 8707773011286746021908) (lf 1204363)) (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 16175079631) (lf 15033172012) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 111063493541962) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 3539291) (lf 1062968270321975384) (lf 1155085)) (node (lf 16107700368) (lf 1080987068958376032) (lf 16107700368) (lf 16107700368)) (node (lf 66526963769431) (lf 112162400469046) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 1004418177973239864) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 107212047745040) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 16845856947) (lf 918820090991149084) (lf 16845856947) (lf 16845856947)) (node (lf 106994141370981130044981282) (lf 138555109113976) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 738671711876186120) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 112163272884268) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 1008906378532012072) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803301) (lf 1098953083654496264) (lf 136905372803301) (lf 136905372803301)) (node (lf 17249050849) (lf 9002812825677532119052) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 945847192219435046) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 688163) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033483997203) (lf 105564793733166) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175177961) (lf 134155385208948) (lf 16175177961) (lf 16175177961))) (node (node (lf 7526974222789667537028) (lf 3211625) (lf 9002893904764476096550) (lf 7526974222789667537028)) (node (lf 64325255864371) (lf 9664004112) (lf 64325255864371) (lf 64325255864371)) (node (lf 14698569931) (lf 112163071557696) (lf 14698569931) (lf 14698569931)) (node (lf 70926621122665) (lf 1044942878508122180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691175955) (lf 1080971122617221136) (lf 8707809069770579001418) (lf 3691175955)) (node (lf 138551351525532) (lf 112160655638556) (lf 138551351525532) (lf 138551351525532)) (node (lf 1876069) (lf 1008919572671791182) (lf 1876069) (lf 1876069)) (node (lf 16980599021) (lf 1098968478159634440) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813389) (lf 11678277678) (lf 10805813389) (lf 10805813389)) (node (lf 99740291233316286277107722) (lf 16912449576) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15906726059) (lf 945832893937762316) (lf 15906726059) (lf 15906726059)) (node (lf 3318163) (lf 8707754992490189996044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3260743) (lf 945853789289201714) (lf 11208351879)) (node (lf 1053944579064422562) (lf 963882483530252364) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610195) (lf 1008911876090232884) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 1044926379995160614) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3277173) (lf 7453367409167124955186) (lf 13892706443)) (node (lf 101717107859607) (lf 981863889644191760) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980385997) (lf 117661435084876) (lf 16980385997) (lf 16980385997)) (node (lf 136905775456441) (lf 1099000917913403462) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14564139159) (lf 927848736091652124) (lf 14564139159) (lf 14564139159)) (node (lf 1581241) (lf 8043744272225569259548) (lf 1581241) (lf 1581241)) (node (lf 15369543845) (lf 9150593986731289870426) (lf 15369543845) (lf 15369543845)) (node (lf 1007735) (lf 7453367386077380771848) (lf 1007735) (lf 1007735))) (node (node (lf 1319067) (lf 113260637044788) (lf 1319067) (lf 1319067)) (node (lf 13758980293) (lf 1117015860944044072) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623630630988) (lf 1004400583371014164) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490065) (lf 828752501322219540) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1138699) (lf 3227987) (lf 1044942876696182852) (lf 1138699)) (node (lf 16040452267) (lf 1135020368882270286) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 981897974504865844) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676543674628493180980) (lf 1004403883919212594) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715085) (lf 3473789) (lf 9002893914660080746552) (lf 10805715085)) (node (lf 66524279136297) (lf 136349106503696) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 16107044948) (lf 1827035) (lf 1827035)) (node (lf 9445854497302006923448) (lf 1044957723592818776) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972878685320413320) (lf 113262784528424) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11953940561512599404548) (lf 95661001654312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1004393985495842824) (lf 15503777959) (lf 15503777959)) (node (lf 2023615) (lf 801730903021076492) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 927848737836482614) (lf 4362346525) (lf 4362346525)) (node (lf 15906480269) (lf 12214255660) (lf 15906480269) (lf 15906480269)) (node (lf 1135039063399366860) (lf 1062972117538930708) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3309863) (lf 7748434233061047418900) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p35678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48de0ef81e902ed48d610b808704a548ce2a48382a4630f742a485b306d2085c040803504a646ec1c1485591422152917c1df03d205f2916c55d0d111fa645087e88447010c111522b8aaa1d4434452298ea61a2a913c8570fd720f43f55225809645da911c52b0a5a1c9a910c5230a4a1c9a8b5c57f22d5487e09581a4a43b1284285521b8c0a0d2c0668276a4331e2438485d70e6618ac90bc8f911f6234290ac6050bb218aa909c78d06b5484627a87950a19483e063879b0f0948361b985030a020eb2378c6df0de21e12905c46d02614826146809501ca0f3a903c08704a12076479881ca40b086c0238226a40741a4120903882ff42042a3908282f705ec0f0817ea403048c22d42d586920b528ffc03106fe01c48fec7c7109d45661a29158a3f700c41bf423b843a019c141823aa3f302441e651f7832206341e651f5907e20464838810a3e313d428681a323df22943f7c8fb0fdd47ae1078715829205f20ecc69b03b1031e38b87150a79030e061800f018d47a610e823aa3cb02441e7516b843a45aa8efc5c5079e0f2c010871d0a792fae0ea80ec959b2b341478beaa3af061425e51d381220f428e8c4f5040e456428691cf908e22ae45688aaa39b154c8e5c04322ed47261a482fb22b107661a4822d0c0a09e40ec82d6a38701048d18028a383051c107830902f946f63898189062d46be1a787232207182c3c2510189fe0d3c3928784871701241c550d78cce048c15b50cf8cae14f4352868ca173147c8f585e6918f15b402a839c8f8f23d43e348bf81fa01f2337c66f221a154c838485981fa02fa402c1170ffb01040e1813a8cdf19bc83847b780a601d23dac103008a47ba3d8c103018119be8f28f570abe43e486b885922060db429f8559221e0f5c1bf88510f6e231c42787b50f8e21343d888050ffa16c433785df0c3e22fc85c82150ad60914028822f00e609bc074829a917f14a4111800d219d19be8f28f570abe43e486b885922060db429f8559221e0f5c1bf884f0f6a22fc42687b11162160c8e986fd222246bc85c91bd0032019c8ef91010ad247a4336866f18e146f629f91d3222247947ab90d710b2440c2ac910f0abe43e41b683d706fe21343d888b1109e1ed445f91af2172201486751af842a15ac12291e90cda165a867c559221e16c42948521044608ec008804304de09ec8ef8fa7219e020c8e182508e031c6c3c246fd8e021db437e50d7806246ba42cd0d70a4e148c42c836906d643e488083df08120f3a42cc859235f475c87c4859a3a644448de90d723ca3d5c8e0884d0f6221ec42c83790b06149c29191c9096a12fc8d79109200e1934227810923a20fac26d8561008e04ea8e4d0d70a4e148c8e651bd88de118c8039109023246f28e0c53f0a4e148c1bf838107aa118c8e583d0a1af47947ab91d3222214fc00f80911f4e00b48eb90f906d2435c8de8380a1af470442687b11162216440291e51eae475c87c836901223e9c04d90cf2386085c03f801f23a644442d991f121ae473c8e451f3a33221328f8c5290a4a094c18982b8a37b149c2928463237947be0e480c6a3db149c29083a8a3bf085c10c91df219d47ae46288f3116147a61b685b10a3d47968f29070a3cf16c42f151dd807247728f2c529007a088a8f1c20902f1478605e81ad037207ea8efd1c521ad477607e80c0a3b70dfc2f391d990a206f647288c681f306f407c80bca3af157c83851bba37620128eac209041e0ce28e9c55d20e147461e791cf88021024880856900a60e6a8e6c3e107a1472e25f9108a3930a8410c853f0a52149c2908ea10c9e147c2b4856b220242e403383ad047a471e359815305d94716294852506360ae28e1c2672383443c2ac9070a37f041403e51bda21212fc22c486590ca46ee479884ca373005c007807ca36f05840aa81faa36b152c01b846f070546ce3328725057104ce233810f026546c63598153092546be25a84bf22120dbc326810f089d46b639880ef11f223ec3ed47e7919a1f9a8d5c6d70dc61e128d4c5530449469e04780bca34b086c10f8f2a8bd31b7437787848bcb0dd48d245198bd214642f251a58b92026c1e751a3822a044c0fd5197a32e1ff28c8c3712321459e281861b082d200611091668f871f0c40051a18ffe21864508860a33f1da43168905120e233a8cec8f310c9466e1b8838ea3331ec442c519791e622f28c1c371230546564798804a327007c09d519187e2155c1c7438986e20e22440c14903f51eee3dd8880a31f15a41cd518d8f6a22fa8c5c63d0b45207e3dd881e90b71ed442d518990d2239443f51878aa645da8c2c5e710ca23cc462518186e246028c1c55b071d46061f9838aa2ff191c2d1517d8436088a436c11702751efe3df886ca2f70dc41c65173a2e63e0c2a88f8ca2f323cc3fe5177843608a28bac56b0b2d45ce2a9855f1f6d45c607887dd915217fe46b87dc8bf717fc29185fa8297053c0a58028a2df05140a18028a2db0334077516b80ce08f28b4c833120e23da1aec34506b91a4608b82b68d171a44292868aa2cf045c32e82b6a2cb08240a3817ca20f06340c883d0a1eb459488383dd21e945961ed83d921f9458e3b9877122c3017c03181faa2bf010409d515d86d211ac1be515ba2b645740168f6ea2bb3c7c8adc02f00663c428acc20706b5) (ReplayFast.packedGroup 6 0x44ae808912a897313dc25c515d805e482a881c7912439243e3c49214921b0d148e8490b89ee4a1a484c3dd2471241e018923e920b1c5c88148fb8696493247cc345242523d61b4923291e70da48fd48ef8b6e481a473c4f723ad23961b5918e91af1e648e440f9807203e2456c37523bd228601c88be84ef0d2c13b4253842e094a128c21704a10f061b683c0913b080c8b6450d89ea14321cbc36b072d0e761b5839c85af0d2416b4231842a08c2117c215045d09e61a58278877b0db41de42d386920b4a13ac34b04e90abe10c82ae86b70d141ad4359868a0d621abc34506ad0dfe1b4837e909700dc8ae437b86d20dea1c1c369070511361b7844c87330dac1cc439b86d60e6a1cfc36b073d11261b7844888a30dbc228444b86de112a25ec4f70979101627d84048f83212c3e048499096212241dc84b107520c642588309037212c40d480f9096203a3f0c84b0fc1077645681dc8fe722b43f94877915a21da41ec8ad11391f7e45687de801720f400547d7907a1f5a3e7c83d0f9d208e41e88228f7b22843de489591422252441c8a11105022646b808891ab235c46a487591ae21d240bc8d7102d20964778824911b23bc44648cd91f623e244cc8fb1131221e47d8886906b23ec41a480b91f6202a45ac9071169225e48388969113241c4444871920e21c2419c907106520a648388288d43233435048df919a237a449c8cd112521a647288688fab23943ea489191ea22423fdc8f30ff51ebe47987ae90f723cc43d4769921e1da245dc9090ed122e64868768916f242c3b448b5920a1da2350c8e70d41147e45b851e916722d428f48b19166147a3fdc8b10a3d1fe645d851e8fef22e428f41dd8ff207723e8c7f703b91f063fd81dc81131f44044400b8f82002a3dec7bd00151ee63dc800a8f671ecc00547af8f5e002a18ac34706290c5e1a3831686330d1c18c44bb89ee12ea23dc4f908f511f627c847c880f13ec20343bb86da0eea1dfc36d077d0ee61b683b8889f0dbc227450789ea141a284c4f50a114a6610f92988a17081c285438d86e20e32932c21d24c90e3e1b8838ea477140491d526986ee49a2111c21b04454aee1029210a5731e648ac52358b6e48d28fbc37523ed47e61ba91f8a403199c90051d386ea474a8dac36923694ade02e91eca36708848d951bd868e46f28d4c21b235147961ba91e4918f0dac463438b86e20e2a95ac04523014ace023917ca56301241c4428d86a60a32112c21b0449105e281841684bb087c12e4261843e098212fc21f04bd0e1e1b8838687a70dd41e943cd86ea0f321e5c37507951a46110869085d70d4417542ef86a20bba178c35105e1114e1bb8452865f0d3c197423d843a08f211cc21d047108fe10e823e84c7087c13142b384420aca15bc221056d116e1bb845a88ab0ddc22a4237843a08da1d5c3730755125e2808496892b140424a44938a02124a174c35105d10bb61a882ec8577088415d42b584420ad215cc2210571099610f8264875b0dcc1d643a986e60ea21d2c37307490e9e1b983a6879f0dd41e743d186ea0f4222cc37708b1123e280848e8923140424844d189fe1342883c375220d4a4e1b99292a0270c3480952af8ab2472a931c37724c5492e10f924aa55b157490251b18a0246c286bc22121ad471e1a891c6a30701248c152ab8a9e1a2211dc57f04754aa67ca90bb04ce42a2953c1af03f54a9601b8380a547489c1c052a18a5a1a22401c8ef100520ae477882a844f08dc11c800d0a42089a94fc67d253b0e0494dc85511c142fe08690c09feb3fd485f529984fa024c13052978fd2238294ac57d0aea1be2145c785051607ea949c0670afe0eb2892c0e101ba00a21c0c369070142f600a852722ed408e297801d23d1404e1a886a9028e0bb2285c4f50f32142a808d01308be11b42349010a027408c23384632025408e811846f2249115e1bb84569feb4a4c7fa846f21794a4e23384631fe54a460c181a4a24f11bc2339126839b1e4427c92870876225c44c890711f6228c445921d039a11ea947c54d0b494a363c884a124f24a2e10088af034a1fd642587f4a513081c938528783121c4c21d84baa50b08340ba41a3814e2fac0d1450f89ea143a5edc4a1093a2f6a1c6c03f07194a0e28084fd09654a062ba85a4a4ff1834305853ca4fb0d440a382e8a4f7229c476c8ef11d949e627a82010a1549de2ac9176a4eb0a0c31c82989f930f5c1ee8fc8a44b157c912512ba03244bc230912aa1830da401b8131244e0e0222bc66708ad42fe7fb90c108ca42fa939ce011df6119476644578246115a938c4f50f32142c8e7835c8973061421d84b8a4df077c0f48174a4db16cc040851f04a222ec404c83d101149ae0f381f502e90e3e025838ea4d3046422c5267a4c2499602d823ca4c713fc2808452a4c315f42bc8784855b0864156525f841205d292ec3770232115a881c79d2205496e1bb8456a4b315a4029859724af01d492ac8c10f9b22843e65253841a05f2928c3730ae60ea2927c21d0aea08e2926c0cd04f11f0e28f82310f8622ea925c5c90136098a924c7870ce61cc2114c21b0aba08a2923c5450b2d491630c86150a790df61b4837ca487085c0408252a4832bc459f80a7182948c61339230a47f15141c0523d8eea1dac37f523b8292124a91cc0352465)) (q (ReplayFast.packedGroup 6 0x1954088844c9baf380c9c394191c86489472594131cce391c6eb9421006e11bc72e864f10430ab441087e9026150661a78351056a0acca08c525002245da72ed4110582390a723ce67069e0d441a693b5008e39747219177057e154c7239419062150962ad838ca847041414b5421869e0d44084810d0566390aa0fc647053150762a8838b87de0e2aa09d4131c05506e2a8838ca82b196c9345413a83607cc0f29413255a15748bb803d02ea07cc0f29414a827489472594131cce39746eb846f18cd506ea098351069a31c41888e4705fa0bfc5c44e5d9cce0d441a6804722ee154c72e941918e20c443628e46a8331dcc3bf86f902d61bdaa0ac6ed02ed504ea088e4328260d3c1a8834d195e0bd47238311282a059c6eb82c11c06399ca0bc03d045150461a78351282150560f981e51c0650540bb8dd70dda0b0473354158ee61dfc0b592ad240a154c37b5413869e0d441518e4328230ad41598525002245dc701540f86a20d4ca06c05b046d502e1a3870b116950260a0869f05460bd416a88f9105220fa996c20326594d7e332935e8e671c2c39954078a2210baa02c0a903fa069a9b0c0d326c1500e0a48176a803075407753ff8e121e2c10093ad26a14ff68fe837ca75f1e2c9d753fb8f4a1bea97bd2f706b54fe60c193f78e160c5a9fac79927e14fce1029376a7e3081428753ef8d3e050416b4837905620da9f6c3f90bf54fae41a88baa7d3180c31551c3811e087c8e152efa5de143a9f3c7610c494f969f291130d8e455a9f2c6c30d92445296bc59125ad4f8e2ec8736a7c3054c24b53df8e124c529eec6990d9d4f6e090811d03f5450e8a18fcf07b244b29ecc41708594f5e1a7818f03f54f563ca85d927754f4e2a5837f25374a6c33d53ab82824eaa9e8c24d264d4bd6103824d0e26062497a8319106a21029cbd39706fd4f3e2df826084ef47d413b53cd840e4bd29e5c83306314dae0c2921e8b5322d49b545a78b4e14842d44beb83fa1f7c3f98beaa793033c0fe93c7a6a21f763ee80eca6db4db407653c5807202f29e1c5550d114f060288230a77f171c13153bd84024d429ddc7090e654e8e9d181a4a3671dd48d982eca7730ba435682b8a76f0a8c8de53b5822e0aca9d9c15309294ec60a48494a75f143c9d6d2bf0e6120c616a88310ed14c563c59314a7571a7c16a53a98f1207f42ec80a7242521e63e08878a74f03bc96581a4a74b1fd40d353a38fe620e2994c1830e164ca40d352dd8bb24b729d0c04101794d5e9ab83bea73f02cc9cec7d710ad4e6e3de8806a7331d8439953978b2e4e568c6884ea72700ec9198028a72300fc1c4538f8af60eaa9c6c7ef034d4e2e0a38178a713148c299868ca70f15741125385a2fa0894007852304c14e0e44688a6a703153c34653558fba4d529bfc89911494df61ae937b834e4de63f98846a6ef033c07647b9903e1ee29bac18b031a00a29b9c5db0c554dc632d925ca6df07ec172828ca6db17fc3e84873913221ca9b5c8cf0c554d6e2ad868ca437181406688a3115220442ff88d524364d6c07653698fae232a9a4c78d26914d9e4388404a6cb1aac3c2536387624d863048404a6bf19843c2535d8c1209da9adc2670c554d668838416a6af1efc3fb5355819a03b29a9c77b05194d463c5850ca69f16fc12f534d8ab645ea440c50111014d2e4668840a693080c055932ca68f04e409b8028a68b093418c534390ee22e29a0c4ad0e294b86970862aa67f0754996533d8fba143a99dc8110fb14ce60f88174a66f1c4c1d884bca66b052c17747e18fc203b2999c72509a14bc610080a725764bc445481d50bfe03b2998c14705d94cbe02080bea65b0d7497b80eca6574b9431553298e661fd63fa8902a64f06243898318a64b069c991d2cb01d94c860c484bca63f078c0f88176a63b051c177531b8aea4c6602d91e8905f1fcc41753178f16177498ad2c10a194c4e0e58318a62315d48f4530f8aae0e1a986d2f706b94c2e3c6835ca6134b2c07553078ab20892982c60308094c0e2bf83aaa5ff1c2425e52f184024bc296ec78925fe4aea317c70b121e181412688cf102220cc96e82768c5318bc3ad8628a60307fc97e52ff914a22a446688d525f54bf63cb835ca5f71ccc3b0862aa5f3093413b52f78fbe211a943c207250d4bd63cc835ca5e700f48bb52f1a5764bbe8f781a6a50f1e6494352ed828e0c42975c8d50c594ba60c181a6a5cf069c8f7850ca5cb212446d52e3807a461a970d2d30a1d4b7e0ae81faa5bb075418c52dba46601f296cc1850e1210ec25d52d78c0618b296ac50d25a722ac46c52d190e21f62967c60904f14b362ba9264a59717fc3f852c98f76214a963d2170e654b16446847aa58707c40be52c18e664afe46688a4a57b4aec3ee80eea50f0d74423926d91561432933c8550fed493640487f8a47f011c8c35239916a228a8b8c205015645c4286523380ae01640fd521d8f7a1fda407c80f120516862a685a097d72fac0d35215a2e24aea909c0ed0c561f863f088daa417152c94f5209819e03ba903c03d22f947fe78f84671e7d47ee41d88aea3e3048c33382b8a3c3003400c813a85170d4c14541a383fa068a8efc04123c1476e10b926ca3af0da48ed41cd8d3207328e8c21d24cd472610091f0a31f0da48ff516d86ea48220ecc2ff03b1) (q (ReplayFast.packedGroup 6 0xc6c3fc8f2a8f8f1934099867f2876067c394943d1e711f0e22784b507a252ac79a40a38a4a14fc29087c3210a193408785230a7e14841b788210fc6086416087c70fd2220c8ae8133033e1f940298cdd01461ef23f1c5230fc621f442d8cdd07b641741e784090802416c470c56900a60e6a3f1c44f096a0f44a55905c8f8f2384410864d06de19fc33e8cb10fc621ec3e38589147e51c466e48218c9a043c83282c11042527c3e34821848a411411e82cb104142162908bb3048e0914842907527824112842c64d021e1494291853f0a42422484282b8a113149415b5085848a091c91a836f2112201c441844d089e11cc25a83ab07a24212844c3130ff2422416c91e904f6412a91ac05319ba0f6c91a83d1079e12d4200844f28b6239291ad06d05b240f2842c31320d6422c84282d906360f6c81d904f14b615ac1339234a1130c4c82287f9063640ca3fcc5b304ce490a3f2c44d089e11cc25a83ab286e42223e3c64d021e11342278473096a0eac1e881310fca1f1c3fc87b721151fe666e87b707b642123e1c7f906de19343e18c66a7830b6411e4f7d8ad64f023e1c2c3056e0ae47c78f8105960b6418d8f7b1efa08542b5824500a216cc3e147f98ff20b047bf47f98c9a043c1b78bb3048a3dec7bf8f8f047a47a410c82cb04f60ab47be881d104616cc46e87f90b1219f2a53d4a71f2152be2b48596a95b041c0fd54a7a14e529c79f54ab87b63372a54d45b0895529e08785230056003c1b78cdd07b642541e79499080242342b48053073628fc43187eb0016028c09654a587b60ef2a50c2d9056d4e6e2eb8cfea2e73fac852802b0022003c85185250a4645cc087836f1e76528416082c320c641cc15b82b905b20c4c18d904320a6085402885b304ce02049cd9242a947067c394943ca943193466e810f07b642441e884b5089e527e442949d8fd604c2a4dc14909214f8635993e0a933148c29084090752005c1e75185810616c41ed9185077950fe1a7834d038e50faa4bc65b292b12fc93454938dda48a2a48c1ff26f9523e08180c2a6f3069c9bc88f8a91b044432a844ea8ff1d3ca39c5550d1d474e1eb85b10bcd23c642488f087db0fb48e9546d8f261b3c478884906b551963c9835aa8c31d4c19d54518a4651ca71ac10d006e20823e8c1c91c0d022604487d09b4f50ac6d34e19802e0302705c52d0a4a1692703c011003e02fa6ebc38323b2178a6b8d2c9089932c60878130992f1d542fe4c3d88c619f2154d199073507de6eb940f055207dca328d79005a369a154d46528fe07dc154948d07e6384a47dc8fb006200b46d948fb9b0a00d46b842ab8ad216520fbd48f0552519470983f1069e0d4c6eb8351047214ac11b801704ca523ca328e070552013ca308e2f28a2386470983f31b4e0204a368e0b04320dac2b183d50f0607dc71a85410b66099c1ef84172926187c21484250bc60aac47d4ae7801a45ea155c2ab118923ee1a7835106a60d345738ba1195e325c61e8cb51962182447d91f511ad0aae3d782ab0ff55196a328dd6a91f51846eb948f28ca38baa47cdd728ca0d4c6eb8351047208dc2b1804f0a8a0aa41ea940f06fe213c8c6834d1af2523c70794930c3e52442c9549386a60d3414c54918d6e0c42a47c8570f9e091c03a524f8cb6496a154cdd7249e0aa2a46c0311af152268fe8380a49b071405f42a99bae519415452358b6e493491a546b848e00c4a3551bba3760dfaa32c35106a65194a44548b8a5617f2a44c35106a608dca43c00d22ed514e1a7835106a6513e12f944f04b90aa6a2982a91c5e151470942a9a8a6375c1548353069a52163228298a90714ac2fa54818ac608e2a3fd40f1bad51f62aa86870a6617d2a3dc61f0b2951e625f8452a8ef11bc85f54758d8a31c2a39c5330d1151c62e987fa85530d3c1a883530552382ca388019057614b411c547186a20d4c11b546d869e0d441a982b5056614b400c823e85530aa47174e25810202ca70fc4bf07a1326642a837e85530aa4a078d7885530864a28834f06a20d4c11b82391c26386471a804f002e14ac296856306d200c41328e070b660aa470f83cf080223948cc885b109a22c4479865528da3892154c5b306d208641a7835107ae021c1bf884d0ff61ebc15582a9193151bea35837ea8db0d441a983dd1b4e12fc048845907a20064295823ea8d7215ca34c7cf00e9519e3e68074a8a7375c1a8835328a651962908238a8c716cc3fd5461a49e375aa2fc5b70779517629583cea8a7514c6eb5297821a0b04a2a929722b951562a182c128a9516e3dd885ea8b3150c3619258a8af216c3d954558c9e50eaa29c35106a6466c0068236a8a30d441a9857f00ce08fa927c35106a6493aa27c52b002e08faa26c017017d512e323842ca89310242f254478ad20e5a8e9c4bf23a5511602e83aaa887156ca1a5441808a0ff41c4543f8ea60cfaa1ec51109e150ee361846d0cf950e61ee837ea56b156c95a54378a2213a2a1ac3ef070d50ce2a786e90d0e14b42d254318aa20e1aa17c03f2335206e40d87689ccf0d3c1a98e66a85b003c8bb542b86a60d340818296a8530d3c1a9934ea84f193c086882105fe508609892970cf94da69b480b4a827020405a4e67811e097272ec55707f60e1a725c56900a60e72723c3f70185390e2b983aa9c07) (ReplayFast.packedGroup 6 0x48d2a66c4fd09fe1d3c1ff84e695033c24540874f09fa13fca5dc3f509cd2a067848a812975532e1ec8382a98f05aca62c6f9250552ee78594bb1bf600cca638ef7298a1f9c42991b51d860fee1fd9234a98b043ca62803309fa13fc096819f29931d5427554c7a98a140427f837724021154747801102120b048c881311d861f9c42991b4a98b140427f846f08ce3b0c77b919100221152a5dc8c91dce0f541ec930f1d8539e61af83429193140427f88c91dee140c73c83d3003e1152a4ed49d10ad39e64648ef70a66498a464c4ff0a0623246e483e523f12326a5d8dfb26063c24a618e7904ce16cc1b784fd09fe071ca6287290ea63c2c2a384e907aa0f9c2f38ec31192118c42a8908a98b13f427f84ea99af0f5466b54c389fe140ca60c09b0b920f4aa5fc117297b197415c54bba9763c24981c3e3260552eea5d8cd31d864d761ef935c99a700cc087836f08ca334c48454bb833e13f427f83e109d152e639484eaa96f005c05e54b5a8e23bda220c50109fe11043278ef724023a3a9f5c4fd09fe139a913c4fd09fe13a478492271d864d7477383db039237229aec4ff0a060f341e5933f801e148c8cd5227a96a0f5c77351598aba472a719c50109fe50ea6a7c31b067134ee32e868e9a4f034c9ae4a81a67e38ca467c8cf07de3b0c5408c391bf651c477b84631e16348e27e84ff038e2c363a984ea919f2a044678b0d1d86348c27f84fd19af071c2744a81919e2a0476183ef161b4e44958926a95032a0477383e10a0252d46934a8189fe14046a584fd1a9a140c69d8a8107620edc6938b0d1a9e180c1fa83f71e123724484803510ae1f5c6028795016230d61008acd0a192c3630f85010a0634ec27f8d4b0762349c21483f507ee2c347848dc9006a42540538e3316b2071c903926a919f13f428088cf07de3b0c61a835f19ae4a1c6a64c35986a348e61c8dfa986b05aca388c351dfd326664c88c899a7489c0964c4b894a30a6448884e919f233c9f594b705e6191428085031a4613f46998f0902060a541498c291b92334c62582670f32456413bc0d30c1209daa5bd4b71dce191478483db02063722a5bc4ff0a060f2c1e694b50a46003c8cd8ec2a96b13fc28191f9260637241ee8f08a7d7140c27e842e986b117477b48cf919e30d261cc46f08ca3c2c61bd4691ded30d627e8503085930be3cb860304063046975835a980b1e5495d8acda5a618b246dc71327d64eda467c2f309fa140428194b5186e30d461787950c0618b446988d9119e236c41588ab1022212495c8c1106120c3c5b98c051872076495d8acca96b0fd47848d991b9252ce08194b186be0a7a6ccc3d504ce38cc73c835f053e0a64912822501d2041413d8ec30a7e36647308051231d52ae3cb8358a5d74bac42254a78e1223e4a52d34b0e61528e08c845aa93f067c09654718a0213fca2b54698cb6498aa2bc11908a950ee1bb9200a86f1d540e384eaa6fb36ec9498daca67f1564902530389fe140c2de83caa46b13f427f875509cd47fe02e83a6a2e702a40fe8789267e4df28aec517070142562d88dd78a92375a844c0672605421627a8671220638ee93d86ce9ba31e8c37f47018f3a1c021bdc545085e10d41ea861f06f632c69ca8594947f1b24121859690634f6c92d4607845e08c4303869b106128de79682c11e3d232e18d924a916701141c34883a8b61122410c35f067510fe2df85f8870b14b411e40a38cf6175c2c940a184c214ac8f4406f8b920f42022c045007e012c02483790ab6155c1c28551014647fc006800f002200ac21f806f01411ffe21b87290c3e1782050c4671f2101be006800f002200ac21f846108ce4294087852306de429c850882104ce41541318261063609bc13d9067208e08642b5824500a208bc3ff87cd0f7a028403748219c7638fc291853f0a4222cc84a83d1079e131c2008883048e091483b9047047a47a416f80e51041220e29f94990a2242342b4805311c2218c8cc87cf117a01cc2ca80e9110522ce2d883db11661f4c3eb919d11961f0c2f184010c3e2316288842c91670f6c04180b3016a03a40cf94070a2213c420087292309220e30f84368167020c1ed80b290df003c130443f9fd610fc78f47f982e2057c0fd443f8a4a148c29f85211ede10fc7f785230a42117c7f28fe907a20f3c263886f08021fe2437cdd51ba2091c1228fdf1fb208f48f4828105be20860b881fa8ff352647f1805311c251a443147e989ce064427847e389ce1efe27885d38322134221fcfed06de16c41ed8fef0c9a117c7f4843f10de21ac8ce87bf10d21f5c3dd85d31fc60eac23988c507b616c4041836f0fc61fdc2b58fd90fd2179ca5180b48fd3099c7ed827b04c11f8e004821908a23f7425a87e28ba715a451b88b2887f0f6c2d8808306de1f0c1df8401087610fc1d48fe30ad2014c1ce8a3728ad028e007917301463c7c7b785d31fd91f8e28887e28fcb0c6c15c45d38a4614fc7f785d31fc65264a558fe48ba719341b78569147e33741ed8fe507a20f3c25a840111c2217c42d88df0f7622c422485d308e611d433d8d031fd21adc26a84b28fc7139c274833505711f1e42d839a8f87020c2d894a481471494291853f00560044007800d021e529c32680a31e7a3c443e1888510f61fac40488dd0f8e0b0479682b90626)))) (q (q (ReplayFast.packedGroup 6 0xdca75d225296953a6a7481f50efa0bb42b4856b0ac649aca4592651ca153a62c1812729cf377430354e58a02140c1d254e38a02140c6c592931afd53868fc811701621ff49be54df8a02140c74d92931c914df6280850326f953768bc87c48c0f14042818606a9b7191414d54d9811e0982a31c7cf10c547e66ee8dd487d313fc28183e923f14fae6f9943b1bbd30de27e850307ee30da9aec11724594c0e2d887faa42b081490a4dff842e1504a314ddda56602c41118da4816302c498180b1088237fc9f594c31bba15049ae8de7006a0f74a6c53eb9bfe02c422092b3298638242d982670a824d7470b803507ba4faa2e7c5cf0b254fae8eb872907c24faaa6cc37f016b16cc133808107ba00d405a54d7a72a491aa65c3132461474e9ca837e9bff474c6ff54bb820a0f8421754b9833e13a205ac4fd09fe02d2747ce8f109d4e9e0fe93a6816b215c42887d7037a02d42f39437833e52e29abc19f09d54d0e2b58051048a08ba94dc3ef272148d601d8eff003248b60e3813a9dff00ec8df436d9db64a4c73240b19dfe02c41b691d3a56638e21b6c0b109fa13fc91680b10882474c2a092b306d9359634d88b486db51c422084fd09fe385c71481c709d61ca43a98e3f06da3594231864d2535474e27e84ff23a648b60e394d6a3a700d4015917d1c2d3bfe38680b09acb1b0c3628e2d150305ac708470d89fa13fca1b43838b7e098a1b6c44106da0efc77184631ddd0db627e850329960e0c1b683d50d2b041421746078ad615a4285ce05252638721dfc3d906fd0db67718eb51b1e3bbc1b78463120d0346103879906b6473c28540b19bde03441b68de7006a11042a283d906fe0efc1fa8dff010616c442881bd10ae1f3c27e84ff0162067c275872923a6177c053861f0c0e04146bb805300e102c61fa8dff1bce00d4220854506fe21440de884f231a215c3eb94d509fa140405880e90c0e187c2c985df0d6e1ca42598df70d861a2c700460789fa140c21a43bf86da379c01a84410a8a0f641bf8851037a215c3eb808309fa13fc28184e909ce48d40cf87291bfe02c42d88eff0bbd0db61f7836d07b648d46ff436d89fa140c216842f19c60a5409fd287197d03460688de7244a3752068cdef027e140c2808deb2526376c10a836d088253542a2803507b20dfc42a85b51bfe16c406887f70e52192c9318df3087a0efa2dac4fd09fe1d54a5d40d190a206f4426919d10aa37ac1ec85450a0614049498ddb042a0db4a6a85b10f86177c3fb870d01a10efe6f7813f0a0614046f592931bb6085422094d507b200d42a2838310aa0db43fb870d0a0614046f592931bb60854a6a83d9006a15141c1885506da1fdc325884d233a020c1de8851037a213c8c680d10bbe164c33686b71c0248b46ea40d18a0614046f592931bb653546b284f30c42188c06882451baa35dc95b822481a3213c8c6884d22f2165c34a88b910ee101c06880d3045d04fe6f58a811bce110409f948b1aed04fe1ec80350a8a140c2808deb2526376c10a808306da53546b284f3048a01449a1837f1c022134427946922f246743d7918d1be608c41df813f0222165c2ca946b0b6a1e3c3034a818a0614049498ddb042a020c1b6844129aa13f427f8a8107de37cc27392350ea637fc70085410b620f6c3269356a9af0fbc27453438a860144122802d01060dfc426884f22f246748c68231045e0efc1dd85970b2a1a6c06986050b6a1afc9a18406a9ab1404281856b0ad2376c9498dea90f321e420254d388860e543d754c7819e081499ed33d01dd52d628085030ad615a4a51ce4f25263aba9cec03b22f93b5628085031cb64a4c76a52278a02140c73492931dbd3c2e28084ff29453bfe074861f08653bde3a885f69dcf140467c4ed9a33a21341bf4ec3806a02d43eb885706fd3a96969862a871b156c1c694d29d1f46342c94dfb822e0ae26e4d413273a23d26ccc4fd09fe1d4c1f784e69adf01542b6839a987319542264c37820610ba540c50109fe115493180190a5a4832467d27b0da521fe1eb85b110fe1eec4348853077e000c47a48c98a46098a360c05d2419110661b8ec309fa13fc22084eb0d8230e40e38dfa8d8313f427f844109d6067c61b8ec31db20fdc6e4803511923b9c54083d70a0223d442b87eb038e37ec669812d1dee042422a4441986e3b0c76c83f71b9200d44648ee701062a042a483d70b62233c6b784f30e521d4c7858eff11ea21344298851233a237c0de83bf0f86179c2ef861f0c06366475284411dee193425b867b0d321b048cf4441986e3b0c77f8a810a92233c28084ff06ee4804a3884411d1e37ec160867e9dff11bc23194b51bf53b6627f84fd09d2139c5408c371d86232477383d7038e0cdc6fd8c391a564a1c6684c3791923b9c54088cf09fa13fca678ef7186e10ec1fe8dc907b60fbc27384e91a56071c19b8ed919a2126494443fd89fa13fc1fe81c909d130dea678ef7186e3c2c54085cd0ee21df4913846708be37eca638efea44f13fc1f792271a513b66a678ef7119e07d40f38eff02ee11d4a458ed8a99f140427f845524c60044292917a986f30dc2ad94cf1dfe0e34a6894d3a4d61bb494154d18ab60e2aa67c55b119e07d40f3849908ea3b64a45838b02ed522e280850323fd3c26290948a95032a046e48f0907fe) (ReplayFast.packedGroup 6 0x30e623a8e02961b35ec714845d120d22de2c1868923f2022405883e910020b6442cc77d0b061dc437f8859186e371242cc8590d9230dc6d8485989fa14046858d1709363402344c8590d120224a0b8e2c90b30fa4344805b07e60b4c044804b0a8a00dc1c0884f231a213443d8127026207d427e81e70a06041421a807d02f2187c008803d0b2622dc35b8859161a3834714847518712c36087810d1d1522fe1848178916f140427f865b08b51a2609380890c0f079c0fa817687e702240fa81e707e6049c0bb94171c2d0fce2c18ddd1c2d0e369c38e16825b1974344408981124e1c70b812d0ab6160c1c591f8825b049c1c64089a70e181c04485450b0636ac058803305a6043c1c088570fd604b427e84ff07e511e62aa85bf1ded0226044946922b238a2044d1590112533471c437b8aaa48ac3a885330bed02262c1837b02d647e4376809f22b222dc0258131006e15141698381109a4664029839d08f2238442b87cf0fd621ec08783e906d613cc096807103fa033c6b388591c1a086432a948d0f5e1fec6ff83b5030a022245bc17322b235ea1bdc3e906f622dc12391590b5635ea45bd1591c2116ae01c805b117d0dee09884fd0a0616ac081837a8b57160c1698d2323f10fa62c183e91ad90fce0cf8b0c87d30b4c45b8e4f0b0639442a283811d7a215c3f584fd09fe04b40cf84eb07d21d4c73443e985a6012c45b8e4f0b0639442a2838110a206f442988df10ae1f3c1f98e571d7a0fa472d864d21820b0c7208e051c921ca42d5867b1caa05cc3aa8d7f1cca1edc1eb85b10b22177a720c8b71c9e151416985831ca20e0475e88570fd613f427f8dada93e13aa2d5c2d3009622dc72785831ca215141c0884d06d604c427f85032986390410b8dff0ff639942d58559285a0f4a5c3c31b068122de9128e0487e70b4c1f48e5b0b06533c72785451ca2533c727850109fe0ddc9008e4509fa12cca3492630d6e39a432582c1253d0fa602581f503ce160c24c8b871c9e0fa409388b702ed0fa628084ff0a0602c48fc8dad28e20fa472b8e5508ea33b468283b107e6337a5c3c5831ada160c728854500961404169838110a6237c5c38e5708ea33e25c3c50109fe2e1a75ec50109fe043c0868e5728763912728c0371adb37747024b9180020e025c3c377240251a472294551cd122de01f82d309321dc43be8583269a1bdc6808e690d86396a42cc2d906db0d7c18842d385a60db442c88b71c2e11bc71f48b7824e140427f8b8708de22dc9394b878a0213fc75c88b788aa5044931485986da181ea3493871c510db6169846508ce118470b8ecd1d7a505ca4994c485a70db42af852524c60b4a2b1c3ef07110db628084ff244a0b4c22a801122f50b4e0938e2908ce118471f838d1c5902d601787b68097142c05a854510b2012c29f917a816b160c2858ddd016a48941698858816b142c91285830a163774093856303ea079c42c817706d2158ca718907109e463445b8e510b06142c6ee8607024e086c93590c11722489c1608b87260e088c16c836d26fa089c13d80b51ce92e46914856329c604c435b86ed248e091ca6f48b78a1622dc9068ae78a42089245bcd690a171404281850a86db1404281836c90b3140428194a28d832b9c1d34607821e043430394e10cce2e1a2b1d48b0ac63872303c50109fe0424087845b29c1158e2b1852125e5158e3b8877d0b061b042b18b870c0e537c70e8ddd282e489c37c86bf858651d22b2c039011e21622b1c6c11ca2016c0fa877d0542158c176823c8ac71b0472892650ac63874a0b922705820a840b990131daa505c63886c3244d158e2c1816723f104c62b1856b0ad21afca7186c102621592303c6c129e104c62b585690d7e538c09885630c0e4bcca0b8525244e0b0c16094df116e2e1a35fc6bf0b06181c24c806b03ea079c6ee812702ed22de72882d9056e00649e046bf8ad215ac2c18ed50d7e53cc2b4856b116e489c35f81310ac60b043038b87172235a6006917c972348349e08e50970f140428194e8916f4e1c30346bf8b06539c03594c48acb160ca7341318c0e53ac2b4856b296a04c4169c46f08ca53b49134131a96a15a42b585170a02140c0989293217e391471994e1021e4302098d4b5006e145c09885690ad60b4c9138381109a207428e85631ca2159485f8e890cba0adc00c823c8acb0b2c16c8e89021a0ab2169d4b5006e15a42b581310ace159428b851d0ac64a7c1c086bf0b12215c3e782d31ca24834a45804f00ea538a169c0370702214c46f867f05e635a428084f30a064a4c5c888b7105642fc74482d305b22e1a5c8c4ff0e122e426b4c5010a0635b49498d68a96b15a42b594b51daa04c42c194f382d647e2a78ce5100b64f02a76d46929c1460e1f99182a96b319c2b4856b29da489ca3494f129c21174a5a54ed8ad215ac2c1845f08da53b4a7054f18ad215ac2c1946929c2118405892b526f904c62c1813129cd53be0e284e8a9db51c48fc54e99d124a4c722413183ea079c09894d5824e05e2098c131298a5352a70c5010a06395c9498ed0a9ab15ac2b494e90b065382a62c12724d504c6a748e330ad2522c768816929aa53bca76810f0a2e160c09887e710a653141c094b4a98b1dc43be9425298953be2b4856b08ca119ca5a9425244d53b630385831bba)) (q (ReplayFast.packedGroup 6 0x5fe2a4817eab8f0bf44864d678402359a975c79725d64c02ae2c17502f6052425952e18f2a4b82ae1d3db08a94b862ed92e0ab8309346934d6d830a35b2969ccb3049a310240bc7970c550b5e87a92d30c5109d616b881704e956fe3ca92e0ab7b473c9e654f78ef653daa6fc679275d21663c8849f29be2162addc1e903e202748b741d38b82102c1e541bf837e074c18b52e7840a4b9aadcc67109424ebaadbcfd107b6451295fd2bf24914b9e05492e6ab6b47c49f0482d80aa08c240bc817105956ce01c80be91f319cc3c38203060623e4ad8c8f127b956be2568178ab5b16e42fa55ab840e143aad4c8cd0e59569e0918458ab4b562424b552f80aa54baa7bc40f29ed568e2d890b8a89b0034a264d678306359aad0d1131f520f7487d559f8f2e0d6a80bc3d9202d56767f682c120c9566e32e82b6ab33007c15c55978aee0e92abfc5212afd56563c987971a35564e6628ccd093a330aabfc5230c394dee0ff937b2afd56462e083ceab1f023404581faab1b003400780e6ab17047c18e82b2ab1301841d455878b860982ac2c2a32755560e04b81fa8f071dec25694f70aee1e0a962c4d1114e10e49624e3b894238eaac0c017075153a627a94e924f147ee2e1825e862b08040c1953123f60c524cdc99d133614f29b1d36310ee211aa9ac56f0b451e0ea9a8782aaff07fc1ad557d86060342abdc52d0a66187245dc4fb266e1c4c45d521f8306487aabcc21d04420baaabbc8f70e6122ee44c88baa7474fe40c193a2aaeb16e42fc4e5b8c2e396aab9c7870ce21b3a813d02708ba405a062c0150046031246dc79711b555c60cd833eaadf19dc09580a91ef155b6a7b94a32681443e88790f907ba3e9aab5c2f501a155a61bb8373091d26c64d789b10a79559e0a3830d24a5418616090608eb31c4c0c484ba8dab196c34646d18daa1d643684783a9460e941d4940300321e0cab2c1b10275558e3c585069c771e4433b8e3aaac319dc3398bd8aabf0804aaf4d679ace1422aafc509114a02b43f78d7eaabb024c130555ba4b61342aaccd1f1a0619dc63947f58e621fd40d255578cf231c2aaac6730ce22e3aa9fc6732a7d38ee71d8506aaa7144437b55518636097aaa7c7910a1d55360548b26aa97007c00c80e6aa93054c1785547828211ea46dc34911b54a2e945850caa8b1fbc0d4554386161be2a9ecfeb2a7a42926b3d1ef1acd55060298e4b28c601caa9fc72f0ebe1b3aa9ec2c120c554ee19982b8aa731e2c2875537815a54caa9ac00d075154ce10092e891d7233447555318f2a143a87ac7950a0d3e9687a8fab1f420f5c7d2472b8e5622d2a97c56d073d54b61eb88f4aa57066c0c98458a3cb0f948f2552982a60bbaa93d1471fa60f6489855259156141aa84c11f2a11548e9ed8458a74b06149d293baaa431bd42d341ab825606a60d481cb0355547e095928caa3b00041bf551b80c608f282dc30f0b4d3f8e8468fe30582416aa80c08d2a01424e8408f8f07b2424aa8cc5d90bb633a2a8bc19b065d545603391e8a3fb47f403c54fb80c653eaa89c685068554462ec85db1795543e1ee8f7aa32f15ac9a191970b2928de51b8f3eaa1b066c0c88340aa17019424383aaaa130c7415c55078bb602b41d88fc6a96f0034a5b54f3a9e6301c17a8c12aa0b411c7ec82c12069540e3458560aa0306cc05e54ff87ae23caa7ed1d911e953ee16f823ca9f3210c41593eea9ef12b49d854f58642098aa79c2f906062ff2a78c33316f953b60e480c2a9d7144421a54e98e2648e2a73c01f0179538e9ed845aa9c3017492854dfa4f6143a312c8d50c4941e67c3907907b63e0a7c3c3dd07ae3e1aa6ec08f0181533e89a914907b23f5a5f2c03100a24d0ca6e8072978f2de45e385dd17c9479620591e4a99b193c90554b584de4d0aa51c05d075132c6658837ea93f005c13054278a4a148416c93c100320aea418d4691061503e1619426a3b7099c8ed51d78a92475a1dfc035077d0b563c382d4a12b0f5c84a53e38f124f8a0e6c49f03994746a0791d0a2db0d4c8b6548d88d24c8a75ec11f1d79395e1028e56a8eb03ec9e254558a8a4a92380c34f0e014d8e0699362a66f062499b42278436089a881c4f52205094613382509efb09147be530b83fe4c2a9a0c211268124261b48908920f0da448348ef842e23ba730c1271bb90fa61f48e60a85b088410f941186760d0c0c7832ea76715144794251810216cc128537d88d60e02991c54b07014a7e023922ca527468c09d52818d664eca931c54f0dd24a02842c56f0ae21e1216ac4a1210906fe34d82d482030fdc00f8011020206fc05f524785863cfa913c065074d48062e083d2a17f15dc1d447838f061dec2808151092a3bde03081fa845f15ac1174ed5a4c2458411e4ebd83de07b4732d35f0571031e10e83730afe031a42cc49f10b1396e309853c9caf03343ee92ba921b1e644864e558bb21e243154407819e180c2034e5187c2391604c84c707a139063cd86f69c0b180c6024d7f830a359a6b8c49b12164dfc2844d6d840206926b3c201034d2c3605388b7819e4c8c97448598f224f721c7c55f071d1a2632782ac87e70b0470640899b3202242c186891bba38b445b85830d1247e4a38808907e6160c0588ddd23f2012c1b5885902ce38347148b0d08ea1954088845d1ae1) (q (ReplayFast.packedGroup 6 0x153431f85f6a1df44f42319138889f19342274fffa1de40042318ffea1df11bc23290ee90530a4421841bf85f20a8c38587870ce655dc4148833037d5a7610093aea7cf4f9c397569bac5a473cacf48998d4e123a445c89911155a6632386fe8c330d4c30c8784a5df080497741998ae60e920cac199032959ce01c9672ad2f02541e7569582925a4e1048176a6971cc49a5946496a715542fa490389f210645a9435d920621241ae56919df21194763568f8ae65112478c8f10d995a362ad8386ad1713dc27c8eb31d6e36d40888451231259aa9cdcd03273633720cac19500515a263079534ad0f07ac26856858e321342999c19b26651c7638e87210a795a0ea2d8398acef152cb3b56818ae21aac29e463584f64dba001c4fb09ee000a2dbc0351db259aa1e0c6350f09021e27d84f7010e16dc1e0567f8a5617e2b3ec7a30d4e1bdab3dc03f2c150eee27b84f509b61384687400390ba4664434884d0776000c1bf566b89f613dcb35567788c659dab3cd2c9070159de1c092c92ceb13dc27c864d089159ce0488028ace313dc27c84630c9a23d49648448acdf224c42f43b989f613dc2d883b8a88f13ec27c9446acdb224c252566b81060eeab34c4f709f2043c2255667823200a20c3c053073102168ca808504a6061c3d756658caa0ab2b31c4c308b2115435593b080f701ec9295661805a01caa35c05128d5597e3018c34acbb1adc338868b22a54e0e257807688fb54c49c1847cac0b034cb02565b807a016c03e565986a21aa43c256578bb241d2037c09b00dd593e033964eacab167c2ce853caca71a9c37c5651802600840605161a2c208faaa6c0ab2a99593e2bf83a8ac9b19cc611564b8d5e12529dfc323277d59267f082c120b1591e5be8b7b0ce62d8aaacd35f05692a36aac955718ce19cc68049e393c62a3c554867713e5278eaab8a8d0ce6278aaabc6712aad5916331865f0f09590e35587850cc6125ab20c575047945a68b4831891d723ac924563f8cb2195c3c2563d8dd648a2b1dc551286956c610187932b620d6ab1cc1fd014e069ab1bc55d0d1d4eb638d832ea59f1e2c33c870b1d474eb42834c7f81a64b3a63ec50109fe140c63e8c7f087631ea750cea31d4207eab1ac7ef10820d5ab19c6a50d4614f297bc20325ed58c60a382110d52404c1868179297e4feab17c30d26394bde97b80eeac5b1e549f8562b8792105ab14c6a704260c3c0a493b12682589e0bc803b2c1558963c793f1114e22a447688d50d961d9431640798d06390203bc6a70929000603c800100ed37261ee8dc8ac4719dc3388c72ac430e94acb95618af61e125ebd56118e22f5c33c8be6ac3f0874146561d8026006c03e561ba4960a329a9d35305e1586603083a6ac2f080c1ae56058c124d84b028278903713ec1a58609103609e2b0ac99d138228443178a54ac274bdc076530d828e05d2075c203261a03aab08c65b08a5453e8a7913281e34c34078560f8c0604d2b06c5210a5617dab05c05d00f958262e283caac0b21dc40c427784ee4f32995c089088104d63cb932b06b104be09a8005025d57662b985a2986b1e5461a5529821e04348705515881617929bec02f26f90efe2a283be82ff17340bf548d80625232a69c6b32a514dbe2bf9514a3cb17048f2487989f621e2685c36b29a532ae1a9936e993b5814aec8d170936342a5cdc61b0c1e0a6217fcb9b193a0bfc66a4c9d85f60c1c65542ff85fe3272653d5ff194e0bfc1838c9a994f329c17d8cccabbb103c85f46318c625772b03d09d04864102aecd60509425762b02ccfd1a02127c67c504d9f06099c82655e38b820f2a2b7c56f0c3940a6895901108d611748144f6580b63d928a7d14f08ca40ba94ed29d2bc63fba94ec46308de3f9a340c54b006e11bc94e8680945f29940688a2ea0a3414484f55edabda41d2b01cf6d25f93a963ca8ea521e958062bc8238a5ab1e5496a862aabff2e945de82fd173157f62b785530b4557ee60f9287181557b682582671f01573e25092889edb3cacaf695ce9e93302c4868c1e9e832e944868bb89e373d241218f409e273c6c1218f1297372f245d382fd17353d0e8628f6d04863d0a862c247048243125f2cf5b217643f45f29112abf341d479e8241208957b613395f49e573cac7885051a0a2099c7c54f2b84ce3caa97ed5ed1e79205e40b92fca5cb081c1008b3a902f4b9440b545f810e517aafbc055243957d67c682451ef557ce8b79284abe3152c85255efa0aa11bc7ed503da122091481e55eda08a091485155eb80a2014c81d55e9a00640342319004abcf0c1c17f8bfca183043c23290c0a99b00c4a664f3babca3cec79482431e5d5796af282470482410aaf2d037048a41ca7b4c5490a8a428a7b2c57923d13d86018920a97cb09145f24f259e4a11bc232910a9e4b43fc23390f69e473d847918f2508c63c9a7b0cf6108de11947b44f619eca119c7b055e388ca426a33fc64d0cfd57867fa8245214a449c7f555dfa0f63f842339082abbb15bcaedc54d0b45576624e8d06abaf12cc0a48496abab0c1c65f4bdb977a2f6c5d955d3974a03445dc55d1977a2ecc2508bb8ab9f414c1229032ab9b45bc0be51fd91e600c48fe55cbab9644b489a845f2251572eae5845d08d24542ae5d15508c6452aae4c03708de482aad3c6672b4d) (ReplayFast.packedGroup 6 0x3d343e390e3001243a4a0b90588f9323848d093428f8f05bc96f44b5a7c208da222c04507ba0f6c86f80a321ba08ac1ea80af010a0bfc74384b50a56498472883cf0a261924200840d086e03a4083810503f6458c7a6805311c2111443188070f9e0e6cb308237048e0b7c86a44b5810a01141ee83db21be028c86e822b096a201c2228f4d020a596c82c45cf9ca207ea222c8610ad20dac2a083dd008a0f6c86f83d5005a014c4708e4b080258142f283cd219212fc10b808123b6438422287bc896b08ac1ed83dd008a437c1cd91e904724c6402780191e9a0aa425a8273219112d602283dd07b6437c05190dd010a238442d802d0ad20dac10e854107aa085c04085b30f6622c482c864b096a173c22c8637a1c24f8422284471a09173e3258375097e0f1c870853d0c9a157487444b5879a12fc87093e1088a33b2154c3db07ba011486f83d5080258142f282a8873701141ee826f04f60aa612890c8810b0f7402290e5010a42b42ba86470b9e168a0a8c3db07ba011486f8017013647a4864826f04a102be2e284c507a1028e204964e810b01141ee83db21be0f54042840d0c6e03dc2184085808a0f740518ffd21ca0f6c86f83d502a243742b68055010a100420580af2192172404d806f1c3e12d4262952921c2191c15484370a22438c23a846129520e7a154d0e11ffa54a417f8e87020a3d342d385e92356438c895968284e7026c2e48260815f0f7402290e50c8e0f541ee804501463ff4019815121ba0214200808107b6437c1398267015d09ce02a856d06d608543e387b2815f102ca9484bf2a52042417f8e87015e10dc2898271ac8a1162085d66d10bd02be20080550ada00cc0748421297202bc15487d2810b01141ee815121ba01542b6836b042a028c7fe80331d020f6c86f83d50bca432413380810b6618dc21880e9020a3d3403887c50f9246548cc80850f5e1f54128839b021602bc1388273034221e231bc04507ba191c8724151808a0f7487282ff1d0e0f6c86f83d50812494400b8065079a131c0fd85152d49028e1ee804521ca0f6c86f83d522fe42b431b80a319ae054486e840924a2005c1e64cd7812a10341e64151808a0f7431b83db21be0f5485680a302a2026472883cd0a56148c20f85a282a30f74022851505fe3a1c28890e307b6437c28983d50146074ca4a8cd721c1028e02283dd0a22438c28a851305fe3a1c1ed90df097e131426384d721c2028c204840d2895028e1ee80451d0e0bfc87090e302a2437402a847528c607c424880a31e9a00b44638b4510c602a43e78070a8c7438c8708e8705fe0544a25d0dd19af11d40fd82ff1d0e46dc0ab8f4d21aa00b412088c71107518c3db4151a10a5884928958902a207ea31bc04507ba42b417f8e8707b6437c1ea8cd7096a12fc26290e10c6e466c8d590e90c9a17a4871845f2896100420490dd0ada015423a8883073d5a961ea944a8c6f18dc205842ca92b5914a4a517f87ba01148bf90e4ac131314b045499898e06c4274519b8c8e169a8bfc57522fe01141ee85cf8aa64162051c3d5020a191c218400988ea15a41b586c308be19340518009000e0e7442f919910b6237c45e88b10b9e19ea226d4990812466c006800f28ba0ea2051c64d0ad2151c23a86c3089a21f443d918d11ba028ab51c647086d5a0e02984752d06112a022c3d5008a00441c4505d8ab61a3a022d6a307b641741ea838707aa0e3c1c4804520bd41761ea838f2d3e4172b51c3d50a4a0e1ab50c65b2d3f12fc22c562f8d5258ba078c203014e03c2adad5b5238d599e100921126fe12eab32c5230a661a3ab0fc3ef256157c60848458abd3046494f53658a024d9299bd35f0575226e29285f490eb02b4a4841cf87621c4c0c49337097a226c0e7887508095086326810f2841560e14091e8a54f468c09d8159254d548e18e82ba910f00ecb3344718a1e11c444388a4a93f0ec425ec50d26fe12f2a14c8ff11aa3952a0fc5210a5a1a3aa0cc239046e14aca4f514b84ce434a896c3f50be944a632285faa2330394b229522a21309740499582a1f30c2c877c6a90dfd413630290078f2a2b34b164fd78f2a486cb164fd38982114a762cf252bd13afe08896649d633f4c3628fd69d571dec7b282ee9d2f14dc29485fc9d071dd424b4e6f8a9215142a591569c271514af84db3a1f2442423290069b0b43bc88c4b978a6a149c2fa4b83843e587a5c0d28126de534a5bfc6a9263923ee826908085ff384c1a683530ee6506474181f711f63a5c1668b7f069e0d443bf8eb1052e0a64a0f8b9716ca09347379429270e3b1421486f91b660bfa47dc351069a0c4435b81f706a60d3414b829923520894903917d04463afc290853f1b0a23ec0068423048a49641d48eaa96ff2dfca0c8e8296ff2dfc9038d8496ff07dc1a78353069a2dfc8948b8296ff2e040fb8353069a0a8c14c86471d7e09145bf4b8183ee0d441a9834d170244a612282990c8e3afa758c1f70482090c6c292e31d7d36ce1a7924b1cce3ac41ed8db2a05700ec94981b1236d409e813902b225a11948a55027a04e11ac23091289d7b051c1a88ebcabef051c1a886b31d7b1e14178832b1d79179e2d985e6903b02448ee42318ad60b341218597117a45e440e8231000e0ab2abbc2152bed06662808503033144f6082829aa273))))) (q (q (q (ReplayFast.packedGroup 6 0x73c2c6858710e6599c32895a2922f07f429c85270a6a14bc4d88a77161a287a467ca0927c22a4a43cc19f0e6645fc01180150522137c05f84d509be149c29a837106ea0ddc2fc8879134626b44d3899f076202a4467487989aa137c1b8837506ee029c43c8a9b14f2299c54583b1119f14447d84879814e135426f81fd10f2176c5308a59030a033c992487986e20ddc7dc88cf14ba144443c48cf86e23ee41ba8fc706ee144443c8a85076229b2399d17f0a4e008c29a801506ea24cc399893d052224fc48f88cf122e02f448d84df09aa24bc2fc95071271246e48f893f0c06149c29a89430bee1e242ec8935123624bc269893928524eea48dc37106ee144405688791f71233e30184e109c6135c4978943243224e2399c733052224fa399c8cf122e08043ca850d1146229444b87ef119a246c4a0891f0e6624a41bb8375266624e49ea833312851cce3ca83772a6602b449787331286136449c893512161f4c49b47338bb21cca48dc8cf122e45fc49986031236249e2c88c34919f0a4446789271236248c17b8527002a45dc8bf8933127e180c3ca8acd09ca0cd426e892f1252073c49c4acd928624fc2938535123e17dc1af9656919f14e401388cf12820c2c354833105724cc2467c92306e60ddc9f089370d32127c3c8891b060a0a4449f8591119e141a553cacd0a0d2a8699d8aa10f2a2a9a99dc78f0f222a7a977c95327c2258a96fc6032b7d4a8e1d889e691cf033c30193a890e74c1443988e6a51708142849251915217fc9f951cf825619e43fa44ab8d4e12acab44fb19f823f0c22e8fb0a2ff186c1b9837501ca105a8b3d3f5239e585a8b1d33b1a4d452e0729166a1f328049f08a82a1cb0c349c5509384124f5a83cd07921251d26008800f036e067239fc7490e7e1e12871d50d064a488a870c57b0d66511286fc183015a4bba86ec20125153ba61ee83d91dd143561009314a19315ec3539444889b0f7c22650adac92420a2dcc5b90b761e12840c79b0dfd3f3e83e909708ca3fa27e5c79b0d1d3da632d84589e9b024c04a85ca9d031dec3b786fe9c3f3da4840854120fd28fe34186850a79239684e86c5214122ce3d390f8916343dc22f90fe91071d4cb1b48799f9e11747e54861921200d49cf48378d4e124a403c03706fd1ffe2a2856b19611f5645983888fa7052435384af09251f26100850c8e5b15d42e7466d8bb64b5231bc2052a9d178639692170c4d173e0a3951a8463193c15f8230825f4a8c09744b58d665522222d4d727650e76107930c873744548a58fac85530a8c9db8837275502962b58a3e801701440054085a7b612fcae1969f090614cc2e7404584f609ca005c24100e900261ee804507b6437c1ea80850a820294007809b2192085c13385b3096a002428a800b21ba0dac083842f086e100430f82a91e9a238442e919910b606f445e88b10bc2164c82c866d045243a2154c009020e46e40524151aa9a2b22005c5150812041c2174009808a0f741ed90df014a025404c801705fe3a1c1ea81fb0012437420495dd0f8e0ea4246852b079613143c285130c9210b2004c04507ba002485687c91e9a0f6c86f80a5088a438c00f80850722002c36190e92d42438423a839c80170914016854124b1002602283dd088a438c04287c91e9a0f6c86f80a50132025417f8e8703f6007c00785410146437482c800b048e435411494fb21d214b4004969f21c1002e02283dd0f923d341ed90df01464374029802d0016519c403400b87ba011404283db21be029404d90c90f923d3405190dd00a60dac115802d0132025417f8e8703f612d42d98217003e005c03f854105520e6c0a888e1176208dc296886310b60f240a9845b001618dc45847c9808a0f741ed90df014a026417f8e87001e041496d47c78812489a222c3dd008a0f6c86f8085096a029404a809905fe3a1c22287c71e9912d62b58569215a028c86e4445805a0f74022851107b6437c05280950132005c042854105fe3a1c22284b30d6e1fe486a824724b2437420483a6888b0f7402280850a820f6c86f80a50136432410b85b3005a144400f801707aa11cc3e490dd06d6392c222886310b6091440488b1215a192c1cd969f09691f261ee80450a220f6c86f80a5012a026417f8e8707aa102424394ad085d11167259541233203a445e947b086d029602283dd014a3d340428445215a09141ed90df0f9243243d9c26716d50e761ee8045048a00b486e88831c950296042804507ba1114856856b0a820f6c86f83d5020a02941e683cf086210bca0384bf0a56148c299861f09aa438c87094a321ba015423a8009073a43a48cc8687117a1adc2c940a587ba011408283db21be021422290ad0f924324040856b042a0f54200840921ba01543ea87d3014a2392223c6d9096502961ed83dd008a437c26381e921c2111485690dd00aa0dac04287c9219216cc04082670ad608542a083d510ba216c0de88b10ffe438c24884751a0a2bdc22380a50f651ffe28887ff0fd11f561b584bf1c3e14cc9348ffd00661f5443195f100151f561cf847308a51f4e02283dd088a42b41ed90df0812437402a840d080202143e490c9010208541b582ff1d0e46dc7fe80332a521ecc42d88e48f930f542a082ff1d0e17242f294491ca2387c200840d21ba09cc870826f0f92) (ReplayFast.packedGroup 6 0x4f844a986970b0e252c30484ba83b3291c0ec8367a512161a0ecc201148e294c8b388a50fde487c0e6841b1372294c3c88347148e07644ff860913ca53a20ecca470f220d1c34d94e90c1227820e7ca53148e0dcc1bb8aa1039e2a2c54f8a9b039a2a549f08a0b0a0e229c451882b10220d9c2c389cf03b2262a1b3ca470d2d073e0e783d515421ca41a38a53148e0d9c21e89151532359427a87c114e645fc20e89cb12721814102962d1fae413445195bf0b0a162c45a870f0e2242e23e0c7c11022180c45d8a47125d22ee2c389cb01a64be44d647c1948e228c93c84e512c910f621e8a4c8c5710ecaa3443d9542294c523843d125a107431586030c0a29b44e281cd0b0e27fc34bc2fd01a118ae5508a5306e60ddc31586970d7b1a6434d90f88d2f1c4c27b8347148e22d4a7488a312c256ac90c462b95421c4c27b834714a6291c0e68507114622d434d862b0b222602315ca47154d12ee45a88a30a0d10f60c4871309ee0d1c5298a47040a58b4451843d0d3235c425d443d948e58b445184f714a60dcc1bb843d15064f84500869b097722d430186051afe29b221eca472c5a228c44b820509ee0f5439484bd097610f43e089130c561a6c45a86030c0a29bc8bf89c88c57291cb1688a911aa228c102836714f222d43158c050d2e16c42c586bd21725a6c7eb858713751f06523962d115e228c102837306ee22ec53c88b50d26125c09e87c1019a033c4a04a798c0618144a0c9ff22fe26ea45dca472c5a228c102869b116a18144e0858705fa5a6a0e7c437185229e44a088bb039e180c30489ce839f2a8452381cf15322a6c87a88a911aa4dcc4d64d6586e60ddc34c869b1f8d250627d8aa1068e294c523837306ee29745328a67128229840e6871314be359487a48bb985229e427d8aa1068e294c1b983770b0e22ec52e8a6514ce250453081cd040e1c4c52f91031acb4f844518d6513f522ee2c38c2914f22a8452392cb039e2a6454d820725c226b20e7c1cf068e294c46788baa5971d843018a9f1536081c0c4949e94f32a841a38a53148e29b453b8a7914e613d40e6871313fe141c34d88ab117218144e295c70b0d30a6523837306ee30a43bd95d713651efe523928888870dd41bb87be87270e4c221921ca54707c420b52678a8a51542b49266a49b0cd450f5219866e28b2614c37306ea30a28b3c79124f13f5e1028fd6a2870c0c95c4fb586ea0ddc45a940b0e123ed24f2c37306ee1a6434d89e4a27f1e2c8b341d994a207644fc511f830a29aa467c37306ee1a6434d88ce98ff08ac63f510b89f213dc54849ed948e0dc41ba851113d902ce2ec80b2a053144481449ff86e60ddc4ff93e114dd26ee1b9837713764f844e4498186e60ddc4c093e112e940b61b983770d321a6c9775029948e26ca7e3ca9127c228127e1d28914593f06ad488a4916322c4234845d22153ee60f481789853036c20b437d895230a41be434b868a0d2c2c389cc9f6b2a649998a1e9f63180c3028a7722fe273275fc7950c063afa7c7c3d922353afe45c88ab0f9135b63f98d6c9c0b3f041ee8645227d35fe8bf89c6987b4a1c5164b0d830a4372566c6a90df52aa618483550b0e408c93e4a7f8e121e343984a6b814e5242523ca43004e0dc400a8377148e48b443c4a478a72149c4cf4a21852601f2506c1ef0f0927964e893e113c9238e322829e9047152c3278ebf1046238c61e42eb8d520baa4f9d2512c59114627c84f708a125ae1b8837512d644ba4f6cb97136f450c4db911f07b63ed21dec11106fa21348ce887b0f5e0ef41ca8e0293cf008c00a83f7249926de1eb83dd1f8526ce85e837106ee268c7e78a429347009c00a922c933f1d4c347497f8a9253fa4b5cfd107b245124a0c6050c06270c8bf8a58927f47cc1c049378a92099c2f191d911e524ce3ba876b0df524beade95aa905b15b4416491f86aa0a7a48dc37106ee40448978917a05a11948a6491186ea0ddcb424879893240a243bc20501d91f7610287dd0a191cce0a488788b1b08043c5849b25b24dfc28745878b0e0a3c5164587a2fe28b439985870522256448889e113da21dc46c89ed13c2180c4c98e550b1a27ca43bc0cf115621dc95d930513d6138426b92a313b9244629c852700460dc400a837522ee245c27084e30d1e2e5c060891120f2299c5358a5d0bb219e48534911972e0dc41bb89b71366269c48885112b95245e8bf8434922317642eb899e8b1b138c2c648e785c208f245bc8b7066e25aa45bc539004e0cdc4a9953b2025163627284328b0f28b42c3858c90f30dcc1bb84ad092121ce1ba8377030a060c4d69333132d16364ce82910b1919461ba837714224ccc523458d8a4e14d42fb8733014e067c0118015017a07f48bf837506ee42f42c68a79019e03b43ed87ef2c724ba40c28a2126662a6a2c6c733014e07f48bf86510b1a21cc53f88b7144921ce05381fd0f12176499488e7142d19464bf88e7131d16361bb837526661ccc05381fd06be0d8c2c689f313ce1e242ec93a48b1b14e4293852f1f023e3c17b83050bb2283455486a90d1e168c37c4587945a0a4443c873322fe1ca419989170b0e136421945878b0e26cc54d8a79014e4fcc9658d7e8b0f13d40fe83670f2a4bc495d8911134626b44cb896f1146033c3018e05030a1c4c1a388b525aa)) (q (ReplayFast.packedGroup 6 0x149c1b8837506ee1a34062911d2246119c4d1900e818b073c16b81a70a4e14e434683d506ea0ddc2c2914108de40740628e048b0b0f541b8837508c6119481080c50c8a222a221c7910a0d03160e280c486cf19c452a41cd948e0dd40e641a78396069c1b383b10ca10d9e16b841f1479069e0e5837506ee16149998a1f06ce0ddc1ba9333039613744aa8201122206045298791148e141c45287ef06ee0dd49998955132e02b40d3436794a6072c1bb83750b0a4ccc0e783d50a72149c1b98687088628943ba86712bae0d9a2c2ca4d0b0a0f5427383d50d9e0cd427446cf85ae108c8bf81cb14a6291c49489bd0976265a2c2c3d503961b3c2c28a168d9f0ec42d445858b0a13a22d4c1cb0ca1161619a84e685af29441ea81cb148e0dc41ba83770b521c3c36789b70a220b5c27493330b0a1f0216bc5a903960b5c2ed8335132d0b5e1ba85a90d9e0dc43878a47136e0f54462837506e2291c4db851103960b5c752924c85af45fc1ba8371148e26dc2888a531f62181416b859112e11b3e2d483d50396291c2e689b30a221f042748335143e3a9430286030d9d1f06523837306ea0ddc9998911143e07ac75286010c06105c50b470f8b520f540e5870e8d9f1b3c50b470f813e008c00a8103017e138c19a8a1f086624a472b86cfa2fe26f22d4c1cf07aa294c29c852706e20dd41bb8687172e16a433885d7111644d48a884652062040c4f345a98a72149c34381cf07aa072c523837506ee289499984e70d9e13ba2c2c5db132d0766529951f1325073e4d38a5303b21e4c0e78a8f06ee0dd40e58a1926662a14132833512c109960c2887483b3073c54781cb14320ccc51641cfa052072c50c872906ee0dd499983d509cd072e13281cb0e1e073c2ee89a6839f072c132870f0b0a073c0ec8a530f0e258426b8a850e1616a4990889711ee4eea2d4c96109ae2a1427b870b068e0ec4536917f083e271c54586050b51073e0e785390a4e1a1c2c2826514a61e1c0e5870f13c62a244b083d506e222ec48587c12269242e1b883750b9a072444548bb87aa1c2c52383751176242c0e48fc892170dd43e0914891770f5c7e095628e1f40a4387488ba99e3f2489183db1f751f0629385350bf90d9e1ea836709e11c46183898886cf291c4b581c51235073628891448397294c13285390a4e073c3438a4706e60ddc0e581cd09ae1c4452e8a610ce20d9c9f08a5f087614448a6436786ce1c460e584e103991b463c3934a839b16144ac41cb839a1614529826512d2258433887870e161b44adc8731039645a2368c58514a609944b489610da2161c4a5824d1291174e7ff90e8839b0dd41bb81cf039a139c2e98a5304ca297453286d1145a009c3888147061246ca388c1cd06cf294c13289fb037e27720e6ca5304ca1e1c3858347148e136c0e6870f03b22a2450084f506cd1c3e5298265149a1c2c3388787148e3a8a368c70b040e56e234bc62b1116242a1b3c6d114da549442388b90c121a5c4e341cd94a609943c3870b068e291c1b9837727c2442c0e681d915121b445369525117218241b389c68da3291c8bf841d0836271c49a8a8b2c5a181491c41cd86e60ddc9f0910b14a609943c3870b0a72149c0e78687068e0dd433881cd1526233c54c890b087620f48a0913b1172100c7d88a7708362a7a0e6c26514a619c41b9837727c20b2c3c3870b039a2a440c489a92b721cc410388f70b0e20cc9a289ba839b442c1328a53039a1a6433887870e1656e43988205040e23dc49c8587281610744e5860914e51b3e4f681c50d7b144448d46978b0e0bf495c4585839e295452185390a4e073c343870b14a61e1c338873111ee20cc9fc88fd11da067c1898585067a0d542c386bd06e20ddc76282a1204649f47fa8697059a0c144ba46bd86aa161c523891b0a4e0dc400a837705e605cc36786d127ba3c8c8bb90230d36160caf089808b0b067c01380150275099652a81cf8d7a294c0e784d509b224440c082650b0a1c446148aa109ba0314293853506e20dd485e85f90e1e0a3c83c8a6514b2270c5338609124d1c3e52385390a4e14d42978a2d060e5244944870f145d1c4652385390a4e14d42978295145a1e4c38846bd8b0a073c26c84d50d7a294a388d49125122994387c0ad13611af6523897d13121e4486f896e8b0b073c26e895884cb073c26e84d514a609944b48961205a253c71d8305128909960e784d909aa294c523858504ca29943c8820124f222943f7921f13b909962c281cf09ba13541898a530a72009c29380230a6a0dc429780150d7a1e443c9858704ca27344d89177049a1a3409d82b913d657bc85646bd8b0a008c0e784d9002a137405f8911030213545298539004e149c346813b0d7a24f4a8f89228d7b291cab789eb21be264a34bc9b913a208b44b94585839e24440c084d909aa294c5448a5d126a1e44973443d947a106451d41cfa052073a0ecca5306e60ddc35e41cf94a6073c0ec8a99135a1e4421e8a61083629cc2c284291271161652393f1114622bc40888492c2e161cae089ca887b1e4452385851272081425d850f139622bc21e85868b0b0a5461e41d9949a07643df8a2d066e13a225dc2050c6e02ac9aa443d9092585a0ecc1cf149a290c2728a53039a1e4420d871309ee0d1c523837306ee0764816895f12c6) (q (ReplayFast.packedGroup 6 0x14dc298899a880b033c39a43738406567a013c3070b22009a175c4d307a50b3e4df87c1043a087c51c889d102a0a44308828d019207ac49582cf2ca2006c00982eb133225dc055864700fa22da175c20305d625b4055934901da26343ec85ff09aa21c442289830762585c3ad840485d7594400d801300fa14ec10d85290a6e0874298821f0c8a191c43942cf8442087410f8931134228c410180ab06e60d149a487d90bfe29f4419884509aa4eb45388a1509ee0624389961726da0c5c3c98357059e29ec17982eb13f922de10d821d116b57d47884815913a2052457c0cf2691227614981030a6e14a42fc8531020a168c4bc8875843614ec2948537043a14c410f8873a5fa3db44cd481588621f06072861b17051a5e34f86968f7f0a8c110821b05ee415a399c4af0e650d9e0cd83668e6f14a429d868e8c2b185414647358f264bda399c6a7276205241078295061e589c8f547118e6e1d5c39a470f806e152ca0746cf848a4102365c6d90dca1e1235ec6330c8258fa328d0e1263918ae3088eaa8beb1dec3b786f68b531a942c042a999f632cc67c82a91941161e808912b10f2245a2c2cc59198a326c66382a9195d15b601f807c8a731e34a5283588a6b1e6497b452f817e4cbc01c94028a4f091481f44ab848a3fd221ec0150e3e1c8cb2a43778ada55da1bac7250679036e072830f01b60a5a1b8c20103fe07f457743678442087c392832e8697134438c84f0818b00540f880df01c605f44438178804f1e5c60840238a9a17d200ac01513b50076082829e802b0dd42c3834b115223544ce801d00460054547890f138d005629c852700461a3c00e8375145a161c062801506ce009c1b883771d8a04ec198961486eb0d2c4578849003a0d9ca5540c5869622bc424801d06ce031418794ab1459008e1a588af1092149c00a9177003a0d9c06280270046067c980813b145a0c3c1ba812b1fbd0dd60628539004e00741a588af1092008c9808a2d2a76404c19988a710560ddc3e9836715062864ac28a00869703141ba834b149a007452382012a610d2e4ce834b003a176429385350c3e008c2fb8367018a10f4255813506ea3ec2255c527002a26748bb801d06ce0314516830f2cad10f600e834b0f12291c283434b8046149c00a9177003a187c1b380c5148e14bc8148aa501a258b42c38a2d12860c3c2d190230696263a011c99d003a0d9c5238023087a252c8bf858712be03443018969026a137c2ed895c887b008c1b38a4709ba138c19b8a2d01a20cd40628539004e0ae480983770fa6442c00e8fb1139a2a4c54c8a1f1412161c34f88da8047267400e8367148e008c516879701a20d6441f8833087a137419a84e315324f4450f443d818a0dd44b44023933a008c29a826f04c20d9c06286b70a72009c18788b7066e0ccca9d8955049a0a8c863401d94a200744bd843d0b0a0d9c06289f9125a108c1498a3d1382034c304822d04f22054408882b107e4fbc46b8a45095629322c2ca2d052a24b21a5c1051e750a76187829e803b10f44fc897b053a10f400a801d01d201f4297823d0a4e0d2c2c389c1045a45dc794434b948e03a44d980c5069612c4526429d92f6007421e852f047a290c2c2829d14a1161652389b3018a149c1b8801506ee1bb437a816b22ee578214ec06b217a0a72221c5ff108a0d5a21eca4713660314b17843d06ce291c25880d1149910f62c3902288071a7c3154375948e0dd21a5c92d0406291c3cc850f069622a451e85ff22fe22744e04375896226ca1b3c0c512f60dd42c390232c5e0d9a1bac30113b50dce05580ec86cf27e417b89da8697033c99e429d8c8e3cea0eccf2b1e79073e3d387a30539073635482ee839719dc18195b0834f00c4a3740c5839a03140e5837506ee069c0ec81a7039e25641a5842914a10d2e20e8a3d0c06294c0e68a4d124e25ea0e7c1cf034f07340d381cb14a6291c19a833713aa287cabe8a2c839f073c0d381cd12d2072c4aa8a4706663f0a0e7c1cd018a072c1ba8377039e0766509933309d1073e0d384d90396073c51683331421073e0e685390a4e14d429781cf134e26c443981d8839f294c3c981cd148e4a2449e911f153107360628a3b09be069e52a85a90e12073c52385390a4e1a1c5218a530ce20dcc0e681a70696100c3c384fb0e6223dc1b388b486e7144478143678e66290c29c85270d0e03145298a47004e005434c8a5f09c204ec35e434b948e0dc41b983770a2236120e7ca4314a619c43c381cf034e13ec0e58a4706ea0ddc50f834b119e4ccc54c87090e6223f447b88ed1f6a55cc30489cd0e22161a0e7c1cf0f7e161a0e7ca4714a6290c52a8443114a233445388ed13c61e440e783672ae5073e1bb81cf148e294c5218a550886229446688a711da278c3c885390a4e1a1c1b883670d96408c4b9824704863d1486181691fe90d9e3af8730839f291c5298a4314aa110c4578849114e23b44f181cb06ea0ddc8a18a2d039e0b5c4fb9333140a4ffc198895285af1a6c17c9572839f291c5298443115e21248a18a2d0a72009c1ba8377039e4ccc15c8aa8839f291c5298a4314aa110c45288cd114e23b44f187910e621d7c3849573060a26120d3ca4314a60d9c0d38a4d14aa072c3288a4714a6110c45288cd0f221c2439841a7887a03160d381cf0a72) (ReplayFast.packedGroup 6 0x265e220932b132b51ac9d94993819e180c2ec921293231ba4941498f915217fc43b498da40a154c730498b9c5a2a046ea49899bc647e437a8df680970144025498781f6261601c8e1900f9260e74982c11e1d0fce6ea83f31c7d260629985250bf125f60288053009525ee2a18e3e92f3193432789779d7238cc7434975894249e24b9c2b905e125c61c48387001a47b24b7c61b0a060d4c88c46438d3e551a1e0c643078125269b79280829b25240a68490825b153c375812c92db435c999496b814e4f1a4b4c6a70df5259e824826720c9259613390a692c700844bc494b819a252a4b0c7ef2c71257e10d817692bb153c347495998d231b424d8c6692af019477b495581522faa3ecc0a726591d6e076875b26ce1f624a9c41f08420a7a40bc6030bb6205a4a8c3f929b9038e0718028929f0814adc494d830a080425e494b840a4af24a4c48f25021aac15b494783c6015c38a494583de57da4a1c32506792506ada964f29a519b6100866c927b1dec3b786f89277126c944459b8aea168a2ccc59b0a2e166249cc02f00e915de2bb9560802b005451f4887802a221a49ac0152ce51c7600a871c92630054b404195802a0652497c01526e924b600a96329257005499a4927802a5732492c0152be5248600a95ba923f005472d491d802a4d1a48dc0152385245e00a924490e300549c94813802a49fa29ec015241d0d9e00a90ce829700540a5421b802a45ba014c0150051081e00a853c8043086c00d813504de264417b881305320a5c4cc82070672251c1b381ff13560d5c01088469027086c00d899106be247a2d2c3330d1d14a632382218a52247210dc01b044208744ca927d0036264409a826f05e60d7c1868299052e26644da82070f260ce44a3835906ce211c4d580218fe609e44d2401b826a09bc110821b0042087400989270b4a49f448d8297003608b44098331017a247c490894d014e3dea00dc1350036004c43889f5049a01f448b4871826a2494066802100260d9c1988a03017a254443881fd014e061403593092c71246e2d28927020a246a48fc1350436087411682f7206d24667bd891f2089169610f822106be04d413782970532081c19c8343275a07bc38d834f0a5214c448c86390de21692494c549231d24661af813504de0a5c0818918924f04d4137892706be5212493c13504de249ca6d4813826a08b410d821d043e40dc81982f71025249e082821b0a520874298918b1e75246e0818870922f086c10e821f123640ca438c21b043a57e410f8871122e0904491cf7b123f099c819491d8a62168a48dc21b043e412c12091a4923304d4137835f0532086c10e821f12323db432292fc923304d4137835f2845245e10d821f2bd924560fb8e2f0486383a489c1ed14192446101835a921f080490f45b787b216da29dc2110a75198e3318fd29217047ca91439d86120e7203dc14500f523de1ff94ec906312c4b1840798d4601e23c1c01504de04d489246018f0e54fa29dd4f70f0514de32d883084f307fc9b540258a76009492d85871481081e0818279040e086c10e821f08523a5c32381052c0509e613c8295250e266213cc42b135d081e09a8537040e093440a42078c02108c2158221066a0cdc09a821d141e287450a82070c12034c13c822d13ea12d450d9271093e58bc5114601866e180241ac5490bbd204e09a89d3049a264229bc337026a09bc14b8337066a10ac21188f7121604d450e8a3514ea0c046938813102220d441f853706ae1d5c989490b866e4a1c51448f7826a27a44eb827713bd1806300813490eb439c0048f9a908b02ac2ed921284f34f348fa82788f7f0804908460184de0a5a29bc221043a0d649e682f311ee261a175c2eb079d0b3e01a9412826b0b3c4df87c10a6e29d409a8a35051e24ec06789af130e13ec110821d06be180419b833312ce27a450e80a7030607f41a387bf26da281c09e82e88c0314dc1678135146a0d7c4df87c114ea0a3c49d80cf135e261c1488a9d0c06088410e8aa32752259c198927d143a27a43df8a06826b0b3c4df87c10a6e29d400d821b043a004c09a82930c8e24ec4c380cf0406180404f80ed0bfe01f44228f3b05e60d5a300c875059e14dc10e89bf026a0a4c4c386470c02006c10d821f002601f47b64875859e14dc10e89bf026a0a4c4c386470c8a006c10d801300fa4bf209ac601059e26fc3e0853714ea088410e8a9d0c06247c0828103130e21d409a82f311ef0bec93e8a0690eb14dc1678987043614a410e8531043e168c7b64601859e26bc29bc53b0a5214dc298899b10ea26fc1478a29137e21d49e6884511aa1e64103897901b22e0c3008103020a0a4c47b862d149d23de300821b043a087c2c18f6d102e293a46dd60720e1235e1209040919f05249c1487590ea28a44df8291119d22ee7f682bd20c921d643a88ba919f1f04167843490eb4f3442387df040e26fc10e821f0c221914323828d0192233c46b80ef10ea25e246bc01b0026246448e887500fa21c2467c21d043e26fc308828d01921e6404f932d125521d6035887491770b3c4df87c1086922de9d68338913b1e34b0b4873819e4bda167c2cf084e0b3c27082cf2c3a109429485310b46004c01080bd0a7614a429b85311256255c4bc899b014e22da438c21b043e076240ac53b0a52)))) (q (q (ReplayFast.packedGroup 6 0x193403f898d131601d4a2a885311be02cc33d87291cf20222059c439072213f43be86b72bad01d6326808900fe26344c5810f026207bc03a84fd09fe140c059838f280e13b474387551d920d7c0818d4f1b6e3d241338e7281670dac044807f131a262c0f783ef07ee0fd41f08e871b6e3b2475a8033010616c41bb8e4f05b2089c13791db1ce60c6ca13822480ff0224096816b025a012c04489a91c7e3754233807f0d6e1bd4220897b0166385c162c3ef0fa902ce098899d09fa140c01b945510ae214c42787d711be463433d85930c3e10d446280e907ee0fd41f08dab1c7202cc711407f80fe0e4409683ad09fa1df4aeb424f89fa140437a84b2845f1404281822e80ff012c4d4836f0a02140c71f899d1c3a142c6ea81992916119c08784411af625ec122897d005e01fc42689071c2e08bea7285210d8101fe10a87af00fe04c410a91790ff61ebc11789a5049e09bc71c93cf1c1104b60fa81e7025a05dc0e38127058a0fcc08b87fd0276003470e8dab136602c21f9c1ef1c190b160fa81e7025a05dc71681c7024e0eb402581ef00ea13f428084ff1c7e38a4162845f08ea209c6a58d4d1ada2d621dec1671bed04b60968dd502ce0222096c3ad0a0638a4716812d29c20ef423a8e1c877b0eb471484611dcd04b63b8804b0efa1bdc22080891c7e38b41af86c300960eb47148e3f08ce13f466c92871aa9012e044946929261d4c1de8d9907e604b4220932b270e38a47168e1708ca00dc2a28381109a215c8cc87cf13563874a458999009635ea1f9c1ef270e38321dec7531a4602240f791f9025a377a1d6c43928d251c44d4408980ea38448d4807501120894708408981121df43b886f900ea3aa40f78e7f075a38443aa8ea70e52148c2208543026213fc280943b1d3e19341b78ddd0abe119c74c83bd07e60f548da884d1bfe39b418d91c5096f007c13143f388ce043c2a181310c9a0dbc6b584fd09e613fc28183cb1d3a16c41eb91b5109a214443d87fb037a113c52b895b14d2298c2ef84b70d723afa1dec7551d4e13fc28181c909ca36c41e583dd12123a7452d930310990eb6220807509fe14040f78e7f28763a7c1d68ddd0ab2157c7538e99077a067c0e48cd31b610ef6098807509fe14040f78e7f28763a7c0448ea90c9a0dbc27e84ed07aa46d44268dff170e39b21d6c0751c21022603a8e11075a022422043ad80ea07bc73f854f0cba267a0f7c70d05820a8403a81f903ea079c0f7877d075a0bb47548e1128d2157474f83bd08822644750846107e63924a43964087e701d4a348e9f07e626c474d43f38aba521c4d943bd80ea0b047548e11011302242ae875309fa13fc91484e70d6e0f54979813100ea360c1228445244a3a621d6c70d021a049c15084fd09fe268c22083ad07e6524ca348753265638b4714846113620ef46bd8999005e014449c87cb0fce36b21ded48b1c390eb6903870d270e0b046d0802f0582049c15082190a0213fc281922504464c1c7668dcf13060da41ee822522fa14842918525001a003c00883d308b60eb477792731df63b7c04185b10779268e8d481270542268a386c2a100ea1c346f191f91316268eb1e83f2931746a48fc470d80ea1c344c68e108e1b348c4c589a3247e1c3491f94711c52117c0b38d7b283a385ca46884d10f630e40cc8e1c934748fc71f498b80ea39847088d23088239844bd813128e208647148e3f06de195438686c308be268c39487550cf638e446e89a50ff51c364c5807580ea46a438649b5801a47a2386c07508823774161870d26560b4c9128ecd28aa215c3e7920713763682386c0751bba0af41618e610882140427f870d1d2a50ec91292731d9a481c4da8da08e1b01d46ee82bd0e1926d6a3589068e1b1574220824309fa13fc91486b70e1a1d4c27383d5026245dc912803d1d0e11146c0470d8cba220a03ac0750e1a26d42208243265526d63868991137d268601d922c8e1b27044da811700ea0c140e384fd09fe13ac274813b0e520f54015804928e238a471f8e171342118c9e9407589fa13fc38689c7138251c44da81171c5238fc28581c7137e05a4274813b1af60f54015804900a6385c03a846327f926fe4e389c1038e26d408b82f303ea079c4df49b5936a38324e3c70d2656264417981f503ce348c0bc470d85e61df40fa822b05de1c344e389c10ea6375415e8e0d0cba1dc43be868b12ba1bfa4e3c9c10ea651a427e84ff24521ba427591f9033e072415e8dab1c523834019865d0d1e51cc15a855b1c720c6c70b8e0908ca27161338dc8938338fc1618dd48e1b0bcc3be81f504560bbc3b88d2313821be4a0e8d23136a51c47148e3f1c1a385c08b93b508c61ff4189831b0e1a36ac70492311c71270694182f303ea348c4da81e7138238324e1c03b0275270608b81c7137f04ec01d817c937b0b04a3b49bb848e012e0178075016a012a4dcc9b9006e00c46bb49b99bce00bc6c449b38a02140c4d9484b806e527442549b5857e38fa4d9c573075926c623a89ab28b6380a4d7c337053d268e8fc80b1134526b601b812e935711d446349a989fe14041f9943b1c51269e75a94c31ce5268e4d18daa933b1934327899d1c5126962d885b31c46530c70449a3838639e24d0c64b0c9a3c2c714499d9c6638324cdd1b5006e52724ccc2451af5) (ReplayFast.packedGroup 6 0x4cc01795dc8f7b19c438847b984220524ad747af8f060a32031c06300be04c22afc55f23011e16029824712711e062a191748efb0c9c09847718a964a920ccc35306a206640fb473f8d4e12bc37d470d812e04c2380c6a92a851bc6385969c8d971b046108c150bae3092360d51919ca177468e46bd8aaa51ccb3286570cb20f042fb402f805e255a2bbc02f0aed0f0601783c08d7300bc35e4695805e1b2a344c02f2ab116e601785b884e300bc1384681805e424a33fc02f0e7d19ee01792a68bd300bc2f4464b805e1fe230cc02f2211181e0179336810b00bc04245b5805e18622cbc02f1d7914f6017902a8a1700bcae14503805e590a280c02f1cc913fe017958e89fb00bcb2244f3805e58fa22dc02f2c41113e0179160888b00bc96d4441805e59621fec02f25250fee01791b687e700bc76a43e9805e42121dec02f0e010ede017935e872b00bc9eb4393805e246a1c6c02f27b50c4e017887085a700bc65542ad805e48ca145c02f051509e601791de849f00bc482422f805e498210cc02f23a1085601786f083f700bc29e41f9805e46aa0fac02f235d079e01791a2826700bc3c24131805e07ea097c1ff2c6a09e2096c02f2c8a538a087c755025902c649686fa811300bc4ab83a880eb00cc7ef40558cba1f92017c10f00aa00bc27e85010966079c0fa94d5186e37148cd80b0805f043c03a8089005e0ef2044c17300e900be0448037021e01d40b9813103f23c14237932310ae214c3f588df005e04bc779402f811211bc01b802f09fa13fc09994370cfd07e60988089005e51a48608ef28263022403a854b1c5a505c782412f811251a47198f0500fe3a3202ac10f005e13f402a82f3061e042663680d118b1015635b808900ea00bc3b8877d02621bec0b48055021243042a4854b0b6a3c3a084c089005e3804231864d186e085202ac0750efa1dc409886fb02d21be435b85030a0247fc087808906d200bc0fa84ff025e38cc22a845305da042400f864b0a664b341e9824f1c0226246f581f91bb637bc61b8219059a01546d28689006a08ba127c5030a0201d48ff808906d200bc01b95c91dbe3aa474a8e691dde30dc10c82cd00aa373c156822f81061ee2097c089005e13f427f8efb1be6152c340803708de1ca49ab812e82631adc087808900ea00bc3b8877d28d2093c22086ff265604c42a2816923f200dc8608c37045e3a7c6e08ee304860f649cb424fa8d200bc28084ff0dd23bcc6348c6b0876319a10acda5006a482a096c3f50bf502ce11696048113022403a84fd0a060fbc34a408980ea02249718e16811301d4a458eaf025a02cc7668979005e140427f84410262150c10a8c3718d631a44ec8db7072a02240588033045e3ad41da87f707261ef40868976845f01d427e850329750856017850318f631f475c947105a6379a0f7c52d0a4a168a0cccca3045a3112059cd99071902260418081134d01d610a808905e607d40f380b303321adc03a8d7b005e37540f7822f08821ba4a0e8e3f1c2e26742318f60833301d427e877d049e11040cc83131baa51c4aeb431381120bcca62424f81120bcc0fa81e702ea08be03a8d7b0112091c0988583024e02c46d583fd0626385c1ea8445132e1b1471f4089842a4a0c03a8089042a0edc70b824f088208bc70e8c371b5602c41fd8e390a82269424c86b70dda38fc4ce835f05a60dac098802f09fa19f446e87fb150e034451943b7986e01d46d58d7b042a022401783b70d6e1bd437680b11c7e26742378f60876f4a0c10a43ad97de03445fc431389fa13fca774215821e01d471641f98a0213fc9f541ef9c5251c46ea410f805e13f428089588167049c0ba408980ea384203fc54b137901d64c6926b23523774169807509320bcc01784fd190e0d7c0688c5c80eb2634303404b8a5a1a32017c02f00fe26340fa81e7240e05da017c07f260e01fc112802f00fe14846b4920c805f01fc903807f076e154c22081310a4a14fc29083ad025a0c4c03a81c9011226344c5804b03de140427f917d001a004422d802f01664f048f48e95130636bc137827b0c9a476c73540b380fe154c220852509fe14048be801108b600bc2818523001e0f4c4c689b907d208541f9824500fe154c1f4898d1316043c28184ff0a4645f400783d30a7e012c05981f887e704b403f898d1316012c6d08d8b1b3a36246c7864d0b62499a0fcc07f011245f4008835f0aa6110409885250a7e1e040fc81f50efa165c2ca86b70c3e0c4414c897305e20c6c14640b3917a23048cc887b10aa0e047578ecd1d6a231c059844e805f00bc76843b7844a01fa096c36906d63aba03ac12d00ea0c4e18983ada44a01fa189c07f131a012c0f7850109fe0c4c74a943b24e50c4e03f898d131607bc233846f12ed04b6983807e80eb01d403f808903de0d7c112917d244a088c19c8521001a0c4c9068e891db63abc6dd8d4f246239d203ac07f00ea46a42204075825a0eb42a18074875b012c78781ef00963a5403f808906be353c9128223067239f476694cb1b9d01d603f8075240e00ba096c4fd09fe5322017c1ef025a022403f898d131600bc2c1850109fe48944bb945510ae1f3c1d683e9044a45f42908525001a00449e0845b1d150eb612287b6825b140427f8d812876364a059d199042a35bc1db8d0a80eb)) (q (ReplayFast.packedGroup 6 0x42ac1338f9680d33c8c9698f1a80370b8c3d1842b085201a414981050c8e0a5431d810703b2096caf6801b09321b842669603045608dc0fb806302661d0c3f4401b83b2096caf682770db63d0400d9603045608dc0fb800d002e018c099895f03621cec27842778dee1a9411c96031e81096e53a822d97162e9417a8b9880d30b8c3d1842b0852108c074824b020a191c14980f7052a18ec0838277065a287c179806909321bcc52d834f28a6299c97e82ff07ba369a034c7a3049609dc1968a1f0bca01a44ea834f28a6297c53392fd05fe35e4af59079125101a63d1824b04ee0cb417985e50dee59f4349877f0d461a941d2823925fa096c5338069146605dc09e822d04eb28dca9e82452a0908b661d8c4d18ca08b4304827484b71dfc10f8561040e209c190825b0262086c0ab804c904f1dfc19d83390c320ad426e8157104e42b47c3813e84ef2e945dc8bb104ee2e12519c34f064e28ca034c21f02ae079c024813100d2025c0144a75848e291e8518f8d04ce414a4cecbb51766126c5dc445b805e267409842e3885610a4149810501ee0a5408382e308b608948be93850a4a011c53a84990fee4c341798a5b030254240db8339145e291c9448d1716921e4c056937a94eb48dc3fb445b85c60a54215842908460c4422d4a639a324a24667494599864a2467e445ba44a0414081845b093208948be8523001e0f3c653877d9f4a296a22dd2b302f50b8e08386490c7603dc2118a6306a21fdc171964f128a116c2cb42e3820a040c211842b052603dc323863b0c92041c53182e30fee1df424b84b28a07316c9448c76892f051c1a886b327c2140c0998121092d1df6828877d2c9e28969408c9c8efb580c4a28bda88b71dd422d42e38efa0b8c1a88a1f06422892539c4b52c9e4a02171c35104be18642e382e28efb0d443fb8147245e186425983510ef929b684e82471e711df60a9877d238d298e14a8a63062229b2538c499099b2e949448bb8892f07a424b84cd08b129be5e29289174d29b60818a69994e57b2531c1070c920a5432381050526040c215842908460c441968a632bfe29a45ed84b320e129a6082814925624a12531c32d0bca298a196cf3b122a2984a27832d1429299e12f933f04b904fe09f8ce294cb052435a4a619e7624545304a63994e3e945d74a61845e08e2119c2330051297e12f825d0a56560252ecd2b121a334252dccbf01a2338a4efc9df266103860f181f101c205f40bc803b00f9296604b94f4949b49bc9868a4c933711bc4cd4a57a496134252ac4890265294e2e5820694a307940f98174949f1d0c27845f98a9a17e24fbc04102f51b4e3c786d28e3f0cbc38f89f6949b15d42274a47997e332459d955f198d29162ec93de8edf1dec3b786fa94030d3c09981f5140124c62e5893094871c7c1974a358eea28d24e7c9cf0c3128fe49686f6947b0c94264874894771d442aa8a398b7217da11fd2950df21aa411f4a1f8b8e287a51ac5cb13bd28ce0988a318236256a517c7252a2d28b62b58569216928a65078440944b04c4171c2e30265288e8e39088943f0c8c12f4a1d89fa496a50dcfcd0d8a3f42380c7a70e01286601783aa942f007c073468d89e61a3429086b4942b018c11b4a13845e113a3a6c7430e9928464ef8132941f1dd418f82ec941b017c11e4a0ba0ee415c1608fde91930ccc8be8225001e2322504c0390889281e1378135036602ec24649bba2fa089400689ba940b08bc11e4a0385c204ca0a6d0d70299280638f820693ff4d94357820693fb3fa483090a085ab08144a7875f05a927ee02194dc8bfb14942fe49f9802a24f24fbc723040d27d610783fc93db098c4ebc52b13ad27ae27e89e9871a496a3a6c74d0265279e7d386c31f51279680b901e93c73dcc7bb83d71ee927862bb83a893bf1ac4356820693bb09bc09a835304aa0c8410d813093b7098c15dc533057516d63cd826f026a1b6c2da801493b3171409949d78a661ad24eac6db0dce04ca4e9c3210671274619080970705273e19081308de71b843798132939b536429191ca891b0d4c10d87ea80cb019424649cb8126039a4e4c0351331271e49686f8938302b40558ab0937f029c59d49bd82b2059409842318d8a150c11840bd811a02f24ddc5210479239e2be88e69373267c2fb49b3869613a24d5c7cf000126a63ba876b0df1269e1de910109cd26961048880934715a44cc499f925a07ea2abc55707e217e24cec487074d26662a28cb0932f05b40ad8130932305740b78130931b374437e85551259262e7c686c51f2103fe497813081eb03fc07a813093133dec7c28f8b13623e22092c1eb03e204924c1c60325d525f610d91e285fb53cc5f68bef05fa31c2334c669122d25ee2df955092f359bc25149779126128a4b9c77f0ee61bea04ac099012a0fea4adc3b7056d255e26783d38b8a0f4a48dc4cd12252416196826291bb1c640ce443d869e10f409943c5832a0f1404e48c7861e1e9c37d487186720ef41a148559f0a422c133904e909f308c60d849f183d209e5f88c5918d630ec62992f518d91236246938e8fcf01040aa816109fe1f9c05f81ad05591fe60f193388fef0d440a381308fd7083406c81308e430f1c3909687082d1f9e4b184ff0082247405f47cb8912130426187ca8fcb4e4495881768f97) (q (ReplayFast.packedGroup 6 0x523a706cd0d0bb234224bbc29f052e03dc14647f190a61b0c4bb4627820653b20d4c7890bb202b40d487f10fe6235448093990c4d382608b953a93cf279c7d64e05a47a3a0437f84410d4a24b4a8d82570c29380e12b82969c0309fcac34df78c0a30d253aca7503b107ee37186d703f526c683589b120dd37ce32c873b12b937be3538dd083f707ec279895c86a70d341a982969bd7040c13b4aa19542153c37186d72a6a168c09985750e7257e246bc7a71bcd17de46b8f388ae335542a685f70b4615c433f4de78f460a7a6f1c11b0571377e323829e978f54445e34dcf8c8e1bf214ccdcf19f90a5e14b801b05313776235846120f533462998cd09bb733342c88cca9b5f36bc1d54dd599fa24346614dcf81a2330a6e4c78b298d371694e95de9b83117c2368fe69b77425c7f48467214136de29592650c2936c6841907d08be41ea6d7d2230aed30e60e081b7026106560ca84d0946b1dec51a411b823630e23b9c77f0ee61bfa6d6c7a521dd36ae35486f69b4b14842968fca972b31c46c78b8f2cba2e526d0c77f0ee61be24f2cb6b1846164461049e393c627941ed83dd201d1ce62aa85b90e7217da6cec5c1079536665c480d11725199e33393e09237246c5cb4d938f360fa24afd59b0cba047e08f811b12be0ad26c7cc71171616446374d819b021a3a6c5c5c107a136263cd86f89b0b005427549d9aaf613ca2e0c5c113b1360e2e085c50de5180647688cd0c01360639d8d4c9aff11045024d7b88aa161a6bcc521290535de7c98009215d35c62e389049adb1e6c4e345f99aaa17e26b5c40928ba528a6b4c7a52aa528461a88a109acb496c2c346b18d624c626aac52b0a46168a357c0350d5d35363ba876b0ded348e8f98d6e9a17275c0994cd9975203445e94cd587ea50f2668c5250bed2a7e290967e913714cc44d4a318a8a3a3c1c0443d8f4610f20e5c49d039503160f180c4926f0f7449b4a0783e628c24e2c0b7140d1c3e237870e8b9300d44e242eb8b920baa390c665153d184e30987208fd70d4c3f549758f2225d21f3c4bf07ce148c1e8801f0a4a1162658c31b0a4a148cacc82629957258c103422f845608ba651c57d026517863c485e0926f16cc49b4c9f88ce508263ec105052931ae3c792d682430484b314c45895e58a261fc245232d30f661e900308c243da409c963102530f622e846b20090bae04d82ea979300442224b8d971a30f4181842b179130f65d3830519a92e365c6842b18b530ee00b91e88ccf199ca9591f0933f56dc8aa492baaf224aa4b9c99f002a25ca61cc11f026130de4ac830105ee326a034c64f00d12f863d186f897473d441ee8f5a973f2e7c5f08b9317be06fc5d14a539f160f6c847481b999a128466148139026294a069c0d3103530a66148f1907ae3c72614c3dd07b23d9a609c52129f5009639b802498234ffc6634c058552319a5cbc38d04e12e1e3c592c12ac52bbe3c58fc10a192aa66058c2306062fc24ffc9ff02652a9e2e7820d00c61fac8f44a9f863e0ad2547c0990799298603191e890371c2c40d49318982139a367cc19183e1284611442b86020c1c63842959e721b3c84e42938eea24c200dc01b16d6191c32481070c7603dc082842b151e0a54149801b14c22a9454f8147261a1fdc92981af06860ce454a83bc953f2a7c5424aa589321c544274a6194c212bc54c4a618dfa374491e93870d522982551c7f72a1249f245bc8b706852a860fb8e0f048235e254fd5e718260bec6034a9da4063d4254dcc0b2512307a54ccc0b183e306c49d8c18952b1acc2594a93845608e4117c1f7045d2a4625a936f27c12a3e215801b052a2a2e1798f48951314ac29986b503e92a165428c1e950f15dc50c4a8581a2302a541c7a30c721b7c21e4a81898a139a4a4c9490969052e85982451ea102760f4809d02950f061e084c50e4d29f62a291d30b2529ee15b941094f30c9419f8191244129de37c81731c81299e24c871517b51a1e27986868bfb14cc2fe401b8c8a006a4fbccdf13ee339a4e4c9c91f011abe01b8f6e8b031abc2c04a5f848640e252dc6111ec928ce197834093ef127c67149b5925a10f24afc34f026124a602083fc92472f6c8284827a07a3cd23bec22522fa14844da46098a424a82214c9f7124d108e23494cc8763086c01481e702f10dde1968bae86d7171c12f432d997e0becb178c9e85c743f47d08267219909deaf681d90482248cafc40b398ee034462d406986d60dda00dc10300d2191c171801b0d521e8c215810501ee0a5431d8107016608942ae830d0df10666636928918b102ce3d1844103b20d440598499099a580c53a95ed05be04c419281b7067102ce35486ff0dee0bcc39e8f4106760d0cb0182df072901a600d82e30f460a4c31d8a1f0881006e081829504ee126400d82250a4245f4006823d05264e142928011056e108c214800f0a460f3c023855d0c8e041491282e30f4610ac03482f30dc2296c31d89a7099a0cec19c874d09ba06649448cc1187e326c66383b1016501a624c89a92ca61df4937925b065e01a42664277803608948be8293270a149400882b7008e15743238105244a0b8c3d1842b0bea1bdcb3e877501ee0a540839237065e1dfc19d833909ba04b42c38cfb1966330c62092f519f9096e762894480d301a486282470482) (ReplayFast.packedGroup 6 0xa5c5e186fd1ba21a9419c834304ae0052685c60f03ca03641078291072605f4139897380ca105a2b8c27903e600840bd85710dfa374495686a7175a05ec0e3857103e637443528e810dfa258c68582972a2625ca685c6fd03ca03640bd829113ea003c130825d066659922b8c2790036079406c802102f648bc2b89165134a2f6c9598bdd20a22ddc5bd8ab916e22d945b98b63040a0be433b885897bb05ec959802101b2079491789a517b645944c18bcf85221eac1988a1f04be47ec685457182f64acc2b882970c2203645e1828d04f20084b278b6b20a257b45ed9281194d2f0e0bd92b30ae20a5c13d80211a9e49f4ae88983994e41c22b8c17b2566083c0108a6716d6395c13cc17b04f2070c00d841b018509e60bd80d9003609e40f981e50ae2070c3d1923d1d02010400d94b71afe0a344fa82968ae305ec0e1817b01b2006c13c809f004252dc31d8571052e0a34b27898315432f6c266498382924a04b25823c8ae3083c5338bb9177a2afc5d892510c6d07ce0f981e50ae11cb606c829f0536083c30d817d0e5a0a320f9c1f302f648fc010898324a605245508bad96d626748284ba7a0a2076447d80010f9e215ca46896496471d4c2784aa18206260e0f986472336036414f829b041e47040be81452c8210a4146492d978a2f0c24d8bc083e705ec0e38d93154207cc32381ef24a6050c010892d0a9e15444c1841d24b62c8c9438b7717ba2f145538bd296472da45d68ba717522a9e2ed95ca925b364c91781e5154208340f98deb0c8e466c2148d5501b2087c4968983083a105c037924b22021e6c1a149838042160c3238d93154e2f745918bab13062f3a553c6470b0600845534d939542191c6aa817b24a6050c147825f04c20cc461bc00f02752a9e5d88bbb2cbe2c72550c1f30c8e079406c8021245e0a7c14d820f04fe37ac54ecb6b086a105c92583331cd507ce323814923d6494c14f41e583ca07cc0be4a258eea1a8c4094279843e01040478e67043609e21e1cb7b16ca0be45b1439386c6287c099417f977a2e6417c8b8a81b3078c961407b97b60086010835302f6036437e923d255a3cec03d922f22ca08240be83f31b4a546a03dc3c3052e03640bd80210dfa4ab479d827b247a3a041a9922f02fe0a7cab3807b100235fc197879b067d05fe1e1829701b205ec01086fd255a3cec13d923d1d0248bc3d1844110020cbc19c40d980420d4c0bd923f01b217342a6863f154235542d189331b2644e206cc3c306a648bc749817b038e0362070c0e1003610a44bb40d981b205ec01083c3247e0e4c92981492c5e39fc6058c1f186e2432070c297053e038451240d982f65074917835302f648fc01083c301b209dc1c99253029208346f580e9052e09fcafc962f1cfe0d0c19c871b03f230dc0bf8a9d1f020f7455343938786377a06cc297008237dc00d807b041a036421483929bef0a5c14f80e1234e289631c828c878700841a9817b245e083c8e087a707861bf491e92ad07e63cea1e1c17b038e0d4c2b88583144a0f0c00d828f17d230845938df7183d37ae2b98a1887870d4c0108571144a05ec8e0820f02fa0514b2081f10f4e47ac093922f0c8e0a6c214828d13ea003c9df8a87086e10d48a583c318422c9c60f8c1d0f2a2c322b8c63f0c6215c2512c20f02fa05148e0964102f648fc512801b051e37ac6aa820f02fa05ec0f8835304c2003c4fa4e619e6611d479b4aa7953a3a3c7974a25841e05f40a291c12c8205ec91f8143144a457c13b4a25841e05f40bd81f100421e9c8f58353245e191c14d89f5001e4efc54388e3886a452c1f0843688531dbc2a79534804305ec959922f06a6008414b8e8b08520a0c471801b154e15f474a48e38042238c214d19b14da1b3c0108429028e494c14f82971d1608d48b2919b14da09ec53a8e6114493a5e2158ccd060a3162214d19b14da1b3c91783532336008414b8e8b050229b474c827b1d2e10a274cc9a519393a5e0818a748853008414b8e8b04f6466c53a916b14da52dc11e857d27623272010c02123360d4c0bd922f041e47040be81451d1a3a2c719916b142a546c14782830a4215f474a920508513a5633f960c885329b45528a75085202448a584349d17466c745817a9d2715d45538dde92e70ce41a1825712e50e4e1c989769807300c17b8bf6884709042119047057e40d2747d5eb231d096612c828c980f0c1417b8c069d1b0a4411b8e8ba5663cea4d8d0371362415a744c61b22960394b0d4e8793ca44320a5d5a11c22052c5d183dd048a42ea48dc91b0261388e711900308da43fa73fc5f720e139f60e48e1c874b534c1d292270af60bba555c0ad01562aaa73ac29f27da0cdc7074e73a8d623ca736c28d0c3610d2735cbbb157e2ee496e8bbe9cd3186c7274e658d4e0eaa730c01b296e030c72dc41b075129b653690709caf006c55f8b1d014e3e2a727c0e50519392658e8abf17722efc9e48bb09c832bec0538b489c233844789824704823e5a53aca752bd938fe14682969c73052c87d40c187ca0302719c27b283138be2a9859a8847090490190350846411a4b2cf9112ca4152038c03100e138b62a28549222538a601880371e41388e234846b201938760818e469c33402c7fc82671ee1385e8688f47048a42a2708cfa91e2a09147ca4e0f87f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36491787f70e5921be0708b6b02f6008495987ad01b248bc10887f706a60d241758f3b20ea0fcc3a186ca8d7b05ec010821101b20d4c0f3922f0fee4d0407084d31832115491486bd16d61cb607086c1980e2fc235ec0e111623a1a2c7c42700410d2601082eb0f5203841a9922f02f6036410887f7069210a637e923d255a108e1f983cb9e762daa1a4c02101c20bac0bd821101b248bc3fb817d028a0d24653802101c20bac0bd821101b248bc3fb817d028a4d0421281a906920a5c137801b0c3e108c5b58c231592302c60a8bff18361e4c10195a106b6163c61f94f886933a345b542eb85d650c41f782eb8042466c07083490d7a191c6aa829f0852108408182eb02f648fc3b942eb8f4a0d4c17583cf079625dc00b84c51afd1af649183498042466c3d2835301c20d843238429069223949a0922f02fa46a46f5898d028a24cc6bf86c108421cb420b924b06661af2360d19b0042191c8d483491aaa39f407086c109aa0f2c3b9d07918291b068cd80210692191c0708353085226343d2893306c205f40a28d7f23521af65b586cb2bf118265bc8b7d0bae2db22fbc6470ea621ba211cf15174630521a4c0210c8e03842c184df0832134c43793fb0d261aa46128c1d1842305c5ff827789ee1c243c486030692467a0f2c74f0bf5038624f80e10c121bf40bd81e5038e260a0f2c0210c121e940bd80e10dfa4ab43b982111b5a48bc91e83f31e76200406c866b038e1d4c58e966513ea0d045df800f065e098435e828f17762afc9f180a717d624020d4c103038a391a070d63b01b248bc01082110fee05f40a2964103ca4d046f5817b247e1824323842903de497473e81c7131a06a4070829f12a6353c21385e504ee2ebc5d98aa7177509de73f89b120f20cb20d4c60902f607940108647085226340e38e7d1aaa036491782110fee05f40a29641247e108c0d4833313ea003c131828d04ee0a6c0748ba6835305ec01081c70c8e036491782110fee05f40a29641247e049c2c186c12bf22ebc5dd8b1d03522efa211c60902f607940108647085226349a081ef24ba036491782110fee05f40a296411bd6079c91f86b709be0adc52b8a330bee57e42118e611c19295e83889b1916226c2519cbb3074a572a4c6cdf303f1260e3a98342924700843238427053d239607b829b01ca20a2437c1ef12b9206640c80ad01562aca40ccb51014e2c0a346c01b29d9182624f80211cfa05ec95993410d1a41448cd8a750c111ef64ee833a8d1b008406c919b245e08443fb8e3302f64acc79d817f0d191af60bd8021038e092c00d841f084a0a4458e8abf17622ebc5c289550d372064693468da33605ec01080d9245e08443fb8e33256641c49598f3b268218265de8bb5093a2eca2c5cabf014e2c7224fc645021d11e61489384874b2eec2ec8bbe870708bc53041f3891627a203dd64f074900860f9807b0706008491e86fd0ea250b437e94732cca2634668402188f2494c010814917b60e0c26644798706127c14f438380f607cc0f2802102f60e0c5bb86090b9a049c5bd8b7108f2071c58b447992ea4a344528183119a2d9c3de94f0870701ec0f981e507060cdc23c86bd0df911e624f817b07060cdc345802123d62f6c09c820f02fa05148e0807b03e658342fd823d07aa46445ca8bd722a63dac897911121862ef45dd858b1ce50e0e8e0807b03e605ec917838300361a3437e923d0ea2200423c8a328d1b05ec95991eb238200845ed8bbd17322e2c17c90708c131bf43a886bc8707083c0be8145238201ec0f280d902f6127c30487a10e820ccc502829b07fa003c1c18e6c8c6f01241fe4609893e0084735449f8c8a01ee03d847b838e05ea13ccb9d17520bd45c7407b83e601ec74086fd01b209e4929847b052e2e0c19c83430f361a14702447b82f607cc03d86fd24a6050cab38801247a48bc147847b065e1d4c1a0447b88f60ccc61b825c88f75994437813a84f309e414f829b03e601ec74080d903ca48bc8e0923d0f4e083c1f9828d23d609e4010820f150e2a7203dc07b04f20a7c9298149028e05ec959802117b6260a16bc9dd067101ee0108b6b00f647ac0bd92b30042248c0bd81e5041e0364494407b841e05f409e91eb238200840bd8127245e01ec5bb8b7b162e2d945b9879104021a6c24f82d7051e09cc50f8b0d0a1e4b145ba42d7893e1a6c3c88b17024e2ae431b8b0d114e2dd444688ed08f610e416b83330e32295a16bcb7d16e20b5c5b1407ba3d6470413c81f303ca00840bd868d051e01ec19991fb04be275c1c9407b82f600840f281f304f247048f5820f0d1a4acc03d841d14ce2f1c84f407b82f600840f281f304f247048f5868d051e182403d8bdf164a2f8c5e88be70402180c2b8c5d925a901ee0bd92b303e601ec2b8460986c651444ec86090c3a1ad41c9468d86c60a6c13f868d17be2c945f192f115891a369598bdb0ae21a2c39e868d026515c6472907084f307cc0f280d9004205ec917896304f215c43078bc30412269409c892725662f746e886a51432105c04d8bac97bb05ec5e192b301b2079491789a522ca09e40108bdb17ba41445bb8b7b16ca2d8c5b8869b05f238ea5e1c27903e600840bd8bc31a161bf46e892ad0d4e2eb2685cbc300422dac0bd92b304f20084ae89050978715c44b181f31a16) (ReplayFast.packedGroup 6 0x12641a7814b2c5e006c31d8607045a3cec2ca92b322fa2f7c5e84607a70e21ba2efc647017a0084258834f00360d0c20d85df1c8e11e605e86470f461be4351820f004212bc0a5962f1e76088c95984790ff227a460145dfa70e3cec72344b7812e2412194c5c7065212dc30345959606340a0a5c645017a008425884af09321ab42ca86470f460d4c95993870ff21be4351814b041227a412d414b817a008425885950932574c32380bd096216540a5801b0bbe3842356c6471e7602f401084b10932574c2cac647029602f43d1820f004212bc2ca92b3270e05d437c81430d461ab45ce8a328b2b02f4010820f05220d34323814b1e7618ec2ca833112a6056430c88ae8b2b191c79d86470296006c30f858b0b29254e01084af041e0d340ba81430d5a0e4c457d5ed16d51ab635186d90d59052e11181c9017a191c01084b106a63cec4578da5029522be53880208297006c61b80bd0c8e00842578f3b0f46083c148814b0df21a8c356cb9d1765052e3fc80bd004212bc1a985370296182c5ca414b803630dc05e962f2b360084258834117c613aa05ec0bd029622bc09c8137066e1ab2457c14b017a08240bd926f0ff2294444084e309651b069258e288d5b06bc71d85fd8f060a5a2d8c1370ff912ee018805128dd0fae60c8cc319ba2bd468188af19d5052e322814a8783287c356414b829600841e080bd04120a5c1a983eb261a329a1f5c137027206c43c189bc82970fac0108499078202f41048647097614440e381b70ff2294492f88810286192431d85b10296574a2d8ca51175e3cec9c38a5d143a3b1225dc0bd041210940e395c487d7072405e43c1817a08244b1834d0662071c0e481b70ff2497c1ce8881179e12ec983804d12420fac2de85fd1e121ad41e044bb817a071c1ce81c90c8e12ec1e1847902fd12ee1a680bd0412071c3fc81b711020e745e781c9004248a414886470c3e2af44a985950a2212ec4d89646817b02f417e85b08d5b097c139825d0a66007caad45f19c8257ea05ec5b114ae02f432385f102fe49f498e86ad1c120e722f8cf3b11924acc98386c08b2b3ea47d08f151f2a1514018856b80a215ac2ca45df9c823d222d8c5b11332008424c8511099916c632380bd14ae26642d88e11003605422d8ce111c7200d4394861f07aa17c435e8e2d052e0dfc137841b109a21448ca81bd04a2177c70b85b114c227d24ccc0bd0c8e0a440108abd13322b1428884bb8042126400d8b6b177a2afc5c284bb17712b1600d861f1bad26664cc8abd841e0d3479d92b322fa4e1c983822524de1fe40088a330a4a22045ce4a578c8a295a54ecac5157a0be455d4a57953a02f43238b8316d6191c05e8a9d1706006c6fb8151177a2efc5d785dd24523ac2363c6c70d923f5223ccf3b08f2295a6fbc4251bee106c00d8e4692d708144b54e41937e4a1c7204e478b1639226fbc647153a02f45c1ce971e7611e495986c194ae0e743604a9d953a2e0c6fb943d004137de0108499084a13325c1c0bd0c8e006c0a58e112482109432380bd1c222a74010849900362e0c7a44a9d804250f454e864725663cec05e89998036187c1ea89990b17162c5b54dd796da2aac4cc4a9d8042375ca1e4a338c3e3cec708847914662a7205ec01b1bee01049d080bd011638ee0108e0586a626f26fbc17b093237dc00d80c3084a38142664e29852e18ec1464e0d974a2efc5dc913f157d381632382231e7537de00d80c31baf083c21295c49b4b010400d80bd2742008404589bc9b270f842784d278f164372044c02f0262022406f80289a1732fc66e8af119ce337c0e58c6299a30a446534519a9fa1462386c0930e1930de00894e687871b041e14c0397ba300a603c4ff27412f9e08b850097c728bc139933282a305449204bdf802228724e0c3ab1432005c0ce4151938205425dacbb517412f765e88ec4976b2e645da8bd78d2e2eda5e8cf2304823fd25e1cb6516ce2dc45ba869716e5295e7a18e1104ce295a5d6c6a51cc92e9e30583bc974710340984b9da4b63b125cac73d0d2927e627996368c17258c305860d13f12e1e61c84f0970726fc0688e40937f26fc5754b1f9e761332512c6a514492aae5558b1f014e2b025bcc7a312c610f42804b51840a54e2553c3dd154d20d641a88f4964b0fdca764b0d97463c52581caf519fa44fc661499993323ea2553c0351bad2a760a586bd1c72385c01a8a678b66375a530c4d9298102760f8809c94af3c6c12382412155266678a8fa100623e542b58fa913323e824fad105216e09147a949b193ea099c4d84a338d7a385c1338e109363434486689b1215127d688990fd217626c671487fe92a7445486990ff1eba24dc7d64835a3b220d2491c5dd0e162e1a472c499004122c600b80ae8b2b495c2ca486f9e7608b235ecf5b21760914889458f89fa114a214c4f32555108e82c82bf21050d2679f82bf1e590bf674b8ba517160c0c5de4021893e0082175d4430df9008601083ef01c34ac40bd402185d603840108353245e05ec06c82110fee0bf43d2842885fb108c06c922f004208443fb80e105fa0d24211829f0b1e0bac070810313ca568460a442386a60bac21186bc8e5b0a3c50a83ca884705ec01092b30f5a036491782110fee038491e84228d7b0d2417580e10d7a21bc5b580210422)) (q (ReplayFast.packedGroup 6 0xd4c07b801b1afe281c1468f3b1c120c5607483d507e2385c5c5424d841a57140ba926f261a03dc00d85d30f4e09341a0831503de047c51784ea862b24f44d48a07065d093610695c5003603dc2e98353051e1e9c0ba8333049a46a4294963b009a249449083e1085a0f24274424d841a4c340ba814324de2854ae286b7029203a449e89a9143a2a1c4d89225041a4c340ba81430566006c07489db0956319c6508cfd188232cc5a18cff05460c541268c1893b700045d949b19e76280c5b545d3852e09bc09a85d3068614cc29281ef1ad9012e290804a926b291c0ec925910a9230e986926f12be22da3e2c72513b5174e986926f023e22da000cff51d8a3c8c2ef80010f8a1f3c8bc88c3136224d416685d28bdf0fd42f793d88ccf199c8e34a03948e076442a89ab1c5a52ba431ca4703b221544318e4a93b7364c26847eb809a24820c9c51103250c9e04b811b064e276a0c9c35f032519a61418a028327057c14b87eb0b8605ac179849900360ce40c99225044a4e1c292952b2ba60a6425585df13760c346b0419382be0a5c3f5833903360c74192826f026a08342e180f706a605ac00d9493021e13a41f7804d0ac2064c18884af0dc21bcc28586689c73302460c8bff18361a5c60e4e17973a385a038c05300e12a8e00d829722962312059cfa501651f1e0a287c7075614c44904309861249f498e86611545150e73785432266151c89845438a82150c89a4e2da4aa00020dfc1bf16c501c603880312911385e85691fd146d384e90182412a1d38263028bae9947328c5dc4605970a2c745dd8bb90c0a2daa2cac4c7151d08ce2ca83db2241065e844828d1cd2565a0c9c3390642064c0cb831d04664d4a6fbc1eb06720d0c190831d0e9a0b849a947398eea1dac39c4de3a29601bc73442bb86360aecaa842d7852e0b5c45b4ddb86be0a5a6ebd15b146e54f47f194592a8211d484d4dc19356428c2a390a49357150c2a090a690c726ac4314d998aa2166c82d953512ed358665180d11bb5328e68b85911a2919b64868cce80d3043403446058c0a19b240bc14702ed1cae0ff88168c43188439549d7831a441c4eb8d8a972718ec4ad4b8997124a1c5c94875858221d2265c4cb07992e0e7b18f5f07b63c5a0a6d2810299141e055850692b72e0c4ad4b7b89ce1fa43f1847f2ab5149e2938f3689573c8c25585de96cf27f46cc41bf96ce2df45b281bf16f5326632294b096a719dc6b049cb88ba3f9a4dac2392c02488c6514287850e272a092c28d024a1eba2dcd47d16a61b9436c85b88b3f167c4da4a4da63629324c9c789132524d61218c988c2f513449a45818c2e16022e1c6472a41096606e82588513170c14449578132255a6d2c1fd26490a4e3bd8292936b1e8c4da4a4d94a22932425c46b109529de3cd8a769b431aac9344d7b9e46091c2ef4cd99c0204ca62ec09d05d92b2e0548aca97ef186c04d8e4e96db02a45b64329865204ca55ec61b01ca2af2132cb2f17ee322463a8c5d190a1e5c13242898512557264cc6c50f0117ae3b685ea990f3b1466c4c039eba3d442318f5497bf24840be4bdd82360aca413c03f104d1b066e086c0979f016c2b64a61a2d6452c5304bc98e42562c5094ba3ab162f2415946ad8a221ab25cece132106150c83f491b8906120448d42dd85ba0c7c0994b83869e0aca581c05d2bb925b619e834f12d9285e67f85911a01263e008803b1af524d64b18e07126925b6098894302650ad64b682b488fb1a7c23e4507931e141a09dd1e107fa285c09d499989fa266251cc51314712b160cd84ea85b70b6c16e8abd8656244c0984a61a6de08dcb00805f082d0e861d092808c3b187409940e381be038a52ec92102ed16061d0858094af39145d14a33837605da508c45d08d2426a4fcd09708c642824fad0ed07b23e7a0ddc1bb13bf06c409849b19e46177c7be8ff48c3b08bc30e4999a4d2130452a88dc92a745ac11d8a10865704c41958de291bb13f492e48af8fa646c4188477f8eda1dfa437cc5d121a321a3bfc7750ef627fa348c691056e050c0bb43a3874610d2360cf3f214a091482346ad87ea10da303d1a1105917be2de8e508bd71dd43bd877f13fd047e08f82b68bc739a48b5914a8b2b0f641ee914688f332642f1414b847208bc38d814a86471484295852d1bf6277a0a5c22b03ee08e411b8a15045e005c00c88dc817b258c05e87a30c8e0c8c0a585ef0bd61d444e3414b817a191c01084b1095e11e419187a30296006c14b83530b2a1be43528339036e071c10484e514321fe421786c12295165605e86470646182c1a98b95004111e632380bd0646182c0a5801b069a0cdc0108b95093212c423c8ba117722c742c58d668647191431d80bd0c8e0084258849902960c8c6d0833b08f216520d7c1af24dd0c8e32380bd0f460084258849902960c8c79d85948be32d8c5b38b7d16ee4b3c5b8459597422ee45d98bbf259e2e2a191c9f9255a29420a5c6450036191c05e832300422c9419983350962052cb17822d0be23842191c5950c8e02f43d18021096212bc1a7814b2c5e006c30382090662063c217860f052e393c0728323072a38ec34a8143143a08b41bb8a991e862f742ee8d028c0f165405e8021096213c22efd14f224e409423190148b2b191c05e87a30bbe0cc401084b1095e) (q (ReplayFast.packedGroup 6 0x17bc03cc34305ae01e434845ef9542006c64e8d612139174e07b82f30026083400d92b302ee051c2e9842708420c443d29387044a1bdc29281f30bb7161c10f45d3a566500c1799387044a14944f485bf8b0e3752038c07118cd16a60ab87ea8b4b30a45c1447da4f61b4a0a0c14108f9163620584cf8132133c489455799420bec6614537899213a2227ca1717650ed6af68a4704862462009c10500250ca65d78ba5163a2ec43958bba843f176c661821f19fd004e081801284d71c44407826a862b066c92542bb8e8a1cec489421fac1e33aa0acc34306721e7c1928158832756748534071a15a28dc0388fe282b30c743349352812f087403380288027006c15d80130962169a009c2bb002603dc00d819302b2087c36e86ef012e0d342c6409786a60a5c6aa89bd04fe025c4828132843f006c2d341938576004c10f80f70326083400d817524de2944ae281491bd61b743778329062a50c4216804d124a026c20b914b23f60ed421fc33309e10ed65cd8416862b006c5288329083a0c5414783932afe54d2194d5fd230e04cc00793be862b0834528926f261a03dcb1d804d052e09fc19482d68577144400980f706a60aec18a89d113790c5615d80130326006c21f828f269e0c5419985fa862b08349868e33051e4f3c00792771e76006cae283b512f60c5221fc193041a004c986926f0576006c2df855701ee113c21f8981009a047c16b444f80260a5c13f8193041a05d40a4930d1c660aec00d85bf06a6087c20e92272b8a16a44dc85f306850aee15d938705764acc24c81930026113c25782bb0a6e0a3c9c24537852e09bc106930d1c6605d40a1922506a6006c0748537099a169454c84b90bb2298a2d2cf4317c914de49e879b143a353c23842bb889e0d4c00980f7057614dc4de80971c0235c434a453786a6113c25780f7041a0aec29b8013043e064c986817524de169420e968d009a249404d89b28b4b004c71986e50db212bc1a9801b244e174c14789d9072647ecabf85a48ba70d4c10f829704fe1a542d485c7002a0d0a15dc353002603dc15d8159137a274c2c6c20d051e273a15dc44f032626a449e84af06a6004c07b8499041a006c986926f057610b42c6828f0f4e09cc54384168b1b38cc2e942bb841a4c347198f3b02ea050c8ad86b7083a489c2c6828f05762e2c2f6d53d146e3f8c4d592588b1b08349868e33163d113e1a9801301ee064c10695c5137a113c14789d2889f0d4c227443f8ab210fa25ccccb25123452238c0011289113e0ac89ce83ef08ac0fb930d24de113a009c511002509363f581748027006c009824d078b1ba42d3424d8026006c126837b076b0d4c37286d914750936009835301ee064c12689bd076a107459143b589324ab4a6883c50302049c335801b085a0ed460f8b27184a1bc45628c08876b12641e283d500361ca460c8c1f18422c9c60b965f04021e543df89e525be11c48e488a3095e136401a91d7112e306c60e83b509710f1670f801b01d229d40ec88fb099a47f41478604849b004c9c38013032608340ba95c5093203dc1a994430b9e1adc8ad8e1f009a17b440a8925124209341e4841d09d10936a21804d124a0834ae286b722b6387c2f6817502920514937930d003610b41e2824d0b1917b653a89348b9f05243e39387009916362c68f3b142a0a3c54c458d96fa2dc45bb8b1716e616345ba424d841a05d40a4922724de4c34074895f275a093439688c2849b29d42fc8b9917422f5c5d9401386a603dc12689bd0036004c2e785a70b3617b42f744cf899e0f422f7c3530bde0a3c8f093108bdf49d453c85e88bdb006c2d3857506a603dc4de820d03ce18bc93a85e90e321c6c0ce800f07f9173e2e78cd5049a173c009835301ee26f40c9801b0bda12bc49e90890bdd17b612685cf00260d4c07b89bd003617b420e8a9f0c3a18bc5cd85ee8c5f0a3c8f091e88c3b12cc11d84850cfd17b6259821d06a610b42f985ed0bd61d2c3a0867f050618722fcca7510c5173e12692b30036173c1a980f7049a26f40c08127032617e453a8c25183e3084593878921b9173e009835301ee09344de819313b64acc20e92b1043a18bc3cd89a90b9d18be20e92b10ac21264259862f238e199c10e936f014608ec2bf80c7051e172c10382b10671276e4de820d003610b4b2786372566087424c856113b612cc333862e93b71e6c49e89a9138e0f842e5462fa3c208dc1478a6905fa2a12009c24d06a603dc0c983f1002626f4a8684ea8bf32efc5dc8d271639174e79d8a7087e3534cb1784b2802709341a9820d01ee0ff40248013001e4acc4de81e70326006c07483f1051e0ccc3d0819d0e32136421685d30b4e07bc6aa85f90bd20fa4103840f081614fc704862f182a2fc45ff82f71f4918beafc95ed03b223ecaf58e13231d176e66e8c190bb633fa2e9cf3b1c11173e49e85612932172c4e343f1849a0d4c10680f707fa01248f092b30326126400d80e9052e25dc73490bf085a0f541f884af127a18c4a9a853f1532076474788fa8a530c0417b8bfc87e3169c58f4001895600021f1cc19188232cc67f862f1a0509360c9820d02ea126400d824d260e0fc46aa85290bf2155c1f187ea87e30834ae28175003624f41f887a70f3625dcb0685ce87e30834ae289a9127a4c1c0ba8145261a) (ReplayFast.packedGroup 6 0x3d608980f480f701ec9f04289a77e0a2409945a983e225ca2c0cacb184d134601d817883e707cc09842db86be008208fc2db023d12ae255846b139512ae83d84611fc1123601e960a885b0004258843685330a64216448380020a7a23ac4b108e31d4c37e445ba6c62442214d3bf19b1109e0fc842887c7007c9e743c987ba0f5c7de43c1840a4eba194c38d2d41047692d925d023a05e2192caff014e2d32178c511118a0a6600d842e851f09ec9c2424d853212ac706407d8022006403e422180ae039a106d14b082e07ac0f181f11d06284a0d9c1fd132506be2c0871c81ef0b8411c40f3978e1822074c87b0895035651a82f081773ebc88b83db223502de288858680cb120c4f4400186a6004c03285b101d203540098065016e02ec000801b044225f2074c065002606cc07480f3132103a6009806501aa000405b80bb0036088449240d580260ca40324071923a05e2032c10501ee0084009801b0002088407b80d50b4e559c0f7820d01d21bac34880652c7601c206bcc891916175c63a40d58026035406b891d263d03de00080130036169c37a81af041a088407b8131028a1fdcb2084af1bd626f4b1d86dd1aaa46a4026821b049a0f84272892104b60cc414791fb0725096e3de8296849b12c4009820d0036231412d833706620a3c273825f0792093212dc29717ee2a8a12cd28718b504d64968a6e804b0cdc14b4001820a040c012800101ee0084009820d00cb055c4ef40258026000409c820d01ee19ea000c013041a11d4000817b280605dc98f830f00ca13941f783e1004a04d49c3804d04b216a209ac20d00024c7ca01801300ca136c28583ef09c211d40bd830f05e616fa032c20d000205dc0a2847500264c7ca01817b2ace019427184d7084217bc2859227026a489472e943528861494348825b003603a4365832525fa2e2a192c2751bad096e63e89fd1b762e3a09ac20d0002500c0328421263e004c26b850b08ea1e94271817b061e009409a86db270e36740268a5d04b31ef46ed413582f60c3c179801b0bb50196106800102ee11d40bd92372806559c09a92251cba50d4a21915b0a42149450c951b0d2201941924135803610b4106800102ee050c91b931f280604d492787530e6e4e1ca0f84e7009a286410d83c92c561ddc3f14135803610b4106800102ee004c0a2847502f60c3c1799237263e500c6a685f51bb604d412c840914321f8c29689e884b3139c8a584bf0b7d04d63cd84dd150e35fc6f14065852a09d44ac400188ea12c425784990d6e004c106801b084e1fe4937930d021e019420e84db09ca0fbc1f0845b00021b949c3915b1c3e04d4198828f136a599479d825f126a2f0a09ac7f9270e0134106829704de04d43de824c800308343fc850b00264c3412c8331051e1e9c5ee89b50001096612d84cd1af62512032c01b0026109c937810f041a4c340ba8475096212bc35b80e904b20cdc198828f0f4e139c50a83c107c64894a2189b100ca1be21f1c475095e004c12c8331084e0a3c93784b1066e139c1e0820d261a285400d810f02ea126435b83e3270e173c8ad8e1f1e7624d42f843e388ea12bc00982590662109c147926f066e083498687f9142a2f7400d88c502ea24f42688001803603a400083e284b3109c1068175261a11d4258849904b24894a1a85212a362c7a12cc01b118a2e6c23a84b104b21d4c34a84e70e4a0cea12cc20d08ea12bc21387f902ea006c4628b9b09a20a5c08784b1093211c44d487c1041a05d40a2926f009a158424682590f36139c1e487e284b326a46bf8259138d11c6106817502864c3407482251376149415b847089a302144f484170a5a542a23ac20d08ea05dc0bd835f25d911d610684270a225712213c15f002603dc61c4329938a376a192c30f0d6e17b45c442d79116278c237887484cb174c4fc8db0843f1d7c3664215987a36ca03cc2e90d624cc2009c353020a01e4009802082b3257439d81f880f3006c03c81590aa245eca9a85a7001e08549df8d9882b3041403c83ef06be01e410680130fca05240f883870a4a27a4912815908420e1c2918389001e0f3c10680130fca1484a7d814703d21494958968d00361a441888d4d09a2087c1948c7d04ea1b04132421f96d609d45f8415980f2083400987e5029207c41c3852513d21484a7d814725625a3491282f3002608343488f4118fa09d4360886e80f30414009801b00f2169cab3820d03de1a4437580e900e2055c07b892907fa04c4007801b20b6004c2d386eb2352559c0f791e12c820a5c17989d3067225dc734819b2a5618c490082d7084e087c0ac877285af37547a48159a0a2284447d4071a352500c98f92371bd627a42c38c6719f201c44fe90ad1fc611d42a5909a80f30d7c07b8013041a006c16b807902ae04c419281588bdf1e9411e88e7140a14842968d811ad1174e5088db08b6b0484a4d415982ae083409882970622274c0ac40798ba603dc0818013041a05dc91b804d028e01e4009820d25da05da16bc5d301ee040c009820d00360b5c0ab81310bde0c96ab391e1064915de2bb83aa864b0a5c19c834313a60c943cd8a050c2a25dc2da85f48bdf03dc10681030ba60b5c0ab8131002617bc188928123c257746fb82968bdf0bcc00985ee85af0bcc009820d280605dc91b804d028e)))) (q (q (ReplayFast.packedGroup 6 0x10f430786112372039a02cc04d0166071c4b1805902f62a0c0e380b300b20ad40bd4059816601340e381f100b20824872818f0002056c96689330ede0374197828d039e281a06ec0b300b2056c198876f009a00044b1829f1c06167a02cc04d038e082405986eb02f205ec87281f10a9e063c1a7800112c6257c19a9665283e1a3c38f81fb03de46e43088260809b02cc10481c721ca0d3c35b804d02f205ec74086fd00b2141c19887a31ba20cd427986a501ba00ac11e820902f241740bd9417028605244b1947f2cca493c1b3825b042a19bc60c8cc31a0641d448685dd06fa41a212dc279045a12acb0340dd8412071c059804d02f2439437e923d03e2037419a833104b503760c785fc809b02cc0c7804d02b61a041f180dd1a9a0cbc092c27d1bb503761f182090166071c872804d02b61a0419a818f069e0ab436d86e707e60a241978a43056a187c82e87770e060d3c36d86e7051228bc335920702b60c3c17986b728fe1a3ca0f823d01b64adc6ed807701ba58441e98125005619a4212859d085e278c4db8ddd186614e460746699e921676828885511f6291c2b484ab14610a260498288885f30b429c8c0c87e701340008209031e0d3c50443e381660c3c4b183e30a66149432e8a3f07d71e8c24143e3809a00040598209038e439403e82b6809b0cd405981c72d26050c0a2931f061e0824872818f009a566c1f1832f0eee507c11e8e3e87c701340598209038e4394b498145061e0d3ca0f823d052e09fc33493bf13a901361878001053e02cc2fa8d4d07d60f8c0e3969302865a5498f830f041243940c7834f0f46256c1f9832f04ea096c217842509ae044c3468645009a22d497e882707b6318a217c95905290fae05981c72d2a4c7c18782f304120d3c9128225270e14944f485bf0166071c9c38001263e082419a830f044a1494a589225069e5a544f48587084a107c1f543e38166071cb4981432d2a4c7c18782f3041243941a7800107c6489411293870a4a353419a8a7b13d2092c2c38b7117b22b0c5d494b1113a2104405890d04d22f4c2ee842517810f8e05981c7263e0c3c104834f000210bc2fa83e31bce047a1f1c0b3085e35340e3820921ca063c1978e3307c510be05981c704124394b4981432b360cd41f1941f29f50f8e15a87a3061e02cc0e396932d2a4c7c1a78963052e1844146866904ae086c015842f083e489c5c583e312c61adc51f853f146e54f492c8fe2885f0bcc217899d16cd10be3d1834f07c71b6c21442b5861e120a041d1e701064da2126c9630626249a059c24d096200044b180b3026e063c1a789bd0272038c21740b3849a12c40c7834f053202cc06d864a816708241a7818f095e09342588001086e0a6437a87a30662183c35b859d1322039406f840d134e1a9435186dd0d520d3c19a89a70eea1f8c50e8457088e063c4b182b50e3e0f8c05942b58a461494130833509ce0ad4517459d84120d3c0c784af049a12c4000843705321bd43d183310c1e1adc98687f9082e167405e968d28624c3c1c385230a4a0cd414b80b322d9167692f814509620934000843704124c3411e87a30b3a1a9494a8ba7283d1bd68448a19082214844c8864b070e02f22fec95f065d0936126841b0a0f0004198829e849b063c1a78331049a04dc09c85fd137909362588001086a1e8c0c7834f0412136c1fa83ef07ee1394126839513221fdc3258145017a08f4266d41f252909362588001086a1e8c19884af09320d3c26687f905e6524c37a8ddb0c22163c140824c899b12c40008435066213348dc8220899b258c30884cd0dba10f2266c173095e12c424c8281240e09f426683b515310b5e121903a827f297c83440b38636071c0e4818f0412187c1a784990002139c14c872d17c609cc50e89e90022006406487f9071218140598fe32a7a42b42b4813f0d5e0b5c51840b381661cac2838bef250e2fe2395c72b18c1141e39b8ad518be316c3c585068e6f4a24570934918ed1cb624c80e504f626441778b1e8e574a2465682f5192508fe18780012c5e404c1ce805b149a08fc32e86f180fa0ae20f6c1e903da273a08fc3b7023d1b4e1ea838e8d831d4c6c446b18b0e3402229c00108b2114c934807d280503de3ba876d045e03da185c7a706162b32348d23d1d0235fa247c77f091d19fe0f181f102f119a600f800f04aa1eba177d2250179027604e8a3505dd199e23787708c6b016c318c03f237d18be15e810d10951876082960a8c2b00e44a846098d5236222acc001026e30da004c00920cd02d62ba863f2bb5002600482231f3d00268d48559244a43a400490db21e215149038f4f048e4acc30493b32002215c3e781a7016a013c87586350afe45ac9b79583238e065a2acc09f244a43a41ea83dd13ea43cc2ac85bd192d182600490db244a43a403590b1017a26541ee810f21e5181601e91be8bf3154caec43ff91ee0ffc3aa801b0bf5089e11380bc80134c1c00491a921e1002687982231f3e00249038f4f0a8248948748ddb11e609bc426919522f209449a190cb051e42c22f9c0392a0246e407c84448be3018cb2045efac9a30922f6c037006a3de22edc1330d2a4e241b345d3a9a64dbcada45cf820a10da2abcfdf20d2119483742798aae09e22d8c4f909ee34c2032c0650261044e03784192981) (ReplayFast.packedGroup 6 0x273a343c3530d0d0ec61a983b08e830d4c3a6473b86a6286239bc35313211cbe1a989e08e5b0d4c50246f386a61bca395c35314291c061a989a48deb0d4c3e5406386a6018a096c353025900be1a9802e8d730d4c35c469586a61a52344c3530d1109c61a982708cf70d4c33d45e986a617a2325c3530c9518661a986188ddf0d4c9b2408586a6021229ec3530a79142e1a9850a8a030d4c28044ff86a613fa27ec35309f913ce1a984f2888b0d4c22243fd86a60ff2372c35311010fee1a983fa87d30d4c1f443b786a60eda1c6c35307190c4e1a98312855b0d4c156424f86a6093a0fcc35303f1079e1a981e682670d4c099413186a604c236fc27d2b191a161a989ea8d070d4c5d1920720ad087657a8c19014e2d0a063c0c7043901961a980648c73382c95543a599462efc5dd8bbd00022afc102921111522dac46a83a51caa1d84aaa8aee8c130af400443eb87d630822bac1f12b490fae0538b4a847f000411f829d1b1108fe000829d047d0cae0079192847f0d4c8408b9512c61a143418917090d07d61a981472c5e404c18683eb0cba54240fa86e50656083c3fb8281047e283c1c1423f841e404c6fd823e86575184374830d0d5200040268343174e0a7a0fac30d0d5207d484088b30da507d61a9901307d61974a84800112c61b8c0fa820f0656470408b91b9062507d61f594610d520fac371962f0aea404c32e800112c6153c10381f5053d0fae18686a90c1218e446383eb0df5182618686090e021b4e1a1804d067518e6b17814720260c3435480010dde1b4c08b86df0c720a0c14d46df86a628a45f346d38dde58bc195927506a6404c3548441063e1d3419d432bac5e15d40a39013061a083c52683f305060cac22042b1a0260c3435487a5096220c437d8dad0562257231cc3530c722de2368c1fd03fe000457646ad842a337207fc353041203fa34ed3912a0519a614c8627822a105a30ac353000205bc222460788d211ac00545fd8a920f5c8dd88ee8bdb01ac01045c383a6102c26a82988b6b0a0c98845a9800205422c0c35304f6287c14b836106c607b41c1448780020a6a223c21f0e5d0d3640c8581164d0bfe2888d928577191435641358a225a340d382f1081e104424384470966422415d86e90dda10b405e944500ba26442968779026a1d3c2558b7a826b0bfc1a68605122a369c7748134890f0bc4208840f034e144423f8487090a0aec4d98c390ef21d4c3f142bb85761fa22cfc3e90dfd014602889390d8649541228780821b04341ee899a8b3b12fc037459b8b222efa090c0012c160484222455387c204148dc8d6a85bf0b7c50a4393a3f60e4a298ce550bb21e24963452f86be444a1b5c2730c320dac8fd83ed02650d461a886b3049d087e3ab821e8a0f0fdc28881c9164512ae00c8011237d0f9e1f3943481eb071407a87fc846712ac11983d707b639f47db44ab84660f6c25592251f1908ce2e68e7d1f8a08cc369909081c34e4407044cb899600047038f69249e130400981e30a2a10dc14c860f14aa105a009c14909fe004a265c5130e8a13c208ac63b086d03d608a80f51c0d12ae1ea87b483db07ac0f64309841e0c22249c4ad0b690cae3bc832a865f50fc1974479a8561f9a21ec0011889069e1f081a6885f03f430a43f380be560a1f6c77b0b51026604c84ca850f017c14343e3aaf2317210ec21d12a50f4e1f08a5687270d341c94013802614ba195c66506550d9ea158c06864714c4191432f931a48a2174c6071add0a2638486d0820304045f8425b95562c9c5b68ab8848301ac0be41fb892612442bd83a8839f073c3c887931991073e68b87991999040656b80a71655034e1f684bf0a66335c22c81010719002e7f7822301a63fdc12d9019240e3c9c0e7832f206215247bc83dd06fe213442b91790f9e002c80691a91bb652d481740d3851e3fec90380d30042088c19790310b66096c80c81cf0a923de41ee82670102475c7618729033e39e20e7c25b203200c414440d384b64064197903101a60f541ee86271ef1069e20482f0831f010c08180c081a73fbc069818f051e3fda0c7c25b20320cbc81881fb1e4e063c81791a91fdd034e7f781fb1e4e096c80c832f20623fec0698ff7031e40bc2a991cd04821ecc7bc418f80a2152412281a681a707ec793825b2032073c7f78e2f205e4ecc426919d0456034c80d82232c9e0ba47bc40d384b6406419790310a9223cc42881bd109a46648ca85b306d215a44708e4b1bfe088c34e8f79031e099c12892430c46034c2f3434f8812528a120c1cf0b36170c7fb824120190cbe0e7810e85d3096c80c8401081240841ec945e851307ec79341cf839e3fec17482891ef10ba6322903103f63c9c12d90190c3e24da144c2231fdd073e7f7825b203207ec7938647205e191481885490062073c30f828f1fee30fc3ff826f07ba27347bc427987be0e3a12dd2251fdd073e0e781fb1e4e09147f78ff70c8a40c40fd8f270c3e489414790191ff624dc1118f7884b300e4b0541fba40e3fba0e7c647205d06be00094b0832f016c8df418f8b663de42f6826708f1053e0d789fe828742247349619032d030604880c081cf053c17440dd9c520a7a059c4ab1f9d016612c8c76809b0824000834f031e02cc0e3804d00b205dc3408179055a0c3c36f848312c6)) (q (ReplayFast.packedGroup 6 0x389a327c45b0725188627b84f5097e14441f08d368b0b13ec6904065898601922b6ce71010e3aca2afc4fd0fce49a424084c10265142e2888cfc894718ccaba443b89f213d421d420d8d86128a0a7c74d029e131438e84c10afe083222dd1f3288d10ee3f89322831f1d9c27b81d103b61d7427a84e309ba35749098b148087010c24f8f0c8087010c21d8eed089a3b2c71e818f1b9a0f7420484fb09ee13d46778cf119b613542128cf719e6176460b443b9c7a10ec76585490b6e088c6e6443ba44a38f2021cedd0086367c9038e3c84f300f40cb40439c7a13ec27c80530732217443482791b9a010c196818f1dd9010e71e82791b9a010c2af8eca84f313ec27c805307324664426885d10d238f401687c31dda0e4c13c8eca87271524a1c418789f613e40c3432d87ae0ee216ec03901fa0302106d3e104190ac6256923b276208443d286f483770c6c93e41b5836a000404496a2836b06d417981bb240e07241a941bb85e606ec19892070512477412e83b517e60bdc1828c0116fe30aa144c001237107de12f83930c3214ac299814714c906ee1968b8c836b0004b3d942f0ada0824044852300ae0ab48838668836341a41ee9074824b188c9d192910c9e1fb43fd85670c41037e0fb80bc8113144404440d58406584a044c08901be138c41040898362022406f815b09ae138c270804d0d020cc400e920702b6258c3d48cd71bb60494323863b06220a0434e82dd01a906c627184e1225104e60db8444826f00e40da844481bf022410480df03e2015c0bc8139237d037e04480ff114206c427080010862191404480ff01be08240bc86d70362051c26b850b026e138400091b9079a0a240dd8331194e3e9435641bb8512000404491b901fe181432286470f52037c1048179028e1b5c26b813709c6138414a81bb0432488c932429593da10a20ddc001041203fc06f817903d211140dd9229131d0a260448001041203fc06f91b90c0a191432387a90dae06c426b850b026e138c270804d0d220cec414825d016606ee5d98353076a309a0d8c209011203fc06f8179028e1b5c2708001083e06c400784d709c6144c14f83310f660a6c8a583d1022636da0d8c0ff237e022207fc963001a005c0a281bb12f9037e4b1813902aa03fa038c20912c607c402b80df00e104de04484e12721022626b8089026e013427181b106aa0cea09bc2b1052a06c41aa84d709c61384104800112c62a34144814705fa5a4c418843b026e04e43c180e3093a1e4c6218ced15ee341422d8cde85130d545468ca7087612746868af71a0a080c144443b9a262bfc68f82030f1a529a158c1b109ae138c6818cf919f61c241588d0306aa0bf45468538856306c40008af50406138c681804d056232cc650940918cd0a5610484d70876138c27081c702f65a4c17981470b0a01346028bb50d2e161c1c783872862304c14a46978dd6507ca7d9387052916160e3820909ae10ec0d884e309c20004546868b229a1f542c386b11a0633e457a88f918cd06c626b84e3036216140e3817b2d2a5a4c1798147198633146678cc71936100c34b869f111232bc474804d2ae633320d8c1b10b0b0d7c23d443ba8ae4c7c28540898412022435541b189ae06c421d8149092a526c6d09694887710ec17984d709c6564c02682b10b0906c626b84e3041206c4ac987a5009a1ecc02e814500c220c20d8c43b115e135c044853b000201f42898270811305244b182092d2620c409b813903620184071808903f614b493446ab8292124424a86ab08a510ee26b84e30dae564c02682b1198633146638c9b195e10ec3ac889f10764edc62c435386a604fa36bc4d712c608240a487150f7204dc09c853d128e038c0fd92690a5a1aacab646598dae25742a786e30cb25a2409944d18292082407f84d10e29124e0a4821108121034249813091bb139414c48d58aaa44b2463c1330e321d7a462d2b3260e402a461c0630e5922ce39e8132913b3dbc1338fda9103060c18b462795ae319462c8c2f18dd0aee3138105057521be4378f808c4f0f54440803d020a181430a960b00ae2274291851105e23914313489da5e622061ea817311024e4409fc13f20fd22060b9835301f60f544c2435386a621bc1ee8875a146090c822486f9f1a090c7bd4353a0ea0f747c0401386a6004a090c3530241132e1a984ca81eb0d4c07a42df86a60b7a2cfc3530b3d0dae1a9836a81a70d4c069486386a6265a0a7c353029d09361a9824c812b0d4c04a41f386a607ca386c3530e19176e1a985da891f0d4c247469186a61a422f9c3530be517c61a985f0884f0d4c213442986a610a2425c353179115de1a98576823f0d4c08f432986a60ca2106c35304190c9e1a983268c6f0d4c31b483186a628ca0acc35302b1209e1a98bdc85bb0d4c16e481986a6275a2dcc3530b7120561a98abc901f0d4c4da47eb86a6246a3f3c35311b91f8e1a98a388f970d4c4cc47c786a62e1a0ddc353037504ee1a9813a87a70d4c1e947c186a62f9a3dec3531729163e1a9858e8f6b0d4c4e0408986a602221c1c35307051ece1a98dae8f030d4c50e477f86a637aa3bdc3531b15046e1a9811a8ef30d4c61c477386a6360a39cc3530e711dc61a989e88b830d4c2e0475f86a636723abc3531afd1d561a98b968e9b0d4c4ff474b86a6) (q (ReplayFast.packedGroup 6 0x525c27b84f909ea103420493e11a0a341c26384638a2a1fda0acc3e112ba4e042e1815888bf1b8c4ae8df307d2005222dc023013200d432744518e9e1a549e143f589ee13e45af85b101522c4a04cc02309f613dc27c84f5013234146838ced0832108466f8af70152135c5a2409988a20fd40348de5004613ec27b845f0a2214542898ebb0002116c04c84630832134c67744639bca2cfc0958c6288b713ec27b896308c602a45a08b4708b62d0a231c96309f613dc57c8af515e6116e230845b0dea3ada22fc45109ea01a41fa8de5169233f40958c6c88a30fd40348de5008613dc27a84510112343c26e88cf0d15116e021849908c23adc32d84bf0d563b1c2aa922b123e4a8c03b44518776010c27d84f7026a3aec22885150a26135c6778cfb081e104423087551d6d114627d84f709ea343c678819108221c02226c48f1132514221dc4fb09ea2d0420c8b4887eb010ca6892ad1c29013e27d84f9030e0e646c3804f1dfd0dbea2381871b2d0d3e224844b0a3600141c040238046368c1a78042822319540888450869f4ab46d442c58a8a0e020e4c5452cf259a2011c0430046510c6da40238046010c232803708d636fc6e181c91b8e1d4ca1941c98a8a07241ea83f507c2372c6de8ed90659072628880430cb604d46dc944710ba21a40e48dcb065a36f4b5084bf28f2007c27384810e8a1dea0e4c5110cb61d3c2dc922b126218cc34a4023808601a46da8037039235cc1a782c51b720dbc6e5874f0046104c6e340238aaa18f4ad680228827116ca2a436f869e13ec27b84f519d633ec67e841f09aa4e6a1a7c3f507c2372c1068dbc858b36d458184fb09ea0b146e5820d1b7a0d3c204857b1a7e58242898132858b010c3a79128804718f431c80230b7607e20e4c0691b6a00dc27c84f5039236e41628dc3094a224c429937d120e15246d48dc71b9618f42fc42c58086069c09a8dbd07ea08346e541c989ea042c2858dc280d3510c021c069008607249128da88393510402140bf817e055c0b184fe811f0244047856c8087010c0e48e1d0085074e6ba8dfd1bda061c1eb8002829b034c772404380d2010c6da814d1b4600dc23782c51b8610ec6e381d31ae64b8c6d441d388de13e427a81d2858b01a424f8dcb006e010c237820d1b7a144416296771b7d0b1627b84f5097e3542106c32d10ca54b20a6c069029a36a20e9cc4b29190536034849f1b96010c27b95e91b7e118cb3a887d0f7621fc42d88531b7a05346b9948d030e370c0d38db8829b01a402192e31b8e05340b48dc2829b118cb3a887d112213e427a820c825b13dc6704069858a01a434083dd013313ec27a8cdd19fa1064675406980d20fbc04c806908260e3c21c8668813301a4209809907de0e3c710409980d2104c162804307be113404c84f928624e443ea8ef50d3a364204cc38f10be1eecb3a866880d3104c16280430d02151c27b84f909ea3acc0348eb706de1934b3a888510fa1eec404885b07c2026414c84091d5a130c726812d00de2a5c6ac8e7127c216cc128851f04de5202096c4131d66026434083e1058a13d409684dd1a562d6c0548001161d04b627a8d2b1aae177461840998d020b142098eb307c204b426a8098825b0b1427b8cfa813313ec26b8cdd08be350c5aa85d70152350400d8b0880d3104c75982c509ee13d425f8d5108263acc1f0859d1ce2020434085b3097e074c66b8e15058a010c2a385130a22145427e8ebb025a49a46f280330132102420f8ead0d2e3b040a68e2f1d0a01a4726409981321d7c245813088270b1434083db09ee13d420985851a5234ac22fc4d708420d32209c2c50d0213ec27b841309a6107620c8d3c882713ec27b84f51a7e354420d84d91aa6355c2ec8c30858b104c3408043058a107422f961f0232188222fc41d08be11b4233cde5244a374a22fcebb244a38aa20ec46908de37d408c929f1c550b16162841d006a11a477883dd2ce10b161f792b10faa0b142368ef0883b3aec22f8eb68827010c3408547013e1a7c35885110dae104c20e8eb70c9a119c6f2855f08fe5a2c74281170c434a7c70a447f8a221b5c1f0847e8abf1a0428886d707aa1aac23fc40d2932381220ec511083a0f5435584bf081a13a40e08084883b144427d855f0c4211fc7598ead0f864614433826710b639c470a84c3051e3932209c6b100861a042a3803507ba59c4237841d0c42104c2db8dec883b0f7428886d70d861bac272841c8dd713d4671441d89f613dc27a83e1083a13647708b1516c2029c8c246c38a221b0a2afc4f709f213d46998d5b09b23562261c4fb09f254ba209c6b10a221b5c02186eb0abe104c26146eb8002144427c84f50c9210dc37584af0f36356a375c4f50dd613645a98c928dd713dc27a8c8d0cee357a261c4f709ea38142618d0e8daf13ec27b84f50532352426c8d468d8713d468c46b18086144433c84f518d91ab627c84f51a0d1aae1ed83dd1d651a7e340869f087248941f7851109ea19a41ed8ce28d3f010c912961f058a119c713469d9c963b3a162c2c51be11a0624f86811d8e127c9128e368d2f13e427a86c312f2511a085c4fb09f213d4029810b07311a0624f80350d023c04021846909f213d462593228d03127c01a80430a9616dcb3b8eeb1df213dc27a8511097e343a334ce2107ce) (ReplayFast.packedGroup 6 0x1682069c15901a6008c0c78187018603d46cd418f8206008a0c3c18710ba21a401187d1031e3bac0438e7b13f638da0c7d6a100850566069800702b1034e03480070046034c0c78eb700062074770418f8086196c069810512c617342a780b50722008c07a8e070c2e159492d8293276103d6082804301ea01f492740f5804603d4045808d0e0103d68ee802281a717342c180b5000e008c0c781c907ae15240698187233221340e98ef126fa03d46f841d3800e074c069c0231b22034c6c641d3830e466442680b5029a4df40e2c0b50046010c06981d3038a132a0a6c14d004507260348e15239a008a0c7c023013e1d9c27d81d103b61d7427a8ce319b6107c2108ce515e21f84316400389f613e42a483d7065a000c8ce8399109a54720acc0230206027c77c83f91c1e19140c785fa8133008c1ea83f907ca3b1c1dc8eb2809f010c8ac8022800f008c0ac8007013202d475d40078132008c021800708c2119c027811123062014742400789f213d4003887d112212920acd2b50085013e43e885b0132008c0219183009d001e27d84f709f2112c22480070a3a0e7c42f889309f213d4252414fa56a379204cc4fb09ee13e404c845d029e112c2248005065d053e27d84f910fa1eec42d8853072e0e6428b8b908133008c04c8465016a06a46fa40b58046141c0214099816a21348cc887b030e130cb348098816b13dc27c80b5069d04b628d8380816b21f442d8187098602d404cc099288e130c021812d029e498c0b48dd8829f05a46fc412d8986061c6be836f24c6010a05ac87d10b6130c0c380430826026405a8d9724c635f205ac037082621f442d84c3004602d42d58e5e816b130c01185ab016a398c10688f51ca60f5440e40b580861ba4011863d251e0fe43a88d788133008c6ca85ab1cb1008e0118099025a053c28881e5039205640eb8df508ca59a4209887d0f763bf442d88530986242472c80b51e01075e0ac81e50392008c04c803509f613dc27c845d03ae112c224832f800e146c49f839883af02640f281c902b21174011803509f613e443e87bb10b6214c8ae839682b307940e4804302b2053c28a83290a2204b404c8df11de211ac20981d71de907960ac814f0a2a0f8428984090b2a582424741c9808605640a78515065214440968023013200d46f48ed303ca3b3c23581c91dad0ca61f084bf19ae0ca20f2c099025a37a4235804303af153c27b8cfb029e14440ac804309f2135425f8a41089a33e20acc14f025a0264011851103ae05646fa8ee507b259ac43587bb03ca3bc4232966883cb008c04c83d92cd64674426814f0a22134c26a851309820cbc77e864703c90cbe0a78511025a37d404c8545100d0796011809907b259ac8ce884d006a010c2a784272b5a0e4c7804159829e075c26a84d30a26144409680990046010c0ac83d92cd6467442683bf065e11ac22e81e51be2153c32384c1084e56b41dd432f804602641ec814f006a010c33587670ec613ec1068d211a5e178420f8d2c82b3053c0eb84d509a6144404c802309f605641978eeb07ba348420f939a865f053c288815909f633ac0a781d709aa134c20f85fa83af053c28880990046010c27d84f709f2075c197837b07b20f7477585550e9e352c69e847f28fa1a9c3f1437b865e13dc694432f829e13ec27b841c83af053c2888023013213dc0eb832f02b20f646704159825a02640ac8dec865f053c27d84f7083213845ab41d7829e010c27d84f7033e1d4c277841919dd053e197837b029e10ec27a8cfd06f613643b181d703a21d7427a8d19239e31b21ddc12d0132008c6f68dfd0a9216da1bdc14f1646010a0a7c3bb029d079609680991bf211ac77e414f80860fd43a784e700860fd42aa837b0d5a079432086b90c1e18fc23f8963029e16ec228447f8e9e155400d86410c1e18fc3438c991bdd0fd627a832f07ea338a234c64902650fd6096809906f2008c27a83d907ba3bac6fe84bf2d2233f21bdc4f709ea13ec6a381a589b60a620acc46b1dc904b604c80230086056409681a507aa0f641ee8eeb0e9e071c27841a5825a1bac1bd84db08760dec26c812d024e010c335876303ae07443ae84f5034a1fcc48087311a310dee096832e85634624088412d8046010c27d84f709f20004044812d056250546a28b0b16ae1f4c0548d2509be1a2a158c043025a1354158847e825b04b420c837b0112010c26a83f505631a2c35382b087eb049c021866b0ec6075c0e8875d09f2240c3fa8d3486f704b420c841f02b20264011804307b20f7477584d5113651fa096c419083e022400081590132008c021941507ea1f4c1bd812d07b20f74775445bac9e4f82197c4f709ea343a0acc043292e131c205840909ae107c0ac832f0e9e16f446a41598086144c279851108d23b4c22d81591df911a6011809907ba144c1f0804319ba11740968ecf098a135422d84271de90cbe02184c70816135c288949708d20cbc24544d789f213d468384dd098e1024021949709ad13761f09499098e103470244c787c20a640219497098e11fc28884d7913248a2263c4c707c20a62263c3e10b2a582428a8513091f00bc397448b8046026401a8ef91d223c04783811108ba4b24162447f89f613e4676446980862004021949707c213ec27c846919da0bc48d844698086))))) (q (q (q (ReplayFast.packedGroup 6 0x191c0828435077e034c39e8658877f191c082829d246a191c0828435086e0cb433f876f0df643241f08416877701f44d0432d820a12bcb4786471aaa0cb489e43b987360b8cb0f802c8063055c0b18130805b00c4798802d1f050e6e255896305c600ac071956507f50b8e8ad86af25360b4a03ac0751f010b4e7c180331fc10a7e308860d0c1e30ecac8410795822f141e08bca81f31844307954a802f005c00680f901f65404156407f893e0a7c03f83b91f4101fe14f95ed00fe481c78a407fabda0f14af682d3053e0b8c333884d22f201fc0838f9885c70a7caf691a91f510a7eaf6829f05a74e1c1cd429f853e0ee4171429fabda0a7c462829f2bda0eec8d483bf22263d6c333884d22f2041e08395ec853f57b41dd91a9077e0f741338f4721a24ecc4269179020f08948be85210a4a0044a8482b705963df4954877d07e60b9c14182d306320d840838649053d0eeeaf683d9078a099c86382c107750f6686c95ed00fe0f169598e18877f481caf643bb84ce043486343b9a44a57b21aec78d06ba29fa1d3c3df05310e8e322835282070174081439f873e00040bd81d308890e7e01e804702f5061e0a4818709290e66956941702f50296052939505890e5e972837116790e4e3d0833306d50e0e83885ed1eae19bc97943818bda3d5c33783d5285e443a1bdd1e11dfd0dbe10180cf0eb64cb21b4c8ad151e0f34af18f4d02610d3e3c9878d1ac50cbe44e8fec800b1044002431982660c7c28042f592e20e1c2908389001a0eac242950b0822103c167c5110e821f1a147cc37234e1eba145c72b0322203a12cd28123621bd4ad3894912de29ca129c0cd01de4b449b04217895e496a087d2e31b8a043c7ec9039208e1c3c81a410f821e416485682cd18a1043e087800b2136002432a82cd057a38d2087c10f1fba3f9c8cd82cd057e1adc411410f8a9600dc161870f20be466c35b8c9e813f0fbc1c790768007000c80192251fbd000e001900b021e000c322900a80070964197900907ba00d404f85490b9a0de41b48de105ea4ecc145884d10ae2144005919522f21f5c0de8fdf06320a3c7fc8e19042e16cc040893704a60b3c71285e703fa000a18cc06b06310bd617a8f20865f46a47ef432da9d605740b783d322950c667f880bd04364d0a17ad2071fbd0ac618d8a0a85270f14010428ba70e3f7a12cce7d1ee1086e1378486841b106c27841fb84721cac8718a92806300d40188f1083f33cbc9238f1e83cb0a4413941dd8f12077447684470d9a23fc3b2862483bb1e2446988fd27cd076e72a921727c5075e05480d483a7077c7dc41d188ae534c86b41c98486411a0e2c20f028e22fa028c24500a106e611794fa831f228c45488330bfe500418c41878002258c0a48715247605e402e91b9110d05663b88586829f2fc463985d918dd022e424808a829b0fdc3464135853204b68dc80892b65049637c89a90d522a4a08dc63b026504663ba86a70aed0446a1286fc82170fbc14c410380ae105a07ecfe908de428207aca53213d02fe02080be81330a6430984e8803f0264280801f016a046a074ce890535034e2a783e90b4502d613e825c813309fc8fd400380060492047c00326d9023600181dc8117000c3b44087800622e2034c747116500be554802f03ea14a45b482f516c9013e14583828087018c11e402f96c62fbc55482fb03ea2fb2014c9a90ead008e1b88e41250e333c57593bd12d622940ea938c800f346457d8b491992307c3c687d903aa29aa002c1fb074d000e02780031c36013c0028e2b0046010c1fb8134800b001c002806908d600dc01184f909ea12944498853070215240148f07255e38c2014c069000a00dc23584f909ea129444988530702152401191cd07fe38da003c00500d211ac01b84f909ea312c16240058046010c002814f000a008c01781b9000e007c8af8022800f008c0dc8041008600040b0821102c6258c997800700520464a68808a800f010ca68800700ce010c04580bd0cb60e8c92e402f800a001c0118963010e02340d6802f12390236002800112c6008c020808704360d9a045c02300823adc04c886b0f7604444368e84810f008c021808b011a1fdc372880126e24ad40478eb705623a12003c0030046010c8c18eac800b001407e80230206001c0018de9000a1264011804309f613d404380b519e21024b4a83f7099502d60038d75010e000c6f4800509f613dc05a8cef0a2a144c37a40b5800637a40118409083e37b473a8dfd12fe219419640878ece13ec0e881db0eba13e427a8d0719da2bdc20f84191a12337c4228c1a800f000c6f482590045001627b84f909ea001c6f8845d010e129400280e9111d021e27c84f508ba129427b84f9111e224c43d8853025a1122003c1a90045000e0218007016a000c778810b1be24ab471340038086196c05a806901ea51fc043810b029a000c780408781fa010c32d947f01a6021c07a80691bf215140e2410b810e01a4069846b0216104c6cb40fd82321ff40114087810e03d61fb8022810f008c07e80870046010ca0b84791ba5021e03480d3016a001c01180f51de23bf4a23885d10d20fdc0a68003010e3c042178e7681eb01a4069804308d6104ca0b8e3080d301a4011804322b23852069c02307ee010c069863f0a9e128c54f873903f2) (ReplayFast.packedGroup 6 0x81a15ac2b50215069eb1d8001288617d425883ef0229044610487010efd042e08582eb021615441c58110821758ec91284b12882000435b810b07724a6c2b183ef288650d40068011086e045417a87d50a7e149410b87a300523cec84c908724b23cda085c4b1021504460bd941b0221050e64e84b30705019e288861105220a043248067034e050c25993e10621050e1f0801b0dc21bcc1d489a7098a53ec911843309d1019e140827b0a22184414880672296050c0af83a98de61b8432584c90755050e259845b0621019e30880670afe050c1d4848529f6106c16743ab8e821de427540fd875603f483e445980fa085a12ac25508511136179890c88971b145de41459eb63d440a28f1480cb019422c44498bee1bfa216c2332a4d0fce03f83dd8642492a1d8c57d07e50b06024935c821b0b0408643ab8c0e3f84236908285470f74430429b89e658da149c8bb20e902560b0803b02ce05a44b18095081a0ec211fc07d088a46e40ce421da15a181c4fe41b183623e02074d63d01d105162e48f4681d3191c14940c189be2a543a04013842212b40094017843a306400b8337009a33fc0608cbd19764b7457440c183ea328400b833719fe03045ec8bd325ba2b0a060c01718ce0c3c0e3804d03ea083c3d382f705461a0c22387f9028a209c82b843523524e1c4dd86f9175a03a200bccff018207d418787a715662cdc5ad8795040a2c8411f8333165e2ce417b829b114e143c24c801685370a8c412882b058e5614335873f16b108fe5ad8b2725ba2d72060c29b018208742268c33162233fc9788d56818308740cf830f041e1e9c1998449095e10b421a861b0f7a1364060823f0d4a238c1d580190f69030630d84af03ea112c2f4845d018249bc73491e1252a08f222ec77f0be203a2224c21d002f0c3c010801701621d4c224444d843a113467e44518d0a0fe2226ccff04ee3062223c1c724bd10f602e8576886726bc219863b0d4a1d02219c4e309ca0a6431d87410f360cd43ba86a90d4e00940db81c111861cec744409b86be094a049c211095a500a011c0930136105a003c0071e92008c4868b3a80870a043fb8042881707ac9ac43c1a88a48bc39d434d841e2f7a147c437022a11a2096c55d1a7504162e78105025a0afa07cc0f90d1108762588b250171076e2508d0281f30acc07c882681e7071cb4940c18b8e12da05cc30f00421eb41eb81f5247a086423a8001088e094c1ef843d01120304a21866b004201f492780b9138602ca060c30f04a6121c010820f000200e41e084308173106460c80b9179a2f540ed8bd881730874437403984a61eb4107817902f600040e2803908620fb405c403984a6121c0bd820f03a60ab4318855304b6127c3d680890cfe071400083d7086246e420580af11860a34744831b0b3a0ccc06090270071030607980b3069a21ba05cc487237210a42f1403980021b2c0a889891f39005e225830f05361e9c4b18039002e5404060861d0c2a452c3488e81086602e4147444b81f602c2224c30f03ea0a6c3d386fd13521be410c90c9086a3a240728e6906421cda223c0b109621bf2217c07928190f7e10792b3073d0f5e32382be85b71c2c29c426d8a761f2a004ca0b07be002212dd2b304260e7a129c0df085e0b6c03582910036109420f849f1cfa4e44044825b04a62e1455f8bb1163a092c5f5869a84a7006c5b58b85157e2ec45d78b1d11f62fac0fe880d04a60f5c136442f8c8e0b6c148801b0f5a01f431d842f087750341738078885f006c2128e7d0112054443742db8a220b6a013c3070b22009c1ad876511e1036691780d908c5109e20d8b6e8843016c06e41db8c06076a20ec64514490e561ca8826857f02c42d3411d823a259415f896688274ee498e42df8c221eba038c07101b107a60f482de881f1a942cf43ff8b82133a169c6af05a50d3e3cb834e816b024c05a41ed8ab61b520efc1df03d90c9e0f5832681f3006c07c43f983361f121fbc19110310fd643a907487d317042c64079828e01e21f2c7eb0d0907ce32f81f281f703ec2f9432783be0c9a173c95b05ce0c621efc2bf05863f720e4d07703924292121c0031fd6090c7ec40098016002415e8a0a87b30d7caf643d186be04767c0811d1f21037e9128ae7041e0a44959920701bd0f160a581fa8783039429e43bfaa9a2b3c0568ab6870f25ac9de81d512c222921bed2d127e50cb6a9b91ef0f7d0bb61029316853b09fc1318717026509de10085d90ae21d8486a424d975e4e44987838f28623cec1c483872882003429091e904f629d460a41efad1a1bf20d6c3110422205a08cc1190ded064e1c1846b000502e605c897d041206b42ac824c814b1514052411d857e3dfa069c775141e1f0417640b181a602c206bce230705034e08287a71bbd02c63238105053a04144b1864703de3554069845f04220cb48dc807d016224cc3b786fb12d2153422086932192035c0f583130cfd035e082807d0c8e07bc15b8211023a258c6aa845f0a0a4b8ca0d85830d6e14f40ac82e301ae10c41ea84df09a6064c63d8c8918a2321413b8c8a832727f4087c37d2159035e08282110a7a01f40f782b7259a258c6aa845f0ede022497191b92836160c20c841707a2135406b8a0b0326043c07940d781ae2b746448b2f18ea18a44aa88d881a7)) (q (ReplayFast.packedGroup 6 0xd452388fb10aa15a48df802b14f900d600d805b04f646e40504023803618ec324807d0876001c14882fc800f03ec03f9207000e4a6c8344007818a191c8398581145a01c41ea861f139221bc00380350d6e29f2003c071003646e420d8649000e0a4410781f70442077c13086e50fee2a22003c01b23724efc700864902661a4c03e858100e2008c14b827d000e1ca4045832109b20672045c0710836191432383d5004603ac00d861f00d61cdc1fd929b00ea41a40e782db032621bc1fa89bf106a0d141ac85af0b5a022a003c02301d6006c00340c5818a01c2052d0c90836374425791fe80e30214038816f070603fc038816f02c2078c07582990c1e100404280230036105c94d807f2336000c0a88fa31f423ea4022803703260b146918f9480e301c407582990c1e008c00d89630c8a01f4052815d020e0394071803d2bda02d421f8296820f105c098807f062a01ba052c0a501d60214322801b0706074c33f84450dca04543fb929b00fe00f45ed8e330c8e0d4a052c085014901c60428071014b05a4052838280e303ac14c80230c8a01c4007803d2bda10449df810702921b940bc874b14b20c8424282910223093c19f410780ba19242bb40718036582a011c071272201c40118645020e57b42c080eb053202141048121001e4efc2088123022a1cdc372811106a62f6c1c041238c1e071c0e98649034d048632281072bda01c4011805d010a03ac14c820912c624bc51082731f4a104408ac7370dca27dc1c1410780e2008c00d848c80e301fc038820901d64a6452c87370dca0ab41c18c9d009a097c131800f144101c603f82090036148c299841b0c8e06dc2728445041203ac00d86df0e6e1b941c18c9d0d1e1bf2011c209038e03ac14c808500e20e0c0ae807f2536183c01180eb0c8a041c072840d2aba09747d2852306620cd4281868b25e60ac2083c13107e6105a038c1c7093201c40e9810681ff1264052867f03a603ac07f81078e02327207fc01b091a03140a88f80818b006c8dc8645091a57b49df841b00ba192439740a5803600ecb0581610076055424c80eb193a048424840998c8a04d452340858c8e005202cc42d13c61afc4454015a72203ac14c801502ba05bc04c84e900b20f1c1e9405981d6006c3d18115002a026427484f10e321a5432281330d46069c0b784af02d2021414c8103082e452c30281eb0ac2556c1a58a2502460e4c0048058813300540b780eb0f460a6400d8645086601343f48737055a1034072860501321be42b0836b144902660758299003600540b784330fd20ab4302873701ca05a4026808519ba12bc24c81150d2a1c0c331866b01d6006c03e94bd085e041c32281b50aad005604280eb0036045414c8dd10dfa432400a867f082e06541049387065202cc66e40158dfa37bc0e393710029025600d83ba810b03ac00d81150532025410780c5081a02640ae8084813303ac14c801b022a02540628409052207d4a06814d07be0e6c0a683a30c8a0a640f28195038e2dac052807e812b03ac00d8115053202540ae816f018a1034042c73705321034204808507a6026421987e8818b053432281030c0a41e204ac0eb0036045414c89631ba2432404a802301fe452c20b826100e2031404c40ffa49601340ca4095a47a1e8c20786fd1bde03ac00d81150532191404a8dd1219203ac00d87a3022a0a6433f8417032a03fc34880dc832b13a425f8015a47a1e8c20786fd12c613a43098015041902564b181c700764dc404a81030b9606546c24095812a103421041358c8a187c47d87ff123103ae288842527220844075939d073d03ae16786470036107c14383a90112084431d80eb03d6074c146803b027503ae1298425059e191c00d841f026a022417e82870752084403e91b90c76258c322806b062619fc146847506ee0d4c5df8b85157e2c745d2878d019a02a407543a984a61ea402d869105f90a1e00d8211083e0ea402d828704f646fc11b87f70076074a1d4c01b083e109409a8647059e094c17e8dad06ee19141a9822c814b23ec523905112320cbc23580a485b72ef45d88ba5080a2afa167c01b0112109420f8135059e505c2d48f80859f0b3c2588dce859f094c2129391240e191420f801b233615841678297011246e416d82eb879a13541a142db8a6614ac32283390e46095c40942cf884a006c8dc83cf0c76481c3228253084a4e442b0801b237202249e2896306720d0c1de85eb20f2342a0ebc1d705934a1c68a41d7ab2a000457e80a9265a033c6798bbb00022bf4aca8d1b03fe0c1ca3288470fe60b240ea81d685930004a028afc858f02a49bb41d78832075c67242af81120d0a094d62304060bcca328841119a210c47688250596292c5248bb918da492438882db043e1c1c38285410b12147c40f82c9058e04a415742b583fa080c59d420781564a2a0d3c133090a10f20afcd6519b901a615a80690022158a034c7a300d2042c1868b9280d3042c0d383ef00d212c40af86e1059e036c14c4069834e58ec085896300d20ad41f787a305d64ac410342eb8712003408c420792c6042c0d38069056a58ec0a6922505c63534b3e94350a7e4a6c3d183ef0d6e0e243ea800d00221d5c3c082071716149c84c4207aa7a3f8c51b827524b101a636d86e70ab601a42799665283e) (q (ReplayFast.packedGroup 6 0x1e6353818680eb0b24665407199fe346c03a8ccb00e2573c68a407198de01c45a580751996075c6728d1b19fe0c0c09784d31a2101d668d807518de0c145dd407580e22d2c68d8cff00ea347403c8d1512ea22943f7833318de243c65b407980ea34740388b4b1a36017467f84df1842339463780ad0cee000406192291f5901d60388b4b1a36017467f87290ce2000457e83eb18de1a2c0958fad0352000a038ccff1a36022468a84a100e2347419b84b880e333fc68d80891a2a12840008afd129e4a243858ccb066232da02ec2f300ba34541af890d199501760448b4b06be332c1798cff18de0d0c09784d51a210166000843680ab34445a5818519e6000457e80cf07d6369201eca810d2900d65dc9287174900960758025006a001c1988f48806b00f4903833705221eac01a83d5038e03ac00d800700fa021414c89870c1e140403c842f17e206fc00485f725360e8a01ec03d01d600d41ea82990c1e021400d807d2372071c94d86490c8e140493e8055114218141d18b8b2452002202ac025038e4a6c307803507aa08240758963001a017408182ad12fa102c1f483f709320aec29185c50902176c643403d81d600d41ea829900362f3c01286450b563e9420691b9015e192410c81470ef1009601a83d5010a00940038054804b006c012803d085e4c6429686f0807b0a44003802e804b0164012803c80b3006c1488059194d00f601a83d501d6191400d806b036a00f402cc14700fa104a01ecbbd00362e7c54e879122e20f0a01bc209006e329c3d1804d01f100de3d5833101f100d60038035006e00f41e1802f052201e201ec035000e00f402ac331005d00f600d807d000e00d415982b9028e18ac1db87ab005d00de00d807d0f46191c0268037297a016201bd207010a082400d81370c8e0294467803d1716042c26d807d08aa10cc0e382d3009a191c35b8035033e191430f8037085e04fc437824310ea03146699098807b021426d801b00fa082432380a5119e11543d1841b021610cc02691b9000e071c01e9417036e00dc11087370166306201bc291067500d610481c7033e191400d861f0046001c01a803709ca136c09b841b00aa1e8c323804d02160f8401e941700ea387c83a906d01063e0201ec07d007a016649e850080ab057400d807d0412071c075868b028600f4ad3807b056e0e5429686610ae900f6004803d027100de03580eb000e00d424c801b158e2fe40688bef066e106c5fd8dc917e900d600d807d2372071c0018209033e03ac4b1864503a619fc1c1897d055a1fdc268803f007a32744ce84db0f46191c02686fd0d223da470f813f042a0aa44d64023982a001e90380070c8e00dc07d8645148e008c00a841b0036071c01d815502c2028404e825705220ce2003c0370c8e3fac07d802305c6191452387a30d6e00d400d91b9277e380421486a3000e01c422c869521324294a9e8dc1193d001e00d807d006e191c7f580fb0c8a291c011801507aa001c37e909d284a015483f862f20c5008e01a803701f6008c32380070c8a006c045815d02de05a49038a4700e2418c85190431fd60b3415e8059052209cc04e82330836313a045c08b006b481c01a408b8c8e00dc00d807d237203ec4b1864500b20a4410783df148e077c189867f0129016617e8006806f00dc04c800700b20f7c17e405981d6008c02c808b003646e401b8099000e00d407f408b803601f48dc81c700760584b05844503be0c840ce82911d12022a07fc67f03a6329c04ac7ab0522083c0fb82610dca2a2202cc099000e191c01180fb006e0254362864500362ef402c83b4812b00dc04a80fb0046191400d896500b34acc1ef867f01b900de04a80fb0c8a016401b920712c900de32280fb02d203fc02c8107006e481c1974107a40e23ea01bc00701320b0c36286450046025407f86470a86187c01b846f020e46d442988df0cfa147453e410785762ef202cc0ff02d205bc04c809501f6191c00386450036041c39b844504fa02d401e86df04e60c6c20d800900b2318a083c099000e077c52c82910a464bcc01a8ca681ff05bc04c8007003600fc07f9225006a111466881de81ff48943238099012a03ec01180070c8a038e1da844b12c9026694d809881431c3404e929913ba098a04cc0950c8e1bf40b480a1240e03ec01186470c8a0b8c04c40a1812a191c37e816902de05745f086a3002a106c1ea80a503ea1adc07d8023000e006c30f809d04fa1cdc4858a590a464bcc1718009018a2e2a04ec70d04421d2a04ac0fb282e025404e82e3284a02841259417006a025404e8647002a106c1ea80fb05c6029435b8023000e187c062801b01d6001c0358bb1045a2ee455f80cf0522081407791631709031609f82d70ad229f2050c0fb0046191c3228099876a026204ec01b2372505c01a8007194e0a44107809d03ee09841999450813b505c01a800701f6008c3238645076a05fa04cc0fb0046191c00a83d50131022e19f84d9053101c60ae816f064e0c6c05a8130806b19143238023263a1db493e8651028e073416580fb000e03ac00d89630c3e00d452383b5123221544169179117a0ba415582fd080214fc70f829106120e9cac6809c806b0c6c8ea801f8636007a011c05b1142006c5e7805b04f2191c322861f00461adc00a80a507aa) (ReplayFast.packedGroup 6 0x50e00083be827f00041cb413b8002238a05fc001017d04e60008626826f000446b40dd8002037209ac001044104be00083248253000409d412380022aaa090c0010b1504560008a9c8217258c38f410792c62802081c963138d03fe000837081f300043e840f380021112077c0010869038e0008adc81bf000456940d780022b9206ac00115ad03460008ab88197000455d40c780022b42062c0011601030e0008abe8173000456440af80022bc2056c001160902960008b068143000456d409d80022b8a04cc00115fd025e0008ad8812b0004556408b80022ad203ec001086101ee0008ade80cb035c762838d00c901d668c8cc906ba343a00dc3bf155655340568307155d00563a9864705220ccc3ce835f00ea126400d860b135204940348733088202f400a800709b238e200dc35f01be083c1488645066605340fb801b07b2291c071835f01be083c1488645066607dc0a6801b148e0f6419b879d078a01ec19786bf12c9006e03a835f066e037c04d820f05220ccc3ce801b078a174c259407ba3c20c8c8f4401b8f3a006c1f880f917e200240b480bd00924ac420d813a80eb0d7c19b802106f60d7c199802101be083c3ce81c501f200240038bf080db0db4033c00100ce01b420f842501362bac65f8cc1013601ec0448b3b01524ddc3ed87ef18b206ac661406d80da07d403a8b6b18460c145f8407580da0bcc0fa82fd041e18ec3d58147000e05f41ce80d3152a04ca038c001157e2c745dc838716d501b6033808b00022bac03d8cc903ea333462c806d198a216433b8cc280db019c0458c0b00fa31640fa8071195e33340e7800115d601ec66480950e020644663871300da01d4667406d80ce06446638713031a062c0c086b318b22e940008aeb00f628ac513879d06a218ec2cb84970456031c04b964f0a7e00ac20d8cbf015645c43ee850d097a01b406588a711460ecc401883304920c5c2c482a7054a487204ac33b052e039446e4071866a01c2045c07d06be029203ec1f50116000403e835f041e0a4404a8c1e811701f4000808b06be083c1488b27012b025404c408b840201f4000835f041e0a44323808b114622a440885ff012a02645b58ac917d2033407780ed00d616a41ce841b2566305c63f8f3a8133083c0a3835f000e01fc1b3839c812b051c2c081bb0c31022e1af829101160804284408b893200845c08007109d01f6033800119922cec1cb807d0bfe22a404a81cf01150256354830d01a21264284407d8002019c59d8cc915d601f466093f3014e302a045c81b24f101f60338b3b00023324575841b197e02a443b81d503ea073c973406780ce02741798001061a02643d4808b15622bfc56b81ff01422bd457b867700f9022e04c841f084a1ea404e830d00ce0bcc10180a1012a1e4c04540a1842212b412c4099813a0c34943800115f6345c04c80af1a31026604e830d250e31b467e879d250e019c0008afb1a2e02741798b4906aa073c0e5812f1a0e343c35987190266183c0508cf080cf0274179928700020c340448d1718da2bec1019465108e20fc41e88330132183c05c8d190f3a0cd465a8cfd0396341c35981330e32343c8de8759054210e425a923b00ce2a4205cc089061a345c00080b915f50266000928701122bec1aa809d061a073c68b814705e633c4439806b01e6126404c80b98e5202be0948cfc813302241aa81cf0132346204ec0a506aa030c35b82fd0f2602e4943800126620314150820328ca20fc41980af1692035467880cf01390356101860f0836338c05480d503aa4de468c879d077a04cc65a8703110102be212841f01d64d0405740c3a50e030a045c4430115030e0fa80c281a31e8cb4c40c3828e030a05cd28700021aa40a380c50172030e0618d16818b051c57d80c3842203ac288817c81730d5435482fd0d6602e420f8142814b051c05240b986aa1aa417e87930d6602bc2128142815f025414c40a5804a111a041c083160102860678b49013b1f6460f409985320d5417e80d119e2033c06a8a85014e13945a4409584060d5417e835b108e1f7c2128089012a33ac5a182c719b90256101835505fa0d6c42387df0116006c10183551a160264163809519d902665a281cb165502560e58c6481172d3467382c719e9020e5df8083060231ca041c08319d2080c1ad88470fbe022c4868d188117107c0448cf7058e2d3a041cbbf0836109468c80830116343449d8d028117233cb27962f19520bec486408384060d5417e8d1f06b6211c4558083084a34640ed93f08107020c68f835505fa022468c81db01a1020e1018ce906aa0bf41ad884712aa2d3a03ec699093a51b203dc205056a02246644071999e333400d8aeb05fa01c203ad2bf26a101c666482d51985017615b800880ab01c402e84b100aa39f405c405580ba02245a5800115fa332c03a8d1d2616211c4aa8ce50832134c02a40759996017426a8d1101122d2c67f8bbb18de0c04097405d80ea34540008afd19fe01ec0418b4b00ba34745a888a50fde31bc1f581aa80bb34540418b4b00ba01c403c8d0900022bf403e8333196e07d41f58c6f194a54cc4179584810733fc0388001086634740268cb70e162bf4102807b29be31ba03ecc6f00e22eec17b81f5194901e610784af00f101ee107807100ba33fc24c849b1a12)))) (q (q (ReplayFast.packedGroup 6 0x1f349a189190146215402988e10f0a0cbc958802d11f6268c039820701560dbc0a240a5800a015c000814d05fa01fa002c00500ae019c0528069062102960338057062200040378645029a191c523806700ae0a5c137861f03b2387c61f891922d621542b482810c9218ec35b8593117a466447084010532022410886d30672047c2ca93ac80df015c000822522fa148c00783cf081a019c4dd80dc80af0a446ed8647002a00040a6864504a6015c011802114ea12645df8071175e2ee449183311741015e1489225004600e4113400184e60a4400080570bca107c323804500de04fc2d4406f80460bbc79d8f408003015c2f28023249601bc392819b081a545413982f300420a4400085e9008a0bbc79d804d0245000601182f3004238140df812300025754052405784e60a442f2805700460bcc010841f008a02f417983f100d2329a02bc0570bca008c925806f0e4a107ca8a8273029a0a44323804501fe384445a922525664e1c036917d0de61a9c35180858022496c2df405784e60a442f2841f1e8100fe54988b1046d008e0a68645240e009402b803f000a008c0d88005010a001c0578039078502be002808505f902b69448ce28047008c002c289004a015c01d803f02e6001414c80bb015e03241af8cbf167e0bcc035890d015903260b687a301b6218c6b583e9119e1a8c36d815919b902be00282990c1e0d7c0b9802500ae003405780c90f46036c3238119219204cc4318753128503261af80bb004a2cfc002806b019202b665f8d39015a1e4c0788c1481930d7c05d844d197d02be1af80bb197e001414c860f05e601ac20b80c901b603ac29a80ae81d734e439a80ac817705340128057007e191405d920720f1034e07e8dd48177001414c840d10c60d7c0128057001a19241ee83e911ce0372002c35f004a0a2420f82eb02e6191c0a9863b004a015c01f8645240e387c3d48505007612ac0a6861f136e278c21680050ad216a405d85931182225425484a708c211ac23987811f6502ee35b806c800b054c20f87a9004a015c01f800d029a1914002872f01760f240698fbe800b009402b80f310c6054c0a68645007e16a400280bb07923efa002c173083e05b4a5180eb000903ce6ed863b0f520d7c0128057051212ac03380f3147a0862079c1eb01e60a3205dc14d0c8a02ea0a9c02503bd03ce190833f09aa0672075c52d0982114a04dc1d7167d015e04d8057002a083c079950d09d9015e04d8057010a001c17e8f4880af46fc02b886306be016c4e980dc813703ac6ed91bf00ae03ac431805b09560b7c108809b02a61354ab84153a37e015c4ee8160804b04fc0124083999e34643cc8082828b14445d5410d9e220f6c79a40e9898203fa066c6450c3e41d484a906c80c30334834920700c1033694d806081030fd45de406180c23d449128f2e80c3018424f8f5a80c301849598f2e80c30de47978061270e3d72030cf2f00063d440408f1500c204347a58cb1044902061118f2e80c33d440308f5d02a602042328f550cb6220c797408182a63d4478a8f4704ce16cc0308f5d01d23d6404085490b9a2c344848aa724620514151884d10a2188c0d09195037a09442f380cd0e1646b20a9c00300c23d749568f2e80c3054c001815500c23cba0aac1531e8e3d4478a808104ce17344849231028a0a8c4268183232a094406693a682a73c547a385b304ce17345868f5108de46d4553884d0c3e465410d825080c319acaf48c02807300e4033805880730224a4780610a2200e2073d2070739013e8e381530d66013c18f8665128220542e9404fa38e054c3598133009e08ec18e95b480c3039c3598153238e534c08b81550f5a084c030804f03220c742e9415581ce054c359806102a9039e0c6825303ea039a0c6c0bf00b1039e259820f238200ec14491bf01e6065c49580e70cc254220c2c7870b2206143b2876111d61b320c2c7870c5a234c46888ed119a0612069cf8f226d02fe0ea81570422022405f81f709aa07a466b852b0a4600c41fe80d30e92107c0c642018e8639e20ffc7530da502fe0ea92b103c202fc24f92b320f107de0ea80891cf107a672283d303cb5a5c09840778f4a01dc136883683c3075404481df967e0d7c3688cbf05e6075e0578357108e16a45f541d58a22073e91a8020839b0f042b9857b0dfd072e12680bc8387401ca98876508f906661be8406820312640cc84990666054462981011656359c63641ab835623ea03ec0ef09be01f20dfc209011257120ddc147082501863b58060800b07c40024079861e01e2009c089002502fe0e180be81b307840f440b1842212c4872830d01b236b405888052025034e2de836880531e8c01440618eee034a002c061000906d61a48f2e83570cbc2378964827f01b41af811b809a054419d40ff8c92046a045c0ff25ca022c09f419f80163ff41188ff2832b0d8c18c419186c606420c9c4571b89064614182e6831b0ccc241414393ce1b1c50d40a582862cfc61580a7014901c60388bbe825f04bc611418b853a09720c3c7a70891061610f9248830312c415f817a816b02d414083b482fb41241338f7e8117080c045401b829a52ca000c0010035020e000808282df0004a754161800208fa0aec96306990556000828e802f000400b4151800210ca080c0010201) (q (ReplayFast.packedGroup 6 0xe9200ec0010039014e000856e80a3000422740438002279201fc0011b1d00de00086ca806b00040d74033800203ba018c001166500be0008c5480530004640402580020272011c001192900660008c78802b000464740078002121a002c0010905000e02c8001806200cc0118005006a00043d58015041e0a440fd804f0965000614b86490006001c01a803300460004308858106860304014803306860ce438d822f0932008c0028001029a191491480c10966329c11e86ef2bda0eb400c91e100b9001e01181c7037d000e3248033095600dc0a692070c6a00d4012816905a6001c52d806b05ce00041ea86450c3e2c9c017834300c2000c5f8872902561464149403794b61eac148843a806b00cc01a87ab002a083c1488021032e07ec01d81c4806b00cc01180050042009452d800706860ce4017879d0e360ef41c182190d66213a019c031004600143238035240e001c0198b6b0d9e236a019c005004600c43238035000e2fc40128b27240e01ac000849902d200cc5de80d116ee1e44a638426806700041ea814d0c8a187c43783f5048600cc0959229039200241618061019a299c465904a806b191c01880bd244a3cec5c58031017a008401b8001006a071c0b282c100920e2c31b852303d64a6445b8291083604a201bc023000a00049ad934d03da14b432b95d7001a396a01ac0310046191c05e92251e762ef40108005029a002401a82f9131600dca698072806f0f0c08a8037014e2c6a01ac031017a48940fc814d22b6008c3238f3b177a187c04f867520e615ac81b4031804601b2014c02306da481c91289bb0179008e011835f00460a443d180290062083c0fa83c480631e8c011829100520054198820b03ea0a2a014c00100520fbc05e4029804600140008289004a0a4420d81350c761ccc10780150f460d0422884ea8047046c31d8031004626ec1a183390d520ef2011c9830086191c01f80310c7609ec01a8499004600140a686450052016c53a8a9a808700d431d86e110e100fe01880350c8e18ec3d1803f024a1b8406c8067046e017c0b8814b12d900fe01880350f461d4c3768067099a08e2018c0350046191c31d800500ce010c01f80311e761bcc79d82f3093204240b5872104e9010e31d8035240e489405e82010de500c601a86470c761e8c00284ab02e658bc1a1810112b600c201fc0350c7600143a984eb0d2a1d4c1ba4035807e010c01086db0ea619ac31d87a3067a440401a403f807e191c3d180050dfa1bdcb3e82f30d4601448be92b30109014632387a30dee1a8c01f86fd05e659f40028dd501fa49741324043807e191c002920713061bf4179816701a500fe1f78000806b0bcc002808b00ea020c4868c11167500c6238875314ee05a436c8008804700d4002c4250003000401f835f03fe014a000c03f00da00140288069000205343229078800b008c01f835f00a2010c24c814d000a14143d481e1042218ec8ad931f035a01a408f86b718c608740874005853200fc021813f000a01a41b689f70d66293c07f4005800218ec0218499004600c498f84170c92014432386450ac2015cb3e86f702321a8c0024057807e04fc31d864906be010c24c836d13ee22bc1d086b309fa32ac0838110806300fc324805700da014432286470ac200fc09f835f0086126400080db0dee00c44e9841c80af00fc0ab8163008612643f240518c9218ec01f922500a24acc9c382250a4a45f4008805706da010c24c8cdd10f235941389281091203a202bc0430932191cb3e815e80a3489402184990c8e00040a68645085a192431d92b3044a45f4903938713c6149400680110b4a222c94b805100a636ac6a68757056e35da029c06d007d010e01f806d007e010c3708053053203fc09f80db0a6e192a021c0430c8a00040a689b7244a015a029c00100a6010a02bc14d0c8a03d2029c14d0c8a12c403489b6808700fc179835f197e010c0448b3f0da2026a021c03f06be018a01fc001004600fc0e5805700860a6201fc02300020534322803f1f4a18ec03782f52562014c178406f8046008201fc001007e008c05e802105e2010e0338a60807f00fc000943100de028c123804328860534322899f0dfa112a051c38f286200043228233214501be95882f500460004178860f00a71fe420b403f804600040a686450b4a0e3c01f40438d9207bc5de403f829a19140868f3c8003191c037802311ca01bc0118053017a000403787ab052200e401f40018086107c0008a9a80c702b465f405380022dac0298043071e107c03780230c1e3cec958968d038206dc03180292b89014e0378043071e107c01180a300a63cec53682f507ce13c41c493e10f3a1d0c006872c814701bc0708043083e01ce03484b280df0d7c0008043083e2a2a021c0430532015e01181d50a2205ea029c00116d5010e2f280431bb618448b6828d03c607c414c80bf004605dc3b9806c80870a7c02187ab06ca0a4407b80d90b820ffc0f240438b2a014c18882970bca015c35288e70d46010c00c94a1116d015e02983110f460a7c3af88c722020cea029c2970bca0b8416c8235008603fc4ab88b6808747dc1048042800b00640af40018046015c0008645029a01bc14b826f0c8e291c05286b7000a01fc1d7861f0042076453a84990b3222f4460919922f2) (ReplayFast.packedGroup 6 0x127c003827b008100b600d800d1cfa127c2c08965000a000400e868a80470004258868a8037003401a8511003500360028015001a160424f8e7d06be0d8c1b0802d1376010419782bd0586008c4b2884b0502257a016c00d01ce0d841af8015001a160424f8e7d00820cbc15e82c30046259432e82e52a12013c098402382fa0a4a00dd20700410036002835f001a006c01d80208037003400285811cfa006c01192291cfa1604002849f256601041af801526ba0472011c36306be008c117807506be49940ae400d801a006c0fa8a6100e500360028361093e000c73e801b001a0d7c2c083d5008a012c01d80470092010491480390b6a5774016404ba6ba0f8c1d8867a801b003402f867a808b00141b089bb008a283411e800d0cf501160028581093e15e40258038807b29d42258a468013002400a402d91f6291c0ec93b310ae1f3c01682f314ea1edc42a401b87c2006a01cc1a906be0d8c020801500ba045c08e401b803648a4002801b0bee04dc01c835f0042016c3484039800a007400d8753000e0a0c01e401b803600d400280391375006e00d8005008a016424f836306c2001c141828103ce017602082f3002a0b9c08e4059808a127c0208965065e0b0c00a404187b2001200dc09101f21ec48f28041003600141b1801505ce0022027c281000d00fe072800680630cc470e402f963a01b45d88bbf0366030a014c78912aa236448092fa804f0f5400140258ce6061200acc67002a009462c801d004e555c000849f0d16466c01f805d22ad009e00a8001009900965c58055004a00540008089009a318c06a917316550096012842b05f600540588c4c804b0094013802900aa035400a879706e6210c632882b10e601ac1228061016231a49f78c4c8053106400a4027802a10641aa8058804b0054000806318e203541018055151a009a011d23d0bee24ca00ac01517e10066107830f02e90056636801500aa09dc00c92f101ad0066012801900460014199801901be015400a832d18d900960128005066631b402a8795002a4bc41b1836106be037c03d81830e261f244a688a3075e20cc9a29327018e092c8a58e690bc6013c8444025800a015400a835f18da009430192f1019630d42c1859118e204042384025a5e20282011c4d9012d0066636801525e2015200ac00518da01fc0128031066e0cc4011802f0e160bb400c84db000e01fc0128c6d000a0d7c018833700460cc40178029002a062403e849916a2228c419889727ee4c9c97f82a104960ebc73485e31446452a03ecc6d00fe00140188337004600540128331005e1c2c3c5807d00520d7c01081c700d60624003850d097a063c1d781c50496178a03fc07f000a2cac19b803680ff31b496e807d18da176400280950662037c385931480fb31b410280d48053001401480250142025430183370662035c06f870b0a6100a66368205005206940188b2d0f2a180c0678845167e13642b88b34805331b4102800500fe021419b807d005e00a400a80230e160624067878b26a24f7c45187dd04ce4f2a03ecc6d00fa4b74641407d8c06021c46c807d1caa3242043cc6d0f2a0814936407d819e180c6368795040a20e446c8e5527d218b44f789f118ae17542e8834703121c4c99391bd010e099c329856700fa0664047851f0d7611dc16886a0810b31b4002820500fe0d841af834100622cb45988b290f2a180c0c48713068e2c6404288d9010e18b463586930b061b046384085819e00c43ca820511561f7c046850f241204f424c824080ff0cc419980311662291459a40758d52061c185406f84de001a00ec35f003a12c412d401d802e01a4258801d06be084c3d68e7d0cfe01d40e986ff03e602ca00ec4b106be073a009c11d00fd000600084df017d000626f8093240e4a6c04287530e86144426a85150f3e000400e801309261bbc0458cdd08a602da00ec00109be024c0379207253602143a087530a22135428a879f09c6163c05b8cdd003a05e4238814707da281c16e800918e22cbc07180a9028500763a98093253613543cf80850b1e02dc26f85110a2a026c187801c8137056c00d8cdd0002481c94d874101160f4c29585330d6a0714002409389aa02143a085150a2205dc00083ed02261d0c3cf817b263e0d7c0dc8e3e8117127c83c4085800e186c00040838c36001a03ec02301ae324c4f98c8280ef01342ec805480c312c40a480770125013601b804d055e346201bc35f18e6127c5df804d1a3202245a780c500c233a401c948f015232a417b80371f5501860268d1901122d3c6398d03025603140fe8419184a33dc05380cf01da55143ed404d809a2d3c062805525e23092026c0c5040a015403084992a62229c415807d095e34340268cb903ea31cc654958505ee2efa030c07d018a0154282808300d6252c624808500c24a1c6674061841201e43d3830f039a0182042c0c5010601ac02a9215169e029c612408380fa020c179830f0cd9020e062820500aa484445485ff114a1fbc23d817b169e049c0d18c2480fb347c0ed80c500aa347c102807d0b36070a03ecd1f177e0c146394001800201f203ac00103010156000805480e700040b740178002005a037c001020901b60008bba80cf0004610406380020d3a030c00102750176000814e80b3000409c40578002))) (q (ReplayFast.packedGroup 5 0x7d48cd4039803e00440e3801b02d205ac00a849900aa00f40e88013164e02e460c81fd007212bc25881f51836307c40082b7276a2ffc3ca850f2ad614cc2928661114e302c44687a708060c740ca8103183a38141428053082a4cca01ec01302d649f40b48bff007200ee0e38b27017207f460c8055093212bc2588c1b183e1e5428788a7114a22343f784030c86243c60e8439181213641fc401f82ca071c1fe801f096200fc019401f803e05a40b58039a33600a600983ca803f05940e3804f07f9006e05f80028027001c00986b7000a006c03b8001003e00d4014401f800a006c03b80011772030c02a833725e22c7200dc005007600e400d835f002a126400986b72336127c9f28021270e083c07d83631f5657b4090801f038e0a4a01cc0130d6e00148cd8055093e00342c880390a5d00ee00986b7000a466c02a849f003600ec2c8852e8077001402a800d018600ec000803300062ee4734962d0496228c41984d906662edc9938ba08077006c00a801300aa1e3c35b804d0ce6077402b803b17624fa4469860111a100ee061800d1cd210641258baf015609aa00dc0130d6e00148cd849f001a00e40bf830901ca00cc0008089003500e643a92071e8500be2119068805b0b0c3044029841e466c24f800d0f420ccc0149207246a03ec14484ab076a02d49df81bb006609fc14a86e51d12069c0e9402980723cea009c0290026001400e8035000201dc8cd802d177900a60098035000a00740008077093e0034903919b0101004e017801302a201dc24f8005002a00a41af8331007612ac0e381f505660a4a01dc151000a00a4026807700aa00ec06192dd1771004e017800d000a001c01e8039007a00141af8753093e0ccc0208021002a0d8409b800d03ea01140d493b506560f44009812103161b7479d404580121fe441340418ea6481c255923503ea0acc004403d800a127c006807700e200f49038289061e51d41eb83f4807b01c403b8005007600a601a91a9005100ee24f800d06be57e2017c02f233600ec01a80288077345c0028099040a01543ca92bb2436311c006803980662324734402f805e345c002919b06be026402a800d066e04bc5de95e5242900be68b809900aa4b740264029a40e01dc0168077240e01540068007004212640618029177258b410288a525be202c5d88e69049609a2014c0c300aa013403b808900362c740148419175d00b624f800d1e861af2006c49f0019006e090802e801b160400d8e7d008200ec0168039001a001400e919b007900ee016866b0036003473e80050b02007431a819707ae00ec52381ab00a100e600d8e7d05e6) (q (ReplayFast.packedGroup 4 0x466c0218c23060a41ca001c005000646a41af800707321bf2003c00503ea00548d49225240e0d7c1b183610e521264006801924de1fe400b8679000e08a42ae812d0536507c0078e010216307c9678c08800f001400b800d127a002c50383e5005a3c92001c00506be0d8c1b08079000607340138c1500660f8400f4003800a01a403c835f06c61ca424f8015001a005c00486d92cca01bc00180310662001c1718b2702560bfc01140038682000c019808309e604cc26d872680473f6c7f68fe50bfa3f82003c255000d007e8a580068013064c004401b80262daa006d2b30036071c8f0816902d60054006801300aa0e4424c8b27017230640fe801f184612bc25881f51836307c0a08bfe803f02e402a86770052160c72196252682307a006c01b02d600348448c19095e308c01180408037071c8f0801b07aa05a40b58015003e00ac0248039001a00f460c803f008a06d40178b9d06fe215c3e7803b184619dc83b83050f6e4232022c01b002a008c611803ba02600ec5ff40238046307c0e38b27183200540338795093202e40fe850f114a1fbc4878c090d6e55f43458333181500fe01c800d1832071c8f0801f002205ac01f8005008252fc199868a808300540068c230cee01041829076808300345b5403f83ea0e1415b403dac82) (ReplayFast.packedGroup 3 0x98005000600740008067002a006c6128c23060a0092001c0b9000a000c0338015006a001c00d919b0086307c6118205060a41cc0e1849907bd001e003802101f6003c1eb86fc800f0014107806900f207d400a800d002e002490391a922fa08949c389bb02ea1fe4008852500ca001c10b8bd08013001400b800d00d201e40058008801f0014005c753006d001e0028017001a1e9c24f8543127a1a1450385df1d8a3fd4791802d033e009c25d4003800a000c1af83610e52019c00a8007240e2a9402185ef183e58946114007800a000c1af80150036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35678 : (runProg 6 (evenMask 217) (s35678,get4 s35678 0) p35678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h76 h84 h86 h88 h90 h94 h100 h104 h106 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35678 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,Z7106,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R Z4444 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,(R Z5343 u86 86),Z1977,Z1977⟩,⟨Z2806,Z6168,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7255 u18 18),(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),(R Z4651 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,(R Z5563 u90 90),Z2218,Z2218⟩,⟨Z2991,Z6409,Z2991,Z2991⟩⟩,⟨⟨(R u104 Z394 104),Z3878,Z7655,(R u104 Z394 104)⟩,⟨Z1405,(R (R Z4867 u36 36) u100 100),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3123,Z6683,Z3123,Z3123⟩⟩,⟨⟨Z618,(R Z4232 u84 84),Z618,Z618⟩,⟨(R Z1736 u36 36),(R Z5209 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2645,Z5980,Z2645,Z2645⟩,⟨(R u127 Z3260 127),(R Z6905 u18 18),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3560,Z7151,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4504,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2065 104),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2860,(R Z6203 u18 18),Z2860,Z2860⟩⟩,⟨⟨Z250,Z3756,(R Z7286 u18 18),Z250⟩,⟨Z1235,Z4716,Z1235,Z1235⟩,⟨Z2254,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2254,Z2254⟩,⟨Z3042,Z6474,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z450 65),(R Z3994 u90 90),Z7745,(R u65 Z450 65)⟩,⟨(R u94 Z1481 94),(R (R Z5066 u84 84) u106 106),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2525 113),(R Z5789 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3164 127),Z6736,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z682,(R Z4282 u86 86),Z682,Z682⟩,⟨Z1808,(R (R (R Z5248 u36 36) u84 84) u100 100),Z1808,Z1808⟩,⟨(R Z2695 u84 84),Z6028,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨(R u127 Z3294 127),Z6972,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R Z7183 u18 18),(R u65 Z66 65)⟩,⟨Z978,(R (R (R Z4562 u36 36) u100 100) u106 106),Z978,Z978⟩,⟨Z2095,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2095,Z2095⟩,⟨(R u104 Z2899 104),Z6236,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z296 u86 86),Z3799,Z7387,(R Z296 u86 86)⟩,⟨Z1298,(R Z4775 u84 84),Z1298,Z1298⟩,⟨(R u110 Z2327 110),(R (R Z5709 u36 36) u100 100),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3084,Z6559,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z531 15),Z4044,Z7807,(R u15 Z531 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5149 u36 36) u100 100),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2542 49),(R Z5820 u106 106),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u94 Z3212 94),Z6764,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R (R Z4332 u36 36) u100 100),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1897,(R (R Z5278 u84 84) u106 106),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6080,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3327,Z7010,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3649,(R Z7222 u18 18),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),Z4604,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,(R Z5541 u90 90),Z2140,Z2140⟩,⟨(R u113 Z2953 113),Z6284,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3848,Z7591,(R u79 Z343 79)⟩,⟨Z1376,(R Z4822 u90 90),Z1376,Z1376⟩,⟨(R u110 Z2389 110),(R (R Z5756 u36 36) u100 100),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3107,Z6607,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z602 76),(R Z4164 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z5183,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2593,Z5871,Z2593,Z2593⟩,⟨(R u63 Z3238 63),Z6842,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4392 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 (R u104 Z1952 104) 110),(R Z5309 u84 84),(R u110 (R u104 Z1952 104) 110),(R u110 (R u104 Z1952 104) 110)⟩,⟨Z2775,Z6121,Z2775,Z2775⟩,⟨Z3399,(R Z7043 u18 18),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,Z7115,(R u1 Z15 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4456,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 Z2004 104),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),(R Z6176 u18 18),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z218,Z3716,(R Z7260 u18 18),Z218⟩,⟨Z1171,(R Z4660 u106 106),Z1171,Z1171⟩,⟨Z2229,(R (R Z5569 u90 90) u106 106),Z2229,Z2229⟩,⟨(R Z3013 u90 90),Z6416,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,Z3882,Z7673,Z406⟩,⟨(R u76 Z1426 76),(R Z4876 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2476 u40 40) u46 46),(R (R Z5776 u36 36) u100 100),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u63 Z3127 63),Z6704,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4240 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5224 u84 84) u90 90),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2656,Z5992,Z2656,Z2656⟩,⟨(R u63 Z3266 63),(R Z6911 u18 18),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7162,(R u65 Z34 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4514 u36 36) u100 100),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2072 104),(R Z5384 u86 86),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6212 u18 18),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3761,Z7295,Z262⟩,⟨Z1251,Z4732,Z1251,Z1251⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R Z5616 u36 36) u100 100),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R u127 Z3051 127),Z6492,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z469,Z4004,Z7757,Z469⟩,⟨Z1491,(R Z5103 u90 90),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z5797 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3177,(R Z6748 u18 18),Z3177,Z3177⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4292 u86 86),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1814 u100 100),(R (R Z5261 u84 84) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6035 u18 18),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨(R u127 Z3298 127),Z6979,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7189 u18 18),(R u65 Z70 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4573 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2104,(R (R Z5472 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6248,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z300,Z3816,Z7413,Z300⟩,⟨(R (R Z1314 u18 18) u30 30),(R (R (R Z4789 u36 36) u86 86) u100 100),(R (R Z1314 u18 18) u30 30),(R (R Z1314 u18 18) u30 30)⟩,⟨(R u110 Z2331 110),(R (R Z5713 u36 36) u100 100),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3091,Z6564,Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4128 u86 86),Z7817,(R u79 (R u76 Z545 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5153 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),Z5834,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u110 Z3217 110),Z6790,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),Z4348,(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1912,(R Z5283 u84 84),Z1912,Z1912⟩,⟨(R u113 Z2745 113),Z6092,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3353,Z7015,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z139,Z3665,(R Z7228 u18 18),Z139⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),Z4613,(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2150,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2150,Z2150⟩,⟨Z2961,Z6292,Z2961,Z2961⟩⟩,⟨⟨Z353,Z3858,Z7596,Z353⟩,⟨Z1388,(R Z4842 u106 106),Z1388,Z1388⟩,⟨(R u110 (R Z2396 u106 106) 110),(R (R Z5760 u36 36) u100 100),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3111,Z6622,Z3111,Z3111⟩⟩,⟨⟨(R u76 Z606 76),Z4176,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5197 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z5890,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3247 63),Z6873,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4406 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R (R (R Z5317 u36 36) u86 86) u100 100),Z1957,Z1957⟩,⟨Z2779,Z6135,Z2779,Z2779⟩,⟨Z3418,(R Z7048 u18 18),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7131,(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R (R Z4476 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 Z2010 104),(R Z5367 u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2841 127),(R Z6188 u18 18),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3726,(R Z7269 u18 18),(R u65 Z227 65)⟩,⟨(R u88 Z1217 88),Z4676,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2237,(R Z5580 u90 90),Z2237,Z2237⟩,⟨(R (R Z3017 u90 90) u106 106),Z6443,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3910 u86 86),Z7681,(R u1 Z426 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z4888 u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u110 (R u104 Z2491 104) 110),(R (R Z5780 u36 36) u100 100),(R u110 (R u104 Z2491 104) 110),(R u110 (R u104 Z2491 104) 110)⟩,⟨(R u63 Z3139 63),(R Z6714 u18 18),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4258 u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R Z5230 u84 84) u90 90),Z1765,Z1765⟩,⟨Z2665,Z6007,Z2665,Z2665⟩,⟨(R u63 Z3270 63),(R Z6916 u18 18),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7172,(R u1 Z39 1)⟩,⟨Z941,Z4522,Z941,Z941⟩,⟨(R u104 (R Z2079 u100 100) 104),(R (R Z5399 u86 86) u106 106),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z2886,(R Z6223 u18 18),Z2886,Z2886⟩⟩,⟨⟨Z269,Z3765,Z7331,Z269⟩,⟨Z1274,(R (R Z4758 u36 36) u100 100),Z1274,Z1274⟩,⟨(R u76 Z2287 76),(R (R Z5664 u36 36) u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3062 127),Z6538,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4018,Z7766,(R Z483 u12 12)⟩,⟨(R u94 Z1529 94),(R Z5110 u90 90),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2533 113),Z5802,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z6754 u18 18),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4300 u86 86),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1873,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1873,Z1873⟩,⟨(R u49 Z2706 49),Z6056,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3318,Z6993,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R Z7197 u18 18),(R u1 Z91 1)⟩,⟨Z1046,(R (R Z4580 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2109,(R (R Z5514 u90 90) u106 106),Z2109,Z2109⟩,⟨(R u49 Z2926 49),Z6260,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3827,Z7431,(R u15 Z318 15)⟩,⟨Z1357,(R Z4799 u90 90),Z1357,Z1357⟩,⟨Z2347,(R Z5718 u106 106),Z2347,Z2347⟩,⟨Z3095,Z6580,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z556 79),Z4138,Z7842,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5158 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),(R Z5843 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u94 Z3221 94),Z6819,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4372 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1922,(R Z5290 u84 84),Z1922,Z1922⟩,⟨Z2757,(R Z6102 u18 18),Z2757,Z2757⟩,⟨Z3366,Z7030,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3680,(R Z7233 u18 18),(R (R Z163 u12 12) u36 36)⟩,⟨Z1141,Z4630,Z1141,Z1141⟩,⟨(R Z2162 u46 46),(R (R (R Z5549 u36 36) u90 90) u100 100),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2977,Z6311,Z2977,Z2977⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3864,Z7631,(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R (R Z4859 u36 36) u100 100),Z1393,Z1393⟩,⟨(R u110 (R Z2400 u106 106) 110),(R (R Z5764 u36 36) u100 100),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3115,Z6655,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z610 76),(R Z4196 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z5954,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3251 127),Z6889,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4419 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1962 104),(R (R (R (R Z5330 u36 36) u86 86) u90 90) u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2793,Z6147,Z2793,Z2793⟩,⟨Z3455,Z7056,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z7136,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4488 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z2058 104),(R (R (R (R Z5375 u36 36) u86 86) u100 100) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u127 Z2850 127),(R Z6198 u18 18),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3735,(R Z7280 u18 18),(R u65 Z238 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4696,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2242,Z5589,Z2242,Z2242⟩,⟨(R u63 Z3024 63),Z6456,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3982 u84 84),Z7736,(R u65 Z441 65)⟩,⟨(R Z1471 u30 30),(R (R Z5059 u84 84) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2510 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3153 127),Z6723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4270 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5237 u36 36) u84 84) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2672 u36 36),Z6020,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨(R u63 Z3274 63),Z6959,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7178 u18 18),(R u65 Z62 65)⟩,⟨(R Z965 u84 84),(R (R Z4554 u36 36) u100 100),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2083,(R Z5406 u86 86),Z2083,Z2083⟩,⟨(R u88 Z2892 88),(R Z6228 u18 18),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z282,Z3773,Z7338,Z282⟩,⟨(R Z1286 u90 90),(R (R Z4768 u84 84) u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2317 u46 46),(R (R Z5671 u36 36) u100 100),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3073,Z6548,Z3073,Z3073⟩⟩,⟨⟨(R u76 Z496 76),Z4032,Z7782,(R u76 Z496 76)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5131 u106 106),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u113 Z2537 113),Z5812,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3208,(R Z6759 u18 18),Z3208,Z3208⟩⟩,⟨⟨Z708,(R Z4316 u90 90),Z708,Z708⟩,⟨Z1892,(R (R (R Z5273 u36 36) u84 84) u100 100),Z1892,Z1892⟩,⟨(R u113 Z2727 113),Z6067,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3323,Z6999,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z7217 u18 18),(R u65 Z116 65)⟩,⟨Z1065,Z4592,Z1065,Z1065⟩,⟨(R Z2134 u106 106),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2943 113),Z6275,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3831,Z7576,(R u79 Z334 79)⟩,⟨Z1369,(R Z4817 u90 90),Z1369,Z1369⟩,⟨(R u110 Z2382 110),(R Z5736 u106 106),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3100,Z6592,Z3100,Z3100⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4152 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5172 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2574 113),Z5853,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3233 63),Z6826,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R (R Z5297 u84 84) u106 106),Z1931,Z1931⟩,⟨Z2768,Z6107,Z2768,Z2768⟩,⟨Z3392,(R Z7037 u18 18),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3688,(R Z7249 u18 18),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z1154 u24 24),Z4640,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2204,(R Z5556 u90 90),Z2204,Z2204⟩,⟨Z2984,Z6340,Z2984,Z2984⟩⟩,⟨⟨Z390,Z3874,Z7647,Z390⟩,⟨Z1398,(R (R Z4863 u36 36) u100 100),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3119,Z6667,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z614 76),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1712,(R (R Z5205 u84 84) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R Z5962 u18 18),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3256 127),Z6900,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4432 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z1966 104),(R (R Z5336 u86 86) u90 90),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2802 u86 86),Z6159,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3465,Z7070,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,Z7108,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),Z4450,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1989,(R (R Z5345 u86 86) u106 106),Z1989,Z1989⟩,⟨(R u63 Z2814 63),(R Z6170 u18 18),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7256 u18 18),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R Z4652 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2219,(R Z5565 u90 90),Z2219,Z2219⟩,⟨Z2992,Z6410,Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3879,Z7662,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1407,(R Z4869 u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3124,Z6685,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z621 15),(R Z4234 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R Z5210 u84 84),Z1737,Z1737⟩,⟨Z2647,Z5984,Z2647,Z2647⟩,⟨(R u127 Z3261 127),(R Z6907 u18 18),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3561,Z7158,(R u65 Z30 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z4506,(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z2066 104),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2870,(R Z6204 u18 18),Z2870,Z2870⟩⟩,⟨⟨Z256,Z3758,(R Z7290 u18 18),Z256⟩,⟨Z1236,Z4718,Z1236,Z1236⟩,⟨(R Z2263 u36 36),(R (R Z5613 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3045 127),Z6476,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3996 u90 90),Z7747,(R u65 Z452 65)⟩,⟨(R u94 Z1482 94),(R Z5069 u84 84),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2526 113),Z5790,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3165 127),Z6738,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4284 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1809,(R Z5254 u84 84),Z1809,Z1809⟩,⟨(R (R Z2696 u84 84) u100 100),Z6031,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨(R u127 Z3295 127),Z6973,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R Z7185 u18 18),(R u65 Z67 65)⟩,⟨Z979,(R (R (R Z4564 u36 36) u100 100) u106 106),Z979,Z979⟩,⟨Z2096,(R (R Z5467 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u88 Z2900 88),Z6242,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z297 u86 86),Z3800,Z7391,(R Z297 u86 86)⟩,⟨Z1304,(R (R Z4777 u84 84) u106 106),Z1304,Z1304⟩,⟨(R u110 Z2328 110),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3085,Z6560,Z3085,Z3085⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4048,Z7810,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R (R Z5150 u36 36) u100 100) u106 106),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u49 Z2543 49),(R Z5822 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u110 (R u94 Z3213 94) 110),Z6777,(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨(R u94 Z714 94),Z4336,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1899,(R Z5279 u84 84),Z1899,Z1899⟩,⟨(R u113 Z2739 113),Z6083,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3328,Z7011,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R Z7224 u18 18),(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),Z4605,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,(R (R (R Z5542 u36 36) u90 90) u100 100),Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6287,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3849,Z7592,(R u79 Z344 79)⟩,⟨Z1377,(R Z4823 u90 90),Z1377,Z1377⟩,⟨(R u110 Z2390 110),(R (R Z5757 u36 36) u100 100),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3108,Z6608,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z603 76),Z4168,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2594,Z5872,Z2594,Z2594⟩,⟨(R u63 Z3239 63),Z6846,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4396 u90 90) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1953 104),(R Z5310 u84 84),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2776,Z6124,Z2776,Z2776⟩,⟨Z3412,(R Z7044 u18 18),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,Z7116,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4460,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2006 104),(R (R (R Z5363 u36 36) u86 86) u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2834 127),(R Z6182 u18 18),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z7263 u18 18),(R u65 Z221 65)⟩,⟨Z1174,(R Z4664 u106 106),Z1174,Z1174⟩,⟨Z2231,(R (R Z5571 u90 90) u106 106),Z2231,Z2231⟩,⟨(R (R Z3014 u90 90) u106 106),Z6428,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,Z7677,(R u1 Z408 1)⟩,⟨Z1427,Z4878,Z1427,Z1427⟩,⟨(R Z2477 u46 46),(R (R Z5777 u36 36) u100 100),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3128 63),Z6708,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4244 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1761 u100 100),(R (R (R (R Z5225 u36 36) u84 84) u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z5996,Z2658,Z2658⟩,⟨(R u63 Z3267 63),(R Z6912 u18 18),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z7165,Z35⟩,⟨Z917,(R (R Z4515 u36 36) u100 100),Z917,Z917⟩,⟨(R u104 Z2076 104),(R Z5388 u86 86),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6215 u18 18),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z263,Z3762,Z7304,Z263⟩,⟨Z1254,(R Z4751 u84 84),Z1254,Z1254⟩,⟨Z2274,Z5623,Z2274,Z2274⟩,⟨(R u127 Z3056 127),Z6534,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R (R Z4010 u36 36) u100 100),Z7758,Z478⟩,⟨Z1492,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z5798 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3182,(R Z6749 u18 18),Z3182,Z3182⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4294 u86 86),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1815 u100 100),(R Z5264 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6036 u18 18),Z2700,Z2700⟩,⟨(R u127 Z3299 127),Z6980,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R Z7190 u18 18),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z4575 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2105,Z5475,Z2105,Z2105⟩,⟨Z2912,Z6254,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3817,Z7422,(R u15 Z302 15)⟩,⟨Z1341,(R (R Z4792 u86 86) u106 106),Z1341,Z1341⟩,⟨Z2339,(R (R Z5714 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3092,Z6567,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z550 79),Z4132,Z7835,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5154 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5838 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u94 Z3218 94),Z6806,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z726 15),Z4352,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,(R Z5284 u84 84),Z1918,Z1918⟩,⟨Z2750,Z6095,Z2750,Z2750⟩,⟨Z3355,Z7025,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R Z7229 u18 18),Z141⟩,⟨(R (R Z1100 u24 24) u30 30),Z4620,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2151,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2151,Z2151⟩,⟨Z2965,Z6300,Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),Z3859,Z7604,(R Z374 u24 24)⟩,⟨Z1389,(R (R Z4849 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u110 (R Z2397 u106 106) 110),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3112,Z6623,Z3112,Z3112⟩⟩,⟨⟨(R u76 Z607 76),Z4184,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R (R Z5198 u36 36) u84 84) u86 86) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z5906,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3248 127),Z6877,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4408 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1958 110),(R Z5321 u86 86),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2781,Z6136,Z2781,Z2781⟩,⟨Z3420,(R Z7050 u18 18),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,Z7132,(R u65 Z22 65)⟩,⟨(R u79 Z794 79),Z4480,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 Z2013 104),(R Z5371 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2846 127),(R Z6194 u18 18),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3729,(R Z7270 u18 18),(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),Z4680,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2238,(R Z5583 u90 90),Z2238,Z2238⟩,⟨Z3018,Z6444,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z3950,Z7685,(R u65 Z434 65)⟩,⟨Z1447,Z4889,Z1447,Z1447⟩,⟨(R u110 (R u104 Z2494 104) 110),(R (R Z5781 u36 36) u100 100),(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨(R u63 Z3140 63),Z6715,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4260 u86 86) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1782,(R (R Z5231 u84 84) u90 90),Z1782,Z1782⟩,⟨(R Z2668 u36 36),Z6008,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨(R u63 Z3271 63),Z6919,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7173 u18 18),(R u1 Z40 1)⟩,⟨Z960,(R Z4525 u106 106),Z960,Z960⟩,⟨(R u104 Z2080 104),(R (R Z5402 u86 86) u106 106),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u104 Z2888 104),(R Z6224 u18 18),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z270,Z3767,Z7333,Z270⟩,⟨(R Z1282 u90 90),(R Z4761 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2289 u100 100) u106 106),(R (R (R Z5665 u36 36) u100 100) u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3063 127),Z6539,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z484,Z4020,Z7767,Z484⟩,⟨(R u94 Z1530 94),(R Z5112 u90 90),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2534 113),Z5803,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6755 u18 18),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4304 u86 86),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1879,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1879,Z1879⟩,⟨(R u49 Z2707 49),Z6062,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3319,Z6995,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R Z7199 u18 18),(R u1 Z92 1)⟩,⟨Z1048,(R (R Z4584 u36 36) u100 100),Z1048,Z1048⟩,⟨(R Z2130 u106 106),(R (R (R Z5522 u36 36) u90 90) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2927 49),Z6263,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3828,Z7433,(R u15 Z320 15)⟩,⟨Z1363,(R Z4814 u90 90),Z1363,Z1363⟩,⟨(R u110 Z2376 110),Z5719,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3096,Z6583,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z557 79),Z4140,Z7847,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5159,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2571 113),(R Z5847 u106 106),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u110 (R u94 Z3222 94) 110),Z6821,(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4374 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R (R Z5294 u84 84) u106 106),Z1923,Z1923⟩,⟨Z2761,(R Z6103 u18 18),Z2761,Z2761⟩,⟨Z3372,Z7034,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3682,(R Z7235 u18 18),(R Z164 u36 36)⟩,⟨Z1142,Z4632,Z1142,Z1142⟩,⟨Z2189,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2189,Z2189⟩,⟨Z2978,Z6312,Z2978,Z2978⟩⟩,⟨⟨Z380,Z3866,Z7632,Z380⟩,⟨Z1394,(R (R Z4860 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2401,(R (R Z5765 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3116,Z6656,Z3116,Z3116⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4200 u84 84) u90 90),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5202 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z5955,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3252 127),Z6891,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4420 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1963 104),(R (R Z5331 u86 86) u90 90),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2796,Z6148,Z2796,Z2796⟩,⟨Z3456,Z7058,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z7144,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4490,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2059 104),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u127 Z2852 127),(R Z6199 u18 18),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3738,(R Z7282 u18 18),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4700,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2243,(R (R Z5598 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u63 Z3025 63),Z6460,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3984 u84 84),Z7739,(R u65 Z446 65)⟩,⟨(R u94 Z1478 94),(R Z5060 u84 84),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2511 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3154 127),Z6728,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4274 u36 36) u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R Z5238 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),Z6023,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨(R u127 Z3291 127),Z6961,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7179 u18 18),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z4556 u36 36) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2084,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2084,Z2084⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6230 u18 18),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z284,Z3774,Z7341,Z284⟩,⟨Z1287,(R (R Z4770 u84 84) u90 90),Z1287,Z1287⟩,⟨(R Z2318 u46 46),(R Z5689 u106 106),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3079,Z6551,Z3079,Z3079⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4034,Z7786,(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R (R Z5138 u36 36) u100 100),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2538 113),(R Z5817 u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u110 Z3209 110),(R Z6761 u18 18),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u110 Z710 110),Z4320,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1893,(R (R (R Z5274 u36 36) u84 84) u100 100),Z1893,Z1893⟩,⟨(R u113 Z2731 113),Z6068,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3324,Z7000,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z7218 u18 18),(R u65 Z117 65)⟩,⟨Z1069,(R Z4593 u106 106),Z1069,Z1069⟩,⟨Z2135,(R Z5533 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2946 113),Z6276,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3832,Z7577,(R u79 Z335 79)⟩,⟨Z1370,(R Z4818 u90 90),Z1370,Z1370⟩,⟨(R u110 Z2383 110),(R (R Z5753 u36 36) u100 100),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3101,Z6596,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z599 76),Z4153,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1629 u30 30),(R Z5174 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2575 113),Z5859,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3234 63),Z6827,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1934,(R Z5299 u84 84),Z1934,Z1934⟩,⟨Z2769,Z6108,Z2769,Z2769⟩,⟨Z3393,(R Z7038 u18 18),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3697,(R Z7251 u18 18),(R u76 Z172 76)⟩,⟨(R u88 Z1156 88),Z4642,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,(R (R Z5559 u90 90) u106 106),Z2212,Z2212⟩,⟨Z2986,Z6343,Z2986,Z2986⟩⟩,⟨⟨(R u88 Z391 88),Z3875,Z7649,(R u88 Z391 88)⟩,⟨Z1399,(R (R Z4864 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3120,Z6672,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z615 76),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1733 u36 36),(R (R Z5206 u84 84) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5964 u18 18),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3257 127),(R Z6901 u18 18),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4436,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u110 Z1967 110),(R (R Z5339 u86 86) u90 90),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R Z2803 u86 86),Z6160,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3467,Z7081,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,Z7112,(R u1 Z5 1)⟩,⟨(R u15 Z767 15),Z4452,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),(R Z5346 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2815 63),(R Z6172 u18 18),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3706,(R Z7257 u18 18),(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),(R Z4656 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R (R Z5567 u90 90) u106 106),Z2223,Z2223⟩,⟨Z3002,Z6411,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3880,Z7664,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1409,Z4872,Z1409,Z1409⟩,⟨Z2454,(R (R Z5774 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u63 Z3125 63),Z6688,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4236 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1757,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1757,Z1757⟩,⟨Z2652,Z5990,Z2652,Z2652⟩,⟨(R u127 Z3263 127),(R Z6908 u18 18),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,Z7160,(R u65 Z31 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z4512,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u104 Z2070 104),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z2880 u40 40),(R Z6210 u18 18),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z260,Z3759,(R Z7291 u18 18),Z260⟩,⟨Z1241,Z4720,Z1241,Z1241⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5614 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3049 127),Z6484,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,Z3998,Z7754,Z455⟩,⟨(R u94 Z1483 94),(R Z5071 u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2527 113),Z5791,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3166 127),Z6742,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4286 u86 86) u106 106),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R Z1812 u100 100),(R (R (R Z5258 u36 36) u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6032,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨(R u127 Z3296 127),Z6974,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R Z7186 u18 18),(R u65 Z68 65)⟩,⟨Z980,(R (R Z4568 u36 36) u100 100),Z980,Z980⟩,⟨Z2099,(R (R Z5469 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6244,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R Z298 u86 86),Z3810,Z7395,(R Z298 u86 86)⟩,⟨(R (R Z1309 u18 18) u30 30),(R Z4782 u84 84),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨(R u110 Z2329 110),(R (R Z5711 u36 36) u100 100),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3086,Z6562,Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4124 u84 84),Z7811,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5151 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),Z5823,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u110 Z3215 110),Z6778,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u110 Z715 110),Z4340,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1906,(R Z5281 u84 84),Z1906,Z1906⟩,⟨(R u113 Z2743 113),Z6084,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3351,Z7013,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R Z7225 u18 18),(R u65 Z129 65)⟩,⟨Z1075,Z4608,Z1075,Z1075⟩,⟨Z2145,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6288,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3854,Z7594,(R u79 Z346 79)⟩,⟨Z1381,(R Z4825 u90 90),Z1381,Z1381⟩,⟨(R u110 Z2394 110),(R (R Z5758 u36 36) u100 100),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3109,Z6611,Z3109,Z3109⟩⟩,⟨⟨(R u76 Z604 76),Z4172,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u88 Z1649 88),(R (R Z5195 u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),Z5882,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3241 63),Z6847,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4400 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z1954 104),(R Z5311 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2777,Z6131,Z2777,Z2777⟩,⟨Z3413,(R Z7045 u18 18),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7117,(R u65 Z19 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4468,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2007 104),(R Z5364 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2837 127),(R Z6184 u18 18),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R Z7264 u18 18),(R u65 Z225 65)⟩,⟨Z1181,(R Z4668 u106 106),Z1181,Z1181⟩,⟨Z2235,(R Z5577 u90 90),Z2235,Z2235⟩,⟨(R (R Z3015 u90 90) u106 106),Z6432,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3885,Z7679,(R u1 Z414 1)⟩,⟨(R u76 Z1430 76),(R Z4883 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R Z5778 u36 36) u100 100),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3136 63),Z6711,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4250 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5226 u84 84) u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2660,Z5999,Z2660,Z2660⟩,⟨(R u63 Z3268 63),(R Z6914 u18 18),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3577,Z7166,(R u1 Z36 1)⟩,⟨Z922,(R (R Z4516 u36 36) u100 100),Z922,Z922⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5389 u86 86),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6216 u18 18),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z267,Z3763,Z7322,Z267⟩,⟨Z1259,(R Z4754 u90 90),Z1259,Z1259⟩,⟨(R u76 Z2275 76),Z5649,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3057 127),Z6535,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4012 u36 36) u100 100),Z7761,(R Z481 u12 12)⟩,⟨Z1493,(R Z5107 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2531 113),(R Z5799 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3198 u46 46),(R Z6751 u18 18),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z702,(R Z4296 u86 86),Z702,Z702⟩,⟨Z1817,(R Z5265 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2701 49),Z6040,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨(R u127 Z3300 127),Z6981,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z87,Z3632,(R Z7192 u18 18),Z87⟩,⟨Z1025,(R (R Z4576 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2107,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2107,Z2107⟩,⟨(R u49 Z2920 49),Z6255,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,Z7424,(R u15 Z308 15)⟩,⟨Z1343,(R Z4793 u86 86),Z1343,Z1343⟩,⟨Z2340,(R (R Z5715 u36 36) u100 100),Z2340,Z2340⟩,⟨Z3093,Z6568,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z551 79),(R Z4134 u90 90),Z7836,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5155 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2568 113),(R Z5839 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u110 (R u94 Z3219 94) 110),Z6808,(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨(R u15 Z727 15),Z4356,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1919,(R (R Z5285 u84 84) u106 106),Z1919,Z1919⟩,⟨Z2753,Z6099,Z2753,Z2753⟩,⟨Z3357,Z7028,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z147,Z3668,(R Z7230 u18 18),Z147⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4624 u106 106),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2152,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2152,Z2152⟩,⟨Z2966,Z6304,Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3860,Z7611,(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z4850,Z1390,Z1390⟩,⟨(R u110 Z2398 110),(R (R Z5762 u36 36) u100 100),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3113,Z6627,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z4190 u84 84) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5199 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z5918,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3249 127),Z6881,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4412 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 Z1959 110),(R (R Z5327 u86 86) u90 90),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2787,Z6139,Z2787,Z2787⟩,⟨Z3451,(R Z7051 u18 18),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z7134,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4482,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,(R (R (R Z5373 u36 36) u86 86) u100 100),Z2019,Z2019⟩,⟨(R u127 Z2847 127),(R Z6195 u18 18),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3730,(R Z7271 u18 18),(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),Z4684,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2240,(R Z5585 u90 90),Z2240,Z2240⟩,⟨(R u63 Z3019 63),Z6448,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3954,Z7687,(R u65 Z437 65)⟩,⟨(R Z1468 u30 30),Z4894,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u110 (R u104 Z2495 104) 110),(R (R Z5783 u36 36) u100 100),(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨(R u127 Z3151 127),Z6719,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4262 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R Z5234 u84 84) u90 90),Z1783,Z1783⟩,⟨(R Z2670 u36 36),Z6011,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨(R u63 Z3272 63),Z6920,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R Z7175 u18 18),(R u1 Z42 1)⟩,⟨Z961,Z4538,Z961,Z961⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5404 u86 86),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u88 Z2889 88),(R Z6226 u18 18),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z272,Z3769,Z7334,Z272⟩,⟨(R Z1283 u90 90),Z4764,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2295,(R (R Z5668 u36 36) u100 100),Z2295,Z2295⟩,⟨Z3068,Z6540,Z3068,Z3068⟩⟩,⟨⟨(R Z485 u12 12),(R Z4024 u106 106),Z7768,(R Z485 u12 12)⟩,⟨(R u94 Z1536 94),(R Z5114 u90 90),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2535 113),Z5806,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6756 u18 18),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4306 u86 86),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1885,(R (R (R Z5271 u36 36) u84 84) u100 100),Z1885,Z1885⟩,⟨(R u49 Z2717 49),Z6063,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3320,Z6996,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R Z7201 u18 18),(R u1 Z104 1)⟩,⟨Z1063,(R (R Z4588 u36 36) u100 100),Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z5529 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),Z6264,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3829,Z7568,(R u79 Z328 79)⟩,⟨Z1364,(R Z4815 u90 90),Z1364,Z1364⟩,⟨(R u110 Z2377 110),Z5723,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3097,Z6584,Z3097,Z3097⟩⟩,⟨⟨(R u76 Z593 76),Z4144,Z7848,(R u76 Z593 76)⟩,⟨Z1606,(R Z5165 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2572 113),(R Z5848 u106 106),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u110 (R u94 Z3223 94) 110),Z6823,(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4376 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1924,(R (R Z5295 u84 84) u106 106),Z1924,Z1924⟩,⟨Z2766,(R Z6104 u18 18),Z2766,Z2766⟩,⟨Z3375,Z7035,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3684,(R Z7236 u18 18),(R (R Z165 u12 12) u36 36)⟩,⟨(R Z1151 u24 24),Z4634,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2191,(R (R Z5552 u90 90) u106 106),Z2191,Z2191⟩,⟨Z2980,Z6316,Z2980,Z2980⟩⟩,⟨⟨(R u88 Z382 88),Z3868,Z7644,(R u88 Z382 88)⟩,⟨Z1395,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1395,Z1395⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5766 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3117,Z6663,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z612 76),(R Z4204 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5203 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z5959,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4422,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u110 (R u104 Z1964 104) 110),(R (R Z5332 u86 86) u90 90),(R u110 (R u104 Z1964 104) 110),(R u110 (R u104 Z1964 104) 110)⟩,⟨Z2800,Z6151,Z2800,Z2800⟩,⟨Z3458,Z7062,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z7146,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4498,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2060 104),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2855,(R Z6200 u18 18),Z2855,Z2855⟩⟩,⟨⟨Z244,Z3739,(R Z7284 u18 18),Z244⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4710,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,Z5599,Z2245,Z2245⟩,⟨(R u63 Z3030 63),Z6464,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3986 u86 86),Z7742,(R u65 Z447 65)⟩,⟨(R u94 Z1479 94),(R (R (R Z5063 u36 36) u84 84) u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2515 49),(R (R Z5787 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3162 127),Z6729,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z669,(R (R (R Z4276 u36 36) u86 86) u100 100),Z669,Z669⟩,⟨(R Z1789 u36 36),(R (R Z5240 u84 84) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2678,Z6024,Z2678,Z2678⟩,⟨(R u127 Z3292 127),Z6969,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z7180 u18 18),(R u65 Z64 65)⟩,⟨(R Z967 u84 84),(R (R Z4560 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2089,(R (R Z5444 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u104 Z2897 104),(R Z6231 u18 18),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R Z294 u86 86),Z3793,Z7356,(R Z294 u86 86)⟩,⟨Z1291,(R Z4771 u84 84),Z1291,Z1291⟩,⟨(R Z2319 u46 46),(R Z5692 u106 106),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3080,Z6552,Z3080,Z3080⟩⟩,⟨⟨Z512,Z4036,Z7790,Z512⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5144,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2540 113),(R Z5818 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u94 Z3210 94),(R Z6762 u18 18),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z711 94),Z4324,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1894,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1894,Z1894⟩,⟨(R u113 Z2732 113),Z6071,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3325,Z7001,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R Z7219 u18 18),(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R Z4596 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2138,(R (R Z5535 u90 90) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2947 113),Z6282,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3842,Z7588,(R u79 Z340 79)⟩,⟨Z1371,(R (R Z4819 u90 90) u106 106),Z1371,Z1371⟩,⟨(R u110 Z2384 110),(R (R (R Z5754 u36 36) u100 100) u106 106),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3105,Z6599,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z600 76),Z4156,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5177 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),Z5863,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3235 63),Z6828,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4388 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1943,(R Z5307 u84 84),Z1943,Z1943⟩,⟨Z2773,Z6112,Z2773,Z2773⟩,⟨Z3395,(R Z7040 u18 18),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3699,(R Z7252 u18 18),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1158 88),Z4646,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R Z5560 u90 90),Z2214,Z2214⟩,⟨Z2989,Z6348,Z2989,Z2989⟩⟩,⟨⟨(R u104 Z392 104),Z3876,Z7650,(R u104 Z392 104)⟩,⟨Z1401,(R (R Z4865 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3121,Z6679,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z616 76),(R Z4220 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1734 u36 36),(R (R Z5207 u84 84) u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2635 113),Z5967,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3258 127),(R Z6902 u18 18),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4438,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u110 Z1968 110),(R Z5341 u86 86),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2804 u86 86),Z6163,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3498,Z7097,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3524,Z7113,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4454,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),(R Z5350 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2821 63),(R Z6174 u18 18),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3708,(R Z7259 u18 18),(R u1 Z213 1)⟩,⟨Z1167,(R Z4657 u106 106),Z1167,Z1167⟩,⟨Z2224,(R (R Z5568 u90 90) u106 106),Z2224,Z2224⟩,⟨(R Z3012 u106 106),Z6412,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3881,Z7665,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1412,Z4874,Z1412,Z1412⟩,⟨(R (R Z2475 u40 40) u46 46),(R (R Z5775 u36 36) u100 100),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u63 Z3126 63),Z6703,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4238 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5222 u84 84) u90 90),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2654,Z5991,Z2654,Z2654⟩,⟨(R u63 Z3265 63),(R Z6909 u18 18),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,Z7161,(R u65 Z32 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4513 u36 36) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z2071 104),(R (R Z5383 u86 86) u106 106),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z2881 u24 24),(R Z6211 u18 18),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z3760,(R Z7292 u18 18),Z261⟩,⟨Z1242,Z4724,Z1242,Z1242⟩,⟨(R (R Z2267 u12 12) u36 36),(R (R Z5615 u36 36) u100 100),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3050 127),Z6488,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,Z4000,Z7756,Z459⟩,⟨Z1490,(R (R (R Z5078 u36 36) u86 86) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z5796 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3175,Z6747,Z3175,Z3175⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4288 u86 86) u106 106),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R Z1813 u100 100),(R Z5259 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6034 u18 18),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨(R u127 Z3297 127),Z6977,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R Z7187 u18 18),(R u65 Z69 65)⟩,⟨Z990,(R (R Z4572 u36 36) u100 100),Z990,Z990⟩,⟨Z2102,(R (R Z5471 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6246,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z299 u86 86),Z3813,Z7411,(R Z299 u86 86)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z4785 u86 86) u90 90),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R u110 Z2330 110),(R (R Z5712 u36 36) u100 100),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3087,Z6563,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4126 u86 86),Z7815,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5152 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),Z5828,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u94 Z3216 94),Z6781,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4344 u106 106),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1911,(R Z5282 u84 84),Z1911,Z1911⟩,⟨(R u113 Z2744 113),Z6091,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3352,Z7014,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R Z7226 u18 18),(R u65 Z130 65)⟩,⟨Z1086,Z4612,Z1086,Z1086⟩,⟨Z2146,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2146,Z2146⟩,⟨(R u113 Z2958 113),Z6290,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z349,Z3855,Z7595,Z349⟩,⟨Z1382,(R (R Z4839 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u110 (R Z2395 u106 106) 110),(R (R Z5759 u36 36) u100 100),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3110,Z6620,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z605 76),Z4174,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1659,(R (R Z5196 u84 84) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2596 49),(R Z5886 u18 18),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3244 63),Z6861,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4404 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u110 Z1955 110),(R Z5312 u84 84),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2778,Z6132,Z2778,Z2778⟩,⟨Z3417,(R Z7047 u18 18),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3534,Z7129,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4470,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2009 104),(R (R Z5366 u86 86) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2840 127),(R Z6186 u18 18),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3725,(R Z7267 u18 18),(R u65 Z226 65)⟩,⟨(R u88 Z1216 88),(R Z4672 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2236,(R Z5578 u90 90),Z2236,Z2236⟩,⟨(R (R Z3016 u90 90) u106 106),Z6440,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3886,Z7680,(R u1 Z415 1)⟩,⟨(R u76 Z1439 76),(R Z4885 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2479 u40 40),(R (R Z5779 u36 36) u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3137 63),Z6712,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4252 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u106 106),(R (R (R Z5228 u84 84) u90 90) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,Z6000,Z2662,Z2662⟩,⟨(R u63 Z3269 63),(R Z6915 u18 18),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,Z7171,(R u1 Z37 1)⟩,⟨Z940,Z4520,Z940,Z940⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5391 u86 86),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6222 u18 18),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z268,Z3764,Z7330,Z268⟩,⟨Z1261,Z4757,Z1261,Z1261⟩,⟨(R u76 Z2278 76),(R (R Z5653 u36 36) u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3061 127),Z6536,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4016,Z7762,(R Z482 u12 12)⟩,⟨Z1499,(R (R Z5108 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R Z5801 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3199 u30 30),(R Z6752 u18 18),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4298 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1871,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2705 49),Z6052,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3317,Z6992,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7193 u18 18),Z88⟩,⟨Z1039,(R (R Z4578 u36 36) u100 100),Z1039,Z1039⟩,⟨Z2108,(R Z5512 u90 90),Z2108,Z2108⟩,⟨(R u49 Z2921 49),Z6256,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,Z7429,(R u15 Z309 15)⟩,⟨Z1344,(R Z4797 u86 86),Z1344,Z1344⟩,⟨Z2341,(R (R Z5716 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3094,Z6579,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z555 79),(R Z4136 u90 90),Z7841,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5156 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z5840 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u110 Z3220 110),Z6817,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u15 Z728 15),Z4360,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1920,(R Z5288 u84 84),Z1920,Z1920⟩,⟨Z2755,Z6100,Z2755,Z2755⟩,⟨Z3359,Z7029,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3670,(R Z7232 u18 18),(R Z162 u12 12)⟩,⟨Z1129,Z4628,Z1129,Z1129⟩,⟨Z2156,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2156,Z2156⟩,⟨Z2972,Z6310,Z2972,Z2972⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3861,Z7622,(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z4855,Z1392,Z1392⟩,⟨(R u110 (R Z2399 u106 106) 110),(R (R Z5763 u36 36) u100 100),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3114,Z6628,Z3114,Z3114⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z4192 u84 84) u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5200 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z5942,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3250 127),(R Z6884 u18 18),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4417 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u110 (R u104 Z1961 104) 110),(R (R Z5329 u86 86) u90 90),(R u110 (R u104 Z1961 104) 110),(R u110 (R u104 Z1961 104) 110)⟩,⟨Z2790,Z6140,Z2790,Z2790⟩,⟨Z3452,(R Z7052 u18 18),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z7135,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4484,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,(R (R (R Z5374 u36 36) u86 86) u100 100),Z2029,Z2029⟩,⟨(R u127 Z2849 127),(R Z6196 u18 18),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R Z7278 u18 18),(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4693,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2241,(R (R Z5588 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u63 Z3023 63),Z6454,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,Z7733,(R u65 Z440 65)⟩,⟨(R Z1470 u30 30),(R (R Z5057 u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2509 49),(R (R Z5784 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3152 127),Z6721,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4268 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1786 u36 36),(R Z5235 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2671 u36 36),Z6019,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨(R u63 Z3273 63),Z6929,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z7176 u18 18),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),(R (R Z4553 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5405 u86 86),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u104 Z2891 104),(R Z6227 u18 18),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z275,Z3771,Z7335,Z275⟩,⟨(R Z1285 u90 90),Z4766,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2312,(R (R Z5669 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3071,Z6547,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z486 76),Z4028,Z7774,(R u76 Z486 76)⟩,⟨(R u94 Z1542 94),(R Z5120 u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2536 113),Z5807,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6758 u18 18),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z4312 u86 86),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨Z1886,(R (R (R Z5272 u36 36) u84 84) u100 100),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z6064,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3322,Z6998,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7215 u18 18),(R u65 Z115 65)⟩,⟨Z1064,Z4589,Z1064,Z1064⟩,⟨(R Z2133 u106 106),(R Z5531 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2940 113),Z6272,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3830,Z7573,(R u79 Z331 79)⟩,⟨Z1366,(R (R (R Z4816 u36 36) u90 90) u100 100),Z1366,Z1366⟩,⟨(R u110 Z2378 110),(R Z5732 u106 106),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3099,Z6591,Z3099,Z3099⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z4150 u36 36) u100 100),Z7852,(R u76 Z594 76)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5167,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2573 113),(R Z5849 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3232 63),Z6824,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4378 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1930,(R (R Z5296 u84 84) u106 106),Z1930,Z1930⟩,⟨Z2767,Z6106,Z2767,Z2767⟩,⟨Z3380,Z7036,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3686,(R Z7237 u18 18),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z1153 u24 24),Z4636,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2197,(R Z5555 u90 90),Z2197,Z2197⟩,⟨Z2981,Z6331,Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3873,Z7646,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1396,(R (R Z4862 u36 36) u100 100),Z1396,Z1396⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5767 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3118,Z6664,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z613 76),(R Z4210 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5204 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z5960,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3254 127),Z6899,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4424,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u104 Z1965 104) 110),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u110 (R u104 Z1965 104) 110),(R u110 (R u104 Z1965 104) 110)⟩,⟨(R Z2801 u86 86),Z6152,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3464,Z7067,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,Z7150,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4500,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2064 104),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,(R Z6202 u18 18),Z2859,Z2859⟩⟩,⟨⟨Z247,Z3741,(R Z7285 u18 18),Z247⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4712,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2248,(R (R Z5608 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u63 Z3037 63),Z6472,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3988 u86 86),Z7743,(R u65 Z449 65)⟩,⟨(R u94 Z1480 94),(R Z5064 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2524 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3163 127),(R Z6731 u18 18),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4280 u86 86),Z671,Z671⟩,⟨Z1791,(R Z5243 u84 84),Z1791,Z1791⟩,⟨Z2684,Z6027,Z2684,Z2684⟩,⟨(R u127 Z3293 127),Z6970,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R Z7182 u18 18),(R u65 Z65 65)⟩,⟨Z969,(R (R (R Z4561 u36 36) u100 100) u106 106),Z969,Z969⟩,⟨Z2090,(R (R Z5454 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u88 Z2898 88),(R Z6232 u18 18),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z295,Z3794,Z7361,Z295⟩,⟨Z1292,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1292,Z1292⟩,⟨(R u110 Z2326 110),(R (R Z5708 u36 36) u100 100),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3082,Z6558,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z524 15),Z4040,Z7806,(R u15 Z524 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5148 u36 36) u100 100),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2541,(R Z5819 u106 106),Z2541,Z2541⟩,⟨(R u110 Z3211 110),(R Z6763 u18 18),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4330 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1896,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1896,Z1896⟩,⟨(R u113 Z2733 113),Z6079,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3326,Z7007,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3647,(R Z7221 u18 18),(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),Z4600,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2139,(R Z5538 u90 90),Z2139,Z2139⟩,⟨(R u113 Z2952 113),Z6283,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3847,Z7589,(R u79 Z341 79)⟩,⟨Z1375,(R Z4821 u90 90),Z1375,Z1375⟩,⟨(R u110 Z2388 110),(R (R Z5755 u36 36) u100 100),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3106,Z6600,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z601 76),Z4160,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5178,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2577 113),Z5864,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3237 63),Z6840,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4390 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z1951 104),(R Z5308 u84 84),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2774,Z6120,Z2774,Z2774⟩,⟨Z3397,(R Z7041 u18 18),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z194,Z3701,(R Z7254 u18 18),Z194⟩,⟨(R u88 Z1159 88),Z4648,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,(R Z5561 u90 90),Z2217,Z2217⟩,⟨Z2990,Z6404,Z2990,Z2990⟩⟩,⟨⟨(R u88 Z393 88),Z3877,Z7651,(R u88 Z393 88)⟩,⟨Z1403,(R (R Z4866 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3122,Z6680,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z617 76),(R Z4224 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R Z1735 u36 36),(R (R Z5208 u84 84) u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2636 113),Z5968,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3259 127),(R Z6904 u18 18),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4440,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 Z1970 110),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z2805 u86 86),Z6164,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3505,Z7101,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35678 ok35678)
