import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s18492 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085084) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1099005860212703268) (lf 1400875) (lf 1400875)) (lf 1108003719927611542) (lf 3195173)) (node (node (lf 92918464454789) (lf 105565330604086) (lf 92918464454789) (lf 92918464454789)) (node (lf 8929061901273685835922) (lf 134153707094086) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 16577781927) (lf 3211625)) (node (node (lf 1543675923) (lf 1564708) (lf 1543675923) (lf 1543675923)) (lf 68723839311917) (lf 132507192074449) (lf 105564055535644)) (node (node (lf 1319063) (lf 97865930522636) (lf 1319063) (lf 1319063)) (lf 1712269) (lf 14020102025499227553852) (lf 963883583041880142))) (node (node (node (lf 1597575) (lf 94569274638376) (lf 1597575) (lf 1597575)) (node (lf 8633913990596238000266) (lf 8707709970787567370278) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 843877) (lf 3309875)) (node (node (lf 11476885643) (lf 131954281152576) (lf 11476885643) (lf 11476885643)) (node (lf 65424633159703) (lf 134154915053656) (lf 65424633159703) (lf 65424633159703)) (lf 131957033566376) (lf 3309941)) (node (node (lf 15944596496403) (lf 891820491177246788) (lf 15944596496403) (lf 15944596496403)) (lf 11806208975238779568160) (lf 16443662515) (lf 1080956277062393896)) (node (node (lf 1319057) (lf 9002956940865608237068) (lf 1319057) (lf 1319057)) (lf 1071971074416623758) (lf 2056431) (lf 6715389541134645952528))) (node (node (node (lf 4630814725) (lf 11275272232) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 118759201898546) (lf 130303739125901) (lf 130303739125901)) (lf 1990851) (lf 3547567)) (node (node (lf 1140973579) (lf 14362312790) (lf 1140973579) (lf 1140973579)) (node (lf 35737953443865) (lf 9003074065242245660740) (lf 35737953443865) (lf 35737953443865)) (lf 68727060930605) (lf 3408255)) (node (node (lf 14429642899) (lf 666607514057605128) (lf 14429642899) (lf 14429642899)) (lf 1613893) (lf 16443654372) (lf 13087719478)) (node (node (lf 56628540203047) (lf 945837291111645204) (lf 56628540203047) (lf 56628540203047)) (lf 50033618231379) (lf 3162371) (lf 92367030124568))) (node (node (node (lf 13355786375) (lf 131952938975276) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 127555966140476) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 15638241477) (lf 3211601)) (node (node (lf 44531361898505) (lf 891817738707189768) (lf 44531361898505) (lf 44531361898505)) (lf 138001394393259) (lf 7449731119) (lf 94568939094040)) (node (node (lf 6107144219) (lf 127552476479496) (lf 6107144219) (lf 6107144219)) (lf 1663051) (lf 113643491687329514818043960) (lf 105564055994432)) (node (node (lf 22542605918217) (lf 458788) (lf 22542605918217) (lf 22542605918217)) (lf 64327403610181) (lf 3490065) (lf 105561169854488)))) (node (node (node (node (lf 90119) (lf 963865983540641820) (lf 90119) (lf 90119)) (node (lf 90068884532266470469812234) (lf 8707628905994274553894) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 66526426882073) (lf 3326245)) (node (node (lf 92368171745412) (lf 131953610063926) (lf 92368171745412) (lf 92368171745412)) (node (lf 16443220117) (lf 129755928952906) (lf 16443220117) (lf 16443220117)) (lf 108807751488355205487820840) (lf 3195245)) (node (node (lf 5570453523) (lf 1564728) (lf 5570453523) (lf 5570453523)) (lf 12685107373) (lf 1153054011731837160) (lf 113262784528412)) (node (node (lf 1269903) (lf 108861046964236) (lf 1269903) (lf 1269903)) (lf 15906414733) (lf 1056887) (lf 117660831416406))) (node (node (node (lf 1597587) (lf 7084369471799921393704) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 11408965674) (lf 24741897609229) (lf 24741897609229)) (lf 942187) (lf 3211577)) (node (node (lf 15944059559941) (lf 13825114190) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418983) (lf 945863679390810168) (lf 135801968418983) (lf 135801968418983)) (lf 8255266859) (lf 3424633)) (node (node (lf 46731190542357) (lf 1098986074036666436) (lf 46731190542357) (lf 46731190542357)) (lf 11806492703664705568800) (lf 16846315699) (lf 864785697394393132)) (node (node (lf 352291) (lf 882786895388770324) (lf 352291) (lf 352291)) (lf 1513271052884099088) (lf 1958079) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 7084369473998944649260) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 13556596792) (lf 129753983303820) (lf 129753983303820)) (lf 7315726437) (lf 3260741)) (node (node (lf 5301985295) (lf 16107110512) (lf 5301985295) (lf 5301985295)) (node (lf 11511056563710617518104) (lf 9002983994349209714758) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 132507057873069) (lf 89619861569552)) (node (node (lf 13745439023113) (lf 909801896485879816) (lf 13745439023113) (lf 13745439023113)) (lf 11953940565910645915652) (lf 16577880279) (lf 100066497888310)) (node (node (lf 127005338443943) (lf 7748515297854340235284) (lf 127005338443943) (lf 127005338443943)) (lf 133605092909203) (lf 3285391) (lf 94563637493784))) (node (node (node (lf 13355901063) (lf 94566053740588) (lf 13355901063) (lf 13355901063)) (node (lf 11289920813158002606098) (lf 111063828348996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1892455) (lf 3162451)) (node (node (lf 10035389081661512728588) (lf 860280996711710732) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 9224227824150620029098) (lf 16175194287) (lf 102265520603160)) (node (node (lf 102264984453258) (lf 666609713080860684) (lf 102264984453258) (lf 102264984453258)) (lf 1053955576127045770) (lf 8389615723) (lf 688163)) (node (node (lf 57727112241161) (lf 13556596772) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 3293461) (lf 16107044888)))) (node (node (node (node (lf 1106053) (lf 688156) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 107763280150566) (lf 129204361732267) (lf 129204361732267)) (lf 12765696389844702937114) (lf 3309867)) (node (node (lf 5033271307) (lf 864793391090106426) (lf 5033271307) (lf 5033271307)) (node (lf 134153036513428) (lf 127557308317776) (lf 134153036513428) (lf 134153036513428)) (lf 13282196226605860028456) (lf 3375473)) (node (node (lf 14161191059) (lf 13289119814) (lf 14161191059) (lf 14161191059)) (lf 516155) (lf 1153054011597586640) (lf 774711505823563816)) (node (node (lf 855771900466610318) (lf 127552744914956) (lf 855771900466610318) (lf 855771900466610318)) (lf 44535523139655) (lf 974959) (lf 131952335093872))) (node (node (node (lf 1409359877) (lf 102265856147496) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964941) (lf 111062083518506) (lf 59926403964941) (lf 59926403964941)) (lf 1990885) (lf 3506491)) (node (node (lf 9731940491) (lf 14362001492) (lf 9731940491) (lf 9731940491)) (node (lf 1107989974220062870) (lf 1098997064119550008) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15906726059) (lf 3187075)) (node (node (lf 10182981046451145187332) (lf 1044953867785855064) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 565315) (lf 68727329415253) (lf 94568939470892)) (node (node (lf 1466531) (lf 103364025614356) (lf 1466531) (lf 1466531)) (lf 16174948559) (lf 8658067569) (lf 9664692240))) (node (node (node (lf 1006706695) (lf 819749698503360556) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 15570108472) (lf 25841409253391) (lf 25841409253391)) (lf 7852630117) (lf 3211591)) (node (node (lf 13892722831) (lf 117656066408534) (lf 13892722831) (lf 13892722831)) (node (lf 33539064487979) (lf 9003074071839315427408) (lf 33539064487979) (lf 33539064487979)) (lf 16175177901) (lf 837759150552727568)) (node (node (lf 48929945329673) (lf 93467615510536) (lf 48929945329673) (lf 48929945329673)) (lf 12027736546106338197510) (lf 16577650871) (lf 1080966176089964602)) (node (node (lf 127005875298439) (lf 9002947938064399990804) (lf 127005875298439) (lf 127005875298439)) (lf 133055068520594) (lf 3293449) (lf 837769590141796376))) (node (node (node (lf 13745036271623) (lf 105564793733166) (lf 13745036271623) (lf 13745036271623)) (node (lf 16308953267) (lf 127556503011396) (lf 16308953267) (lf 16308953267)) (lf 6912794663) (lf 3391835)) (node (node (lf 88520417976457) (lf 891817738975625228) (lf 88520417976457) (lf 88520417976457)) (lf 1548349) (lf 1974385) (lf 1597464)) (node (node (lf 10478020867438799962124) (lf 9395535884) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 13624713357) (lf 8255135803) (lf 1597530)) (node (node (lf 57728185999369) (lf 15570108452) (lf 57728185999369) (lf 57728185999369)) (lf 119311441748119) (lf 3473693) (lf 8322482200)))) (node (node (node (node (lf 1597573) (lf 1015836) (lf 1597573) (lf 1597573)) (node (lf 129205167055019) (lf 127554489745446) (lf 129205167055019) (lf 129205167055019)) (lf 1777873) (lf 3506479)) (node (node (lf 10403029131) (lf 113262583201856) (lf 10403029131) (lf 10403029131)) (node (lf 65424767508519) (lf 129756465823826) (lf 65424767508519) (lf 65424767508519)) (lf 1080992019110461608) (lf 3539313)) (node (node (lf 14161240211) (lf 14094426194) (lf 14161240211) (lf 14161240211)) (lf 1564859) (lf 7718199347) (lf 11275624488)) (node (node (lf 2214797329) (lf 1044912086343680012) (lf 2214797329) (lf 2214797329)) (lf 114912858300615) (lf 2105591) (lf 9663873040))) (node (node (node (lf 2483134469) (lf 113260972589096) (lf 2483134469) (lf 2483134469)) (node (lf 59927477723149) (lf 129753781469226) (lf 59927477723149) (lf 59927477723149)) (lf 1990887) (lf 3440961)) (node (node (lf 11611021453) (lf 1015892) (lf 11611021453) (lf 11611021453)) (node (lf 66524816023607) (lf 9002947964452679057476) (lf 66524816023607) (lf 66524816023607)) (lf 15772246187) (lf 3416479)) (node (node (lf 1677910023) (lf 630578717038575624) (lf 1677910023) (lf 1677910023)) (lf 1614019) (lf 13724936103172250681444) (lf 837769597188259894)) (node (node (lf 10773348921001831055364) (lf 118757188632596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1712273) (lf 8657969217) (lf 229400))) (node (node (node (lf 4765048839) (lf 864785694508711980) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 108864268189756) (lf 96218744414351) (lf 96218744414351)) (lf 7852564517) (lf 3293515)) (node (node (lf 7600842263877932630150) (lf 9127321608) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 94905178124558541550600218) (lf 7584211051) (lf 89619862077456)) (node (node (lf 84628054252196339615170568) (lf 107761266884616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 963883583311200390) (lf 66528305946681) (lf 13087801408)) (node (node (lf 8486322021408760414342) (lf 1062940778772611108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 48933972369429) (lf 3293453) (lf 12482723864))) (node (node (node (lf 9740061028098481635332) (lf 11677958190) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 102816619585683) (lf 114362497499206) (lf 102816619585683) (lf 102816619585683)) (lf 15638257831) (lf 3514795)) (node (node (lf 936836693155233932) (lf 1062954524816015372) (lf 936836693155233932) (lf 936836693155233932)) (lf 33539064438813) (lf 13577380161132323242088) (lf 92369915805724)) (node (node (lf 221199) (lf 91268860657676) (lf 221199) (lf 221199)) (lf 1712325) (lf 68727329366077) (lf 1015843)) (node (node (lf 127554691580040) (lf 1044942872669356068) (lf 127554691580040) (lf 127554691580040)) (lf 1108004270019068102) (lf 3473695) (lf 11274616860))))) (node (node (node (node (node (lf 90117) (lf 94563637493788) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 1099008059235991588) (lf 32438747504683) (lf 32438747504683)) (lf 1777753) (lf 3227941)) (node (node (lf 756683911430455428) (lf 864791190053584950) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12685041813) (lf 114362765934666) (lf 12685041813) (lf 12685041813)) (lf 15503777959) (lf 3309929)) (node (node (lf 1812111379) (lf 12819152934) (lf 1812111379) (lf 1812111379)) (lf 68723839311901) (lf 141303419347177) (lf 1335324)) (node (node (lf 1319055) (lf 9395699724) (lf 1319055) (lf 1319055)) (lf 15906513037) (lf 14020088513050675347516) (lf 113260637143118))) (node (node (node (lf 1204363) (lf 774711502937882664) (lf 1204363) (lf 1204363)) (node (lf 8633913991695749628042) (lf 8707745999584586399782) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 942181) (lf 3326259)) (node (node (lf 13624500363) (lf 12885884992) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 129757942218856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1925227) (lf 3342709)) (node (node (lf 46730922074131) (lf 909834889686761540) (lf 46730922074131) (lf 46730922074131)) (lf 11806492703664705601592) (lf 16577880275) (lf 92369916493864)) (node (node (lf 1581217) (lf 9002983962463372509196) (lf 1581217) (lf 1581217)) (lf 1712209) (lf 2056383) (lf 7084324422609508073488))) (node (node (node (lf 9463472261) (lf 11275305000) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884109) (lf 12616958008) (lf 130304812884109) (lf 130304812884109)) (lf 1990819) (lf 3178821)) (node (node (lf 1140973575) (lf 16107044954) (lf 1140973575) (lf 1140973575)) (node (lf 66524816023593) (lf 9002947965552190685254) (lf 66524816023593) (lf 66524816023593)) (lf 13429734148749317144620) (lf 3506559)) (node (node (lf 12282159239) (lf 9127100424) (lf 12282159239) (lf 12282159239)) (lf 1459221260487139394) (lf 2023543) (lf 927848737836482614)) (node (node (lf 88859811120682653817520134) (lf 1098959680723943444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 63227757764691) (lf 3187075) (lf 819749693805658136))) (node (node (node (lf 11208351879) (lf 11543707692) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 129754989428796) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16443613413) (lf 3244369)) (node (node (lf 44531361882121) (lf 909832137216704520) (lf 44531361882121) (lf 44531361882121)) (lf 138001394393243) (lf 16175194347) (lf 107213926793240)) (node (node (lf 6107389979) (lf 129751499767816) (lf 6107389979) (lf 6107389979)) (lf 12175328513094792527882) (lf 113643749955258445145505848) (lf 105564056027200)) (node (node (lf 57727112241189) (lf 12616957988) (lf 57727112241189) (lf 57727112241189)) (lf 48933972254741) (lf 3522833) (lf 688152)))) (node (node (node (node (lf 155655) (lf 100063611633692) (lf 155655) (lf 155655)) (node (lf 90068884532267569981440010) (lf 97867675353126) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 66526426865689) (lf 3162407)) (node (node (lf 92368641532038) (lf 12214796342) (lf 92368641532038) (lf 92368641532038)) (node (lf 12617924756) (lf 134153975529546) (lf 12617924756) (lf 12617924756)) (lf 13282160193960349040680) (lf 3244397)) (node (node (lf 10134659219) (lf 12819333180) (lf 10134659219) (lf 10134659219)) (lf 12953559213) (lf 1085498367919587536) (lf 131952334995484)) (node (node (lf 1237135) (lf 111060070252556) (lf 1237135) (lf 1237135)) (lf 1941645) (lf 1056863) (lf 131952334995546))) (node (node (node (lf 7158066364012550996100) (lf 100066832859176) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 103365502009386) (lf 59926403964965) (lf 59926403964965)) (lf 106994141370981130044981282) (lf 3277113)) (node (node (lf 24740957921293) (lf 13825163342) (lf 24740957921293) (lf 24740957921293)) (node (lf 855784546461073558) (lf 1098986069003108408) (lf 855784546461073558) (lf 855784546461073558)) (lf 7181262891) (lf 3449251)) (node (node (lf 10182728842672787832836) (lf 1098992666072973375) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106115624304800) (lf 16309182643) (lf 11544059948)) (node (node (lf 417827) (lf 936830091722522644) (lf 417827) (lf 417827)) (lf 184725470322704) (lf 1153058960071049406) (lf 9664364560))) (node (node (node (lf 13221601413) (lf 100067101294636) (lf 13221601413) (lf 13221601413)) (node (lf 1062952877763674252) (lf 13959299128) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7852597349) (lf 3293509)) (node (node (lf 9731956875) (lf 16107143280) (lf 9731956875) (lf 9731956875)) (node (lf 11511308765289750265880) (lf 9002947967751213940810) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 15906726061) (lf 756694357259911184)) (node (node (lf 31337759301653) (lf 936823494652755976) (lf 31337759301653) (lf 31337759301653)) (lf 11953940565910645915652) (lf 16577880247) (lf 864793393975787578)) (node (node (lf 100616656707719) (lf 7969876226739257507860) (lf 100616656707719) (lf 100616656707719)) (lf 133055269986498) (lf 3318163) (lf 94566053412888))) (node (node (node (lf 13356032135) (lf 94566322176044) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 114362363281476) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7986815079) (lf 3277139)) (node (node (lf 10035389081661512728584) (lf 12818939916) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 9224227824150620029082) (lf 16040943791) (lf 105564055535640)) (node (node (lf 33537050976269) (lf 81373255860236) (lf 33537050976269) (lf 33537050976269)) (lf 1712331) (lf 8389615707) (lf 1597524)) (node (node (lf 31338833158153) (lf 13959299108) (lf 31338833158153) (lf 31338833158153)) (lf 48934106587207) (lf 3326229) (lf 983064)))) (node (node (node (node (lf 1138821) (lf 737308) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 108862791794726) (lf 102815948431499) (lf 102815948431499)) (lf 778331) (lf 3375405)) (node (node (lf 5033385995) (lf 131953878499386) (lf 5033385995) (lf 5033385995)) (node (lf 16376103060) (lf 129756331606096) (lf 16376103060) (lf 16376103060)) (lf 132506789404841) (lf 3408241)) (node (node (lf 12013723795) (lf 13959299135) (lf 12013723795) (lf 12013723795)) (lf 516151) (lf 7986913395) (lf 819747502097350696)) (node (node (lf 2214830105) (lf 129751768203276) (lf 2214830105) (lf 2214830105)) (lf 61028197556295) (lf 974943) (lf 79166716444688))) (node (node (node (lf 2483101701) (lf 837761897989619752) (lf 2483101701) (lf 2483101701)) (node (lf 33538124849165) (lf 114360618450986) (lf 33538124849165) (lf 33538124849165)) (lf 1876163) (lf 3350935)) (node (node (lf 11610988683) (lf 737364) (lf 11610988683) (lf 11610988683)) (node (lf 9076653868811560468630) (lf 7969885260326791331908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16040943819) (lf 3219847)) (node (node (lf 10000416900) (lf 1062968266563772504) (lf 10000416900) (lf 10000416900)) (lf 581699) (lf 68727597867109) (lf 1080958479508570156)) (node (node (lf 10773096719422698307588) (lf 107762072190996) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14027448465) (lf 8658067521) (lf 94560953008152))) (node (node (node (lf 1543577607) (lf 102266124582956) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 15838576696) (lf 61026049810471) (lf 61026049810471)) (lf 7315693637) (lf 3342663)) (node (node (lf 11745222795) (lf 860264503768612872) (lf 11745222795) (lf 11745222795)) (node (lf 32439015923739) (lf 9003074076237361938520) (lf 32439015923739) (lf 32439015923739)) (lf 15906676909) (lf 864780748316999696)) (node (node (lf 48932092846101) (lf 765686707202113544) (lf 48932092846101) (lf 48932092846101)) (lf 12027736550504384708614) (lf 66528440295481) (lf 102265521111098)) (node (node (lf 6715398561535624495238) (lf 7969939277134040809492) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1089988771729391762) (lf 3326217) (lf 12214255640))) (node (node (node (lf 22541666230281) (lf 11677630510) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550824083) (lf 129755526299716) (lf 12550824083) (lf 12550824083)) (lf 16040927463) (lf 3490139)) (node (node (lf 114908697043081) (lf 909832137485139980) (lf 114908697043081) (lf 114908697043081)) (lf 35738222026797) (lf 62129856913489) (lf 113262784528408)) (node (node (lf 270359) (lf 76969572335628) (lf 270359) (lf 270359)) (lf 1941707) (lf 16846315707) (lf 16107462768)) (node (node (lf 128104447402121) (lf 15838576676) (lf 128104447402121) (lf 128104447402121)) (lf 135804250415303) (lf 3490077) (lf 819747494782369820)))) (node (node (node (node (lf 1138823) (lf 117653784674332) (lf 1138823) (lf 1138823)) (node (lf 6862972516324592599178) (lf 129753513033766) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1777825) (lf 3162419)) (node (node (lf 11476770955) (lf 12885590080) (lf 11476770955) (lf 11476770955)) (node (lf 30239992635415) (lf 134154512400466) (lf 30239992635415) (lf 30239992635415)) (lf 1080992019110461608) (lf 3178869)) (node (node (lf 14161436819) (lf 15570821224) (lf 14161436819) (lf 14161436819)) (lf 1564855) (lf 16577896691) (lf 13087604776)) (node (node (lf 4362346521) (lf 7969876222341210996748) (lf 4362346521) (lf 4362346521)) (lf 1071971074416656582) (lf 2105583) (lf 864770297587531792))) (node (node (node (lf 4630618117) (lf 11274977320) (lf 4630618117) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 11945836594) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1892515) (lf 3473729)) (node (node (lf 11610988677) (lf 14362034262) (lf 11610988677) (lf 11610988677)) (node (lf 31339772715033) (lf 7969939303522319876164) (lf 31339772715033) (lf 31339772715033)) (lf 9224444023324234301610) (lf 3539325)) (node (node (lf 3691192343) (lf 76974940848136) (lf 3691192343) (lf 3691192343)) (lf 1630403) (lf 13724936103172250681428) (lf 864791194952532022)) (node (node (lf 10773348923200854310916) (lf 129752305074196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16174948497) (lf 2105585) (lf 8053293080))) (node (node (node (lf 9597689991) (lf 864785694777147436) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 111063291478076) (lf 131403384971431) (lf 131403384971431)) (lf 6778560549) (lf 3457359)) (node (node (lf 1187857) (lf 12818907144) (lf 1187857) (lf 1187857)) (lf 103916399648939) (lf 7584211047) (lf 1080953530431176720)) (node (node (lf 84628054252200188107210760) (lf 111059801817096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1035941177349128326) (lf 66527500640313) (lf 927847087293972544)) (node (node (lf 8486322024707295297670) (lf 11408850980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 64327135158341) (lf 3326221) (lf 102262634922008))) (node (node (node (lf 9740061028098951421958) (lf 95665565417518) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 133603213631667) (lf 118760544075846) (lf 133603213631667) (lf 133603213631667)) (lf 16040911047) (lf 3162467)) (node (node (lf 936836693155233928) (lf 1098983321835044876) (lf 936836693155233928) (lf 936836693155233928)) (lf 68723570860077) (lf 13577380161132323242064) (lf 94568939094044)) (node (node (lf 778263) (lf 747674507715854348) (lf 778263) (lf 778263)) (lf 15906513093) (lf 14020102025499227619436) (lf 1335420)) (node (node (lf 127554691580040) (lf 1062957271447273508) (lf 127554691580040) (lf 127554691580040)) (lf 972895731106496662) (lf 3490079) (lf 92367298560028))))) (node (node (node (node (node (lf 155653) (lf 94566053412892) (lf 155653) (lf 155653)) (node (lf 25841543503883) (lf 93469628776486) (lf 25841543503883) (lf 25841543503883)) (lf 66526426882133) (lf 3260709)) (node (node (lf 79174032212100) (lf 12214501430) (lf 79174032212100) (lf 79174032212100)) (node (lf 16443220147) (lf 118760812511306) (lf 16443220147) (lf 16443220147)) (lf 1908841) (lf 3342697)) (node (node (lf 3422724115) (lf 12819185706) (lf 3422724115) (lf 3422724115)) (lf 68723570745373) (lf 132507057856721) (lf 1597468)) (node (node (lf 1564833) (lf 103363488743436) (lf 1564833) (lf 1564833)) (lf 1941701) (lf 14020102025498824900668) (lf 113260637421646))) (node (node (node (lf 1335435) (lf 774711503206318120) (lf 1335435) (lf 1335435)) (node (lf 1417261) (lf 8707773021182350671910) (lf 1417261) (lf 1417261)) (lf 876647) (lf 3359031)) (node (node (lf 1155085) (lf 12885917760) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407757334) (lf 134155988795496) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315742795) (lf 3252619)) (node (node (lf 46731190509587) (lf 936856487451033668) (lf 46731190509587) (lf 46731190509587)) (lf 96718788228421268288241696) (lf 16577880243) (lf 819749701120606252)) (node (node (lf 303139) (lf 9932406804) (lf 303139) (lf 303139)) (lf 62127843434513) (lf 2023663) (lf 94567664025616))) (node (node (node (lf 10000343173) (lf 8855364989270316662824) (lf 10000343173) (lf 10000343173)) (node (lf 103365704237196) (lf 13153894456) (lf 103365704237196) (lf 103365704237196)) (lf 8929278100447367282850) (lf 3195205)) (node (node (lf 3154255887) (lf 983130) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023577) (lf 7969939304621831503942) (lf 66524816023577) (lf 66524816023577)) (lf 13429788191944845590572) (lf 3539327)) (node (node (lf 14429642887) (lf 74770549080072) (lf 14429642887) (lf 14429642887)) (lf 1459212463387459588) (lf 8121147479) (lf 100066497609782)) (node (node (lf 100617059377319) (lf 7305793440084505690132) (lf 100617059377319) (lf 100617059377319)) (lf 47834460741651) (lf 3219847) (lf 864785690750451736))) (node (node (node (lf 13355835527) (lf 11543740460) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 134153036005436) (lf 1466419) (lf 1466419)) (lf 15906676933) (lf 3293521)) (node (node (lf 44532435656717) (lf 936853734980976648) (lf 44532435656717) (lf 44532435656717)) (lf 102816351084699) (lf 16175194343) (lf 100066497314840)) (node (node (lf 12550627475) (lf 134149546344456) (lf 12550627475) (lf 12550627475)) (lf 12175328519691862294538) (lf 113643749955257345633878072) (lf 13825761358)) (node (node (lf 31338833174537) (lf 13153894436) (lf 31338833174537) (lf 31338833174537)) (lf 64327403610133) (lf 3178773) (lf 14362001432)))) (node (node (node (node (lf 155659) (lf 12482723868) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 11140530214) (lf 102816082665643) (lf 102816082665643)) (lf 1777878) (lf 3211559)) (node (node (lf 92368641532036) (lf 12214829110) (lf 92368641532036) (lf 92368641532036)) (node (lf 16376103090) (lf 115462680232016) (lf 16376103090) (lf 16376103090)) (lf 13282196222757368004648) (lf 3342701)) (node (node (lf 10403094675) (lf 12617244732) (lf 10403094675) (lf 10403094675)) (lf 105565801365676) (lf 1153054011731837136) (lf 10939760668)) (node (node (lf 1564823) (lf 114358605185036) (lf 1564823) (lf 1564823)) (lf 1062963874826322060) (lf 1007735) (lf 10939760730))) (node (node (node (lf 1089541) (lf 8855256902879259574312) (lf 1089541) (lf 1089541)) (node (lf 33538124898317) (lf 107763548586026) (lf 33538124898317) (lf 33538124898317)) (lf 1892581) (lf 3359035)) (node (node (lf 9887652990688889487364) (lf 13825409102) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107989974220161190) (lf 1098992666072973368) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16040960235) (lf 3506553)) (node (node (lf 10182981046451145187346) (lf 1062964968028889170) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1153027620231151776) (lf 9224480056519836713138) (lf 13087637548)) (node (node (lf 1368227) (lf 972858889278357524) (lf 1368227) (lf 1368227)) (lf 1712335) (lf 2105473) (lf 9664413712))) (node (node (node (lf 13221666949) (lf 819749695819005996) (lf 13221666949) (lf 13221666949)) (node (lf 129754989961356) (lf 14093533240) (lf 129754989961356) (lf 129754989961356)) (lf 7047258181) (lf 3342661)) (node (node (lf 9731956871) (lf 1015928) (lf 9731956871) (lf 9731956871)) (node (lf 11511308769138242289688) (lf 9002983996548232970314) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16175177957) (lf 774708755769425936)) (node (node (lf 48929945346057) (lf 972852292208590856) (lf 48929945346057) (lf 48929945346057)) (lf 125357547602052) (lf 16577781975) (lf 12483584058)) (node (node (lf 127005875314855) (lf 9002902902068126203924) (lf 127005875314855) (lf 127005875314855)) (lf 117661905731730) (lf 3178761) (lf 94566321848344))) (node (node (node (lf 7305658333200028598407) (lf 94566322470956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 115461874925636) (lf 12550856883) (lf 12550856883)) (lf 7047274567) (lf 3424599)) (node (node (lf 79724190736521) (lf 105012756152332) (lf 79724190736521) (lf 79724190736521)) (lf 9224227824150619963546) (lf 16040911023) (lf 107215269134360)) (node (node (lf 85835946946058649289785356) (lf 7231790286609372577804) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1663173) (lf 8389615675) (lf 14362894422)) (node (node (lf 57728185999397) (lf 14093533220) (lf 57728185999397) (lf 57728185999397)) (lf 103367511432038939215151126) (lf 3424537) (lf 1015832)))) (node (node (node (node (lf 1204357) (lf 16107044892) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 114360350015526) (lf 129205167038635) (lf 129205167038635)) (lf 778327) (lf 3359023)) (node (node (lf 5033517067) (lf 12483231802) (lf 5033517067) (lf 5033517067)) (node (lf 1499191) (lf 134154378182736) (lf 1499191) (lf 1499191)) (lf 132506789388457) (lf 3457393)) (node (node (lf 14161207443) (lf 13960208464) (lf 14161207443) (lf 14161207443)) (lf 516143) (lf 7852679251) (lf 837761900606865448)) (node (node (lf 2214830097) (lf 134149814779916) (lf 2214830097) (lf 2214830097)) (lf 100949364644900102929465358) (lf 115457138689183988937637950) (lf 774698303697911824))) (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 118758665027626) (lf 59927477723173) (lf 59927477723173)) (lf 1876131) (lf 3375425)) (node (node (lf 95117487743109) (lf 16107044948) (lf 95117487743109) (lf 95117487743109)) (node (lf 35737953558569) (lf 9002902928456405270596) (lf 35737953558569) (lf 35737953558569)) (lf 16040943787) (lf 3375485)) (node (node (lf 1237015) (lf 1098997064119550015) (lf 1237015) (lf 1237015)) (lf 614467) (lf 68727597867093) (lf 94568939749420)) (node (node (lf 10773348923201055662114) (lf 114359142055956) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 132505178595473) (lf 8658034801) (lf 100059182235672))) (node (node (node (lf 2617319431) (lf 105564659515436) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 16375513144) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 7315693605) (lf 3162443)) (node (node (lf 11745222791) (lf 105012487553032) (lf 11745222791) (lf 11745222791)) (lf 67623924949035) (lf 1080994218402152620) (lf 10939924496)) (node (node (lf 48932092846089) (lf 9127264264) (lf 48932092846089) (lf 48932092846089)) (lf 127008023109831) (lf 66528306077785) (lf 102265521143866)) (node (node (lf 8486322024707362447522) (lf 11140382756) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 48933972369477) (lf 3178765) (lf 100061598367768))) (node (node (node (lf 79790579942186610048679940) (lf 131953073193006) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16308986035) (lf 134153572876356) (lf 16308986035) (lf 16308986035)) (lf 16577798375) (lf 3539291)) (node (node (lf 7674566190327676371080) (lf 936853735249412108) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35738222026781) (lf 62129722695761) (lf 10939727896)) (node (node (lf 778273) (lf 882782497342259212) (lf 778273) (lf 778273)) (lf 1663117) (lf 16846250171) (lf 1335416)) (node (node (lf 11342758024) (lf 16375513124) (lf 11342758024) (lf 11342758024)) (lf 119311441649815) (lf 3522845) (lf 837761893560287260)))) (node (node (node (node (lf 1204359) (lf 6715389554328785485864) (lf 1204359) (lf 1204359)) (node (lf 8633913991695816810658) (lf 7231970444888118886438) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1712289) (lf 3195187)) (node (node (lf 13624254603) (lf 117660629778496) (lf 13624254603) (lf 13624254603)) (node (lf 65424633258023) (lf 127557845188696) (lf 65424633258023) (lf 65424633258023)) (lf 128108541542568) (lf 3195253)) (node (node (lf 7748434236364146507923) (lf 15839256684) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1564847) (lf 16846332147) (lf 92369916215336)) (node (node (lf 4362346513) (lf 8560172032700990390284) (lf 4362346513) (lf 4362346513)) (lf 936862535504150670) (lf 2105535) (lf 9663905808))) (node (node (node (lf 2483200005) (lf 11275026472) (lf 2483200005) (lf 2483200005)) (node (lf 103915460059277) (lf 103366038880306) (lf 103915460059277) (lf 103915460059277)) (lf 1990891) (lf 3506497)) (node (node (lf 774698310208405636) (lf 131955757547606) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279136297) (lf 9002956971651933814852) (lf 66524279136297) (lf 66524279136297)) (lf 1941613) (lf 3359103)) (node (node (lf 5838675991) (lf 630578718380752904) (lf 5838675991) (lf 5838675991)) (lf 1663171) (lf 13724918087124272316500) (lf 878307492667850806)) (node (node (lf 1368103) (lf 134150351650836) (lf 1368103) (lf 1368103)) (lf 16174948497) (lf 17248952513) (lf 774711497837576216))) (node (node (node (lf 10134560903) (lf 11543412780) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 114361826410556) (lf 855780147877691534) (lf 855780147877691534)) (lf 15906709733) (lf 3490127)) (node (node (lf 9346855575561) (lf 9127583752) (lf 9346855575561) (lf 9346855575561)) (lf 103916399648923) (lf 7584211023) (lf 89619862355984)) (node (node (lf 84628054252200188107194376) (lf 114358336749576) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1035945575395639430) (lf 113643749955258445950943288) (lf 105564055748672)) (node (node (lf 1384489) (lf 936842186350477348) (lf 1384489) (lf 1384489)) (lf 46734814781461) (lf 3375377) (lf 12885426200))) (node (node (node (lf 9740061028098951421956) (lf 7084387493895012302902) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 133602945163411) (lf 127556637229126) (lf 133602945163411) (lf 133602945163411)) (lf 16040911015) (lf 3342691)) (node (node (lf 936836693155217544) (lf 12819005460) (lf 936836693155217544) (lf 936836693155217544)) (lf 68723570860061) (lf 13577380161132323209296) (lf 100066497314844)) (node (node (lf 86441664369572614215221262) (lf 93467883945996) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 14027366541) (lf 114852675792889672658419772) (lf 1015875)) (node (node (lf 127554691580040) (lf 1098986069003108388) (lf 127554691580040) (lf 127554691580040)) (lf 1108004270019068054) (lf 3522847) (lf 819749693805658140))))) (node (node (node (node (node (lf 548869) (lf 819750793317302300) (lf 548869) (lf 548869)) (node (lf 90068884478223274941366282) (lf 6936741474914936373286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106603545) (lf 3309861)) (node (node (lf 756683911430455428) (lf 12214550582) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443138197) (lf 127556905664586) (lf 16443138197) (lf 16443138197)) (lf 66528037642281) (lf 3178861)) (node (node (lf 5570207763) (lf 12819251250) (lf 5570207763) (lf 5570207763)) (lf 12953559227) (lf 141303419314385) (lf 113260637044764)) (node (node (lf 1269911) (lf 107761535320076) (lf 1269911) (lf 1269911)) (lf 1613965) (lf 1056891) (lf 113262784905294))) (node (node (node (lf 1335443) (lf 8855220874082240544808) (lf 1335443) (lf 1335443)) (node (lf 33538124898341) (lf 97867943788586) (lf 33538124898341) (lf 33538124898341)) (lf 942183) (lf 3424567)) (node (node (lf 15944059559947) (lf 963875879414054976) (lf 15944059559947) (lf 15944059559947)) (node (lf 93696104730988573316399126) (lf 134156257230956) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 7315742763) (lf 3408249)) (node (node (lf 15944596496389) (lf 1062957271447494724) (lf 15944596496389) (lf 15944596496389)) (lf 11806492703664705601568) (lf 16846315731) (lf 837764099630121004)) (node (node (lf 319523) (lf 81367618846740) (lf 319523) (lf 319523)) (lf 184725470322766) (lf 2023615) (lf 774698308798349328))) (node (node (node (lf 13221568645) (lf 95669054717996) (lf 13221568645) (lf 13221568645)) (node (lf 129754989961386) (lf 13288128568) (lf 129754989961386) (lf 129754989961386)) (lf 1876069) (lf 3227973)) (node (node (lf 5301739535) (lf 1015898) (lf 5301739535) (lf 5301739535)) (node (lf 66524279021593) (lf 9002956972751445442630) (lf 66524279021593) (lf 66524279021593)) (lf 16175177963) (lf 94568939282476)) (node (node (lf 14429905047) (lf 891787497707962376) (lf 14429905047) (lf 14429905047)) (lf 1459221259480481796) (lf 8121147447) (lf 100066497855542)) (node (node (lf 96218610196615) (lf 7674728321559367811092) (lf 96218610196615) (lf 96218610196615)) (lf 102158438002440724053245970) (lf 3260675) (lf 11543085080))) (node (node (node (lf 11208417415) (lf 94564040474668) (lf 11208417415) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 108864805060676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 16443547845) (lf 3342673)) (node (node (lf 10035172900632860393480) (lf 1062954524547579912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (lf 7010609527555859234970) (lf 16175194319) (lf 107214597963800)) (node (node (lf 12550627467) (lf 846751500763332616) (lf 12550627467) (lf 12550627467)) (lf 15772278987) (lf 2056315) (lf 13826023502)) (node (node (lf 57728185999399) (lf 13288128548) (lf 57728185999399) (lf 57728185999399)) (lf 64327135043605) (lf 3277077) (lf 737304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 103365233573926) (lf 96218878664843) (lf 96218878664843)) (lf 12765696389844703002650) (lf 3162411)) (node (node (lf 2885787659) (lf 105565599039546) (lf 2885787659) (lf 2885787659)) (node (lf 16376021140) (lf 118761215164496) (lf 16376021140) (lf 16376021140)) (lf 13282196226605860044840) (lf 3285391)) (node (node (lf 12013707411) (lf 13154902084) (lf 12013707411) (lf 12013707411)) (lf 532543) (lf 1153054011731804368) (lf 13087244316)) (node (node (lf 1564815) (lf 118756651761676) (lf 1564815) (lf 1564815)) (lf 1695823) (lf 1007711) (lf 13087244378))) (node (node (node (lf 872488965) (lf 7084387486198430908456) (lf 872488965) (lf 872488965)) (node (lf 59927477723179) (lf 108863060230186) (lf 59927477723179) (lf 59927477723179)) (lf 1925349) (lf 3391803)) (node (node (lf 9887652997285959254020) (lf 13825441870) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1107989974220161174) (lf 1098993765584617528) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 16846266603) (lf 3539321)) (node (node (lf 10182981044251920580612) (lf 1098993765584617535) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 140750441922720) (lf 2007157) (lf 927836092177694764)) (node (node (lf 1400995) (lf 9932570644) (lf 1400995) (lf 1400995)) (lf 16174948559) (lf 8658067577) (lf 9664659472))) (node (node (node (lf 1105927) (lf 819749698234925100) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 14496235576) (lf 1433647) (lf 1433647)) (lf 7047258149) (lf 3162439)) (node (node (lf 11745239183) (lf 117655797973078) (lf 11745239183) (lf 11745239183)) (node (lf 1531963) (lf 9002956978249003581520) (lf 1531963) (lf 1531963)) (lf 132507057823917) (lf 819744752043212816)) (node (node (lf 31337759285257) (lf 91268592222216) (lf 31337759285257) (lf 31337759285257)) (lf 12027664488512300269574) (lf 16577781943) (lf 963872585778118714)) (node (node (lf 127005875364007) (lf 7748569341049868779540) (lf 127005875364007) (lf 127005875364007)) (lf 1089988771729391762) (lf 3211529) (lf 11677319192))) (node (node (node (lf 1122313) (lf 102266258800686) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 118760409858116) (lf 12282388627) (lf 12282388627)) (lf 7047274535) (lf 3473751)) (node (node (lf 114908697059469) (lf 882810539720867852) (lf 114908697059469) (lf 114908697059469)) (lf 9224227823600260169882) (lf 16040714415) (lf 1335320)) (node (node (lf 10478020867438799962132) (lf 7674512144379207122956) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 15906463941) (lf 8255332411) (lf 1335386)) (node (node (lf 57727112224777) (lf 14496235556) (lf 57727112224777) (lf 57727112224777)) (lf 119311441748167) (lf 3490073) (lf 117653784674328)))) (node (node (node (node (lf 1335429) (lf 983068) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 118758396592166) (lf 102816082649227) (lf 102816082649227)) (lf 778319) (lf 3408175)) (node (node (lf 9597722763) (lf 12483264570) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 118761349382226) (lf 31339772796967) (lf 31339772796967)) (lf 131957033582820) (lf 3482023)) (node (node (lf 12013756563) (lf 13959422032) (lf 12013756563) (lf 12013756563)) (lf 1581247) (lf 7852679219) (lf 864783498371137576)) (node (node (lf 4362346525) (lf 882782497342423052) (lf 4362346525) (lf 4362346525)) (lf 100949364644900102929432590) (lf 2105595) (lf 864770297587499024))) (node (node (node (lf 1409392645) (lf 864783495753891880) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 127554758180906) (lf 59926403915789) (lf 59926403915789)) (lf 1925351) (lf 3408193)) (node (node (lf 9731940485) (lf 983124) (lf 9731940485) (lf 9731940485)) (node (lf 35737953558553) (lf 9002920942854914785348) (lf 35737953558553) (lf 35737953558553)) (lf 16846250155) (lf 3391869)) (node (node (lf 1677910035) (lf 5460866824533992112136) (lf 1677910035) (lf 1677910035)) (lf 680003) (lf 66528306045013) (lf 11678277678)) (node (node (lf 88255274378863047984037892) (lf 115458653700116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1974481) (lf 8658034753) (lf 105557411463192))) (node (node (node (lf 4764803079) (lf 864785692092792876) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 107764756545596) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 7852564549) (lf 3195211)) (node (node (lf 13892968591) (lf 860280996443275272) (lf 13892968591) (lf 13892968591)) (lf 94905178124558541550665754) (lf 1957999) (lf 927831143100301328)) (node (node (lf 84628054252200188107210772) (lf 103363220307976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1035945575865442498) (lf 66528306077753) (lf 12886237248)) (node (node (lf 8486285992611741450374) (lf 846767993437601828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 64327403610195) (lf 3244301) (lf 864793387331960856))) (node (node (node (lf 9740061023700435124228) (lf 11677925422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16308920467) (lf 111063962566726) (lf 16308920467) (lf 16308920467)) (lf 15638257863) (lf 3318163)) (node (node (lf 936828446616682632) (lf 945860934504169484) (lf 936828446616682632) (lf 936828446616682632)) (lf 68723839311931) (lf 70926084153425) (lf 13087244312)) (node (node (lf 221207) (lf 936825693676011532) (lf 221207) (lf 221207)) (lf 15906463885) (lf 138004951548090) (lf 1597560)) (node (node (lf 15570641062) (lf 118753161838628) (lf 15570641062) (lf 15570641062)) (lf 135804116066455) (lf 3359007) (lf 864783491727163420)))) (node (node (node (node (lf 1335431) (lf 7084324435803647606824) (lf 1335431) (lf 1335431)) (node (lf 8633859947400709554314) (lf 7453331373773036159014) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 140751985574048) (lf 3277107)) (node (node (lf 11476787339) (lf 12885639232) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 129756868477016) (lf 65424633258007) (lf 65424633258007)) (lf 131957033582760) (lf 3277173)) (node (node (lf 1220629) (lf 16375513183) (lf 1220629) (lf 1220629)) (lf 1581121) (lf 16443662547) (lf 1080956280485314600)) (node (node (lf 12953329809) (lf 7969939272735994298380) (lf 12953329809) (lf 12953329809)) (lf 1071971074416656526) (lf 2056439) (lf 92368640737296))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884139) (lf 114361155321906) (lf 130304812884139) (lf 130304812884139)) (lf 1925283) (lf 3522881)) (node (node (lf 1171471) (lf 14362280022) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 9003056050843736145988) (lf 66524279136281) (lf 66524279136281)) (lf 68727060930667) (lf 3383707)) (node (node (lf 12282159251) (lf 7305541231908302716936) (lf 12282159251) (lf 12282159251)) (lf 1728707) (lf 13724936103172250566740) (lf 12215148598)) (node (node (lf 30239724216359) (lf 882786895388934164) (lf 30239724216359) (lf 30239724216359)) (lf 1728595) (lf 2105537) (lf 11274616856))) (node (node (node (lf 11208302727) (lf 11543461932) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 118759872987196) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16443580645) (lf 3178833)) (node (node (lf 44531361898509) (lf 882810539452432392) (lf 44531361898509) (lf 44531361898509)) (lf 138001394393267) (lf 7584210991) (lf 10938974232)) (node (node (lf 3959660571) (lf 118756383326216) (lf 3959660571) (lf 3959660571)) (lf 8486466157489704943750) (lf 113643749955258445950812216) (lf 1080969474624847936)) (node (node (lf 31338833174565) (lf 11945787428) (lf 31338833174565) (lf 31338833174565)) (lf 64327135158293) (lf 3457297) (lf 105559156588568))) (node (node (node (lf 92918464454791) (lf 837769594302578742) (lf 92918464454791) (lf 92918464454791)) (node (lf 133603213598867) (lf 129755660517446) (lf 133603213598867) (lf 133603213598867)) (lf 16577781959) (lf 3178857)) (node (node (lf 1204243) (lf 1062930883168428052) (lf 1204243) (lf 1204243)) (lf 35738221912093) (lf 132507192107241) (lf 102265520603164)) (node (node (lf 1319067) (lf 7674611223571009454092) (lf 1319067) (lf 1319067)) (lf 1941713) (lf 14020102025499227619388) (lf 1597564)) (node (node (lf 15570641032) (lf 1098997064119549988) (lf 15570641032) (lf 15570641032)) (lf 1108004270018969750) (lf 3178789) (lf 864785690750451740))))))
set_option maxRecDepth 524288 in
private def p18492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6c13e46bd86622c12130c1ad04c11ae618d8b4a89db0c7427646b78b622cba2e5c0950b9508e611a82388d670c545a346b1861e2cb2355c3311641186e255861a8d4b08c459346978b7a1432208c413082119e60c28aea8cef16ec58b4673807a2bda320c1a516290d4e0218afc84cf06ac13341b3834a06ca194c30f0651095618a8254841706a410542078352081a189c33306a50a9618982a48387069c0e14257862a095a1b1c33506c50a9e18982a6837306940dc41b5834a06d20ddc1a5037509ae0d5826a864b0c3c1924323861e0c8a190c30f06410d1e198834686870cc41a143c7866e0f1a1a7c333069d0d461998350872b105c1ca45f78c8217da31fc6410c7d178e32085e282fb19e40be45f38cf217ca32ec6790cb918ce33c86728bc319e42f045ef8cf217ba304c6330c11176e31985da8ba718cc2e946238c66188a332c6770cc9176633b85d88d2b1a5c34a465b8d2e196a336c6ab0cd91a7e35c86b68ce31ae4338462f8d7218ba2fec6bf0bf9171e35f85c68c5b1afc31646258d7e1892347c68f0d3d18ae347862a8cc71a9433145d78d4a175a330c6b30cc118a6359862888571ac421545c18d621702334c6b10cd1165636285948cfb1b042ca467b8d8616522fec6bd0b2910ae33d842a8bf719f4215417d8bf605f22fcc5f902f917de2fe817c8b8f17dc0be400f8b8e003a2e0c5c1001d0b5e18882d685b30c4416c440f8826103a1f6c41507d90e5e20b839686cb0cd41b2434d86720d32197c1a3065d2d560d68b5496af0cfc5ab4b3f89562cfa57dc33115f52c0622a8b0096330c4458c4511863a14425b3c46115cd097e18e825e843706bc10d421f835e087a10ec1af04390da619e8368855b0c6c15642b186360ac2159c31b05650f2e19f83ca85df0c6417742e986320ba2173c31905cd07660d681d883ab06b40ea41db835a076a110c1af04410f3619f83cc83a706b40e9435d86760d72155c31b05550abe18d82ae850306c41404223835e088a1afc33b06bd0d6e19d835a86af0cec1ab435986760d621e8c33f07a10cae18b832a968b06bc5a24aff86362bfa5a7c4e90a1d018e07d806303ad17b635585ec84c3074c0ec847d04c1189e3558626957714f41a4864b0d41274e2f486a093970354069802a86930cc41a449c993960f5c1f283e11391272e4e983df07b6272a4e9c9d307ce2aea415cb67169e1efc15b882a969f0b045a74b678fba220415d883487a70cfc1e94b65863a033c2884b63832e0bd40af816e96c3117424e4b5f82de17d632085f4869b011c1a64b5d88f212725adc4e509c61112354c6ab0d512d6623c849896770cc401f812f16760d221e9c52b07a52a6e53a89bd07ba2a6a175c31905d52d5e08883d096ab017c0ec4b53890211f42d54269835609a211cc23912e10f3e19f8111079d2d4619f83ce969f1f4c15a87dc969b1a0c2e8c6770ba12d2e158814301112ade19d847706b52ad655a8ab707222ae25a4c1ad08f207525a3c0c504ad0bb618c82ec968b12e4051822084c70c7413144ed84be13ae27684eb08890d161988344841306a40478208865f16fc1974b4392aa038c4c14b41935e25540a88a4e8b970cd425585cb167d0d2e01d834a967f06a404a82088697114c1a5464b8cee192a2f4c6770bd12cf6163853c967719342f5c6330bd52ce621b84390aed2b7e2418ade966f16fc59ac1a306592cce26f8315018a0952349c6b70d721a4a598c0cf01f12cbe26f84c109f52cb62d983249657067c1964b298662114c1a34b27811e00ba335c4510cd52c9657485fe964703f42f24ac18b7e2b0230dc095040d03f6358861a81ef03f40c180f69583068c20f49fb93f6116422a8ac093f727ec22889fc87a7046c1e942a386260a8a2e7c5cf0c892c8601a834684fb00ac571827d055d185635f8614963f27ac50a81e112b9075e0d681d695bf06b456f4b1d862e0cba58dc17901d110460b084108c23035c3084b198ae2058c16b4b1783460cba58ac44f03712c4e0db8b1180ee2c3e30085cf8d66173a586c4e90a192c2e3458602805f00bc07180ac9603069401c8b00961313d4583c4a509852c161a384c51607191c345c6a50d152bf607880bc8c1f2bf43074b01846e06ea57fc551028e0aba32ac65515fb1ac43214afb88ae00fc1f3834a95f3140c27f85aa95ef11640dd4af58aa2051c1fe4af38c0a179e34785e68bab195435885d495e317bc33c86ac95df0ebc576c4e70a192bae0c1818104c61694158451189d2098a046c09b0179022e04680110115142e285859b0a210436212848a8217043408581908c2313bc1cf4007863a0982001c00700061842327c6b10ca9170e2e1864e95d31ac430746518ca2195a335c579098917262e4866a8d0f001c000846d06a11a0624685c58b8a1a0230fc5c90c3d19462e286508c2312941b145cb86c6172c30846598caa1ac4343460d8d66183212ec31d04b9172e2e586588c171ac43054ae786720d322efc6970bbd2b960a0814500552b8e0a1813f00550cb618b832c95c3143422e850e95bf01ac0ec4327861e0c9a56ec07f010200aa56dc97d046e28e256cc97113e608c44ed4ad7846e26520dbc1a5036d2b560318067032124de56a8937005e00cc4b4493795aa250401c893695ab00c401b803d127108be117823513b5) (ReplayFast.packedGroup 6 0x23d434388f28007240c4808041005a0c6c18e800300be076c2168ae7121d000e48080330072010446a890318ca237c46988e111ce0df41b888e50006238a343c39106a119460a9812e80070e4400186510d0d326e236848a9933017c5f74c978ca20d8a64ac82b1211235646a891a9927240c1128c61121e24744828389045223aa587cb0f1849324628f8b50991f117c5734c8d830a107a46ac31b12060c7423c81db00222d9c487890108b60c6c481831d169207cc46a81dd17472e8c1a348d5808200d446a488191020afc4514c8b851e117c6274c898b9e0d22643c24d048a12c41114c8598a206da307c60f068d320e15f82c51091318618c831b063a0874630821a8cdf174463d465b8cb619ba640c293051a0c6418d8c7f821e0a02578caf102ad31f6231854098f7015c03c4c79807a053c0f58c1e89132efc2444c7780ae053c03c4c75811e02b2234cc6506360c74234846d03b6017c47045a38b460c642d4831b063a089463a84370976076c00d821a98eb0c6418e8225045608744824c738c9a18243204c718972028c1114c6f80661902636c4ab06c52f062278bc10c8131ae587807898d32c3c0db4c67882e03240be4c45820a3112632c31b063a318e241806b03b5318621b801b03b5317e2ff86070c06193c2ec868b06c602b41d284c298bb116c0208c5298b72f4c0b74bd197a206ea62cc4f50985315e1f78c5580c20d72629c1bb18a3181c3258346815f176405745398c0a1a3c29c4c4f8a3e1502626c3190636312e08d852b0501311e0268b66967b06cc427c5d701591a6e18c831d188d188642c82b7109d0af618c831d17610aee28b8105057609a431080fd0bd21a6c59e812e85770aec15e89d3825e274c29e45d78bae180a624c04d175d311e04d821a988b04bc57986409887130c2128488988311b4189c057062530fe01e812f15e606e21e7c3ef079d30f61f7847706b930ee28c8109078d30e629e8c378d1e181261ac04d15cd30ce233834c9863145c29e4c2f88c20d32616c51f16ad074e18d831d00be074a1d0c3b5074130662048c1898570c442b685fc8c4b189431a4c298b722e560ce8b948b2b18fc2ca434380820d0c5d081b6879310e41ad83c884bf06bc0d6825e87930f2420045258a5214922c0c56d0b0109de13b811d184f147c147420f8056272c1074c25807a06ca611c1a1077a16ec20f4c21806607ac22c8c1f80f2307658781b89837032c066802a96eb2dd419442d782be15b416b4bb5860a080c5da4c19827a15141f6432b833e0caa60bc1eb13e1304e6098c10982b116c1a44c1393e607b45514c1192aa29440f789e0981f2b8c015826f055d303615f813b0a8e0a92605c5bf163930264c1823713c1301e4f78a9f046e263a56bc147080104664fa8ad7154d045608c8115032130160238088963b067c58e4c038026006c0444c01833e2ffe2de8b1c8aeb165c2b9857515c211125fec22912012fee4f18985045228aa317c62f0c6d2fe604d8bf78962087a5e4c19d166616e430a86350651185e2b88616894317f45e4449f893e10b42504b1b832a17842f98b1a8bf317e40744bf580aa070a5f5c4ef17d52fce25b822097e315ac2c04be797ce05ba5f7c045010904fe09f82aa97db051c1ff4beb81ae098a30bc2031666185c16c4b458c222d1459645e38b62065426080ab0bc52fa62fa817097cf17cc31846178c5e185a046c04901192f9602480bc841f083c0034be382c2103a5f0c1c504c6062c1584bdf890601ac1ae420d841a2cb606b8b2c97bb17143224b9d973a0ca25e1c31917852f6e0c480fa97b317b431c832897af11fc1ae4bd5864e05c45e9c5f30c792f465d08348979f031c2f14b2b952608d44f5461f8b7a2caa007c139026e09a430f800e9767057c5d94bcd82ca06425d9c2fd17652f2e09d815a8bf3177c2fc4bc98d2213ea346c5db0d192f1e2d982f717292f162a485aa978715cc17585258a4a16aa12ac4e104a92f062468bbf8b8a18025dec06101092eee2ba82ec97730c0c2d98326976f16841764bb582be2ece2b682d8976312c410e4baf88ce2b9a5d6c5b317570c9c2c08ba98d3e18da5bdc20305b102fe05f817916f52e9e22d8041174b0d0c5d1c1b91743182432640b5810202d407b4b9f864a2e765b4815a97372b8c158439781920e5a5ccc4cf08892e5e268850a972b0c9c5ba80e8972315cc5c84b93819a03ea5c8c16504fe0bba5c7c4df16f21a6427d4b8d86d20e322fac5f50d7525fe11b897e9717017c0eb4b8989ce034457780f906ee0e7a5c3c22b14092c6e58d8170970b11e40eb4b83961613125c0c56d0d6e137c1018b4b8d2218543168b4b04a92dfe094816e96fb16941ff4b7b85b208040034b79832e2dde2dc832696eb178431e4b7382c205c25b8c0cf165d2dbe22f849c96db1a5427e46998c7e1a625b5c5c10c852da62f7863c969705e416c4b4782c215ac1e0840e965f13a40034b2d89de001a593c4e104ad2c862308477093927264e48a9a8c93257c4ac83e112c917262e48648962f15ac2074b158d261602582c1e913e12bf634f8580865f0c5c1974af780b601740c8449988ba126233dc17d0cf5178e07484fb0bc61a621d0c4e707412aee22b8aba95d715ac20846c5818e03aa361c3db13651b06274825e8d7f258c229895884fb)) (q (ReplayFast.packedGroup 6 0x1d267dc46d17812d3602b8b4d193533e605b8ae295af00cc56b4cf7822e064267ac147056133ce02081b899e300740424c8580823212677c181083d31d60cb83030d612fa633886368a6314c421546ad83420ee407c45ef807231d42ebc5d7036d05ce0b08be917e105762b286ad0bde05660ae817302b105de0bb816e99db0d6c06a825c99d7059456e4ce985b60a3a673c5b7173d019e03381d8973f066c5cf4ce5813202f2671c0470109338603581d68b9f173c03e46258b6e066c3124cdf864a188c2b14ba980222ea2665c013199533761418afe981b218c16288548c4b3034312832499b70ae43e14b4d969a01da66cc0230179335e0e282b099ab151c2b14cd1806a3342669c061156d334603b8ccf8b9e1aaa666c0cf04b9332e00d8084999301841ad492192420d1a245c46f0915331e41b83050fed1af625286bc86df11541b7420f84be083a2bac5a10ae909f6220827c8d7b114c35e4cb5877632d22d1c0390b4511a62248468998b00ec1a34c59889231621a1c45b0685311601e8c44971f16e45c74b8185f62e025c4c3bb1711330e1f08cba8d0b00e43424cc1807a06e248cc1a512312c262248b0898cf0c546334cab828632aa16bc2fd05ad2ee60cb8bb886970cc41a5461b8352186a33bc3170ced19ce0d2867297f309045fc43a181a20e8265fc17f031203e237fccbf0dfe1d5417a870c8dff0bdc18186fe997f1d2c3b182fd0e0132f622686aa9977115c1a44bed8aa22fb265cc47308ea16aa151c547054532de04d8097000d32d6285838901ed32ce2d285a10a5a2d6a658c06906b10f2600e8141079112ce2598368995f11ec1ad4cad80ca0642655c1cb0561305e0f88c1699532a3c4af80e3131d329e0688190994b066c0ab4793832e06740cd87929947026c1104ca183420ef407c43c78cd20f1a61dc3eb1875327e04d823d17c9168e11b85a298ef00c463b4c9d80222b9a632c1ed18c9194608383d90ca1324e1ef853c98df07bc6374c8b8136087a632c44f174701045d14c5f8c9a176c63a4bcf87222f3a629c64f11f931362588220983f00545734c15809a11945734bdd896213525eac44f007206ea5e8c1ed0c812f3e02c847106a12f1e60e8c7a9757028c25c83688bd700fc2f58afa9753006c05e4ba5855e0ac41388b83839a11122f5c5eb0c990956064825496db16e426e819d074a0ca45b6863a96472ea42bf4ad798d201f2329c64d0ba6194a494c05f0111194e63d86450b8a19342e986430b8611b4329890300ae122c03b84dd03322f3a492c5b30ad62eaa491c1ad03ed09ae0828517025e2c8c135492197ba122a48cc2370ce524565808091094a317a488c21f086e075a2d1c4490b462efc0db490b871e0ea2483c249049a0c2411140ad812202b247ec09111f9240e236805706a123f62528362805b11b40164209894e08c410448f588da1232474c8e9078d17ae2f5812e91d30fa420648d38aa22b5a109c21302ce0b9a416c041182920a619286230abd142648788e91202234c28488ea8fe72ee42e386348a131424483469b970606e2284c8f50d36142447e83dd1236322c48c450991fa041400181e308b601040dc85ff01fa0c6418b8509061916760cb8bd48a13121417885a90b3a090c2848909000606f418d8317052e07dc13388290fe620b416981970b722f5247ac8f50d37241411e869a91eb0c6418b88f5061a090c48e48f988b601040dd48f5845623be22d804117a123a6485890111ea23bc020845b18a60894113823511d20af447c48f5920223d448748fb82a201e247ac04108b623d4303864b11ef116c020834691eb06ec11282270d362412311c63f0d5d17ee13586230bf523ce2db855f11e31abc31f832891db12f412348e781fa09a2472c42f087a1502471c19d178d238623b8c5691bf109c13448d39202234c223845b08b224a446dc5210a81235e02a81e1183d235604281f491a7235447e8909121e313446983dd1231234e001804111a523564878041050e313400188d511ee23ec47683db11a52356087868691a7077c5d24687809204ca342c237036d194e2368057091601dc1d2835087071a1430481b486df06d40e9cb0b098500b602b86868007240c632802d00062442016c8d51202240c0ee81ef03a5000e46a8383005a000c480844f036e18042e285a306de0de448a45a388da11a627a848a870724741c2836e805b00b41b7437b80ee2d34245402d868224044818469005a0dea1b7c36f070623ac234c903044a3184480822912090e0e001890111aa113c0dd80031202235422786070c960d1c487436f921e0dbc001838283a7074c46d4383920223542278c511202235422781ba86df000c481890f06de074c0ee890111aa113c639834686df000c4878903044a318448088d5089e31941a386430c9e0dbc47088d70456239c1bb838311c6239404a84ab07220d8a1b7c64d0c12000c48088d503de1902001c901008200e4001837b06de243a1bdc903044a318448088e90456324a1b7c9010082240c016c38906e2168c6494003920200cc01c804111aa113c4818003005a194c30481b503ba07b40e988ed0712237a016c90311aa24040198469007201040008c65005a248447783770706248c3438924805b240c46a8901006611a401c800118ca0e241bd836f11e2) (ReplayFast.packedGroup 6 0x362424f4c8388f207d24e5cbdf04c613bc641425f84be00ac4e5805f04c5366e00b801f010d36660ce869895e70674193412b807a06e4579812a84ef110422182770055362e28f83ca9b1307d423c8496937b10e424b472d937a362c6c4472b8e561cb40154d39887234e2140c293051614841404d97885a10dc26a4ba394a22e8c4f0435d86ba01941cf46198b42165c28641318cba1862096c45b07ba041c61f40058262001409647f585ee1fd241bc30b166d20be3fb883705fa20ba51cc4bd14711e6e0cc879a9a27152c68942a3857e0a8a1cbc4e1072d0f262a483c8998700d4661468588aa1a1267ac55119e933862418ce08bf706ac2fd400f8276003a6c3c565080e293a6beca1903be27c262fc4ff1af92e8e0f18a0c9743294c522898313c2114c5d18ba116012e8e1a388f7007625ca5b4c03b18be0d1a172ca5113c228341728a4495b723dc25580950722361a079c0f30a152b6600a801d01112aae56c8a0115b608a44c949bd9b120f841f189bc85cb078c361411781420b9408b81689537005c00f80888643056c5b4832094db017c55546c388b62e8a23eca6d0d862a6a0eac47d03a9277641a89dd108136564aa8a5103d228324eec2c50f7d25fe4ee822b12fd27764bb823113b931b6227805716212dde40f87bd058a208a500cad904562b6a34cc69916ed26de1bf80f68d331a644db49c3812a31b24e0c457140126fe4df89c307b627026c9c1eb129d364647789589b1f0a4c6b8828c955f11645534aab88fa075a554caa907ce0f745574aa995560f7c5544d7983c235e26c6c4f512c528d651a822b153d362e55083e71371362653a8a6f07ca26ca582cb0512c236244a14b059b162c144ea4d8b83de078450c4c179822305c4b081ed128529b654d83df07ce29b26c4c1ef03c6253a6c3c65506c5273e1e08129139d36164b18943045625426aec1e11ab9360e506895503c227826c0c94f1286077c4aa4d7f952608ac5194d7d88e612626bdc1ef1621329e6928bdb01f6329c69c4d7980aa2c426aec05513ef115458849ad935a053c4fb4b1180662c440dc45cf8d5600d42e74d5b83623572509c05700aa284a6a4c52b1ab52cf604782291679336e22a81b89473114c4fd495392a608ac4a24a3793d608dc4c648b1980e35ca117c22f116128be4f88a3704562a8a45fca2d0456279217cc9e7045628ba179c2f3101e215417c888e845f08bc51c822713e522c65158a630456278a310c6210f89203630a825485e70bcc17f82f510a50bce40082f31019202e3108cdb0f951ed63da880a8ac316dc2b083288f6b0b143da44079a9222c445b8407117d11ee2d2847b028a320a606cc0d0f8d35de0cd81970f7135d62dc83289ae729bc64289ee8ddb26442ab89948dcf1b9c16286ec936f16e427d46c38d8626da6b8c10f02651b9616282b90dc903d61c580f49adf16e427c8d6d8d322dda6b5cd510a5933e60588cf8974b34745d24b839a3a051c67a8d13170517be11485ee9ad306040c580f49acf02e41c64d538b4205946a982ee9017202c15b87ba9acb02e43564d638336065c3dd487f8fb60adc43f4d039a060a4a6b0c01d02d1158631185609abf13446a14ad3835e091202cc05903852b46569841915a11e6e0cd81930f3515ee34f857a9abb354c0154d5b82360f426accd390801355e1858b349a070c246814cdf861209d41454c278a8e0ae466f46e38dc6309a642c45b190931a602180848faf31a403c436f894e0dba267c495099e142a3dac7b705721ed23e8c7d705721f42373c6ed05721b9a6aac3bb0719084e184826d0425354e2d48cf7822633da675c16719d50ece0d080d1076603e26a8c1110265353e17b880c99bf16dc66f4d4d8b4208f417584b4962700cc5894d4b9142232416287e8995732ac60748b1881610244584d498fc61f9420287ea896b12d41114d478342107a68dc45f1a3535162308d1a990711ec1ab456599061592692c1811a49350e0d782489a8302e407b4d3f88a6334269ec5a90b42166c69a4d3b8132025c0c84d3980ca0d6a69bc4b5043d34d65a981da97b705fc5ed4d33804604ca39ec2bf0e79348e0c08d229a630b1420581769a5f04d41594d2d82c205f2694c06f02b51cf62d78193081604a429a8d288ddb1bb415f873c9a571cb439584449a3306b40fa46b1832e0c0c35886231a3105de094819b06061ac431c863d0bda17cc0bb4d298276151c5784d27855e0ab40a181d69a4b062c07d4d23831603e2690c3bb01ed347e272849c9a3b06b40d882ac968f12d4645417782ee055a558cc2b0ada0bf435a857e8ce310545a3856b0ce219f2556caad08322ac268dc473092d34662d785350abd345e43187c70816217268ac271055905161fe83f9028a0d6a641c33f06760fe2310cc830c411b8e0d8833f0a561112370c6e10dc61112689c271055d335615c8cd4999b010c044440f8ae2058c2074589835e06b4666456595ca0ffa2b0c5650b121582688c0d9032105061ff814107f1343e04f821e9a1b0eec28545f58ad605842bf85f502dd2e2e09e8b9e82bb04a40ae40639716018a578caf10abd342e1db850a9a1309b457f4d07828e0aca682c06f03f1340e140828e9a03232420588b4828305041e84cff87161ab267ec1c503ed30760c382b2854704ec1514075983a))) (q (q (ReplayFast.packedGroup 6 0x2b341cec33b067a0cfc1f4839d0e861e1c384873d0de50f0654583a3088210cc2a087770052006419d833d067e14d41ef878f07821e241ce878702662712545c4410866150419e8a8b1acb1ddc688c5350efd2b363b683c10ee12b2e378833d15961064566455f8a8e0ae42af4cf3875a1d9a4e8c19b1ae927161c889c4938f27441ed89c6938b0ce419d89cd07b62712667ca2913c208ac5294c5b945227841148982964f0c24136828a926306f459347818b760ef4286474386760cfc3a188d30f01137626e8930978f27846428a4489fb16e427e46f18ed61bc420587768eb32cdc3ac4aa198b62bca0b7c19702c205ba51ac56b0b6615fa317c1eb174d0b5e31782d6937328d44f7461d88b633ca306c297021218743068058922b134424d46558caa23f2473c8e718ba27ba473c33914dd1c6e019845503a606da1e2c26d055a0aac2cf8914878727bc4af833906761c6c0ee8a6f006a29ec02b833f152e116c5278c7913722f1c14a88d30eda0f0c55083db174d0f0e19c8a6f08b60cfc54b8ba703720a1c1e183c50bfe239c5204bc78e82344415b8bc68e371c6c5278d1105821bc2581c45b036d130e229823109862c0c3554471999e01e202cc47100b1280625e8a009a5b02e412249a189d22682688c32f0eb1341e052817099d30c1c59b4ca38b9a01e262ac26d0519160617e858098a333a41494c4d97d632bc1314bd98a1a143c23b8b60979b09b4159466d877a19b2256c4ad095e16aa5e5cd3b1a212e6626984cb08892db612c8bcd18990846108824693470f8c5d3499f834203e23eac7d5133e0f6c4d14b49843e086c25b82ea966b0024103409f8962027a578c23f17ed2b2646d828a958b00ec226846f12412ace126809b048d08762cc85a50a1d027e626821d013e098a120c4b10482135232dc0cf04c50e7e06884e7076a0e7a1f6c4b10482328a1cac545081204f41d284dd018e0e5432d83ec8d271a4c27c4239847227cc11989928d2b20843d280730f8d19be2a88d068cbb055463d43998732368a32cc4390862125a27dc66f0c0d131628f83d086cb031c0cb830f082e35d45b6863d1a5a18ec34a863d0cba17842dc819d09f613740638449072a03a425280ab014e131432c836482e3057c17e817094770adc5e549d38076114c6288b00938310e4218849c937f16ec26883b70a1926860678ca1126716ec1de838b0a1924c61d28698925b033c6b249278a2a041c4e9491f945228ec1688a428ac701146d3407d8b6a18e431d86a90d2a01f42b14915830e0baa47fc5b302c21672468c5bd166912666cb849883ab07545a4850e919f077c0f089549177364c50646bb88aa1aea453caa9137d221e6a488d282b30564441c19b17b104260848b989053113c0da481b8b4a202e53682b08fdf167c1754621887610d424b45938b2618823efc44d13811f561ea83e113411aee01c82371229162e2c58ab28d5f10dc21784968d4f0c742dd84e90b5518fe22a81d30d09164e18f880a8b1f0ad40df8a0c8b172b241ed8ac48af72d6c2874415850a2bfa0d1c47706ad05ee0f9849e82eb05ec0ba857b082616fc3f382c5113d05d60bd85bb0826230c0bd85bf0af6247c29785930826162c0d184030abe1abc31f889f02ea162c19441a382f616fc2bd8415123e104c44f858f08ce118c0d188ff1165068e48f852f0b2605d42c584f50345163e20a8541123d15ee20988c4882b104c462857b123e14bc0bd85210b7e100c20a84130b1e2bfc35382c505721f52353c7df057e220a2c7c17b123e15ec2df84030826227c2c9858b0a5e157c357863f02ea0ca220ac593082605d42c5841511a2229c467858f0d7620a22bdc57b1175163e20984150606206a2bdc17b0b76247c28f843108722bd424b891f0a5e164c2c784130b1622cc46288c3118e221c3f382bf0816157c49886a709ea15ea0bdc17b1b691aee2098415114e0b143f746b185721ac2311c6bb0c7e0c9a2aec47718a905ee0bd88ba83470ca4311855c82f7249c20988c50806247c20987e7034605ea196c45f0a81068e49682c5113e068c142832c82f7104c462891f0a5e164c0ba817b0b162bc40948812925b0afc57f8886924f0e8c56084130fce227c40988c71a62231247fc92712660f8c1ea88ff16ae24b2192cbd30649247e48f84131b5d0e761cd839d0b4a062c2004db5882622ca6d9c4e7073d36c66cb8b749b5f22cc4638535118936b600b8027026534ce0098d328a9311d42a48444977b01145de46578cc2195a6d5c01d026519ae11a866a9177104c20a88ba8ccf0774361409d812e02741cf45d380ee174c3334da983da33026d3c11100550d3e02b834e973314641344365894a0d92264c4c91731368e0358da29b4b2b540ed4da389060d6a6d0cb250375367e2a683fe97e70b845f94be7886e10bc24e4bb3876e2b02293c15f17ce2eca291c5270a4616aa331c5490b56149c20041d988f20762323c3ab0cc6191a6bec3b70a1d306628e851b0b552c9e0648b2696eb117424b44fb89ba0e9427d40eb833a03aa2eac0ad0baa23f2075cb7501d50ec61d884e70cdb16ec2874591827a15142db83290c7217b433686a9194a30641ef855e80fb164427e407b80fa000403d4ba380962d9a0a0c42d086205140a083d1003a0d6a0f3cba31afa07b40f389d49b3b) (ReplayFast.packedGroup 6 0x366c0128017017a0edc0d681af146627ac4c68b1f04521c4247dc45d09a923b60348cac91cf02ac5ca44b9860e187a051c0a30972087a46ac16106062c5c46a867502a62d7a46ac161162e2fa463a48cf99c218446d140018002002c09748bb808207ac635861c892310ec21a849c891f1244210848e903700c447d401980322e622b1c0190ac5152600c85488af700642bd425f8032097a3f9c0191735132600c84c88fbf00646ad47b5803233e23c7c01917491e2600c8b828f0f0064675477f803232aa3bbc0191965083e00c820e8ee3006460d476d8032303a275c01909d515d600c85748ed700645ad44ed803213b23b3c01915c51d1600c8ae48dfb006456e402b803200aa222c01908891b860b9830b0da5110e2218435087e10ec37043318662331401d8b6a846305cc178858904061ce43a483070dfa1d14118873a8bf7041428b85fa8eb3162412781b1035a10ec0d787588463065c389823112490c860cd83208eb30aac69381870b3e0bba3a3c82b18b51d0e2d0850e8d8316cc3604737860628d227ec4df09f91c4e18188fe8d27026c349427d888609f2384c04116051c1622d87de8dff113c6d446f9833a35d21cec09b073906ae0ba8916801f06ac00746f580722cf2378c31f0f691b960c98b7e8d2735345a34671858a339a13ec54b04f918960f78c6c8c2f0adc31245678b6e335219ec1af0acd079619e89d513c207944a1458b835e16166bf89ea8acf1bc4519408793b628140f0808712a1058e0b18616864725f4113897085d301cc07342e7835a079a125c6e504961d1a168c2030e9905ce168838b0e6e05ca168c2d10ce205ca168c77b02e62cdc18083050e010a7e31a86150c7a0c54062819d0d660a840be42538b662bcc5dc86c884970adc15c86f482e71bdc0b98ad3035a07d405c858a82e72cdc0d881af02e6092c38b87290e96094c14f82e905a20b9c4ed42e9836206bc4ef82e783be247a14fc1b1035a06bc50282d11415094e5698b370e2e02e4129424b853e16141258173166e110c21a843f035a10ec39a872705d216cc507890d13c6077c191863d0c6a0b9c0cd86e0853f092c0b98b370dfe094e00f81ad002e283c38489e2849705cc2c48315036206b40d787230e221c5412585b30b0a1b2c507890d145628f4062819d0d82094c169863d0c6a05f46158135053e150c1598712841316243af875d09be0822174c7050e510b9e2c48315036206b40d78a0f145628f40df825304a20b4c3928c2b02fa150c697424b8e460bdc38a42098b621a4a0b9c1730e460b9c3a48589166e1d8c0d6858e82e70b9c59b8589035a05cc104824b05d2163c38042e98b122cdc0d7817304120b9c12581bf06061ca4174824507160b3c0d681af13b228241ba8a25167e2ba42ff838711f2288a174cb3706061ca40d788ec84971cec18186fc84131c5c18186f882e72cdc2c4824b041206fc0b98710849706c40d782e90ace0b9c39d87250e8a1bf40cb824a82e71c5c38e86f90b66065c0b9424b91fe092c5d64209835a275c0d78a07059e08245108373070a287c50e8b3f164a23e23a0c197175908260d68b37059e06c40d782e90ace281c4eb88ed0e521c4439886fb056a065c47f83c3124a00e422c8da104110b9e0d881ad035e0ba4173859f18391cde0d7822e8e1f007c0d6801711a91a4e3498bf0849712f4052824a8e13077c0f0808312cd161e05285868cf7135455542d5836206b409a829b05561c9214ec2d505360a7433d40eb8a860aca063c0c701d51c1617b87268de702ac18288fe89bb067426e46c185ee2bca2c4c737093706b40d785890d82007c0d68017010a1bcc21a81ad087607d424d46f7888610d421f843b1a551bce58281f90e311bc64c6822913d51b9e0a88c448ce306bc5fd4173835e091c12284bd014a05ca2c3c4bd1a8516160d78d2c8b0716142c385828c53080c26f8b4b09f1162e00b801f010915fe22d8d7889af11e40f98b54896f0fbc5ef447185d60b9c25b8c8a888313a440d443388b611344f843c38b662c8c19143c1832e0654369439d847a2fca1cdc3b91a810e4e0de81f48673137c19c433f8156080c4be433d919e22ea19dc6290c010ce60de825680530c3c0b087f2804300d423840198efe1ddc37884410866150419e876b0a6a008456880290672006419f837f0735008626b86710de211042198541067a1dac3bb85350dce2b2c1ce858b072616bc20b833b067e15fc35a85fd0a8e0084469874080431bc40108019081a0f041e183b901091b9e49a84191255162e378833906760cfc2c584191585135e22084330a821dac3bb853509ae0bc43ac86f30ed61ddc29a833d088210cc2a086f1063e1b9c55646f386760cfc4698419078119c62b5877089af1bc4473823513fd0e76679876b0eee0e741e0c76b067a1ddc0148019067e0f0429a87890dee1e3c09989cf0e1d0f063b5833d088210cc2a080290672006419f839b95722b3c1ee8133138d0cf63b583a3088210cc2a0877715160f046b2833d07360e44379439b87ba00a400c833b0266273219ec7770efe16bc19d8d65088210cc2a0833f158e2a2c1c8892f07460cf41ce87710ece1c143b6839b0a8a135c33843c1888210cc2a0877706720cfc1e08d1115790f0619c8441086615041e0833d07460cec55a87770de7)) (q (ReplayFast.packedGroup 6 0x9e60b9802b03b6059413c84708b97026c10d8173008601fc3c3847104e600aa2dec10f005516b6600830c8b3b28dc549458793d626341198a5c8b0306140c780f88497092c3b086eb057e1cea2bac493005115c602e83b5010914762cc85a50a19141e11e829287d7007463443c7820e19441f583c70bc91386270805d01091406378880e86570c2c19544e1856211d424b42f985f229fa267c459198113266048a52892311545838b0b036d110e01c85d7007202b221dc2b90fb908a611b82288813301402d86ac8407138c1014229812208a21fbc3910ba90f0618b85bd1971059e0b3816500550ed605c8d2286df1714247436987ee2f5a1b1c3b515d90cfe1bb839e842f085c0b38bb7000d0cf61f38ba6864b11e426b85030aea11142a585aa8577116401e8c3105761a8c3048cc085cf0b9c192815502a2269a192c94502a62502173c9ad12990b562a082d10a36147428085070b550b464de8540856711540da42a1832e0bd41928b62853f0e4402b85d307510a6e476835a840b112c102853c84d710941b1425380be07cc5c24231909e2f52114cb010072213a104c03311ad0816340869c8407131c28641bf840a17020b8c237190903ae019805503c201e2073c15316750326258823f09a9020e0418818817b066c30b8c27027606f42428d050ce1021e267876b0af6143424984c88107353c4074029898e13342224025980220aa00fc47308c232741ad401783ee022a007c1bf0b120a840b981ad0106003c18583090eaa1d2c2d9802902e60bc40d881ad0cde1d3c3748753027a102403982c1173d003e043800f037e0a840ee80c9003e10d421f81af002e00940528229155613541d7833d01c60a7a012c00f037e00940d681af002e02f44b8897903be316a014c58f0e71003e041858905420314064838f02e60bc40d881af0d8e1cd43938731060e104c37d829b0e521c4c0b085b304a600a405380a9154218f431b86330d3e2bac58b87370b960f7c28a8a27001e09aa041c1bf0b120a8401281af002e039c07580bd067e020c0398442810706fc00b81dd003e06b40418d8081d7039c0df8589035a06bc37d8203140a276c0ef8a2881cf06fc2c482a1018a05cc178830b053603ac386870104a618f42f0817101ce02946a184bd09a21c2c26f8d6f090a0b9a0b8c0730dbd03ae150817306160a6c0df8589018a03ac1188209014a05c42f885df01ce01cc375420981d6350c25e8173061608c40df82f1035a1344104848503cd03ae0df81dd086a10ec0758d43122a0b9a075c15f054205cc06482f1014a090c15980eb0f222bbc2d6859c856702940af817305e216cc2ce42a182e60bc436e82a10dc20c242d982530da21b2431e8637032e17cc34f8581097a341c6a142a1810e1b740b982f10b1200940d780170d9a080c36883070db21b2405e86d30ad628043a04087837e077400f81ad035e005c043429f8106250a14dc19d032a1c02075c15f033a1624062817305e20c540d881ad09be16e45bc863d0c6a185431686b316661e342098b190ae205f414e85fd026a03ac3a4423182e60c2c3b141bf8e1e1c62074c4091715032606480e90ee50326381877b0daa0a843b281bf02e60bc40648309046218f412982a10ead08c60ca817305e217cc11887290eba02ac5b942318e2202ac389876e81931b54064858909c206540ba817305e206c40d6830d0eae1d342d9825302be26fc31e863518ce1694615813505660a7a0dfc1bf01920e8c26884910a1506fe36a80c9004e007c0128017017a1cac1688703004a10fc1b48589018a05d40d8801f035a10ec0d78195015625f44c0897913160e444c4835f0cde08c40df829b0e2e1c8c014871c85a31cbc38387850eb61bcc3c142a181d219dc3b940e981921b541d2876481930a842c480e9018a0b5406484df02e60bc4380870d1b3230a425e84c1014a350c37d42a185aa03240b9830b09e210d4012843f035e005c05e867b0df503a636480c98b120b5426f85e301d21b5c36882d10d9a1b742d8836f02be1624064841702e60bc40d881ad07821b4c193863d0c6a319c30a8c2b026a095c2a182a105661b3a168c58917021b72074c2d50bc6161c0ca8589018a1adc07485dd0c2a2ccc2c482d10ded1ade013801f004a005c055872a8b0f05cc185875702e60b541788589018a137c6cc85871851178e3bd82d502e6178c18486b68bc7162416a84df018a178c36586f68d6f16c40b982f10b121b64366856b09822c5435b46cb861205ca1b7c31f0dc10a7e14f873e85ab0b543c8878b0db61c2c0ca8589018a05cc17881610ad60dbc3af85b30e262eb447380a5097a350c399436f82e60bc42c4830b060e1ccc3a880ab16f62c6c31842d5835a0b541b78d9b11c61b2a1b7c67705aa1c541b786cc8e2b1b241e086d30dba05cc1788025035e005c11280bd0db20edc2b5897f17591c462c480c5062a10d421f87310df61cd43978729082615ac0b08195177213842d980290c6a04d42fe8543053e1e3c39242d58e2219dc012801706de02f41db8589018a06c40d681af035628545198a3f13d6263411487310df61cd439482d5032a00a21b7c1dd035e08941db84d1146627ac1b78a928e2319dc0b981ad1b361c44184871511c70edc58f47158b12031438a87230e2e238c0528d5e8e23) (q (ReplayFast.packedGroup 6 0x1dda171c3bb1a46022410e809f064a0b8c274880a864b027c6018225004a0b8c2748d3718b50b8e04483ec84c727ac50a81df1495022607984af064a03cc112830d01120ddc13180f30a0a349427f850308ba027c5b08b5d17b211d45e6852884c703cc192809f04c62fe2044c225061a03cc281809f008603c418c808916c22bdc1718cb88a5303cc282809f004a12e65148a4b141a29241918a46864b03cc19284af8a062c72192c0f30a0a348c07b809f064a2dc412984af0b3e0ac43a344af81e6141404f85030b021b52192c0f308ba12c40d7809f0a0a03dc2c084ff044a0c3419282bd96ca0af2079c3bb01e6142a03ac03300e912ae01881e885df09b417743c1970e27521d4c64719890dee020846f03c6028217fc44f00660bfa0f4c1e906f50e8616d830c873f24a4257439d82ce0c3219fc42d0872150217fc1ef1699067e1c883a90cae270a079c2ff070e0e7c4f9809f07760cfc5b880f308f2067c1ce8226833f067c031439d873a03cc19f8b71013e33841d08b5d088e094c17f839f09e2036c1e086470d5510ee16382c111450f064a3895306ea25241c8889910720b0c45640f3873e03cc4f9432389560c8a079c2ff073e24041ce833f077618644ed89d5094e03cc34b819f0782139c1ba89e906460be46698ca6864702541c88c97179d03ce04f833f077614741918d25056203ca1cfc39f067e2dc404f8479077610ea1cfc4b9073e0cfc06d82270afe286a25cc33f16e212e41298d8489730cfc6c2832305fe0cfc04f811301e2300c56c8ccd15ee12e40b444af98061fca191c2ff00860cfc04f83bb199e0c8c415850d0b4a1ae221dc1a100c50e7e278833f073a036c11380410c8e2ca21cec33f0776161219fc09f05fe2f9c11289a119150c8e17f809f16e2094c02185990d7203ca17fc22507762aac04f89a1057b03dc5f38c03043d09e652189e1046a294a113c8bf14e5044e482891d04562402079c82b199d027e04f81f5022603cc0ee83bb044e08ce30f825e844f29744f18957006608cc06d84f106e20e7c52d8da3053e2962089cd21013f027c1dd82270a160e2434e80f101e6187c11281f702260bfc1bb839f1b460bcc52e89e314ae28ac52d8adb14b1044e089827885231b443f5843b0fa508ce3618a56844f08cc04f81f316ca2fe41dd80f303ba0af41488905044e2402148c4ff0a0603c40b980b10aea1b3c14842bd871229744f18a0f14ae18742ff85c3057a334c1bb8a59179e296a15ec33f074108ce0f98b65013e03cc11285cb045d027e07983bb044a08e4116809f057a12c46918173073a07dc0e281cd176209ec014409f83e62d9404f422d97f60c8c119822d13b50af61dd858101e608e40b982bd0b2e1684257869d15c2124c2228c190a520a3215ec9a10776160403f82bd03ee16ec69a42bd877603cc2c0823902e6125457c8c23098e15242064277844a0af42d6424b9486260c11989e0847308e44f18985046e298a079c24b03fe092c13b80f316e2089468c81f5037a000c1dd8bdb0dd6140c27f85730a4a15d2375c277049607d460080a501e6333c37581cb0da21b7a375c24b03ea124c0798b7103b60eec69284950f021694271878e849709dc0768cff04951ade4f786c314dd19ee4f086c31489092e60080f316e209dc07680f1044a333c3c085a50d6e02c437e8d1d049509de690827707761a7465f80f30b5a02045b8892303ee16ec65081a10a1e19ec06585a50efd1b4644082b7058a222a2d6c90517fa23aa13bc08104ee03cc5b88225092a124c1298c0118b6308c65084c70b5a10343688cf504951ba6226844914e509de55580f384ee0e2c07946db807e269213bc9a101e612c41128276873b0abc36c85990b4a2b8213bcd0f194103ce68686db16ca089424a86e901e60e7404d81c7039206bc1dd8b0d17b634942cc85ad04320b6c22280b704ed03ce0f980f28dd3348436d8b6503e63432370c455155d1b7e3f687dd0f721c4c3f346db8db6343236ec0f10d9d1b6e36e8225014630bc36d8d548dbb089469086db968e1e0236cc369055d1b5e2928c19051d1b5665c8b608da72eac1c645eb87ce17aa368c44517221dc2131c0cf08ba317c5ae82628d9f03b408586fc8d9b115c22d8a3914051b2e23c8da4825b053c09646c984da0c32363c25b03e91ade1868b471aa514262b18509022911c623b8d9e831b169c0c683fe84ef11c413b457397f215d42d684bb8ae60bba21fc59f09760da2139c0b100560c340b28272886b10fc21a84d48d632bfc5ef469d8b2e1d0a33dcb531b4919be2a386b08be331840c18d0f086e36922f2c44f0255178e1b485aa8a9f167c16f82ae84e709cc177454d895e15cc22244d7978a15342224471851235aa1f6c5bb1af90da62a7854b088901a6034836885ff05cc3c382ec855306f40018525055212b4222425f84be11c4407425f86020bfc40c411389d232dc021825f063a05cc1f68b6d02ca1d9c08984d705d6165c28745dd998e0bfc18087fa85233064292829084431174258850503e60c94601822084ff09fc22245d788da0282238c305114902862268920813f13fc5fb84b1013e0284238437b80aa11bc1bd45d591a2125a13cc04300be322c04d843704f2086a2e9c8710f9e0b1443b433f867e334a238c173092611742818bc30889) (ReplayFast.packedGroup 6 0xf1424c850309fe117459b84ab01110f162af8567166e305c2ee8a611362297c1e28a428acf153c2afc22f011a08e22a7c29308be2b2207ac37f01e90276273802517ca0ebc04e45419b22250a29fc9eb12ba07ac525453b9686292a299ccf506ae32c423f82b080d30ab403482aa8a532e9c4a1444188822912293c01b02d22b52291c369055913b64b18943046e24ea272c7e909821fb226bc10b0d0d135629f84230a75120656a8b8480cf2bd456f83f907f6120403344c3819e343a0c7c43d031d12ce42183030ff112be0f181b485cb12bc5284019865e00641c3808b004a006424f808f008624a417243c18782286a09fc31b19ee04fa21fc5a5087d12be27a8a5289570c6c64a4441974e278221ac3e3135d028e11280a2881313d44f943ed96fa12ba118c04104610f162ad81530f810dde18d85e285bf23e411881b2808f01040234019811610241978019011e2e8213fc30b049909ce14986c9051d09be01d83ec846300e401e896c8147028c55540078312001a0f3c303111d075e52289af07ba29320c7c43109a9016e16f885480330cbc00c4047807625c200cc08b01b60064023882b044a11044c189e10072127c528823101220dcc52440478032089404584d309960ee43568d2300b6032c1bb81b104de00ac023849b011f027c4ee40198116036c22080190d5a016c06580cf0932365c0478bf703ae20ac51481e713061bd44f0408f81b612646cb86ad00b6032c0678bf703ae08b404783c503ce09fa00cc08b031e100c220806f05e20ee43568d2300b6032c06784350932365c0eb8bf703ce00643a3881d04e604ec3de401980320aaa13ec25318ba299c5348a1114d60c8c51640e98b6e03a20c7c441093e0e1404584ab1056293c56c81a107661ab41dc8d470312062c0c78599080e0ffc1fe827d053512ae2558a4f14de2a7463289ee895712ac67a84068957022c1d98da317da101a192c3690649126e5228c5d13c10066136827100320c32220c025011503a616280e8873f066c1cf443b84b217c2110c2210ae910162db855e87a315443c44217893613b20efc1df1211034e0698216805300a4110c221001d0ef60ca8aa086cb0e941b243bb894e130a1d0c3df124d0e7e202859086f708dc31f436385fa149a119cd1d0ed9047646d8d8b023908561198b7682cb059410a425393ce27a44ea89eb0646276a0abc82b199e094c4104025877a00945cb802509a2055c0128c2f017200941de85bb06c61e0465080cb0966359a1bbc6d9035a0aaa0e7c1cf0a210c9668e87f28643345422242f5919a1fb416288a485db148c1fe42eb88aa2c4a10ac173042a0bb2056c0ad0d1a2c1a0efc00303be240213fc27f105e0c0c17a883284ff1fec3fa87f6842b085413f82ea858f16a419242c38e8a0ff215ac2f5112d045604086fd0e8a0454200427d88720f42110c0250172357a0abc3bb1a8200964d08c01004a055c1dd82c3184606842dd840d1712056c0e68593058e08843e2885b0ffe215c39e8848844300942dd82c31802055c611840d077606845c4815b039a164c1638485064208840cd827d11e2159a13ec8510ffa34c442642218f9a1f0c3d9866f0f9107364438afe82b72adc6698b9282af0eec0ab81ad0a16056c15a81cd005208846928d128443142c0ab81ad02b60ad40e680290396020413e80b11a46344a0adc69d0a16055c0de8c01004a056c07b8bdb17f21f1c42a886510c6212c30b82f105ee0bb4429415b82ae0ad403f8d3d0cd9055e1dd81f718020884012881f0f7a20944118321058600946008221103e0b140cd821d09e2036c506832914a218e42f686a902b60ac40ab881c82b704d46948d2482af0b140cd813b0abe056c0ab853309550b06138876a857b135c2d542b5804a088441042539096211c2c78854844308840ee82530b4a139427482b5077a0684692806305610ad61dd825309d2077411085a514da0ad402186b8856b094c0ee82211a461102129c253077624cc07b42538cda0ad44d08252856b0eec11081dd15360af428e82b500860e7a15ac2bd0a3a0ad411042bd8cda08840ee8a9b17ce11741b48c03057a010c3f942bd8442077454d8be706d20ad669182b0811f29844c289e31456023c15e422184420094600885484430eec0ee8025056a0c7c4d085bb03aa308c2018d8300de0b7c11042b585820ad43e142c7858e21a2190c5b70b6621b2171c13d17390b7e432830310010b1e42c87cb100a05dc43642c38806308a15ec039046109ce40f88230ce21ef2119c23310b20b043e5423385860b1c3e2422190aa212c13987c681e7219442a88010e26217a04fc43b0fba0b0c3f5402586ee348404f80250465027e0798025045a09dc0b9809f044a0eec16f84ff04420af216fc02501e613c453082df14b20b8c23689e3130a00e405081ed04950b7e01280f3077613c406d8a6114ba278c16f82e3870a295a16fc8f706f6191450786611216368a139c13b064107460858132804b0b8c01280f3099a131c1dd809f044a30042a783690a52150436c82b103a20e8416f80f7016e09ca16fc2df1671153e3ac830c8a83111468985298f6a35a2177c30d0a9e0bba044cc190a81009604f802505c6022465a8c110cf512be3318d9f08890fb601f896885c70b8c1bbc38b01e50c963ef802b022a))))) (q (q (q (ReplayFast.packedGroup 6 0x267c06583b319a630bc00c81f300fe020401286210056008c01286210cb21abc4cf80cb1a460ecc5c6845d16ea11d405884010236045414740b1933e032c1928d23197e0f2c197811d081a27242bf8d868047009c4cf80cb0032020403f80250c4200ac0f9802307661abc6698c2f1a46158c08782ab016209245ba84750802267c065832f081a0a446c340b1933e032c1d9802511f62e32013c0b10032009401386210df9009e076802300320cbc0d0807f0102009c1c580b9027e08bc089839d061a042c67b84bb065a0a3a09fc01901da01fc0d080a5070e142405c81f3027e0cbc01286590b2604542c088a70632042a08ac45f05a1008e0d0801903e606bc2e5816501da008c03f85dd063a196c62685a50b3604542068d468bbb059405c80250d5e322a0b2c019035e172c04085dd03422cc4011845d17ee2bc464385e30962008c5788bf7035e15340b245e3867e363a2eec3b30b9f30bc36945cb81021dc437e809b133d16f604581568b5b00e40db45ab80661f5a26dc6c314e10e5e3d6879d0f321ea426d87b0817b1e8c3d087a7017a1e5212ac971127607bc4c84131872e04c412a45a9902e228c46287131199169e54889eb12ba189453c45a18a6a0b3a2cfc4190e59165e23781c28b231f544c3458f894e2cd218cc319061a32022c0c86b10ae219c38988028aff226c44282b9116d15de42e884b10aa218c400866f10c915d636689fa8ae700d464440838106290a2b3c6e113e611244f843e394d60f8c5474433886627942278a708abf07145f542e185c2261a294c52912b1156e4ac80e3130d022623180888a971e4c3db43e387c626d2111ca9113d607b452541658046059411140eb82a203aa246c5d1001601e21c1c44f07061232257c44f095d0e7e162839e8877062421d41b1836216f22a4c00f004a1c7a14ec311053914260138508878f0f641e342d588be0b52073c3e301cd136e0cd88d489b3136426d842a8a6727ac293c6c314d5148e0e28cf489bb10e42a58d26859b166416644b986d21e3a255c3f907f616646774499893200dc01e8976893326ac01c896e841f071c10743c59b4618441e24487802a33c21bbc3770e0a27f422589f888e7269436189b286b334cc6a882c2842f085c631425b934a23bc4d94217965a085a06ac9cb01aa035c1ac4217842e368c2168cec81b332144a1406580ca0362107c25b041d11c628b8980889b038c2e743c998ba29d21e2cbdf15ea318a1e1c3ef07a50bf66428a66859f27d46428a74842f2cb46d182171a72097215ac1bd0005079e4f58a9103de2572041c083056a079c16782fd01050eee61b84d487530bdc1e1407d80fa27421bbc70508b2113c55f435d8f62232c1d288ae856b0ad445243458fc620ec03987aa85df00446d542cd8b3e16942d382bc82e3294c52289e102e2260a160ca1100b2299a15fc90f0d86240213cc01519b1050669d8be4814305040fe80a084bf0afc43e40a1859a0284012800f099a0cbc415827905820bba0b4c3c905360d6c00d816881430d140a080a080b7097c02d434587160b36685814183ea0b340a0832f08ba13fc177c82b063616ec012800f098e09e41bb852504da15da166c1410a0a0bbc5b084f1067e14ec16642ef87160502166ca45149629544c18457075105060a082cd076e0bba19dc19d184d0bbe2dd8aed0da609220a0c1f5076e0504166840d19ea16ec286847302822dbc2068aed0a3a009400780b301761d141778d510d0e100400e8cae85df2704681828f003a046c55b8400859b0cec2498495059a0cbc2dd83b705de0a4219dc2cd065e0504415832199ea1032177c025001e080c28e8320859b16ec27883b705de2bb43698a45059a294a177c3b70b7607942868b0d168e29144f08ccf19090ade45287ed056e2232176c96b01c626d2170c6c312e10ac632183448143365427882b101410b364aa8983077628a2158ca45141a2b1452842a9916e1f8c162889a814302844cc4279804a003c41584c70a45028649e8997006a25ec23789990142265a0a0cd0b02820cbc04741418b760edc577851d04f2293c0a0840684f3055c68f89be845b11c4222854905d9074e22a81d30375085660c832c839f0a3463f82928347129438d418586ba068a0bfc01d0a4d055e0bf8157182e20820bfc49f004a0cbc0ab8695042a25520b9c2cd067606e20abc18502fe05cc0ab84bd065e0bc41db83b9075a305c3cf88351072137441f418582fe055c1c5832f070a03dc0478a5112aa260c5228a4b01c611343cf87af090e0ea20bfc157065e05cc22e849f18be2d845ae85bb0a0a2f6423a841f030206141588cb9061a20ac1b982e10971055e0ab832f011e13220abc17302ae073c04d832f02ae023c0bf822d1682305c3df422d87722f920bfca5314a2142c52584f5182e20fa0abc32f093e2f9c01285bb076e2ea4586841f19162e140bf8156839f305c4dc8a2f1b0a073c667417f82fe06041774173966e08b40b982a9166e09e460b8389011e1efc4208a4f13c229142058ba684f32cdc04782788553009424f424b9b4614ca116c08f049505ce59b8173182e17745308a5f12ae290c0e7c55b02aa1f020b9c3c5166e12ac0b9849908ba140c28284ff083e060c1c5855f045a092c263882b1a66022410f828d0cf2073c154455f8526) (ReplayFast.packedGroup 6 0x97401186c684a7115434d41d198de00cc27d40038006074211dc00304c108be00184d682d3000c0b44215800608520bfc00302fd08ae0018cf68437000c56a41f980060b520f4c003053507960018bca83c3000c25641bf800634ea0d4c0031b49067e0018af68217000c0854191800606420c5c9c10659056e001815b080206446b0835a82b7062c6ac410d833628ea077c10d01de0e2c07b87ab12760e1440880ab0a8104364b180ef12ba1f8c25e8769117222cc408856b021a24ec07b87ab01be029c0ad836d12b61aec4a1415b927605840c988dd11b2256435f838d06c2104433a85f7026e04e4198410d902222cc45c80a50e260cbc44d40ef86fe258c40888b907460ee41db83ad0f5622d445481950d8a13042ef885d0c762ee441b889a81a304345df8684819b114c307861a816f314c2ff40638a2a0f7c08388e880972a442368a78805b0094112802d09861abc112802d098610dc06780ed01de032c0c18189014a012c4f589f313e213d422480d11692018c076894313e2033406580db13aa07a405b803103622692068c0cb019e0334112815b0402034401282f1033e08ec0fc8613104e2034422404b80ee032c06780ed019a0894016815b01de036c025896312c2257427a819f129e122c3418665075501de22a844f1545012e112802d098610dc07680ef030601dc0d4804b00aa018c50d404b809601da0d4c22501da03bc06d81a9033e35e450a41a989ea032c06780cd044a056c012819f03f220fa0cfc4c3086e060c031c1ff00c501de06580cf01da0334112802d02b6130c21b821b01a22a8c11a8a6105b601dc02b805514fa28641af8aff0875056e0ee8911160901de06d8b108097036c6bd402d81da033c07780db014a16146c2843f02b628bc0258ce105f2015c0cf803303de113c17f807709ee13d42e686530b8600b454488f706e2089a0cfc0ed1b0a10fc067804b19c20be402b833301de06b42c2815b145e009406d89f313b613d422481a9033e27a41b880b7044e1dc401a86ab10ea03fc0df8642809703b46c280ef0b0a056c517843f045e009406d8b050782069c237805503c227cc4ed8d3f09ea112423484a7044e1c842a481e90cfe012c215877100622694141811113be14644f641e181b6113c6bc415b800610fc0768d8501de161406880cf0306062406d8481078201540f2815b05f20dc4129803303c201dc2e685c3179e28c41158a8883cb000c0768d85087e033c0c181890902033406880db044e079455b8a1307e510fe07681ff016e03b46c280cd01a2036c23f822706e211840fa8003019e032c0c18189035a1b2c21f877e88ff07741f98057156e0be21f9cd3f19a2116c4f943cf986a10c41e742bf910632920efc0a70b81059622c83f281eb03d43cd854a8007242415f891b03be000c0de8165185e07d215fc485000606f40fb816483bf077c15f446387de324221ec55703e223d221cc99301c62a4a158c5c10561095e26f825687fb10341978aff05210fee1a6842d18ad0fce01e84cf187e1234303434183d630fa03acc3f001601d20d7c57d0db9018e0d7806285a716ec577413f868204fa040c025010105a621c8168853b0b4c14e43ed804613821accdad06b106360c683ec828315f40a04245804a093404082448727143c044850c848316d42d888cc81eb064c0ca81970f2d020625881a10102090426180f484830e6c040c3930032020411f82411b1d0e4e25884c319fd0df61f980d486a336240ff424186a231f42318bdd125a146c2908439048200642318bdd00fe02040ed82af06fe15c21a8c24100460c92120c463048226da051c0a307190c6e1fe83fb08fe0d6a18bc1dd00310c36206841e83fb005c0fe42bd851e3144625427787120df2110c15503d616aa086c44f09ea04341bd40898716009413b808902660e4c0014133808a121c099408989fe140c1a88221057a13fc281808905190af621e84d1025613fc281849308ba0094007830d0a9a0af4206430d8cee0c3213bc4d10256100c2928317063609dc2bb45258a0613fc36b822086a31494110426b8c9e170c02b839104d60d42130cb2f04c214e40ed45959a662f920a1c143055515f60ef8387057d0ad60248133090e008c07880ed09ae0ad4192450598d213e602f832489cb121c34344dd9a36117c28f876a85f7009427287c6835f033c0d742b98b762d3a0bacb8102ea13042da84df05f615b415c85530c510ae62b685b518561a4435a84f90aae15f2138c27109b908b628a8c92830b16e418782b90a8e165437c412b8ac6077409585050a0613fc20f8181030a08841c286630b0106162828503083e06042b18493025613fc22e8025001e131c1b9822d0309160620386b68ac7134401285bc825714142818c8c80e3002c038812a8a73124c0ff450985ae11e40f2412d83d604b227ec45f092d12ee0f589a288eb127c5ae80a08797116401981eb03710e5647a8c9b120631041ca8c7a805f1764017437d86fa142a1cec02516ba022c050432583ee006218ec24b11a50c6601c803312750b5e0ee8019182d0b4622c8539037109be00c815680fb0b1403e41af803203ea0b2c317063620aa09fc23104dd047661d85c91059045616b8bb8822735b427e410f932e32144b940b193d62e9c535402783ba2f1a011c3b9004e)) (q (ReplayFast.packedGroup 6 0x192c5358cbd12b900060008a15147e04140ee895d029e07fc4f5800308f2028c535845b187e0f9c27e8a94814707fc0008a1508f211840514001947e04140ee829700022574018814f00aa046c6514001947e06f40ee81f713d630bc14b8105023e29ac30e85ff0c0e182c07e85e900b204241348a79151a109c47081c3151e0f8c0a9800082ff117409640ed8dfa03b4115416980be035c5ac4145828a2dd2015c02b003a07640ee847908821184096402b82b600545b389af00562aa206bc0d71709056e23c80ba828f10dc217812c828b320c24f4079807a2c3c03c414380ae31e2092c037024a077a017c237005d050622e81fe825b1274051c003092d0276051809c8237182c07e88df17e9045e4fa88ef14e9035e2dd812b076e2c32068c15f02fa18c416c40bd83de034205dc4fd00062dba017c0e308aa16b45898607001200ba056caa70aae2a8a051c7d1058a097a04ec87f112102660fb8c9903fd02360e581428113000c2854087894a0cd4225846f034e10ac2ff84ae80db129419a81b704a614c42ff405d952207c44ae4027949625744da8a6b025a2a3200fc3af1b46000c01281fc8037368c0fe400380da007c04485bb05a6000c00983b704062e32001c0270036000c044805c80db009c00d80030112012402ec3b70a3a0d64203401f988e006e013805d080e0edc00185bb083e060424a8089004a003c169820307260634657801f00362e3202ec3810112000c2498027070e0294012800f03ba147420382d3158216ec20f81450726060426e83ff0e5a3324294847302a21b7a013c0270006022454f84f103ba27bc1c3898f06f612941b68a84804f000c0ee86b680230d1431a400380221254044849303ba009400785bb05a6106420d8b0d0726147430c876b037201740018ab706ae0fbc0f48169175214b408b82dd048d000e0ee808900220b4c20c85bb161a0e4c0dc805d014a000c40888b911661c4c33b889a800710642dd802700220774249808905a6106c5868393037201740528495004a003c3b58087030e062404c808d0cee03cc05d82c700da05fc0018cde811b061c1128b470282089c361847307ce27d2043c4190b760774169841b161a01741ba8025010e08945d4827903ca103434383f108f9021e0528025001e16ec1c9876b09c619dc20080f3035202cc13e869304ea12d202ec0a30da6092442e88630b422192008c05d010e311c013849501120774278838706f20db45738011156e023404e82ed015a167407189711312115402b8c790a7502b605680e31506068c4f540ad9316068c4b8409d92b6129449d837b12850236013893701120774278808d09da02b4252809d128e0dec49f40ad804e256a04ec49112720fdc4a5408d804e24dc0ee84f1011a279c4c48a77046e1154056408d80ae02344f4898b046e0baa046c4a5053e26341bd89ea810f311c0138495011207742788087070e0de41b68ae7126e004455b896314fe02345494087870e021a046c29f1511021e1bc843912c5017604482d2804f00940468c6900ba022466583b7004e147410a8493001e16ec1698087013a0a4c14783090a56103420d815a813b0094272408d81120edc013824901120b4c2e7402783e60c8410a8025199602340138be50525009e04682150526023446880890472164c013408d85e20edc2018485013a19dc012808d017902760128043011207cc264809d03062ffc148409d8a2230bc0514097948a278452a833d135d0236425886306762152015c11b051d000e0018089012e00ac024832f05a60a446a8831d081900ae001808d012e0274044802b0499027633b8c0c812f0234013cc47004d02360448025044a025c264808d199d025e0018097009235c41fe40978006022411c802b85060ff2001c089000600ac60384c90472101c66e832f052100ae6238003011207740b88677181a0a440448003049a089462381dd19ba101c6b94003833e12540f98089000606040c180970056026c11d8bed15fe092c04e8283156500ae0248025001e00ac088831b05860b341d78db2812f01240448025001e006c035856507021472001c04903e6124c04b81890005025e0248025001e086c06b8097013606fc0a3823a81af086c3a281b10056064457f81110352035c18d419f988e02240ee8025080e22c46b98225011a26e2021c00f0086332c6728353033e0fac01542159866117c1ce85bb037208520fcc36d150506e60fc81b903ea30bc1b341f98372139c196851b08be313c46d849303ba051423d840714f62a5c50b8a410c1a293a0dcc4e7065a146c22f8c4f03f202240ee81f31b4610441fc8407153e29ec4f7895f08aa015c01981b913ee181c654864b17462ca4537441188be13a4472840106ce34f40088c8e88030f44206436788be236c0ee83fd0cf50b36166836706350fce4ac8343128506ae127858909d506160d58184853b06ac14e43c1835612821d5c1ab15610dc60d58c2a86bf06ac2fc417d835605f21a2c1ab0b8d0cc60d5867c85ff06ac2fe404180821b6c4f24041808200f44d942d580ba2fba077c34501dd06ae16a81aa85f31ac410b42db80462ef216ac41708260eb4455429b88ae32ec55d8645084e1a02130c55709122f4207dc30b052500b601680fa84bb13041808698819f033c0e28cfd0cb6) (ReplayFast.packedGroup 6 0x156024801504fd014e0248015049a0c2c0248015009a014c04f8ba080a7012400a824d061209fc1248201009a047c0b887bf0ff2210c41880550f360d8a01bc0d70141005600a845d008a00dc0258d9c806f0054022804d006d0056024804d008a08940298c1703fe0154170879f06fe00542ad80e301b10156195808e80a7305c5e34051828e241a025c00303fd00de22e8474803b045c12d801d13e623bc539401d803a23bc3398a69016e261a00ec97113d2279432a834a802313e4671400d846225d401b89a8801316cc3118a34800b0dbc3444001800a2a540068467069a000454780111522257400a89b502a2079c00489eb089e001454a800d050a0e1c52e8587131a01e456b816b00e100264f5801d00222a440028a95001a119c00a89b500022a3c4898a3f020a015450a81ad009625740f3807502a231bc2f283d903a217fc3038a8d14f22ba407e85d1070e147c2418ce115be206c03d898d088a093c14a800900a601440ca80ab02d6128c103826704d215bc068407593d600445488015136a0004547895d03ce1b9a02ac015136a0044548803d03c6190430385d100022a3c02580eb12b9007600e804b800a2a54619800c803b07fc008c00d002230bc4ae40118022000c0028a95001a119c0378d9c802300544da800d185e2574018800102ae08945478a4b13d614fc61286070ba219745908a78801b00544da8001151e00340a98a4a801b27ac0028a950306117c0068015136a29ac01f800107c62a3c52580110bce04bc32880ff098a2a32008c6050c3a07740b48262801b000400a895d07c629ac4f5862f149500160028015136a000454783e5016200544da8a4b13d6000454783e5000a29ac317831712b900160088005185e088a002c015136a27ac01e8001151e292c0a984590ab20e84546852f051e09941f28913099e05cc61f85ff0c0e1814006810302022ba42f4868f0c56001426a853d059604540cb8bb90852144c14a86390c7a0af4313817d14660a9c128820a802300544da8001151e292c0a9855913d6116401e83e51226257429f807507960d040b986070c0a040c080819d070e17a4347898d000a135406e8011177100560258385002a088c00e89eb1522113c0008a8f1526015454a8555010a28fc61886a30c121a146378829131a25742c58b2b0b0a006452e809b035e327a042c001151e00545488055152a15545498223003a27ac1418a5d165615e41dd82b280ab3124025401d803a012e00a8182803b00745468c3508622d5a00ec001151e0f5c025401580022a3c00a8a8d00aa0f5400e4055802a2a344f58001151e292c0438a950a2a11642ac80850a7a25743508c2f0c960152043c9eb149600545468001151e0a1c51f808714d6047453c862f05b62572043c45f1869021622c855918720f2a025cc491529005600a801d988e29aa00acc2d152a27ac0008a8f07c22e9c0ee80190a7d00060008015188e29ac00e866713d5009e1778c3c8003012c4ae8027136a0074525800107a60fbc53c8057029e27ac04288bb14d50216025801d03fe07d423c89eb004e26d4525800107a60fbc53c895d070a02ec370814280db07fc001805d88be367200ec04b12ba009c02e8015003a29e402b833303162a540368c47174626d41c2898d09320db44f58a930b3a246454181a5045217fc3038091024a02ba036c05d14d6009c00a818b152a0f9c4da89c116ad00761f78c3d003a27045a8401580ba009c548806d136a02141f783d3147e27ac00a8a9507ce145c53584b7070a0e1c1b68a15152616740438a82802b012c4ae8a9113d6009c637860708c600545d780a2810b01b402e89b5152227ac22781a50096079c4ae8a7900ae0ccc0188027077e244c63785a703a217fc30386010332048c0a485c30ba217142e083950182024c048835e80db2a44013804b12ba27ac0f380331496061c535804d079e29e408380638aae33ea02ec063136a01b402e804d152227ac5258085020f2ebc54a4085889e009c025895d0796155c30286010d1e1714618843d147e0f0c53c406d80c626d4623806c80c7012c4ae87e3029e292a02ac82d14d5009e5468027152a01544da80850bfe19a4031408593d6009c54a804b12ba0f2c5254055951a009c0428055142a2a4454a89eb08b2012c4ae8a4b030e07fc1e58a6b0c02171421e8a7906da233a02ac04b03ce2a4454a89eb08b2257401981a50a2a0cdc489846f00aa292c1e5855704c217fc16884d90b62182c21585970ad212fc14c83c0810b2a340138a95188e29ac1ed806d809614fc058402794962a3402589eb0a7e009c4da806d188e29ac1438a3f0c3a17fc07e8109052e056c50a406d830e31245354027809625744f580330a7e292c546811f020e053c013805f070e2a440ff898d0dfe17942ff860702d603f42e88a5d18f60a1453c8a3f02120db414b88cf14290176025805c80bf0cfc05d404b831230bc0c48c33152a27ac22c805f136a00f40d28a4b1522088c37f85570c0a1a3c1168a8d069a0fec232804b15260e1c1b6859d150601b415d8d49147d017e02f8023030e29ac60a8a9313d6036c15a898d045207e202fc045010a017c0c48c470649062600c89eb03ba149a0c3c2230d8627aa0c1c2230a650176525805d016104b62ab829a823711dc09640a39522))) (q (q (ReplayFast.packedGroup 6 0x7ac4ac40058772001407b83b90342008c00280a507160cbc01680f281170c4407f4089870230cc20c800501160774665837f11ca0224483821f1556345c6b94089865e07740448170814f012400f408189ea007a03fc039107d012e39680ee804b1ec4463881902c20edc00085bb033a012418f808f065218d430a863d0bc20c3c0018b0d10f203140be80490efa1de442184f10fda02bc09d8137027a04e405480a7111a23042e0865f01ae0e9a00fc8c9003e22842db8815116a1fa40258d0102520e7c15f88bd0276222468482a11125007e3f4801f1195008e002839a803f232441b88b5102a218418281930b5e14d409485f51185001600c81dd016a01fc01282250046036c00f83850ace00144c189e108860db45244005803e0e1400f80230032077403f802501fa089404089f113ea27cc2ab84f5000a2c241b689e8810301fc0118325016a00640ee80fd010202e44ca8aa70b462a041d98da28173020403f80230ace007c00c81dd016a009407e822501b6155c0da86030c021a2c2e280b91326110c1b68a88817313d4621408180fe008c2b3801f0032077405a8025044a036c4c88443008f0db4543401f804a089400c81dd178e008c03f83770032077405a802501fa089406d82cf008e29c44f289870aae007c2f783830c0628b4212868b0102316453940478032077405a802501fa089401180db008e32141a389f112e219142ab8b690b8a276c2478081081102d605c802480ff009405c8025044a30cc00c81dd178e0094122832f00fe0a141488aff081901fe1dc80251a8e16640d08c0b003203e405a807f01960394119829081cb009400c81dd186608945e3402580320cbc05181dd0cf601bc197802301fa009405180e5071200640788a5314a22784192892309ea06f443088c90fd2228466782350c2e026c074888901da2bfc45e40e58146008c07e8025070a0394172886081cb028c62d80810991008614a8c628017002c01040df829e17aa00dc3b7004a006c04540d5879a11f2067c003161902de1f384570ae631da051c2f50096024c60680a30b6a174c26f8315052205d426080b7111e342444e805b0a8a227c2b58afd066102de02584c10126028c2e98029058a0c045c787b88147174c02584df11461fac014819b04ba0bd2025c04b1a95027e20c80008127023c044c2910096022467e824f0b12051c2308d4506d22f82044c2910a460774206858080f7000c685404b811e012600183b7011100ee0488b048073000c285402987460c3c148808f00520b142db87ed00721e6402487d90ada1b0431a804b0f9e148c01d826500f3028c3dc404b8c2a0a44062804b0fd2137c12b82ff037a151467a87e48097006c047404980520b141d1808f0092006c3f440498522023c01482c51a1209b401d85d30fca15143f685b7061e137c3f3856b05fe18d45dc87b880770e8c0e282ab055a06042cc830c80730b143f686ef011e0a4401280cf0fd2174c26f803b0fb2012460682fb060235dc2db83271ade18dc2ab803880770b1401287e90522023c06785d309be16dc17b8d770f720c9c08a863504ca0dc457f80b680530e8c46680290f5e0a4404780cf0ba6009446485b30fd6066c3ba807b102e0c9c31a803b112a012460684c1124a2312024c04900f100ee31680251192137c2d98115176a0dc413288630a860ed41574029919a01ec3f588c5119a16cc0cd83270c6a0c3c40b85a902c2037c1de814b0689006e0448003800604ac01483a3043a134400d802509e216ec197841f03c20e2c2de818103ba0e14266809f007500e634f85828007134401483a3099a000c1c280390032024c05040398072000c02580250a09027e00784b9052100e6001838500720064050802907461334049c025001e16ec15c857b04e2075201dc983148a00ec083403980520cbc02d84c7099a009425e809f0072024a04fc79d0f521ec43d681971249024e197898308020a4201cc05b01ca024c055809e8007000c00c83850006133423a402986fe000200fc709036620a401c899c8037007c6d18029003e00640128cd30035007e00f801900060ec200fc04b00ea007c6708029870a028200fc01f06fa03545f583f506aa2b7c15783af172e2d1413d8028803f04ac00f8b9704de007c089810906e60f1200fc01f0ac5044e09581f682130424035802517de012a084c483099a131c3718028820f291c52885d7148901563ce87a90f6201543d6410380be0a3a080c379000103fe0af817c81fb0ee400040eb87ce04b206ecbeb120d03660aa82ca80c3004c0d84017877201841d68ab71b46005a06bc93119e9028e05187ec81a3358c3f040b78a8a1f92057c199015d02c60f586c2815f031417440a38fba04543ec409f90aa2194492885e8127203c40c892510250246230811a811b0cfc0bf408783da154c2358bc0809b058402640859b1a258203dc8a30606205a03cc309048901d623b817e80e315b41d4405597722fa45754049861209b45938213011a01240b387ef046500761c7801c801b04fc00640538dda260a028c2930026363a026cbb906062f4c372402d805a03da022c435149d0056062819d0b722bcc0898635090a185419c81fa8027011402981f503ba005402a8013038a0124026829102e1004e022805303fe012400a801300a1) (ReplayFast.packedGroup 6 0x16e0de813b027a223467a88c0808b0c2444b82f1016a007c37c86350c5a18e4313863d033201941b2808b115e2fac277855f037a02fc446858d0549010e40c80b5003e229437c863d0be618d4025840303321df43bc886504de02ac021806500ce05e406080c300b60544022812702420ac40534067861e0d140b088c68087206405a88650156012c201826f003e229437c86350c2a21e40628257130606f402181f4809702d40cc801f0096019c44b8073114a16e437c82e30c7223042f6810d1a122232039c06719d2225a033c04b016a007c053832f114a16e437c81590c7a18cc45c83dd081e231a025c04b00ce22942df80b5003e355c59b886505e20c1c44b8163118d019e45c88cd003e012c26f80b50df218d430a86b3037a18e43548627179216e406281990efa0e7c4608cf5111a101409d82a30382061429b82bf053a12a42fd404b809602d443c832f114a019c07088c7016a007c37c8635061e0664032834502c22062033c8cd003e0cbc452807d090a012c03781fe80cb04d409d813d111a23042a88cd680b7206402d816c803300640258954807307fc016801b0002019427a803913e101761c2832f014619ea016c1ff182e0cbc25e8835015e210c0ce84b300590126024801e8007000c02e401f8006007a032c003107d015e001835080ab000c6ce405380061962027c00307d90136001817a808f0bf44f3403f800603a201ac011006a013401f8047070e2642023c37900021aec023404d8006305c0ff883f02020e14024c4f5003500d60018379000200d44f8403f870a006a01ac3850102006a013c003093d00960008c47007a017c013804d007e00944f28943006a276c024801b1652190c327837513d202cc06680951386093c135838f13ce106c032822e809b03fc0134049844a03fa01fc027013603e401e801b188e017c1ba80d7044a00944a189e5006e27a401a86bc804f00f400d8001188e017c2ba803112e2250c4fa89e501c61aac321864d0b86176c35280cb13b60f6c4f68111004e0f3436989e707d20e3c1a7403d80060512012c225079203f40124039800201fc27a84da806300c401c801b007a00fc1e48965188e2a9405e8100807f000c02f8c1703fe20fc00d8419000200bc042403d80720c6400d84551276265402f8255036e181c3258c490d56261a01cc01b046e00e412a803d02323124170403d800600e400d823704aa08e418c852f00a6026441f84c105a20a0c238403980be311c0128118806300c41b68024806300e40008025188e006c03f84f5132200c4543403986f200960128959003600e44c3803114d20dac00d802512b200e44c389590002008c01740398066006c228838106ea000407f8a69044a12940dd81d30bfe180c327868b0cd6295c07c8283145a270c1d283911aba299c17c8a10804b009407780fe804b006c4e9802480631aec04f4025803624ec3618c5d03d6302200dc02512c603f400d40258062294c012806f1826006c0568c49007100c6037802503fe304c420402594a6009453980b113e50096623801b804a2a7c4dd801b12c6294c0a789f303d600c401e8aa303fe1bfc089860514fe18ac6708adf052a0b2418f8092807b006c4b181eb1376053c02f8aa7184205941ef804f00ae2a6461e8a7e806327cc4b18a1b041201dc02f86e0804b006c4dd896314a6009453984bb13e500960128a7f003626ec4b18a53029e024455181f103fe1efa012c9bb0036258c529814f0062015c4f98c7903d622ec2118421088e1b8440d8a73078e173454c85c306260fa460f8c908037006c6178024803700640ee89bb154627cc01e8c730022006a01dc295052100e64f986c314e5009600d864d0c1226ec4f9802500be2a9c18b84ce804b27cc4dd8aa30dfe294a00dca73137600fc57d8aa700be2a8c3748346800701ec242800300920cbc00d808f004a1fac451881702ee22da012c08f0b5e009444d87dd0172203c41a853500e60572012c08f01ea158429a80e48037233445285b70049000e02484031766000c002c8350f7e1fe441d8843009a20f2001c049076e100c00c840700060014033803b0955001620183b700922ecc0478019000a0efc29d80f0800701241db8bb3011e00640028003071a0d8429d8054800b006c002403793e6278c2bc89f4800b04a41c080490142046c08b86a70b76033c002804919c207342064005814200e423c8049006e0bbc05d800482532e8c13b4045823e293c0228151014f29144aa8379000200640948c2f14a213d40534129870a294a03fc1ff182e01fa077c22518b9039600c80ee819f033c0ea4029863e00a2068c0e501a104960018db08193000c0644123800623ea08ec003031d046e001851c822f000c30c406383da018a089c1ef03a1042632483f280c32acc030410784e6164a025c7ed108601cc05a4005800a012a012c005004901560028054802300140084065800a019207fc0050b2903f6002813281f3001464f4043800a010a04cc005013103be00280ee81ef001416a40f5800a03d2079c0050a0903c6002839681db001424340e9800a0d72072c0050f35036e0028cca81af00145f2400f801e1112065c0050f5502e600287a8816b00143d840af800a1e7a054c0050f49029600287ae801f0014007402d924a20f2011ca4513ca)) (q (ReplayFast.packedGroup 6 0x3402680150011003601780310ab2006c01a8047008a11b41f0820480170004144802f004200040128043050600e40fa8031052e03dc2ac82ab1115000e00182890001000e0178001000600940218bdf023e0a0c184830b15fe0be401882010ab2034404e82b706c61402001c00105060c2c018806905210006008805f001a000c00881dd005a0a4c12185750a0e00fc0228041006200bc000802b07ce0d24321864f001e00cc06f814f0015003e02683750042003c4e18323071e334c00d400d81f6000c008802d03ba003401e8575007e01140118031006600040a7844c801b01340a3802d007e01140108031005e2bec321860b001a01d400f801a801b036c06e8b8c80070e0400880170006004400b803d049a0cbc184801d006200bc0218559001900760088017005a077400e803f008a00c4017801b016e00ca00ec0170022015421681f5007a00b4112806b096e0e641ad847d0039005e044832f002e0044026802d03ba00fc0228021006200bc00d8afb0c86182c00fc03b00b100460ff8031008e00fc0ee801101e603b406d8045008210cc1978291164e014c075802f082a0a1401c8105081a039c0214015803e029445180290029001616b8004800f001c01b400981260022023c00713e1011600389e48087001c4f7403f800e269201cc00713bd00ce00389428063001c4f0402f800e27d2015c00713b5008e00389708043001c4ea401b800e279a007c00713d1003600382e7051e099401c4007801a001c60b802d0045001e002800d03fe07d423c8007001e02ec146400f801a07fc016801b00620a2401f800f03ba0034084401b800e0094081400f8036003c028808d000e0a3422e80c9005a00cc0ee803f008e06ca00dc007001e01440468025051d003e00d800d03fe0124003828d0042093c01f804b001e00c401580f900ad00ae01981dd19b6181c2e8800f0056012c01785ff0c9e00340fa803f03ba1b0c0548da30ab60e3c000836b008500be01f803303ba00ba010c00d03fe012c0078049001a07d40ee86c30066336c302862b0c0e174401f802f00420112021c043130d00ae015800d000e0a34001805080af0774361803319b617fc57484550d6e2f1c516858f044100ae015823d00960894007803303ba336c023c6070ba2011a022c6b7178e011406c4047801a07d401981dd000e0be4017c6b7178e1974023402b809600c41448225001e00340fa8013049200ac12c820f0222042c0ee86c300ae00bc20e800080af043c2c8899b02aa1f8a015c249061231c4004820100960894007803303ba336c30385d10bfe193c3618987005e29bc5e3865d005629a2025c02500610126006800280630034003806d051d00ae09888fc800f001c0168034801f00b402840078046001402e8049006200340fa81c9038a015c143852108be0234007800704220a0401585d50095015e024800d03ea07140e4805d00620a4c02d8057023a050400381ce80af0174018829300b6018c024803f0aea06d4303864b00ae034c06b8d17131e33145374057809200340fa81c50062015c0e7405b8062012400681f5038e016c0304063804a153a02ec00500a300340ff400784ea003c0d58219000e2eea024c03100ba01240128287001a01440ab404980ba00c4024829280bb0034036832f00620a4c00681ff03ea11e402e82ef03b501760188293004a00340fa81ff03ba00fc62a81cb00b615d40da86070c960184179895714ae297c6618a6480b7003401e403185060a140184049801a001460b850916dd008e01f8c5d001a008a018c05b009200fc52289b3029e00c202dc03f18b90126006895880631f1c1858030801b03f400680490021014e6438cfd0501003618b800d00de0cbc36180a3014d00360068837044a02242cf831700de0d0c15480a6801b01240068293051614840798c7d049900360008309062e012441b822500de0014076832501e6003402d84cb047e134c02e801f0d86126c023801900a609044478a7109e6018c4078087075501765ef83d1042d016e41b822504920e346388cfd00b6017414881d680bb23bc2bf80a680a70c5c03786c30052029a024c317000a017c149803f03e600b4076814700a6017403a81230486340c16f829519ea17fc305804880bb0c5c02f803f005a01741978107012d017618b8005007e00b402f8575036a17fc305805301da07cc681829519ea1574024c03f058203541a14005865e0012004c32f10e21f3c43c819b10e60124698800910f50126439887703360b142058535073e01c4479886f0a8e2024684880680731f843dd87f1022a1f6a004cbb90c7a18cc2f983030ad600240b783df17c500c6147826505260c2403c402d88c230bc02a402581fa00e420c8025005a305c0184039883200040168048806327c401883870071009620c80fd0049015e218805680b73524262828e8097164c01fc03f044a049416b805c808b29bc2ac8a74808723f4534403f80360064260801e805b03f401e802c80331fb400c832f05e90066197801f114a16e402580b51032006401f88af06ca053406340199032010c00c80b5003e229437c86350c2a0c3c0cc88c702c2011443c80c504ae016c1a24045841a020a00cc043016a007c45286f90c6a185431e801903320c2440c8897008a21e406282570116) (q (ReplayFast.packedGroup 1 0x1a006c32f02fe117401e8031052211e4027400b80be002604c8000800700041448003001600bc000802500860bc40ee8283061600e401885170ab2) (ReplayFast.packedGroup 0 0x32f0062028c00080270009000600180010026002400c800d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18492 : (runProg 6 (evenMask 217) (s18492,get4 s18492 0) p18492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u106 := (R u112 (R u110 (R u102 Z2385 102) 110) 112)
  have u126 := (R u112 (R u110 (R u102 Z2388 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s18492 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5078 u36 36) u78 78) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1023,(R Z7291 u82 82),Z1023,Z1023⟩,(R Z2241 u111 111),Z3489⟩,⟨⟨Z179,(R (R Z5598 u36 36) u100 100),Z179,Z179⟩,⟨Z1287,(R (R Z7538 u24 24) u88 88),Z1287,Z1287⟩,(R u113 Z2635 113),Z3794⟩,⟨⟨(R u1 Z408 1),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1515,Z2891,(R Z4146 u78 78)⟩,⟨⟨(R u79 Z743 79),(R (R Z6946 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u110 (R u102 Z1965 102) 110),(R Z3201 u46 46),Z4628⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5198 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1074,Z7351,Z1074,Z1074⟩,(R u49 Z2509 49),Z3560⟩,⟨⟨(R u65 Z237 65),(R (R Z5714 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1361,(R (R Z7560 u24 24) u88 88),Z1361,Z1361⟩,(R (R Z2699 u100 100) u124 124),Z3848⟩,⟨⟨Z460,Z6534,Z460,Z460⟩,(R Z1627 u24 24),(R u113 Z2947 113),Z4243⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z7026,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,(R Z2028 u111 111),(R u127 Z3254 127),Z4786⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,(R (R Z7496 u24 24) u88 88),Z1112,Z1112⟩,(R u113 Z2537 113),Z3620⟩,⟨⟨(R u15 Z302 15),(R (R (R Z5778 u36 36) u100 100) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1411,Z7768,Z1411,Z1411⟩,Z2768,Z3882⟩,⟨⟨(R u79 Z551 79),(R Z6731 u82 82),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1712,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z4432 u36 36) u100 100)⟩,⟨⟨Z935,(R Z7112 u92 92),Z935,Z935⟩,Z2084,Z3317,(R (R Z4935 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5379 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R (R Z7519 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u113 Z2570 113),Z3690⟩,⟨⟨Z360,Z5994,Z360,Z360⟩,Z1482,(R u63 Z2826 63),(R Z4058 u76 76)⟩,⟨⟨(R u15 Z622 15),(R (R Z6803 u24 24) u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1871,Z3095,(R Z4546 u124 124)⟩,⟨⟨Z973,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z973,Z973⟩,Z2150,Z3397,(R (R Z5010 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z5096 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1048,Z7305,Z1048,Z1048⟩,Z2252,Z3496⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5614 u36 36) u100 100),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u90 Z1333 90),(R (R Z7544 u24 24) u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,Z2669,Z3811⟩,⟨⟨(R u1 Z426 1),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u90 Z1531 90),(R Z2907 u88 88),(R Z4160 u78 78)⟩,⟨⟨(R u79 Z748 79),(R (R Z6950 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u102 Z1969 102),(R u63 Z3233 63),(R Z4692 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5236,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R (R Z7399 u24 24) u88 88) u92 92),Z1082,Z1082⟩,(R u49 Z2518 49),Z3582⟩,⟨⟨Z258,(R (R (R Z5761 u36 36) u100 100) u106 106),Z258,Z258⟩,⟨Z1382,(R Z7646 u92 92),Z1382,Z1382⟩,(R u49 Z2718 49),Z3860⟩,⟨⟨Z472,Z6566,Z472,Z472⟩,(R Z1631 u24 24),(R u113 Z2956 113),Z4270⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z7043 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R (R Z2053 u36 36) u38 38),(R u127 Z3261 127),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5341,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z7504 u24 24) u88 88) u92 92),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u49 Z2542 49),Z3637⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1415 u26 26),Z7790,(R Z1415 u26 26),(R Z1415 u26 26)⟩,Z2783,(R Z3978 u78 78)⟩,⟨⟨Z567,(R Z6756 u82 82),Z567,Z567⟩,(R Z1736 u36 36),(R u127 Z3056 127),(R Z4466 u126 126)⟩,⟨⟨Z950,Z7131,Z950,Z950⟩,Z2125,Z3324,(R (R Z4945 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5401 u106 106) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1259 u26 26),(R (R Z7523 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2594,Z3697⟩,⟨⟨(R Z377 u24 24),Z6042,(R Z377 u24 24),(R Z377 u24 24)⟩,Z1495,(R u127 Z2841 127),(R Z4074 u76 76)⟩,⟨⟨(R (R Z669 u78 78) u109 109),(R Z6884 u82 82),(R (R Z669 u78 78) u109 109),(R (R Z669 u78 78) u109 109)⟩,(R Z1923 u109 109),(R u63 Z3126 63),(R (R (R Z4561 u36 36) u100 100) u106 106)⟩,⟨⟨Z980,(R (R (R Z7207 u24 24) u82 82) u88 88),Z980,Z980⟩,Z2189,Z3418,(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5150 u36 36) u78 78) u100 100) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R (R Z7310 u24 24) u88 88),Z1053,Z1053⟩,(R Z2319 u46 46),Z3524⟩,⟨⟨(R u1 Z201 1),(R Z5661 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z7549 u24 24) u88 88),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,(R Z2673 u36 36),Z3826⟩,⟨⟨(R u65 Z441 65),(R (R Z6366 u24 24) u88 88),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u63 (R u15 Z1569 15) 63),(R Z2911 u88 88),Z4190⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z6956 u24 24) u88 88),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,Z1978,(R u63 Z3241 63),(R Z4726 u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5248 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1086,(R (R Z7403 u24 24) u88 88),Z1086,Z1086⟩,(R u113 Z2527 113),Z3595⟩,⟨⟨(R u102 Z277 102),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1392 u92 92),(R Z7681 u92 92),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u113 Z2733 113),Z3866⟩,⟨⟨(R Z485 u26 26),Z6679,(R Z485 u26 26),(R Z485 u26 26)⟩,(R u49 (R u1 Z1669 1) 49),Z2971,(R Z4294 u109 109)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7084 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,(R u112 Z2064 112),(R u63 Z3266 63),(R (R (R Z4867 u36 36) u100 100) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5351 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R (R Z7509 u24 24) u88 88) u92 92),Z1141,Z1141⟩,(R u49 Z2546 49),Z3644⟩,⟨⟨(R u79 Z335 79),(R (R Z5856 u109 109) u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1452,Z7832,Z1452,Z1452⟩,(R u102 Z2795 102),Z4002⟩,⟨⟨Z580,(R (R Z6779 u24 24) u88 88),Z580,Z580⟩,(R Z1788 u36 36),(R u127 Z3063 127),Z4502⟩,⟨⟨Z963,Z7157,Z963,Z963⟩,(R (R Z2134 u106 106) u109 109),Z3357,(R Z4979 u76 76)⟩⟩,⟨⟨⟨Z146,(R (R Z5454 u36 36) u100 100),Z146,Z146⟩,⟨(R u90 Z1265 90),(R (R Z7528 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2610 49),Z3735⟩,⟨⟨Z390,Z6066,Z390,Z390⟩,Z1500,Z2859,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z695 u46 46),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z695 u46 46),(R Z695 u46 46)⟩,(R u102 Z1957 102),(R u63 Z3140 63),(R (R (R Z4572 u36 36) u100 100) u109 109)⟩,⟨⟨Z990,(R (R (R Z7212 u24 24) u82 82) u88 88),Z990,Z990⟩,Z2219,Z3455,(R (R (R Z5056 u76 76) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5156 u36 36) u78 78) u100 100) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1064,(R (R Z7317 u24 24) u88 88),Z1064,Z1064⟩,(R u112 (R u110 Z2491 110) 112),Z3542⟩,⟨⟨(R u65 Z225 65),(R (R Z5709 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1350,(R (R Z7555 u24 24) u88 88),Z1350,Z1350⟩,(R Z2695 u124 124),Z3832⟩,⟨⟨(R u65 Z450 65),(R (R Z6378 u24 24) u88 88),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u127 (R u79 Z1595 79) 127),(R u49 Z2932 49),(R (R Z4214 u36 36) u100 100)⟩,⟨⟨(R u15 Z763 15),(R Z6979 u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2004,(R u127 Z3249 127),(R (R (R Z4741 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5269 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z7409 u24 24) u88 88),Z1096,Z1096⟩,(R u113 Z2531 113),Z3616⟩,⟨⟨(R u102 Z289 102),(R (R (R (R Z5773 u36 36) u100 100) u106 106) u126 126),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1401,Z7753,Z1401,Z1401⟩,(R u113 Z2745 113),Z3875⟩,⟨⟨(R u15 Z517 15),(R Z6714 u82 82),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u113 (R u65 Z1695 65) 113),(R Z2987 u26 26),Z4422⟩,⟨⟨(R Z888 u26 26),(R (R Z7090 u24 24) u88 88),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u112 (R u102 Z2071 102) 112),(R u63 Z3273 63),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5371 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z7513 u24 24) u88 88),Z1167,Z1167⟩,(R u49 Z2550 49),Z3668⟩,⟨⟨Z349,(R (R Z5973 u24 24) u88 88),Z349,Z349⟩,Z1471,(R u63 Z2808 63),(R Z4030 u109 109)⟩,⟨⟨Z589,(R (R Z6796 u24 24) u88 88),Z589,Z589⟩,(R Z1813 u100 100),Z3087,(R (R Z4516 u36 36) u100 100)⟩,⟨⟨Z967,(R Z7186 u82 82),Z967,Z967⟩,Z2140,Z3378,(R (R (R Z4992 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R (R Z5472 u36 36) u100 100) u126 126),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1273,(R (R Z7532 u24 24) u88 88),Z1273,Z1273⟩,(R u113 Z2624 113),Z3763⟩,⟨⟨(R Z403 u88 88),Z6094,(R Z403 u88 88),(R Z403 u88 88)⟩,Z1508,(R Z2881 u24 24),(R Z4122 u78 78)⟩,⟨⟨(R u15 Z732 15),(R (R Z6918 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u110 (R u102 Z1961 102) 110),Z3195,(R (R (R Z4585 u36 36) u100 100) u126 126)⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z7254 u82 82),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,(R Z2236 u111 111),Z3464,(R (R (R Z5063 u36 36) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5081 u78 78) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R Z7292 u82 82),Z1025,Z1025⟩,Z2242,Z3491⟩,⟨⟨(R Z188 u76 76),(R Z5603 u109 109),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1320 90),(R (R Z7539 u24 24) u88 88),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u113 Z2636 113),Z3799⟩,⟨⟨(R u1 Z411 1),(R (R Z6238 u24 24) u88 88),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1516,Z2896,(R (R (R Z4150 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z744 79),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u79 Z744 79),(R u79 Z744 79)⟩,(R u102 Z1966 102),(R Z3202 u46 46),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5206 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1075,Z7360,Z1075,Z1075⟩,(R u49 Z2511 49),Z3561⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,(R (R Z7564 u24 24) u88 88),Z1364,Z1364⟩,Z2700,Z3849⟩,⟨⟨Z463,Z6538,Z463,Z463⟩,(R Z1628 u24 24),(R u113 Z2952 113),(R Z4250 u126 126)⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z7030,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,Z2030,(R u127 Z3256 127),Z4788⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5276 u36 36) u100 100) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R (R (R Z7501 u24 24) u88 88) u92 92),Z1122,Z1122⟩,(R u113 Z2538 113),Z3632⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5780 u36 36) u100 100) u109 109),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1412,Z7781,Z1412,Z1412⟩,(R Z2776 u38 38),Z3885⟩,⟨⟨(R u79 Z555 79),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1733 u36 36) u38 38),Z3018,Z4440⟩,⟨⟨Z941,(R Z7117 u92 92),Z941,Z941⟩,Z2086,Z3318,(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R Z7520 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u113 Z2572 113),Z3691⟩,⟨⟨Z366,Z5998,Z366,Z366⟩,Z1483,(R u127 Z2834 127),(R Z4060 u76 76)⟩,⟨⟨(R u15 Z634 15),(R (R Z6804 u24 24) u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z1894 u38 38),Z3096,(R Z4550 u126 126)⟩,⟨⟨Z974,(R (R (R Z7204 u24 24) u82 82) u88 88),Z974,Z974⟩,Z2151,Z3399,(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5125 u78 78) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1049,(R (R Z7307 u24 24) u88 88),Z1049,Z1049⟩,Z2258,Z3498⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z5615 u36 36) u100 100) u124 124),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z7545 u24 24) u88 88),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,(R Z2670 u36 36),Z3813⟩,⟨⟨(R u65 Z434 65),(R (R Z6358 u24 24) u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u90 Z1537 90),(R Z2908 u88 88),(R Z4178 u78 78)⟩,⟨⟨(R u79 Z751 79),(R (R Z6951 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u110 (R u102 Z1970 102) 110),(R u63 Z3235 63),(R Z4698 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5237 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1083,(R (R Z7400 u24 24) u88 88),Z1083,Z1083⟩,(R u49 Z2524 49),Z3585⟩,⟨⟨Z261,(R (R (R Z5763 u36 36) u100 100) u109 109),Z261,Z261⟩,⟨(R Z1388 u92 92),(R Z7651 u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u49 Z2719 49),Z3861⟩,⟨⟨(R Z480 u26 26),Z6649,(R Z480 u26 26),(R Z480 u26 26)⟩,(R (R Z1653 u88 88) u92 92),(R u113 Z2958 113),(R (R Z4274 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7046 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R (R Z2056 u36 36) u38 38) u48 48),(R u127 (R Z3263 u111 111) 127),(R (R (R Z4861 u36 36) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5342 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u82 82),(R (R (R Z7505 u24 24) u88 88) u92 92),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u49 Z2543 49),Z3639⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5787 u36 36) u100 100) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1418 u26 26),Z7802,(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R u102 Z2789 102),Z3982⟩,⟨⟨Z568,(R Z6757 u82 82),Z568,Z568⟩,(R Z1737 u38 38),(R u127 Z3057 127),Z4470⟩,⟨⟨Z951,Z7132,Z951,Z951⟩,(R (R Z2130 u106 106) u109 109),Z3326,(R (R Z4950 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5402 u106 106) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),(R (R Z7524 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2596 49),Z3703⟩,⟨⟨(R Z378 u24 24),(R (R Z6046 u24 24) u88 88),(R Z378 u24 24),(R Z378 u24 24)⟩,Z1496,(R u127 Z2847 127),(R Z4078 u76 76)⟩,⟨⟨Z688,(R (R Z6887 u24 24) u88 88),Z688,Z688⟩,(R u110 (R u102 Z1952 102) 110),(R u63 Z3127 63),(R (R (R Z4564 u36 36) u100 100) u106 106)⟩,⟨⟨Z984,(R (R (R Z7208 u24 24) u82 82) u88 88),Z984,Z984⟩,Z2191,Z3420,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5152 u36 36) u78 78) u100 100) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,(R (R Z7311 u24 24) u88 88),Z1057,Z1057⟩,(R u63 (R u15 Z2417 15) 63),Z3527⟩,⟨⟨(R u1 Z212 1),(R (R Z5669 u36 36) u100 100),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z7550 u24 24) u88 88),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,Z2680,Z3827⟩,⟨⟨(R u65 Z446 65),(R (R Z6373 u24 24) u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u63 (R u15 Z1572 15) 63),(R u49 Z2914 49),Z4202⟩,⟨⟨(R u15 Z759 15),(R (R Z6957 u24 24) u88 88),(R u15 Z759 15),(R u15 Z759 15)⟩,Z1989,(R u63 Z3242 63),(R (R Z4733 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5257 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1093,(R (R Z7404 u24 24) u88 88),Z1093,Z1093⟩,(R u113 Z2528 113),Z3613⟩,⟨⟨(R u102 Z283 102),(R (R (R (R Z5769 u36 36) u100 100) u106 106) u109 109),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1393,Z7736,Z1393,Z1393⟩,(R u113 Z2738 113),Z3868⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z6683,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R u49 (R u1 Z1675 1) 49),Z2976,Z4302⟩,⟨⟨(R Z885 u26 26),(R (R Z7085 u24 24) u88 88),(R Z885 u26 26),(R Z885 u26 26)⟩,(R u112 Z2065 112),(R u63 Z3268 63),(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5353 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R (R Z7510 u24 24) u88 88) u92 92),Z1142,Z1142⟩,(R u49 Z2547 49),Z3651⟩,⟨⟨(R u79 Z340 79),Z5954,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1464,Z7848,Z1464,Z1464⟩,(R u102 Z2798 102),Z4006⟩,⟨⟨Z581,(R Z6781 u92 92),Z581,Z581⟩,(R Z1789 u36 36),Z3080,(R Z4506 u124 124)⟩,⟨⟨Z964,Z7158,Z964,Z964⟩,(R Z2135 u109 109),Z3359,(R (R (R Z4981 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z158,(R (R (R Z5466 u36 36) u100 100) u106 106),Z158,Z158⟩,⟨(R u90 Z1267 90),(R (R Z7529 u24 24) u88 88),(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2621 113),Z3739⟩,⟨⟨Z392,Z6070,Z392,Z392⟩,Z1502,Z2865,(R Z4092 u76 76)⟩,⟨⟨(R u15 Z727 15),(R (R Z6905 u82 82) u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,(R u110 (R u102 Z1958 102) 110),(R u127 Z3163 127),(R (R Z4578 u36 36) u100 100)⟩,⟨⟨Z1006,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1006,Z1006⟩,Z2223,Z3456,(R Z5060 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5178 u78 78) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,(R (R Z7318 u24 24) u88 88),Z1070,Z1070⟩,(R u112 (R u110 Z2493 110) 112),Z3553⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5710 u36 36) u100 100) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1355,(R (R Z7556 u24 24) u88 88),Z1355,Z1355⟩,(R Z2696 u100 100),Z3842⟩,⟨⟨(R u65 Z452 65),(R (R Z6390 u24 24) u88 88),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u127 (R u79 Z1598 79) 127),(R u113 Z2940 113),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u15 Z764 15),Z6996,(R u15 Z764 15),(R u15 Z764 15)⟩,(R Z2024 u111 111),(R u127 Z3250 127),(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1097 u24 24),(R (R (R Z7489 u24 24) u88 88) u92 92),(R Z1097 u24 24),(R Z1097 u24 24)⟩,(R u113 Z2533 113),Z3617⟩,⟨⟨(R u102 Z292 102),(R (R (R Z5774 u36 36) u100 100) u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1402,Z7754,Z1402,Z1402⟩,Z2750,Z3879⟩,⟨⟨(R u15 Z518 15),(R (R Z6717 u24 24) u88 88),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2988 u26 26),Z4426⟩,⟨⟨(R Z889 u26 26),(R (R Z7093 u24 24) u88 88),(R Z889 u26 26),(R Z889 u26 26)⟩,(R u102 Z2072 102),(R u127 (R u112 Z3298 112) 127),(R (R (R Z4919 u76 76) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5372 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z7514 u24 24) u88 88),Z1168,Z1168⟩,(R u49 Z2551 49),Z3684⟩,⟨⟨Z353,(R (R Z5974 u24 24) u88 88),Z353,Z353⟩,Z1478,(R u63 Z2811 63),Z4038⟩,⟨⟨Z590,(R (R Z6798 u24 24) u88 88),Z590,Z590⟩,(R Z1814 u100 100),Z3091,Z4522⟩,⟨⟨Z969,(R (R (R Z7188 u24 24) u82 82) u88 88),Z969,Z969⟩,Z2144,Z3380,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z5501 u109 109) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1274,(R (R Z7534 u24 24) u88 88),Z1274,Z1274⟩,(R u113 Z2632 113),Z3765⟩,⟨⟨(R Z404 u88 88),Z6098,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1509,(R Z2883 u24 24),(R Z4126 u78 78)⟩,⟨⟨(R u15 Z737 15),(R Z6920 u92 92),(R u15 Z737 15),(R u15 Z737 15)⟩,(R u102 Z1962 102),(R Z3198 u46 46),(R (R (R Z4586 u36 36) u100 100) u126 126)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R Z7255 u82 82),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R Z2237 u111 111),Z3465,(R (R Z5072 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5086 u78 78) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1026,(R (R Z7293 u24 24) u88 88),Z1026,Z1026⟩,Z2245,Z3493⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5610 u36 36) u100 100) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1321 90),(R (R Z7541 u24 24) u88 88),(R u90 Z1321 90),(R u90 Z1321 90)⟩,Z2647,Z3800⟩,⟨⟨(R u1 Z414 1),(R (R Z6294 u24 24) u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1520,Z2897,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u79 Z745 79),(R (R Z6948 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R u110 (R u102 Z1967 102) 110),(R Z3203 u46 46),(R Z4646 u126 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5207 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1076,Z7375,Z1076,Z1076⟩,(R u49 Z2514 49),Z3572⟩,⟨⟨Z247,(R (R (R Z5716 u36 36) u100 100) u126 126),Z247,Z247⟩,⟨Z1366,(R (R Z7565 u24 24) u88 88),Z1366,Z1366⟩,(R u49 Z2706 49),Z3854⟩,⟨⟨Z466,Z6542,Z466,Z466⟩,Z1629,(R u113 Z2953 113),Z4262⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2040,(R u127 Z3257 127),(R (R Z4789 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5289,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z7502 u24 24) u88 88) u92 92),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u113 Z2540 113),Z3633⟩,⟨⟨(R u15 Z308 15),(R (R (R (R Z5781 u36 36) u100 100) u109 109) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1413,Z7782,Z1413,Z1413⟩,(R Z2778 u38 38),Z3886⟩,⟨⟨(R u79 Z556 79),(R (R Z6752 u82 82) u92 92),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1734 u36 36) u38 38),(R u63 Z3024 63),(R Z4450 u109 109)⟩,⟨⟨Z948,Z7128,Z948,Z948⟩,Z2087,Z3320,(R Z4941 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5381 u36 36) u100 100) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z7521 u24 24) u88 88),Z1235,Z1235⟩,(R u113 Z2573 113),Z3694⟩,⟨⟨Z368,Z6002,Z368,Z368⟩,Z1490,(R u127 Z2837 127),(R Z4070 u76 76)⟩,⟨⟨(R u79 Z656 79),(R (R Z6805 u24 24) u88 88),(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1896 u38 38),Z3097,(R (R Z4558 u36 36) u100 100)⟩,⟨⟨Z978,(R (R (R Z7205 u24 24) u82 82) u88 88),Z978,Z978⟩,Z2152,Z3412,(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5128 u36 36) u78 78) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,(R (R (R Z7308 u24 24) u88 88) u92 92),Z1051,Z1051⟩,(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),Z3500⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z5616 u36 36) u100 100) u126 126),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z7546 u24 24) u88 88),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,(R Z2671 u36 36),Z3817⟩,⟨⟨(R u65 Z437 65),(R (R Z6359 u24 24) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1550 u78 78) u126 126),(R Z2909 u88 88),(R (R Z4186 u78 78) u126 126)⟩,⟨⟨(R u79 Z752 79),(R (R Z6952 u24 24) u88 88),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u102 Z1973 102),(R u63 Z3237 63),(R (R Z4706 u109 109) u126 126)⟩⟩,⟨⟨⟨Z35,Z5244,Z35,Z35⟩,⟨Z1084,(R (R Z7401 u24 24) u88 88),Z1084,Z1084⟩,(R u113 Z2525 113),Z3589⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1389 u92 92),(R Z7672 u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u113 Z2727 113),Z3863⟩,⟨⟨(R Z482 u26 26),Z6667,(R Z482 u26 26),(R Z482 u26 26)⟩,(R Z1656 u88 88),Z2961,(R (R Z4276 u36 36) u100 100)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z7048 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,(R u112 (R u102 Z2058 102) 112),Z3264,(R (R (R Z4863 u36 36) u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5345 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z7506 u24 24) u88 88) u92 92),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u49 Z2544 49),Z3641⟩,⟨⟨(R u79 Z331 79),(R (R (R (R Z5788 u36 36) u100 100) u124 124) u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1420 u26 26),Z7811,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u102 Z2791 102),Z3986⟩,⟨⟨Z574,(R Z6759 u82 82),Z574,Z574⟩,(R (R Z1762 u100 100) u106 106),(R u127 Z3061 127),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨Z952,Z7144,Z952,Z952⟩,(R (R Z2131 u106 106) u109 109),Z3351,(R (R Z4951 u76 76) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z5417 u124 124) u126 126),Z139,Z139⟩,⟨(R u90 Z1262 90),(R (R Z7525 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2597 49),Z3719⟩,⟨⟨Z380,(R Z6054 u92 92),Z380,Z380⟩,Z1497,(R u127 Z2850 127),(R Z4080 u76 76)⟩,⟨⟨Z692,Z6891,Z692,Z692⟩,(R u110 (R u102 Z1955 102) 110),(R u63 Z3128 63),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨Z985,(R (R (R Z7209 u24 24) u82 82) u88 88),Z985,Z985⟩,Z2212,Z3434,(R (R (R (R Z5020 u36 36) u76 76) u100 100) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R Z7313 u24 24) u88 88),Z1058,Z1058⟩,(R u63 (R u15 Z2420 15) 63),Z3536⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5670 u36 36) u100 100) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1341,(R (R Z7551 u24 24) u88 88),Z1341,Z1341⟩,Z2686,Z3829⟩,⟨⟨(R u65 Z447 65),(R (R Z6374 u24 24) u88 88),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u63 (R u15 Z1573 15) 63),(R u49 Z2920 49),Z4206⟩,⟨⟨(R u15 Z760 15),(R (R Z6958 u24 24) u88 88),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2001,(R u63 Z3247 63),(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5258 u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,(R (R Z7406 u24 24) u88 88),Z1094,Z1094⟩,(R u113 Z2529 113),Z3614⟩,⟨⟨Z285,(R (R (R Z5771 u36 36) u100 100) u106 106),Z285,Z285⟩,⟨Z1399,Z7740,Z1399,Z1399⟩,(R u113 Z2739 113),Z3873⟩,⟨⟨Z512,Z6685,Z512,Z512⟩,(R u49 (R u1 Z1678 1) 49),Z2977,(R Z4310 u126 126)⟩,⟨⟨(R Z886 u26 26),(R (R Z7088 u24 24) u88 88),(R Z886 u26 26),(R Z886 u26 26)⟩,Z2066,(R u63 Z3269 63),(R (R Z4908 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5363 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z7511 u24 24) u88 88) u92 92),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u49 Z2548 49),Z3661⟩,⟨⟨(R u79 Z343 79),(R Z5962 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1465,(R Z2801 u126 126),(R (R Z4010 u36 36) u100 100)⟩,⟨⟨Z585,(R (R (R Z6794 u24 24) u88 88) u92 92),Z585,Z585⟩,Z1808,Z3085,(R Z4510 u126 126)⟩,⟨⟨Z965,(R (R (R Z7174 u24 24) u82 82) u88 88),Z965,Z965⟩,Z2138,Z3372,(R (R Z4986 u76 76) u109 109)⟩⟩,⟨⟨⟨Z162,(R (R Z5470 u36 36) u100 100),Z162,Z162⟩,⟨(R u90 Z1268 90),(R (R Z7530 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2622 113),Z3741⟩,⟨⟨Z401,Z6074,Z401,Z401⟩,Z1503,Z2871,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u15 Z730 15),(R Z6907 u82 82),(R u15 Z730 15),(R u15 Z730 15)⟩,(R u110 (R u102 Z1959 102) 110),(R u127 Z3165 127),(R (R (R Z4582 u36 36) u100 100) u124 124)⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z7214 u24 24) u82 82) u88 88),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,Z2224,Z3458,(R Z5061 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1071,Z7343,Z1071,Z1071⟩,(R u112 (R u110 Z2495 110) 112),Z3555⟩,⟨⟨(R u65 Z227 65),(R (R Z5711 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1356,(R (R Z7558 u24 24) u88 88),Z1356,Z1356⟩,(R (R Z2697 u100 100) u124 124),Z3843⟩,⟨⟨Z455,(R (R Z6394 u24 24) u88 88),Z455,Z455⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2943 113),(R Z4234 u109 109)⟩,⟨⟨(R u15 Z766 15),Z6998,(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2025 u111 111),(R u127 Z3252 127),(R (R (R Z4758 u36 36) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5272 u36 36) u100 100) u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1110,(R (R Z7490 u24 24) u88 88),Z1110,Z1110⟩,(R u113 Z2534 113),Z3618⟩,⟨⟨(R Z294 u78 78),(R (R Z5776 u36 36) u100 100),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1403,Z7758,Z1403,Z1403⟩,Z2753,Z3880⟩,⟨⟨(R u15 Z519 15),(R Z6719 u92 92),(R u15 Z519 15),(R u15 Z519 15)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2989 u26 26),Z4428⟩,⟨⟨Z917,(R (R Z7094 u24 24) u88 88),Z917,Z917⟩,(R u112 Z2076 112),(R u127 Z3299 127),(R Z4921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5375 u36 36) u100 100) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),(R (R Z7515 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u113 Z2568 113),Z3686⟩,⟨⟨Z354,(R (R Z5975 u24 24) u88 88),Z354,Z354⟩,Z1479,(R u63 Z2814 63),(R Z4046 u126 126)⟩,⟨⟨Z591,(R (R Z6799 u24 24) u88 88),Z591,Z591⟩,(R Z1815 u100 100),Z3093,(R Z4534 u109 109)⟩,⟨⟨Z970,(R Z7195 u82 82),Z970,Z970⟩,Z2145,Z3392,(R (R (R Z5002 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z5587,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1277,(R (R Z7536 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2633 113),Z3774⟩,⟨⟨(R Z405 u88 88),(R (R Z6114 u24 24) u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,Z1510,(R Z2884 u24 24),(R Z4138 u78 78)⟩,⟨⟨(R u15 Z741 15),(R (R Z6932 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,(R u102 Z1963 102),Z3199,(R (R (R Z4587 u36 36) u100 100) u126 126)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z7256 u82 82),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,(R Z2238 u111 111),Z3467,(R Z5075 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5089 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1046,Z7296,Z1046,Z1046⟩,Z2246,Z3495⟩,⟨⟨(R Z190 u100 100),(R (R (R Z5612 u36 36) u100 100) u109 109),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 Z1324 90),(R (R Z7543 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2665,Z3810⟩,⟨⟨(R u1 Z415 1),(R (R Z6350 u24 24) u88 88),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u90 Z1527 90),Z2902,(R Z4158 u78 78)⟩,⟨⟨(R u79 Z747 79),(R (R Z6949 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u110 (R u102 Z1968 102) 110),(R u63 Z3232 63),(R Z4648 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5219,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1081,(R (R Z7398 u24 24) u88 88),Z1081,Z1081⟩,(R u49 Z2515 49),Z3575⟩,⟨⟨Z249,(R Z5738 u109 109),Z249,Z249⟩,⟨Z1367,(R (R Z7566 u24 24) u88 88),Z1367,Z1367⟩,(R u49 Z2707 49),Z3859⟩,⟨⟨Z470,Z6563,Z470,Z470⟩,(R Z1630 u24 24),(R u113 Z2955 113),Z4266⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7041 u82 82) u92 92),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R (R Z2051 u36 36) u38 38) u48 48),(R u127 Z3259 127),(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5317 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z7503 u24 24) u88 88) u92 92),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,Z2541,Z3635⟩,⟨⟨(R u15 Z309 15),(R (R (R (R Z5782 u36 36) u100 100) u109 109) u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1414,Z7786,Z1414,Z1414⟩,(R u102 Z2782 102),Z3911⟩,⟨⟨(R u79 Z557 79),(R Z6755 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1735 u36 36) u38 38),(R u63 Z3025 63),(R Z4462 u124 124)⟩,⟨⟨Z949,Z7130,Z949,Z949⟩,Z2107,Z3323,(R (R (R Z4942 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5398 u106 106) u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),(R (R Z7522 u24 24) u88 88),(R Z1256 u26 26),(R Z1256 u26 26)⟩,(R u113 Z2575 113),Z3696⟩,⟨⟨(R Z374 u24 24),Z6022,(R Z374 u24 24),(R Z374 u24 24)⟩,Z1494,(R u127 Z2840 127),(R Z4072 u76 76)⟩,⟨⟨(R u79 Z658 79),(R Z6818 u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,(R u102 Z1900 102),Z3124,(R (R Z4560 u36 36) u100 100)⟩,⟨⟨Z979,(R (R (R Z7206 u24 24) u82 82) u88 88),Z979,Z979⟩,Z2156,Z3417,(R (R (R (R Z5016 u36 36) u76 76) u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5138 u36 36) u78 78) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,(R (R Z7309 u24 24) u88 88),Z1052,Z1052⟩,(R Z2318 u46 46),Z3517⟩,⟨⟨(R u1 Z200 1),(R (R Z5653 u36 36) u100 100),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z7547 u24 24) u88 88),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,(R Z2672 u36 36),Z3823⟩,⟨⟨(R u65 Z440 65),(R (R Z6362 u24 24) u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u63 (R u15 Z1563 15) 63),(R Z2910 u88 88),(R (R Z4188 u78 78) u126 126)⟩,⟨⟨(R u79 Z754 79),(R (R Z6954 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1977,(R u63 Z3239 63),(R (R Z4708 u109 109) u126 126)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5247,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1085,(R (R Z7402 u24 24) u88 88),Z1085,Z1085⟩,(R u113 Z2526 113),Z3591⟩,⟨⟨(R Z272 u38 38),(R (R (R Z5767 u36 36) u100 100) u126 126),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1390 u92 92),(R Z7677 u92 92),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u113 Z2731 113),Z3864⟩,⟨⟨(R Z483 u26 26),Z6669,(R Z483 u26 26),(R Z483 u26 26)⟩,(R (R Z1657 u88 88) u92 92),Z2965,Z4282⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,(R u102 Z2059 102),(R u63 Z3265 63),(R (R (R Z4866 u36 36) u100 100) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5350 u124 124),Z88,Z88⟩,⟨Z1129,(R (R (R Z7507 u24 24) u88 88) u92 92),Z1129,Z1129⟩,(R u49 Z2545 49),Z3642⟩,⟨⟨(R u79 Z334 79),(R (R Z5855 u109 109) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1447,Z7822,Z1447,Z1447⟩,Z2792,Z3998⟩,⟨⟨Z579,(R (R Z6765 u24 24) u88 88),Z579,Z579⟩,(R Z1787 u36 36),(R u127 Z3062 127),Z4490⟩,⟨⟨Z961,Z7152,Z961,Z961⟩,(R Z2133 u106 106),Z3352,(R (R (R Z4956 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z5444 u36 36) u100 100),Z141,Z141⟩,⟨(R u90 Z1264 90),(R (R Z7526 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2598 49),Z3721⟩,⟨⟨Z383,Z6062,Z383,Z383⟩,Z1499,(R u127 Z2852 127),(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z694 u46 46),Z6894,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u102 Z1956 102),(R u63 Z3137 63),(R (R (R Z4570 u36 36) u100 100) u109 109)⟩,⟨⟨Z986,(R (R (R Z7210 u24 24) u82 82) u88 88),Z986,Z986⟩,Z2217,Z3437,(R (R Z5042 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5155 u36 36) u78 78) u100 100) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z7315 u24 24) u88 88),Z1063,Z1063⟩,(R u63 (R u15 Z2421 15) 63),Z3538⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5671 u36 36) u100 100) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R (R Z7552 u24 24) u88 88),Z1343,Z1343⟩,(R (R Z2694 u100 100) u124 124),Z3830⟩,⟨⟨(R u65 Z449 65),(R (R Z6375 u24 24) u88 88),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u127 (R u79 Z1589 79) 127),(R u49 Z2921 49),Z4210⟩,⟨⟨(R u15 Z761 15),(R Z6972 u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2002,(R u127 Z3248 127),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5267 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z7408 u24 24) u88 88),Z1095,Z1095⟩,(R u113 Z2530 113),Z3615⟩,⟨⟨(R u102 Z286 102),(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1400,Z7747,Z1400,Z1400⟩,(R u113 Z2744 113),Z3874⟩,⟨⟨(R u15 Z513 15),Z6713,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u49 (R u1 Z1679 1) 49),Z2979,(R (R Z4330 u36 36) u100 100)⟩,⟨⟨Z887,(R (R Z7089 u24 24) u88 88),Z887,Z887⟩,(R u112 (R u102 Z2070 102) 112),(R u63 Z3271 63),(R (R Z4910 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5366 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R (R Z7512 u24 24) u88 88),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R u49 Z2549 49),Z3663⟩,⟨⟨(R u79 Z346 79),Z5970,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1470,Z2806,Z4018⟩,⟨⟨Z588,(R (R Z6795 u24 24) u88 88),Z588,Z588⟩,(R Z1812 u100 100),Z3086,(R (R Z4514 u36 36) u100 100)⟩,⟨⟨Z966,(R Z7177 u82 82),Z966,Z966⟩,Z2139,Z3375,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z5471 u36 36) u100 100) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u90 Z1271 90),(R (R Z7531 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2623 113),Z3756⟩,⟨⟨(R Z402 u88 88),Z6078,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1504,Z2876,(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R u15 Z731 15),(R Z6910 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R u102 Z1960 102),(R (R Z3175 u109 109) u126 126),(R (R (R Z4584 u36 36) u100 100) u124 124)⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R Z7233 u82 82) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,Z2235,Z3460,(R Z5062 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1072,Z7345,Z1072,Z1072⟩,(R u112 (R Z2505 u111 111) 112),Z3559⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5712 u36 36) u100 100) u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1357,(R (R Z7559 u24 24) u88 88),Z1357,Z1357⟩,(R (R Z2698 u100 100) u124 124),Z3847⟩,⟨⟨Z459,(R (R Z6399 u24 24) u88 88),Z459,Z459⟩,Z1606,(R u113 Z2946 113),Z4242⟩,⟨⟨(R u79 Z792 79),Z7022,(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2027 u111 111),(R u127 Z3253 127),(R (R Z4774 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5274 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R (R Z7494 u24 24) u88 88),Z1111,Z1111⟩,(R u113 Z2536 113),Z3619⟩,⟨⟨Z300,(R (R (R Z5777 u36 36) u100 100) u124 124),Z300,Z300⟩,⟨Z1404,Z7767,Z1404,Z1404⟩,Z2755,Z3881⟩,⟨⟨(R u79 Z550 79),Z6722,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u113 (R u65 Z1705 65) 113),(R Z2991 u26 26),(R (R Z4430 u36 36) u100 100)⟩,⟨⟨Z922,(R Z7108 u92 92),Z922,Z922⟩,Z2083,(R u127 (R u112 Z3300 112) 127),(R (R (R Z4927 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5377 u36 36) u100 100) u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),(R (R Z7517 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u113 Z2569 113),Z3689⟩,⟨⟨Z357,Z5990,Z357,Z357⟩,Z1480,(R u63 Z2815 63),(R (R Z4050 u76 76) u78 78)⟩,⟨⟨(R u15 Z621 15),(R (R Z6801 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1817,Z3094,Z4542⟩,⟨⟨Z972,(R (R (R Z7202 u24 24) u82 82) u88 88),Z972,Z972⟩,Z2146,Z3395,(R (R Z5007 u76 76) u109 109)⟩⟩,⟨⟨⟨Z173,(R Z5596 u124 124),Z173,Z173⟩,⟨Z1280,(R (R Z7537 u24 24) u88 88),Z1280,Z1280⟩,(R u113 Z2634 113),Z3793⟩,⟨⟨Z406,Z6163,Z406,Z406⟩,Z1514,Z2886,(R Z4142 u78 78)⟩,⟨⟨(R u79 Z742 79),Z6939,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u110 (R u102 Z1964 102) 110),(R Z3200 u46 46),(R (R (R Z4588 u36 36) u100 100) u126 126)⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z7286 u82 82),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,(R Z2240 u111 111),Z3488,(R Z5077 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18492 ok18492)
