import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 57349) (lf 57349)) (node (lf 8117414157133615939724) (lf 426008) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120437257) (lf 116562057658446) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 107763548586026) (lf 15906676933) (lf 15906676933))) (node (node (lf 110510650499207) (lf 3162451) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160359) (lf 117658213859356) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920481182758518798) (lf 9002677715489687502856) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13429734148749317144652) (lf 1654858) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11745239183) (lf 85764256006168) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 11543150636) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8929206034056095482002) (lf 114358605185036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 9002947957855609290808) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 9150359758868735950864) (lf 3691192343) (lf 3691192343)) (node (lf 1126002723126591642) (lf 13422362676) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294557) (lf 7674647256766074994708) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058959936815292) (lf 127556905664586) (lf 1153058959936815292) (lf 1153058959936815292)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 87971266216078) (lf 14227767320) (lf 87971266216078) (lf 87971266216078)) (node (lf 8560226109437932765320) (lf 954873077803089992) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 8707800044979138199594) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885902347) (lf 3293533) (lf 2885902347) (lf 2885902347)) (node (lf 102816082649227) (lf 8043735265026314502172) (lf 102816082649227) (lf 102816082649227)) (node (lf 53331750412365) (lf 7305739390291907379208) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 1998964) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512712200) (lf 13087653934) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11437512781245968597014) (lf 136350985551916) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510330785941) (lf 7453331359479384997900) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950943288) (lf 114361826410556) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345598984) (lf 116557896908816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1614019) (lf 117653516156980) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 107762072190996) (lf 15101304989) (lf 15101304989)) (node (lf 2056431) (lf 134154512400466) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 15369347241) (lf 116555749425176) (lf 15369347241) (lf 15369347241)) (node (lf 1053962173398212802) (lf 1117009263874179148) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136904835915977) (lf 115461069619256) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 24740957921293) (lf 3211625) (lf 24740957921293) (lf 24740957921293)) (node (lf 15906218155) (lf 11274715176) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 8117477194329896861704) (lf 53331750363153) (lf 53331750363153)) (node (lf 8255332435) (lf 111062620389426) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 15033983072) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 819750793317351470) (lf 66524279136309) (lf 66524279136309)) (node (lf 1540295949585891350) (lf 114358605185036) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1153058410315186360) (lf 9002920942854914785348) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14698373275) (lf 927820695592353808) (lf 14698373275) (lf 14698373275)) (node (lf 1026930679425286276) (lf 116560447045686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 8560235087493820203028) (lf 843877) (lf 843877)) (lf 3293443))) (node (node (node (lf 13355901063) (lf 3260743) (lf 13355901063) (lf 13355901063)) (node (lf 127005875364007) (lf 7600842270470639566876) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928820162629) (lf 9150593983432754987092) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 111063828348996) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3277173) (lf 95118293049477) (lf 95118293049477)) (node (lf 130853629149350) (lf 11275206696) (lf 130853629149350) (lf 130853629149350)) (node (lf 50033483997203) (lf 7453151215494289850380) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724918087124272185396) (lf 7674728341350577111096) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 29139004497941) (lf 85771570872336) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487979) (lf 123156980039726) (lf 33539064487979) (lf 33539064487979)) (node (lf 12765696388745191309338) (lf 93468420816916) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846332125) (lf 8707908145663846449220) (lf 16846332125) (lf 16846332125))) (node (node (lf 103914386186381) (lf 1116978477548142616) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393151111) (lf 136351925076026) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990891) (lf 114360350015526) (lf 1990891) (lf 1990891)) (lf 3326221)))) (node (node (node (node (lf 90119) (lf 3522845) (lf 90119) (lf 90119)) (node (lf 270359) (lf 116553870114840) (lf 270359) (lf 270359)) (node (lf 12101532530700077023240) (lf 117661971955796) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1876165) (lf 120957688315946) (lf 1876165) (lf 1876165))) (node (node (lf 110512261111941) (lf 3391829) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 136349911810076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405666967751) (lf 103363220307976) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148748914294828) (lf 115462680232016) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 11745222791) (lf 286744) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 1008900880973856812) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995624981) (lf 127552744914956) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 129754720993336) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 9664102416) (lf 12282159251) (lf 12282159251)) (node (lf 33539064438813) (lf 14362001460) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332555702301) (lf 7453313349478921994260) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153055660864929980) (lf 8707908148962381332554) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 872488965) (lf 3391789) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 16643981336) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 8265069196502723313736) (lf 1663051) (lf 1663051)) (node (lf 66528037642343) (lf 108863597101106) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 1053944579064430763) (lf 963856089681149980) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62127843434569) (lf 8707691939896383438856) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856946281) (lf 129757942218856) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 13087719478) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107859607) (lf 900814490990870572) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 7453367388276404027404) (lf 134705007206597) (lf 134705007206597)) (node (lf 13872528070710125199416) (lf 127555966140476) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 3959660571) (lf 9664593936) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 981897974504865844) (lf 1613893) (lf 1613893)) (node (lf 1585337444088905808) (lf 9002893894868871446548) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 8658034801) (lf 127558113624156) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 125355869667460) (lf 6346436651858344083484) (lf 125355869667460) (lf 125355869667460)) (node (lf 8634058124478159274122) (lf 1008926169741606988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 129754720993336) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 3195245) (lf 42334217805837) (lf 42334217805837)) (node (lf 15906349229) (lf 981877083783725096) (lf 15906349229) (lf 15906349229)) (node (lf 123709085573321) (lf 115457848393736) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662547) (lf 115460666966066) (lf 16443662547) (lf 16443662547))) (node (node (lf 10403094675) (lf 79168327057424) (lf 10403094675) (lf 10403094675)) (node (lf 31339638497305) (lf 95662612316206) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164759) (lf 120955675049996) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255266907) (lf 8707800059272789360708) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129237020685) (lf 783712100156669976) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834058006599) (lf 136351656640566) (lf 47834058006599) (lf 47834058006599)) (node (lf 876647) (lf 129752305074196) (lf 876647) (lf 876647)) (lf 3482023))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981128999046) (lf 900805692213329948) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 59928820162573) (lf 76974940848136) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 120959433146436) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 3424633) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 963862685006004264) (lf 1466419) (lf 1466419)) (node (lf 120410953392339) (lf 8707529812508821061644) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114419) (lf 8707746009480191049784) (lf 16712114419) (lf 16712114419))) (node (node (lf 83418980840614172431630340) (lf 6346436645261274316816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104750433446281242) (lf 8265096203806836424750) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 138003542139083) (lf 107762072190996) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846135485) (lf 114362497499206) (lf 16846135485) (lf 16846135485))) (node (node (lf 103914654638229) (lf 94561490010136) (lf 103914654638229) (lf 103914654638229)) (node (lf 7896134315035445444742) (lf 113263120072776) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 129753513033766) (lf 1876069) (lf 1876069)) (lf 3457297)))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 1106053) (lf 1106053)) (node (lf 188431) (lf 12214255640) (lf 188431) (lf 188431)) (node (lf 128107132035271) (lf 136353669906516) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 7674647268860702900266) (lf 6912794663) (lf 6912794663))) (node (node (lf 900812293645844612) (lf 3424599) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 954848888547278876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131405532717199) (lf 1114120) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 129756331606096) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 11274616867) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 109962706092076) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045637) (lf 6936804511016068513804) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880279) (lf 9003074058645175894072) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 954842291477315600) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 16643981364) (lf 12685107357) (lf 12685107357)) (node (lf 123709890978005) (lf 8560117993903508357140) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 120960238452816) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 4630618117) (lf 4630618117)) (node (lf 10805813393) (lf 109958679560216) (lf 10805813393) (lf 10805813393)) (node (lf 58829979639883) (lf 954876376337989708) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642313) (lf 120958225186866) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476885643) (lf 3539297) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 94569274638376) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 7748515291257270468616) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991999184976) (lf 7674674294856513683506) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 720655664502898824) (lf 622659) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 828762948696850582) (lf 1008900880974053420) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1098999269653364932) (lf 8707745985290935238668) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303956283625) (lf 7674737355146901635140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361555) (lf 900799097828081680) (lf 10537361555) (lf 10537361555)) (node (lf 97926090784102505085681668) (lf 1008922871206674484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585337444088807456) (lf 8117477200926966628372) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 2105569) (lf 134156257230956) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4765048839) (lf 3178821) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 756690504405811228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 8265096221399022469198) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117020816129425576) (lf 111063291478076) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017453136196747268) (lf 3375473) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1433647) (lf 7822257249148155150376) (lf 1433647) (lf 1433647)) (node (lf 123159329751240) (lf 129751499767816) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315731) (lf 7231970454783723536440) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 79169937670160) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 100067235512366) (lf 136901614297257) (lf 136901614297257)) (node (lf 135254360342678) (lf 8707854071681992327180) (lf 135254360342678) (lf 135254360342678)) (node (lf 2056411) (lf 9002956971651933814852) (lf 2056411) (lf 2056411))) (node (node (lf 85837127537679366701088780) (lf 900805692213133336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 98531217785703672605851654) (lf 1116992771199991862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 8707908119275567382548) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260681))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 1008892084880834588) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625468941) (lf 8559919828922833928200) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 114362497499206) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3187075) (lf 1140973575) (lf 1140973575)) (node (lf 102816619585683) (lf 8265069178910537269288) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 7674611223571009454092) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114389) (lf 111063023042616) (lf 16712114389) (lf 16712114389))) (node (node (lf 85771907383428) (lf 8264898028930557345808) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 981884780365135924) (lf 138001394393267) (lf 138001394393267)) (node (lf 1126020867820241050) (lf 115458653700116) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 17248919773) (lf 129755660517446) (lf 17248919773) (lf 17248919773))) (node (node (lf 121508719763613) (lf 981879282806915096) (lf 121508719763613) (lf 121508719763613)) (node (lf 1646665) (lf 136352864600136) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 9002893904764476096550) (lf 7852630117) (lf 7852630117)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 1319055) (lf 102262098051096) (lf 1319055) (lf 1319055)) (node (lf 128106595131529) (lf 136354072559706) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 103365502009386) (lf 15638257831) (lf 15638257831))) (node (node (lf 1812045835) (lf 3391835) (lf 1812045835) (lf 1812045835)) (node (lf 129204361732267) (lf 85769423781916) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071971074416623758) (lf 134149546344456) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584210991) (lf 134154512400466) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907356971112272592904) (lf 94562496708652) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 12544308438262509879316) (lf 101164465455116) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577650871) (lf 8707746011679214305340) (lf 16577650871) (lf 16577650871))) (node (node (lf 84626873552489231146975240) (lf 100065222246416) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 565315) (lf 1008916274136809524) (lf 565315) (lf 565315)) (node (lf 121510733455517) (lf 9002857866071852417044) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105595) (lf 8560280156475442823248) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122437) (lf 3309875) (lf 1122437) (lf 1122437)) (node (lf 319523) (lf 7516815384) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 1117005965339246668) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 107764488110136) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 59927477723149) (lf 7600842277067709333544) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192781) (lf 7674737322161552801800) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132188991568) (lf 7453367409167124955186) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 936836693155233928) (lf 14227767363) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107986125593821334) (lf 927836088755142700) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9003002017000365523092) (lf 111060070252556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058410315284712) (lf 7748542345840383574084) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627475) (lf 1008885487811264528) (lf 12550627475) (lf 12550627475)) (node (lf 125908377215173) (lf 119854284357684) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709823778976) (lf 8707800032884510294036) (lf 123709823778976) (lf 123709823778976)) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3293509) (lf 13355786375) (lf 13355786375)) (node (lf 127005338443943) (lf 7822194192156302082076) (lf 127005338443943) (lf 127005338443943)) (node (lf 59929625469003) (lf 9150593980134220103758) (lf 59929625469003) (lf 59929625469003)) (node (lf 1925227) (lf 127555966140476) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3506545) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 113260972589096) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329702032) (lf 81373255860236) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 8560136028093227171896) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 79172353589264) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475176) (lf 11677564974) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 7231871355800711905300) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 134153572876356) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 963856087935844376) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 113812943986823) (lf 116560715481146) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876163) (lf 103365233573926) (lf 1876163) (lf 1876163)) (lf 3195149))) (node (node (node (lf 79791760605869319544422404) (lf 3490127) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416524455) (lf 109961632350236) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 7231790284410349322248) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722712141) (lf 127556637229126) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5301723143) (lf 3383707) (lf 5301723143) (lf 5301723143)) (node (lf 102266796662930) (lf 9150593959243499175976) (lf 102266796662930) (lf 102266796662930)) (node (lf 8929206034056162730178) (lf 103363488743436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 114361557975096) (lf 2023543) (lf 2023543))) (node (node (lf 116558702747780) (lf 7379472327789397770256) (lf 116558702747780) (lf 116558702747780)) (node (lf 846779546229620890) (lf 102259682132020) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555817045) (lf 129752305074196) (lf 53332555817045) (lf 53332555817045)) (node (lf 16443613373) (lf 8707800062571324244042) (lf 16443613373) (lf 16443613373))) (node (node (lf 121508719730829) (lf 819750793317302296) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729796874311) (lf 14630469708) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 9002956955159259398182) (lf 16443580645) (lf 16443580645)) (lf 3424537))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 90117) (lf 90117)) (node (lf 8117414155484147122316) (lf 109955995041816) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259970569) (lf 123159127523406) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 108863060230186) (lf 1941733) (lf 1941733))) (node (node (lf 110512261111943) (lf 3227987) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416524425) (lf 119857237147676) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300615) (lf 93467615510536) (lf 114912858300615) (lf 114912858300615)) (node (lf 110016382146554406048989228) (lf 120959835799626) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892722831) (lf 85766403489816) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286643) (lf 94563100688428) (lf 33538930286643) (lf 33538930286643)) (node (lf 1744981) (lf 115458116829196) (lf 1744981) (lf 1744981)) (node (lf 7986896951) (lf 115461069619256) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838675991) (lf 783705503489703952) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 622644) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 97866467393556) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058959936684220) (lf 129755928952906) (lf 1153058959936684220) (lf 1153058959936684220)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 1318945) (lf 14630469656) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 1008916274136842312) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 101167015591986) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3318163) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 8265096193911231774748) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 7674674271766769500168) (lf 62127843434573) (lf 62127843434573)) (node (lf 16040911023) (lf 127558113624156) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724190736521) (lf 426019) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 900814488574951468) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 7674692288364302270476) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872528070710259515448) (lf 8117504244514963456060) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428900450345582600) (lf 117657408552976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1630403) (lf 119852807847988) (lf 1630403) (lf 1630403)) (node (lf 14832803997) (lf 8117450179329202356244) (lf 14832803997) (lf 14832803997)) (node (lf 2023663) (lf 8560280157574954451026) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 15369314437) (lf 1117009263874179096) (lf 15369314437) (lf 15369314437)) (node (lf 981897982089117834) (lf 981902372551442508) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136904835915945) (lf 1507384) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 42333143965709) (lf 3260777) (lf 42333143965709) (lf 42333143965709)) (node (lf 103915460059277) (lf 900812289283096616) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843385361) (lf 114358336749576) (lf 62127843385361) (lf 62127843385361)) (node (lf 7718199347) (lf 114361155321906) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 1597552) (lf 5570256915) (lf 5570256915)) (node (lf 31339772715033) (lf 837765192095268910) (lf 31339772715033) (lf 31339772715033)) (node (lf 1540295949585793046) (lf 8117504218126684389388) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1153058410180968632) (lf 114362363281476) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8043618171440365453450) (lf 1008885488885170192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8412670170696942895236) (lf 119858981978166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876645) (lf 9002956945263654748180) (lf 876645) (lf 876645)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 3293511) (lf 13356032135) (lf 13356032135)) (node (lf 819750800968704134) (lf 7895990175650529263644) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535388872717) (lf 1117009263874408532) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 114362363281476) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3309941) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130853629149326) (lf 136350717116456) (lf 130853629149326) (lf 130853629149326)) (node (lf 63228026183699) (lf 81373255860236) (lf 63228026183699) (lf 63228026183699)) (node (lf 112434528969722038816768052) (lf 107764488110136) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 11677859886) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439179) (lf 97866467393556) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846332093) (lf 9003056050843736145988) (lf 16846332093) (lf 16846332093))) (node (node (lf 121506572230797) (lf 11274616856) (lf 121506572230797) (lf 121506572230797)) (node (lf 127007486173319) (lf 7822320309438543102010) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925315) (lf 1359910) (lf 1925315) (lf 1925315)) (lf 3375377)))) (node (node (node (node (lf 155655) (lf 3359007) (lf 155655) (lf 155655)) (node (lf 270351) (lf 119852807651352) (lf 270351) (lf 270351)) (node (lf 114912455614661) (lf 119860995244116) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 127554758180906) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 900805692481929244) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 107761266884616) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726061) (lf 1704016) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706439) (lf 548888) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 94565516607532) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135158341) (lf 129751768203276) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 134152767569976) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 900799095143563280) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 14630469684) (lf 33538661785629) (lf 33538661785629)) (node (lf 51132995575837) (lf 7748461254658811691028) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 9003074068540780544074) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 109956263641112) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 954873079682203720) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129454243913) (lf 114361155321906) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13624254603) (lf 3473761) (lf 13624254603) (lf 13624254603)) (node (lf 1053937981860438154) (lf 8265123215508996046876) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 44535523123217) (lf 103363220307976) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084186217) (lf 134155988795496) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 114908697043081) (lf 13087752250) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 927836086473424940) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 7674728317161321299980) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554793) (lf 129754989428796) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107144219) (lf 136349106503696) (lf 6107144219) (lf 6107144219)) (node (lf 46734412161093) (lf 1008919572671742004) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401323032608) (lf 8707754996888236507156) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 8658034785) (lf 129757136912476) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 15302197380) (lf 756690502795198492) (lf 15302197380) (lf 15302197380)) (node (lf 44535388921925) (lf 123152819290188) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 134152767569976) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81000833945388945089052676) (lf 3244397) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218125) (lf 1008898681950601256) (lf 15906218125) (lf 15906218125)) (node (lf 114912858284177) (lf 9002956938666584981512) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 120958225186866) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 837748699420622864) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 927837185984856110) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804116066455) (lf 127552744914956) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 115461874925636) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 85765396856856) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630151028807) (lf 900819986133090358) (lf 56630151028807) (lf 56630151028807)) (node (lf 942183) (lf 134150351650836) (lf 942183) (lf 942183)) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 3195211) (lf 13745036271621) (lf 13745036271621)) (node (lf 1035927981531652230) (lf 85767007666204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59929625468997) (lf 6789032397843495747592) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 127556503011396) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284441139) (lf 1008898681950797864) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092925651) (lf 91268860657676) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 9002893914660080746552) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840616371454885892) (lf 756683905725431824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11585104750433446215706) (lf 12214255668) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 121510733373595) (lf 108861583835156) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248985325) (lf 8560226107782356140102) (lf 17248985325) (lf 17248985325))) (node (node (lf 121506840682645) (lf 11543085080) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 116561655005256) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 101166210285606) (lf 7315726437) (lf 7315726437)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 1138821) (lf 1138821)) (node (lf 1288047087359016974) (lf 100063074762776) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 114912455614601) (lf 123159664394326) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 97867943788586) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294115631238) (lf 3473751) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 90068884532266470469812234) (lf 963856087936237596) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1071971074416656582) (lf 120955406614536) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7584211051) (lf 134154378182736) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 11274838056) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 11543347244) (lf 64325255864341) (lf 64325255864341)) (node (lf 51132995510293) (lf 7231952416195958210572) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 7453367414664683094076) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 981863889644191760) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 109956263641140) (lf 12684992669) (lf 12684992669)) (node (lf 15101305051) (lf 9002839851673342902292) (lf 15101305051) (lf 15101305051)) (node (lf 1007727) (lf 127557308317776) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630683653) (lf 3162419) (lf 4630683653) (lf 4630683653)) (node (lf 15100813469) (lf 113254932774936) (lf 15100813469) (lf 15100813469)) (node (lf 99740291233317385855918146) (lf 963883575726948428) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642281) (lf 127555295051826) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3162467) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898317) (lf 774711499985092648) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750395977) (lf 107761266884616) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 9002839868166017318962) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7674566190327676371080) (lf 1597516) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107986675685277862) (lf 94565516804140) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 990909030104334484) (lf 9002893890470824935436) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303956283577) (lf 108864805060676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361547) (lf 927820693310636048) (lf 10537361547) (lf 10537361547)) (node (lf 97926681079912863791333380) (lf 116555749425204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 8707773011286746021908) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249018081) (lf 9003056064037875679324) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9597689991) (lf 3195205) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 774704901304713244) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132458688581) (lf 954876378217087054) (lf 51132458688581) (lf 51132458688581)) (node (lf 1049465172316979368) (lf 114361826410556) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017453136398098436) (lf 3441009) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1360147563759878158) (lf 8264979106917989695528) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 114912791167120) (lf 134149546344456) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846315699) (lf 7674692312553558081592) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 927820693310210064) (lf 12013756563) (lf 12013756563)) (node (lf 12416630952) (lf 9150404811357684154414) (lf 12416630952) (lf 12416630952)) (node (lf 135254360244374) (lf 8707908114877520871436) (lf 135254360244374) (lf 135254360244374)) (node (lf 2056379) (lf 120959433146436) (lf 2056379) (lf 2056379))) (node (node (lf 85837127663781805736280084) (lf 85767007469592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821732469624815622) (lf 109963645616186) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 9003056024455457079316) (lf 1892581) (lf 1892581)) (lf 3293449))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 85769423585308) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947140) (lf 9002641686692668473352) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 115462009143366) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3219847) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 9150539916047970631720) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 93467883945996) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 8117477220718175928376) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558702747794) (lf 756683909751963664) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 100063074762804) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020867820175514) (lf 1212436) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 17248919741) (lf 134153707094086) (lf 17248919741) (lf 17248919741))) (node (node (lf 103914386137229) (lf 1008900880973791256) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453701) (lf 13825065036) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 108862791794726) (lf 7315693637) (lf 7315693637)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 1269911) (lf 13422362648) (lf 1269911) (lf 1269911)) (node (lf 128107132035209) (lf 15033303136) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 7453367404769078444074) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885787659) (lf 3473755) (lf 2885787659) (lf 2885787659)) (node (lf 102815948431499) (lf 1116978477548535836) (lf 102815948431499) (lf 102815948431499)) (node (lf 1071970524325265550) (lf 97865662087176) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7449731119) (lf 1802332) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389073414974177288) (lf 11543085091) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 119858310889516) (lf 31339772796967) (lf 31339772796967)) (node (lf 12544308438262509764628) (lf 8117396131735627300876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9150697582724241866934) (lf 108864268189756) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330320810210796666888) (lf 102264245534736) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 581699) (lf 109958679560244) (lf 581699) (lf 581699)) (node (lf 14832853149) (lf 7453367392674450538516) (lf 14832853149) (lf 14832853149)) (node (lf 2105591) (lf 120960372670546) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3326259) (lf 13221568645) (lf 13221568645)) (node (lf 352291) (lf 1008919572671741976) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 981901273039798348) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 108863999754296) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 15944059559947) (lf 3309923) (lf 15944059559947) (lf 15944059559947)) (node (lf 1351112876580225036) (lf 8264925063722461151272) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 53331750395921) (lf 108860778528776) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 7674728338052042227762) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155217544) (lf 14228676692) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1515577) (lf 9150539918246993887276) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 8117477196528920117260) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445854497302812360888) (lf 111063828348996) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111123) (lf 79172354015248) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853765) (lf 123152819290164) (lf 117111478853765) (lf 117111478853765)) (node (lf 140752589652128) (lf 9002947938064399990804) (lf 140752589652128) (lf 140752589652128)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 3342661) (lf 11208351879) (lf 11208351879)) (node (lf 100616656707719) (lf 8264916049926136627228) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132458688525) (lf 1117005965339525198) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449976939) (lf 129754989428796) (lf 7449976939) (lf 7449976939))) (node (node (lf 86321394720901) (lf 3539313) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 116559507521576) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 6789068428839538032652) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9002857885863061717048) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 1116971880478343184) (lf 1220629) (lf 1220629)) (node (lf 136351858475176) (lf 113261375242286) (lf 136351858475176) (lf 136351858475176)) (node (lf 67626072694859) (lf 7748380189865518874644) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 8560280149878373056580) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023060679) (lf 117660227125306) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 107763280150566) (lf 1925351) (lf 1925351)) (lf 3244301))) (node (node (node (lf 79791760605869320014209030) (lf 3539279) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11342766217) (lf 10469605404) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 7748299118475156291592) (lf 1695823) (lf 1695823)) (node (lf 62129722712109) (lf 129755660517446) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301985295) (lf 3506559) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700723) (lf 1116985074618597416) (lf 133053390700723) (lf 133053390700723)) (node (lf 8043744303020015894674) (lf 107761535320076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 8117504242315940200504) (lf 8121147507) (lf 8121147507))) (node (node (lf 1237015) (lf 774698305845559312) (lf 1237015) (lf 1237015)) (node (lf 1126003273486450858) (lf 954865381221548084) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817037) (lf 134150351650836) (lf 53332555817037) (lf 53332555817037)) (node (lf 16443482301) (lf 115462277578826) (lf 16443482301) (lf 16443482301))) (node (node (lf 6936696433977169445004) (lf 837765192095219736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120453641) (lf 15033172044) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 97867943788586) (lf 15638241477) (lf 15638241477)) (lf 3490073))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 155653) (lf 155653)) (node (lf 8117414157133615890572) (lf 5100699672) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729796874249) (lf 13825343566) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 114360618450986) (lf 16443547845) (lf 16443547845))) (node (node (lf 92918464454789) (lf 3277139) (lf 92918464454789) (lf 92918464454789)) (node (lf 15637881001) (lf 123155772080156) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967755) (lf 97865662087176) (lf 131405666967755) (lf 131405666967755)) (node (lf 13429734148749316948012) (lf 127556905664586) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 11745222795) (lf 94560953065496) (lf 11745222795) (lf 11745222795)) (node (lf 31339638579221) (lf 954857684640104492) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 1146892) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 120958627840056) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691175955) (lf 95667175669776) (lf 3691175955) (lf 3691175955)) (node (lf 33539064504365) (lf 13825065012) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767885) (lf 6936804515414115024916) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058959399813308) (lf 134153975529546) (lf 1153058959399813308) (lf 1153058959399813308)))) (node (node (node (lf 873778601320824964) (lf 3309867) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 2214830105) (lf 15033171992) (lf 2214830105) (lf 2214830105)) (node (lf 1044949476249747592) (lf 109958679593032) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9076870068535266164902) (lf 103366038880306) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3375457) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 954848890426392604) (lf 129205167022219) (lf 129205167022219)) (node (lf 44535523155985) (lf 101164197019656) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040714415) (lf 129757136912476) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059469) (lf 548916) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107957911) (lf 7822320301741961707564) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 103363488743436) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872496543863466164280) (lf 8707800054874742849596) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1269787) (lf 119856431841296) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 123151745384500) (lf 1663171) (lf 1663171)) (node (lf 1008927827197329564) (lf 8560172037099036901396) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 140754267586798) (lf 9003002015344788996178) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 11544100996) (lf 123152819290136) (lf 11544100996) (lf 11544100996)) (node (lf 1053955576127045770) (lf 1008923970718318668) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 128108608430249) (lf 120958627840056) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 92364077432872) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 8117504215927661133832) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 8117504239017405317170) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 11677368366) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804116164807) (lf 8707800028486463782924) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 8117504248913009967172) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 1116971880479064080) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 123157516910646) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942181) (lf 120956211920916) (lf 942181) (lf 942181)) (lf 3326211))) (node (node (node (lf 7305658333200028598407) (lf 3342663) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531660455) (lf 9150368772665060474908) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59929625501773) (lf 1117015860944175200) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 115461874925636) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 3252619) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130853629116558) (lf 900812289551695912) (lf 130853629116558) (lf 130853629116558)) (node (lf 102158438002440724053245970) (lf 8117234002149041668108) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724904574675183108148) (lf 8117450199120411656248) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46732801155093) (lf 7822122127965194256400) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 136351119769646) (lf 33539064422427) (lf 33539064422427)) (node (lf 138003542139091) (lf 101165002326036) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846266589) (lf 9003074065242245660740) (lf 16846266589) (lf 16846266589))) (node (node (lf 121508719730843) (lf 92364077334552) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023044231) (lf 8265096210403906191418) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990851) (lf 120957419880486) (lf 1990851) (lf 1990851)) (lf 3408145)))) (node (node (node (node (lf 155659) (lf 3408159) (lf 155659) (lf 155659)) (node (lf 221207) (lf 123151745187864) (lf 221207) (lf 221207)) (node (lf 128106595147973) (lf 123159530176596) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 129753781469226) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 3359063) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32438747504683) (lf 7822320292945868685340) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967695) (lf 108860778528776) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 120960238452816) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892968591) (lf 1597464) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 100067101294636) (lf 64324987412501) (lf 64324987412501)) (node (lf 46734814781461) (lf 134149814779916) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 8707854095871248138296) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 79169937899536) (lf 12282159239) (lf 12282159239)) (node (lf 103916399599773) (lf 15033172020) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839352759550854397980) (lf 101165002326036) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 1056887) (lf 115462680232016) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 4630585349) (lf 4630585349)) (node (lf 6509830169) (lf 954873077803057176) (lf 6509830169) (lf 6509830169)) (node (lf 58829979623499) (lf 9150539933640156676168) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454243881) (lf 115460666966066) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 1053944578930204810) (lf 774711498374479912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 62128917192783) (lf 7305793433487435923464) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 134156257230956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 114909770817677) (lf 13423370312) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669463) (lf 954857684640301100) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206549) (lf 107761535320076) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554745) (lf 134153036005436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959644179) (lf 900799095412162576) (lf 3959644179) (lf 3959644179)) (node (lf 55530505183301) (lf 113257214492724) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585337444088905760) (lf 7674755343157132083220) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 8657969249) (lf 134155183489116) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 15302230148) (lf 6862945485923151052828) (lf 15302230148) (lf 15302230148)) (node (lf 51132727140427) (lf 1117015860944044108) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835670185) (lf 107764756545596) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81000834017446539126980612) (lf 3342701) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304812884109) (lf 100066832859176) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573265) (lf 120955406614536) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 127555295051826) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161191059) (lf 9663873040) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 954858784151732270) (lf 66524279119897) (lf 66524279119897)) (node (lf 135254360342726) (lf 129751768203276) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056435) (lf 8117513256112264724548) (lf 2056435) (lf 2056435))) (node (node (lf 51131384569869) (lf 837755296490422296) (lf 51131384569869) (lf 51131384569869)) (node (lf 43435608825863) (lf 1116992771199696950) (lf 43435608825863) (lf 43435608825863)) (node (lf 843811) (lf 8707854076080038838292) (lf 843811) (lf 843811)) (lf 3178761))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 1384489) (lf 954848888547082268) (lf 1384489) (lf 1384489)) (node (lf 51132458639373) (lf 7231754255613330292744) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 129755526299716) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 92366493548584) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211795902611) (lf 91268860657676) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662549) (lf 108863999754296) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108525670547) (lf 92368640737296) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 100060658843700) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020867820241098) (lf 111060607123476) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248985309) (lf 115462009143366) (lf 17248985309) (lf 17248985309))) (node (node (lf 103914654638221) (lf 954857684640038936) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 123158724870216) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 7674728331454972461094) (lf 7852597349) (lf 7852597349)) (lf 3522833)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 1319067) (lf 12482723864) (lf 1319067) (lf 1319067)) (node (lf 128107132035269) (lf 123159932829786) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 6936804527508742930474) (lf 16577798375) (lf 16577798375))) (node (node (lf 900812294115631236) (lf 3539287) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 102816082665643) (lf 981870486714155036) (lf 102816082665643) (lf 102816082665643)) (node (lf 936862535504150670) (lf 127552476479496) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584211047) (lf 1720402) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 13087604776) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325524299797) (lf 113261241024556) (lf 64325524299797) (lf 64325524299797)) (node (lf 64327672045589) (lf 7453313345080875483148) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781975) (lf 7674728343549600366652) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 1008885487811067920) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916332482716) (lf 927851479636181044) (lf 103916332482716) (lf 103916332482716)) (node (lf 123709890977949) (lf 7674692292762348781588) (lf 123709890977949) (lf 123709890977949)) (node (lf 974959) (lf 129756331606096) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3227955) (lf 9463472261) (lf 9463472261)) (node (lf 15100813457) (lf 116553870311448) (lf 15100813457) (lf 15100813457)) (node (lf 99740291179273090748661770) (lf 1008919572671742028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 129754318340146) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624500363) (lf 3195235) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723179) (lf 783718697629237288) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843418185) (lf 8560172030501967134728) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577380161132323242064) (lf 7674692309255023198258) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936828446616682632) (lf 13826023502) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1107986675685277846) (lf 1116987273641558060) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1098999269653364884) (lf 108861046964236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641238713) (lf 8560181070686570725444) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 954842291477512208) (lf 12550643867) (lf 12550643867)) (node (lf 97926681115941660810297348) (lf 117655261069364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890896033) (lf 7748569341049868779540) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162371) (lf 9003074085033454960744) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3227973) (lf 10134560903) (lf 10134560903)) (node (lf 100617059377319) (lf 94568469331996) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 963883577471844430) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129196200) (lf 1540156) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 86321394720907) (lf 3457393) (lf 86321394720907) (lf 86321394720907)) (node (lf 1360147563759845390) (lf 109962437656616) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 123159329751184) (lf 8707908112678497615880) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 103366441533496) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 954842291477086224) (lf 14161240211) (lf 14161240211)) (node (lf 136351858475176) (lf 102266258800686) (lf 136351858475176) (lf 136351858475176)) (node (lf 1108003719927611542) (lf 9003074034455920082956) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16846315739) (lf 127556503011396) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280076) (lf 927827290380009496) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 12482871354) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925349) (lf 93469628776486) (lf 1925349) (lf 1925349)) (lf 3326217))) (node (node (node (lf 79791760533807327459983364) (lf 3408207) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999369) (lf 100066027552796) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 81372987424776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 1622086) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 8265123222106065813544) (lf 133602945163411) (lf 133602945163411)) (node (lf 133605092909203) (lf 97865930522636) (lf 133605092909203) (lf 133605092909203)) (node (lf 16443547861) (lf 8707773031077955321912) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558232961156) (lf 774698304234946576) (lf 116558232961156) (lf 116558232961156)) (node (lf 102816351084699) (lf 12482723892) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020317460381850) (lf 120956211920916) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17248788669) (lf 114362765934666) (lf 17248788669) (lf 17248788669))) (node (node (lf 121506572181645) (lf 1116987273641295896) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 14227767372) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 111061815083046) (lf 7852564549) (lf 7852564549)) (lf 3375385)))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 1269903) (lf 622616) (lf 1269903) (lf 1269903)) (node (lf 1044949476249747652) (lf 136354475212896) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 8117477213021594533930) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033271307) (lf 3244381) (lf 5033271307) (lf 5033271307)) (node (lf 129205167038635) (lf 7896134290838605381660) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 6936804508817045258248) (lf 1712209) (lf 1712209)) (node (lf 16040943823) (lf 1900648) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728588) (lf 11543273516) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 30239992635415) (lf 123156845821996) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 8707691942095406694412) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 111063291478076) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345598996) (lf 109960827043856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 614467) (lf 113254932774964) (lf 614467) (lf 614467)) (node (lf 15101305045) (lf 7674728321559367811092) (lf 15101305045) (lf 15101305045)) (node (lf 2105583) (lf 127557442535506) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 417827) (lf 113257214492696) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 1008922871206674508) (lf 129206509461643) (lf 129206509461643)) (node (lf 108807751488355205487591464) (lf 111063023042616) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740152582155) (lf 3342691) (lf 24740152582155) (lf 24740152582155)) (node (lf 12684992683) (lf 819747494782468136) (lf 12684992683) (lf 12684992683)) (node (lf 62127843418129) (lf 8560181037701221892104) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852679251) (lf 107764085456946) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 14362894422) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 8265123224305089069100) (lf 31339772813353) (lf 31339772813353)) (node (lf 1761367) (lf 8707773006888699510796) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 8117477227315245695044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627467) (lf 1116971880478769168) (lf 12550627467) (lf 12550627467)) (node (lf 1026937276696404162) (lf 109963377180726) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1153045214430625952) (lf 115458653700116) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3260675))) (node (node (node (lf 13355835527) (lf 3162439) (lf 13355835527) (lf 13355835527)) (node (lf 127005875314855) (lf 783712100559470620) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928551710733) (lf 9150548947436481200212) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742795) (lf 134153036005436) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743109) (lf 3178869) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 119858042454056) (lf 131403384938639) (lf 131403384938639)) (node (lf 50033618231379) (lf 7231790286609372577804) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 7305793459875714990136) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 15944596496403) (lf 6198808649475800924176) (lf 15944596496403) (lf 15944596496403)) (node (lf 16644513960) (lf 116559910174766) (lf 16644513960) (lf 16644513960)) (node (lf 12765561280206010400794) (lf 91269397528596) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16846119099) (lf 8707854102468317904964) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 1008892084880637976) (lf 103914386186389) (lf 103914386186389)) (node (lf 118210990497927) (lf 123157785346106) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 108862791794726) (lf 1990887) (lf 1990887)) (lf 3260685))) (node (node (node (lf 79791760605869320014209028) (lf 3211601) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 15637749927) (lf 113260167282716) (lf 15637749927) (lf 15637749927)) (node (lf 44535523139655) (lf 81372987424776) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129722662989) (lf 134153707094086) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9731956875) (lf 1597475) (lf 9731956875) (lf 9731956875)) (node (lf 133053122240658) (lf 95669054717996) (lf 133053122240658) (lf 133053122240658)) (node (lf 8929188018558074372242) (lf 108861046964236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 8560226100085774745656) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910035) (lf 8264916043329066860560) (lf 1677910035) (lf 1677910035)) (node (lf 1126003273486450842) (lf 981886979388424244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555816989) (lf 6789203541226405904404) (lf 53332555816989) (lf 53332555816989)) (node (lf 15906611389) (lf 8117513259410799607882) (lf 15906611389) (lf 15906611389))) (node (node (lf 8117288054694580748428) (lf 11677319192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259986953) (lf 917580) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 101166478721066) (lf 1908965) (lf 1908965)) (lf 3522841))))) (node (node (node (node (node (lf 286725) (lf 3490077) (lf 286725) (lf 286725)) (node (lf 270363) (lf 113254932578328) (lf 270363) (lf 270363)) (node (lf 12101532530700077023300) (lf 136353267253326) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2007269) (lf 1392682) (lf 2007269) (lf 2007269))) (node (node (lf 110510650499205) (lf 3342675) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749897) (lf 10469900316) (lf 15637749897) (lf 15637749897)) (node (lf 114912858300559) (lf 101164197019656) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429720636300764741676) (lf 129755928952906) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13892706443) (lf 94562496643096) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 963864884029063212) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045651) (lf 120955675049996) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 127555697705016) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 837748699420852240) (lf 5838921751) (lf 5838921751)) (node (lf 33539064504349) (lf 14227767348) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 7231952420594004721684) (lf 53332555767837) (lf 53332555767837)) (node (lf 1126034063100707004) (lf 8707854105766852788298) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 2214830097) (lf 917528) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476249731208) (lf 1117002666804346952) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 107764085456946) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3408225) (lf 10403029131) (lf 10403029131)) (node (lf 837765199746654346) (lf 9150539909450900865052) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 53331750412361) (lf 8560117987306438590472) (lf 53331750412361) (lf 53331750412361)) (node (lf 1076488969238724782) (lf 134155183489116) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 114908697059465) (lf 1597492) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669491) (lf 8265042159511796252716) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 8707709956493916209164) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259417144) (lf 9002947960054632546364) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946378259) (lf 123154966773776) (lf 1946378259) (lf 1946378259)) (node (lf 1728707) (lf 7516815412) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 8707745989688981749780) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 9003056058540317540434) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1613957) (lf 3391803) (lf 1613957) (lf 1613957)) (node (lf 15302230184) (lf 136347495825432) (lf 15302230184) (lf 15302230184)) (node (lf 1053962173196812426) (lf 117655261069388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899593) (lf 127555697705016) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932933) (lf 3178861) (lf 42333143932933) (lf 42333143932933)) (node (lf 12684992653) (lf 927833887449972776) (lf 12684992653) (lf 12684992653)) (node (lf 101553901283135817486237712) (lf 8560226073697495678984) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846332147) (lf 9002947954557074407474) (lf 16846332147) (lf 16846332147))) (node (node (lf 10134659219) (lf 702640708586242064) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 900815587817979950) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 115458116829196) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332443) (lf 8560226106682844512324) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537050976269) (lf 774704900767711256) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 12214730806) (lf 1630279) (lf 1630279)) (node (lf 827427) (lf 127553281785876) (lf 827427) (lf 827427)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 1035923583082487942) (lf 10469408796) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51132727140365) (lf 5460866824533992112136) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 1605700) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523466) (lf 3375481) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1071952929991475342) (lf 927833887450169384) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102158438020455122562727954) (lf 8559955859918876213260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087123332661300) (lf 8560172056890246201400) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 46732801187861) (lf 9150287701274697891856) (lf 46732801187861) (lf 46732801187861)) (node (lf 11584825526706189451290) (lf 95665028431918) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 121510733439131) (lf 103364025614356) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846266557) (lf 8117477228414757322822) (lf 16846266557) (lf 16846266557))) (node (node (lf 88521223348365) (lf 783720896249823256) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489772093634) (lf 13422395464) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1089999768121016514) (lf 127554489745446) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3440913)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 221199) (lf 7516618776) (lf 221199) (lf 221199)) (node (lf 110514274869385) (lf 14227996756) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 134151828045866) (lf 7986798663) (lf 7986798663))) (node (node (lf 900799099506311300) (lf 3408215) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267570048622626) (lf 8265042150715703230492) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 131405532717255) (lf 114358336749576) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307833233580) (lf 127557308317776) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600842263877932630150) (lf 13087506460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 102266124582956) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158293) (lf 97865930522636) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 9003056044246666379320) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 927820693310439440) (lf 14429642887) (lf 14429642887)) (node (lf 12685107373) (lf 917556) (lf 12685107373) (lf 12685107373)) (node (lf 12839366271999003951132) (lf 8117396136133673811988) (lf 12839366271999003951132) (lf 12839366271999003951132)) (node (lf 1056879) (lf 8117513262709334491216) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 1409392645) (lf 1409392645)) (node (lf 6509830161) (lf 1008916274136809496) (lf 6509830161) (lf 6509830161)) (node (lf 50032947060747) (lf 1008916275210747976) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642341) (lf 1458226) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422538) (lf 6862963506918730334248) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 53331750412305) (lf 7674728314962298044424) (lf 53331750412305) (lf 53331750412305)) (node (lf 70926084186193) (lf 6936804531906789441586) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 114909770817673) (lf 622627) (lf 114909770817673) (lf 114909770817673)) (node (lf 135801968418983) (lf 981879282807177260) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 8117450174931155845132) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 7453376426261984362564) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6107389979) (lf 8265042144118633463824) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943860034904130) (lf 981901273039798324) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12987084341976316379168) (lf 111060607123476) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 2105593) (lf 134155988795496) (lf 2105593) (lf 2105593)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 1368103) (lf 92369446043676) (lf 1368103) (lf 1368103)) (node (lf 59928820162635) (lf 136347495825484) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425608) (lf 108864268189756) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017453136398098442) (lf 3285391) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1062952877763674252) (lf 102265856147496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085524113) (lf 127552476479496) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880243) (lf 134152364916786) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 900799095143333904) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 981880382318608430) (lf 66524279021593) (lf 66524279021593)) (node (lf 118211594469526) (lf 134149814779916) (lf 118211594469526) (lf 118211594469526)) (node (lf 2056427) (lf 8560235113882099269700) (lf 2056427) (lf 2056427))) (node (node (lf 85835946946058649289785356) (lf 10469212184) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687948871) (lf 8265096208204882935862) (lf 56630687948871) (lf 56630687948871)) (node (lf 942187) (lf 9003001981259928535060) (lf 942187) (lf 942187)) (lf 3211529))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 981870486713958428) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 76974940848136) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 134153572876356) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3539321) (lf 1140973579) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 1116985074618302504) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361361107) (lf 93467883945996) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712114405) (lf 8560181064089500958776) (lf 16712114405) (lf 16712114405))) (node (node (lf 117108525670533) (lf 756683907336044560) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648923) (lf 927841584031383604) (lf 103916399648923) (lf 103916399648923)) (node (lf 990912328639266970) (lf 114359142055956) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17248985277) (lf 127556637229126) (lf 17248985277) (lf 17248985277))) (node (node (lf 121506840682637) (lf 963864884028997656) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 13422690376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 7748515307749944885286) (lf 7047258181) (lf 7047258181)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 1319063) (lf 1008908577555300376) (lf 1319063) (lf 1319063)) (node (lf 114912455598217) (lf 14630649946) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 7674692304856976687146) (lf 15638257863) (lf 15638257863))) (node (node (lf 1138699) (lf 3359067) (lf 1138699) (lf 1138699)) (node (lf 96218878664843) (lf 1008892084881031196) (lf 96218878664843) (lf 96218878664843)) (node (lf 1071971074416656526) (lf 129751499767816) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584211023) (lf 120960372670546) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 94561490010147) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950966136852) (lf 116559775957036) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327135043605) (lf 7674674273965792755724) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781943) (lf 107764756545596) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 79172353818640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1597507) (lf 954873077803057204) (lf 1597507) (lf 1597507)) (node (lf 14832853205) (lf 103364025614356) (lf 14832853205) (lf 14832853205)) (node (lf 1720445434587955310) (lf 134154378182736) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 10000343173) (lf 10000343173)) (node (lf 123156108116112) (lf 123151745384472) (lf 123156108116112) (lf 123156108116112)) (node (lf 99740291233316286277107722) (lf 113257214492748) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500509225) (lf 103366441533496) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 95668786282536) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388905489) (lf 9002893888271801679880) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323209296) (lf 9002857882564526833714) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155233932) (lf 14227767331) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107986675685179542) (lf 8265069181109560524844) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098995421161226388) (lf 7674755338759085572108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141303956185273) (lf 7674755369545411149892) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698127515) (lf 981863889644388368) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115943859833552900) (lf 1008926169741606964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140752589652176) (lf 114359142055956) (lf 140752589652176) (lf 140752589652176)) (lf 3187075))) (node (node (node (lf 11208302727) (lf 3260741) (lf 11208302727) (lf 11208302727)) (node (lf 96218610196615) (lf 7379472334386467536924) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 1008919573745631310) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117020815994978472) (lf 120958896275516) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 95117487743115) (lf 3482023) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328842320922066958) (lf 11274911784) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1008921229322158224) (lf 9003074032256896827400) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056519836713138) (lf 8117414170323392626744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161436819) (lf 1008885487810838544) (lf 14161436819) (lf 14161436819)) (node (lf 16644513974) (lf 109962840309806) (lf 16644513974) (lf 16644513974)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 129755526299716) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663780156267462668) (lf 954848888546885656) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127007486189767) (lf 113262180548666) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990885) (lf 101166210285606) (lf 1990885) (lf 1990885)) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333122668064743432) (lf 102265050841116) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 100344827939109294114947084) (lf 6789068426640514777096) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 120959567364166) (lf 1941613) (lf 1941613))) (node (node (lf 5301723147) (lf 3359103) (lf 5301723147) (lf 5301723147)) (node (lf 133603213598867) (lf 1008898683024703528) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361344659) (lf 101164465455116) (lf 133605361344659) (lf 133605361344659)) (node (lf 1117027414004498644) (lf 9002920936257845018680) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 954848892909928580) (lf 94567664025616) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001260109979) (lf 900822184887795764) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 127553281785876) (lf 1810525) (lf 1810525)) (node (lf 16443613405) (lf 8117504252211544850506) (lf 16443613405) (lf 16443613405))) (node (node (lf 121508719730837) (lf 95661001654296) (lf 121508719730837) (lf 121508719730837)) (node (lf 40136939708425) (lf 14362001484) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 115459861659686) (lf 15906709733) (lf 15906709733)) (lf 3408153)))) (node (node (node (node (lf 1204363) (lf 3424553) (lf 1204363) (lf 1204363)) (node (lf 1237135) (lf 13825064984) (lf 1237135) (lf 1237135)) (node (lf 936859236700815496) (lf 16643981424) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 8117504234619358806058) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885804043) (lf 3277149) (lf 2885804043) (lf 2885804043)) (node (lf 129204227498123) (lf 9150512887853136592924) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535523156041) (lf 7231952413996934955016) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943791) (lf 1933420) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728584) (lf 13087637548) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11437512781245968695318) (lf 11543642156) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 134705007206611) (lf 7231970430594467725324) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 8707773033276978577468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 9664299024) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 680003) (lf 116553870311476) (lf 680003) (lf 680003)) (node (lf 123709890928797) (lf 7748515297854340235284) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056439) (lf 129756465823826) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155205) (lf 3424565) (lf 1155205) (lf 1155205)) (node (lf 11611218053) (lf 1008922871206674456) (lf 11611218053) (lf 11611218053)) (node (lf 129207314768011) (lf 116555749425228) (lf 129207314768011) (lf 129207314768011)) (node (lf 108807751488355205353373736) (lf 114361557975096) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42333143932939) (lf 3178857) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234445) (lf 837761893560385576) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 111059801817096) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 108863597101106) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422724115) (lf 14631329882) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 1008900882047959084) (lf 31339772813337) (lf 31339772813337)) (node (lf 47834326425623) (lf 9002920912068589207564) (lf 47834326425623) (lf 47834326425623)) (node (lf 1121531563521933496) (lf 8707773037675025088580) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111115) (lf 8265069165716397735952) (lf 14698111115) (lf 14698111115)) (node (lf 954873085387358340) (lf 12214435894) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140752589553824) (lf 8117513229723985657876) (lf 140752589553824) (lf 140752589553824)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 3211591) (lf 11208417415) (lf 11208417415)) (node (lf 100617059360903) (lf 95667980976156) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132727140421) (lf 1008922872280514644) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315742763) (lf 108864805060676) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293082253) (lf 3228021) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218677297294) (lf 123156577386536) (lf 96218677297294) (lf 96218677297294)) (node (lf 63228026200147) (lf 7305577262904345001996) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724918087124272316468) (lf 7453367412465659838520) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 15944596496389) (lf 702640710196887568) (lf 15944596496389) (lf 15944596496389)) (node (lf 1531963) (lf 117659421818926) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 9002758786880050085908) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846332141) (lf 9003002007648207601732) (lf 16846332141) (lf 16846332141))) (node (node (lf 121506572230805) (lf 85769423388696) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 12483166266) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 111061815083046) (lf 1892547) (lf 1892547)) (lf 3293453))) (node (node (node (lf 92918464454791) (lf 3244369) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 116558702215196) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758551566) (lf 8707529810309797806088) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129722466349) (lf 114362765934666) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 13087408144) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 837764092583641132) (lf 133053390676114) (lf 133053390676114)) (node (lf 8929206032956583854226) (lf 111060070252556) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 8707800052675719594040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910023) (lf 774698308261478416) (lf 1677910023) (lf 1677910023)) (node (lf 1126003273486385306) (lf 102262098051124) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51133398294605) (lf 6936777493816350752788) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058959936815324) (lf 120959835799626) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 8117414157133615939732) (lf 1116988373152940056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874309) (lf 16643981388) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 103365502009386) (lf 16443613413) (lf 16443613413)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p35644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c00e808ca1cf006c04650e58c4218743d250e3852a0dea176c23d05d943862868cb2a1bf0e245f050dd8ea60df286dc3a709f94366305804d0c7601e4462c8c50fa7228c3e950d78c32099286ac0f305a9434e3a9837ea1a306d410050cf8ce602d415650cd8b421362865c23101be04da864c6070499431e6778cf9056a342a862c5ef0c75430e17090c18d461a7c2f343b187320ec285fc427084612241f74a8b935a2a2c0608b22a17342e47aa83fd1e65208615b8820a173100c1fb8f6ea16f42dc85c8d2f08aa354285cd0b72172114c69850bd880617bc1da50bb84f20cd413550b988b242de69e8d3b08d634a285ac46708c6114479e50b3990e045467b50b19fc642c45b58347172142c67f18a00a15f010c0b850ad8f3e1e643a04f5d88b6115c7ae50ab8476028c14950a9858e20aa853c5f3076d208623785f30cbe0e6411d809b00620a4c41083b690b3228c42c50a58c12011c12547f191461fc2851c03f048922de1a786e2905700fc1264823873211b40e4902b208e1fce42d884d0fe51f2e31187ca8fd3059c0e947458bee186483647038206125a0c2c4c5045e1eb434c80f306be229445588f911ae202c41588f70fd2235485082d5023a047c35a86b705161834025809b0052197c2f58293104a208c45188e50f8222dc40c800f0ba2094c0c2870304261e5c0d2874506fd428634c80f305a5427e3d684c50b5d1e2606f80d90f12016c012509d873211842f983b2a13733ec1638e4ca13317c43435097a0da1ebc3d2506b846a41aa84ac72f0e6e1e92419c0a3052104ee4788832826b04ec10c8134a127010c1255091820604ca847c6e90bcd42360ab8500a11700b41d9807521131f3c42950878bfa0922842c02d0765420e1d1805d021a0fba708c23b047a3842840c46b1f2141fe0128feb05ea0cd283ec03f049141ee0558442a0f306dc0d98442a0ef3fb401281b1044126ce26284ad136541d647c882aa0e716bc0e89071914e200647a8800a0df1adc42ec85d10e541b63a7874d0bcd2cbe2be8b2ea0d7040409c40eb8cd61a9a073c0e7002603aa830c0ab08893de674884551cfd3d267bc8f4920c23cda7bccf7908ae11546a24f799ef211bc69b50698cde11043aa85e6a0cf17e439a8650a0cb1d442cd8784a0c706ac2b0506188ba1154695505f8d321ada806c10d201941760558446a0b71d542778570a0b3166c1c98786a0af17dc82ac6670d1d414e0808134915b22bc45650518e9606bc1b4504f8b3e16ea826c0450781412e3788782a0931b540ab82fc840b1b142f3870b0ded080e10182150409231e2e888c70d0d411e1868517027e05aa822c343177d410e308805107a51f3e47987cea08300f40b8474382961d0a81fc4cf0b7d1d0e01e81f302e11cfe3a1879b0e7d40f644688f90fe940ee1398deaa0731edc428503785723b52463c8c711e222ca81ac3b320671a1c817c855119723944654821a05e20823dfc7bf11c21b92818c71903220cd2434c869205f23c4428502d8032004c047502b8bea00cc28b83b6a0531b4c3ae82fea04f143c0a0816aa04b1c640c88550a04708a410985ad101623e445247ef919e1fba810c72b0e621e9280fc041078140760c186ff0342406e39390198ff622bc476481d8432085c17287a3066d05e63a8857082e717f4123409582f200540b94093812a00440494689874a207202fc61905020ca402f82688d0b1a242e18684a02f40540b8481d8ce602d422240078eb60dea002c007000a207280ac149028e0882809c27904894046301824ca01f20cc47888dca01b1a9424b500b83ea07cc3c34fbf8d4a126a3c4c1db03ce036411081471f7d1e1e3c387990f113efe071802503b6079c7df481d8d7e0bb23e3c7c71039402640d88639146218a7fccff91041217647c88d08f6f1edc42e486f874221ba803c8f11041217e42f886aa00b1164734500385c640063ce87a10f0122163df88849183182c1e847bb8f7623022e5c63b0b961b727fbc5fb1fed20de3df883690bf1eec42f4fff8c120932436c86d11ca220a7fec7c310493fee4348ff991e2231a40bc8f3102d3fde1d08415078121be302852f07891f0e3e1886e902b23c440a4835906a23944114ff58b5e3fce0908ff191563fbe46b87e89fdb062c0c780249fd706340c480249fd31d447f3c1b70ae11f2e03182688f931a6425c87ad01e608bc2d788a511561f2c3e488970fd223542b0811d08ba1ad27f2c07f010a009208bc0c1022d3f8e7f1834d068228427f1cbc9067e28a27f0c38517b13f7e77185051e053f760a58fdb8d960bf27ecc217043608027ebcfd71dca115c7794fd788b611b476f4fd58f3a0e8c1d2849a9fa73f4c77a846f1dbd3f4e22e84571dd13c062378f129da7077c0f582209d633b4c7e98eb106163c027e9c31106063b1a769ceb51da60c1c7934fd1843208741004fcf87ea100c65d4fcd86460d5a7e5c5dd05e609aa7e4c79905360dfa7e3c14b004a179417f4fc59cb61ab472c4c299c6a1ab4719449f893e30a46178fc3984613144d64c2f897e12a461a449f893e312c4dd84c11849127e24f89b1985e12ec4d8449f896612dc24f89be985312d425c84a318513f0602d8fbf80be08827dec04107893eee01e81769f730ae415a8cee9f6f3edc6a6846d1f553ede237846b1a91) (ReplayFast.packedGroup 6 0x16842dd51b380de047a8d8d14d0d6946be2d89125034123263dd88c8a35b01041df51ab9002229c2d551a99fe216c28d3c5930b7546963a5842b0ac1468e14c8674a343021406e8134a33f3fac19b519d81f612028cdc75d0ae9459e11484c50182427c8b388ab041e3fbc08e519981ba035c01251978e0e061c2a1519584aa42c28b0c69722c1464e2eb82fca32300f4071518f90061fe40ce518d838215ca8c5c801101946260ea8805900a04728c3c1af0ac1461608090caa307015c13351818c32099a8bfc601077945f611985bea2f7180c1235179836e15ca8bbc69708fd45d631183eca2e7087409951718ef214ea8b3c22922cd45be11780f50d2e1ad446c87eb109a047c2408067078e107a3c7c1c10eba15ca35cc7a30aa51ace35c878f0d6545b611485aea2d7040417151698072092a8b3d09f22cb41c40ea5163915a20c28b0c0f508fd457e05580e8a2bb118467d515b83aa41c42d751598ea215ca8abc697079212028aac2350b75454e01c91328fef20043fb5151899e453e11a85bea29b45142d8514b846616ea8a4c6970d6d451e2d79145915a2362847d08f023d450e43987e2a2131a9417142d58d360b5274cd1091d31450616390a2a27f17ec1de513d823e423c35b48059fde201289dc88510ad44e684f91379fe2047a408c859102144d602191338bfa092a88ece491bfa38e44108cf6a1f31f144524ff5845e12ec0628ff4a1e3014c02a8220a1b31f0440850bd8c2e42ee2fb86509fe713147f9909e8427084c3cb50a7823a1ad4847c7ed11b5422e00c808ca10b17d488e507391761742834c5f721ed412e1ea8552a08f03d408f503580720912634cc69192e0adc6414d099a123aa415b8e0a9ebb041416f484b909622c25e4c1570daa0bfa3c4c03d0f1123ee1d290f091f342ec13348f78bfe423a47ac3992069172e2f685ca8f9315ec3e448f387fa4362478c22920e523ae1cc908a91cb1eac2d64117844e045a470c45d1eb9235e01690bc91ab43e45e448cf8732429a460c3992109208e01988229067198441948af87362302451c3a520d121e60199046909f1ebc825428f84760a3a149c23b05250a4611d829087a70e6c1e942538472094a128c23904a110d61ce843485df08f417743b387320eca1d7c399075d0ede1cc83b689cb0e7c27243d187360f42405c84f1015212e427884a9087213c42147fd909e1ff23f6c84f0fd9084e4578212900f22bc403484d915e21e23f5c8af0fd51fee45787fa801f213400747e1909a1f823eac84d0fa920ee426883a8f83228c3e048a1914622823efc8a30fbd22f646b88d490ef235c43b482f91ae20ba445c8eb111520fe475883e912323ac448486791d6219a44cc8f51131222647a888890e323d4438484791ea211a414c8f5105122e647c88b88f8b23e43e2489791f2225a446c8f9111921ce47c8872908b23e442248bb919e238244fc8cf113d2276472889c90ff239443f47db91ca1f6a43ec8f310f922ce47888b28f6b23c43da488191e222023cbc8fb0f2d22e647b87968ba322e42e848b5916a1742459c8b30ba1204e45e85d0902322ec2e842139022084a407c80f0425202e40982128f8b202c109400f8f8a003a3e0c7c1001d1ef63de800e8f731ee400747b58f6a003a898c8f9108a0c341b4512f808a14ac1e24c2f896a30ba21bc39d086d10ce1ce843289cf0e7c27351178742445a7dec3a11f7943b61d090eca1d70e9c875509f845e427a855c661215541e61d29078a0f70e9483d508d8daa423282ec3a520b940ae1cc902aa09f08cc8275061874a4182821c39b208541361d0904ca03f0e8480f4fe98b363fa2809c04320250f0e1d083c287830e841e043bf87420efa1e2c3a107890ef61d083bc88930e942244443874a110a220c3a5088113e61d384f88a030e9c28044fb874e13ea1f6c3a307d90fbe1d183ee87d70e8c1f543e787460f9a1f4c3a307d111161d28444888f0e9422344ff874e13fa888c3a3222109263018248a25b181c849512b80823fda437c04510dd44a609c805b04cd449e0ce912591521fe647587f8a247098c134861d05c544860a68176901b2034109481f91d6207a420c8eb1081447e0da81faa23b1b8c1da8d5f90b2238a6accd591abd446e3f888e2a233188430c873aa22f18041e25115837e05e2889c05700c6108a16ec7a505ba0882888c0630c460fba887c109020a00921dac399076944362ce85ba936712e44d9510b9aea395c0e38d069f9306f47e45109a212143c2858da0a21336f428b8f4a9bdf1d442cd87829ab7286c5de834315a913f61d384fc9ab335646ad85171bdd3566287850b1ab1441e0d481d29e9b143c7a651058a2e143c7a75103837e03f41104809845222c40e9884f101144060d7874b21ff13742af50fd8ea60dea87dc8a911d323ac47450f9a1f2278c1a38acca1f30d3c1a28a10a1ef186432850f580ae00dc0464d3f88aa11bc69f4fa5827621427afcdcf1ebe14347d250f38f361e7c3bf50df873200cc0b487f3076913f636a84fc97932f245144df9a1be2a226f8c71507b6154a6afcd5f1bf214346f84e999cde35ec2868e9889fb055c27e50f18846109c24183eea1df0e9433985e6a1bf437c5904249807e0b2c1244827909a209a5e4cae306862f22876c047078943ae0a684fea1d3)) (q (ReplayFast.packedGroup 6 0x197421a45d18f7e17429abc60b07fa01341e8531f8c160ff498f5355862a4ca40e388e30fe2409a9a9c32304d1497e306925ea6a3182c1fe863aa69f10143568638a69b205c3dc443588ba10d29a5c32305f94d2623783b2a5171c6494553478baa174c24183eb268b006422250d1872243429a1c29b037a0de29a0c01f01d14cfe3788356a67b007c072533b828a1b0c273533988aa1974343400d801a0bba99bc83b1025013e11c809f009e003a99ac55909cd4cce3e3885aa6631044327532f80320392978c03525e14cb600a801f01c54cae2fb864ea653143c993c6bd0dc91b8e38f86e2a63f013498f53258c161ab41fc8638a64701dc990c8c50c714c7e23e83d0a63b182c31c485f90be10d298dc6c921b54c6636485e6a62f07cc0745315977a0d1c5f85313805a0ed48448076a623174c415523b8d7e48ea987c34716194c36008824c912721dc4495019a0320672985c66720c14b0e2b184f8957b4b0c55e53098e3e2e42983c6c9029a149c86d53058022006c0ba5303809a065c03c530181520aba97fc09b01994bf633980b5055d4be63308434979b4be45e652fb8bb6111297cc34717fd221644288608f9306bc3a587c8a5af4b5c31d52f78c46018c13552f58cce4172979c5fb082a4132978c08f25df006407152ed8bf644ba975c56320b94ba602c83ec886f028c3308436a5cf18142948fbc807700ec1e0511b8bf63ef245bc19711e50d1635f813f068a0bb441c813b0fe2237445b8168868b0d0c1a2816922361b8a972c6cb05f54b8e30182cb10554b8604d80d0a5bf14b40fa8094a5bb007c0ba52db8bf21bda96cc601258d4b5e38e8356a5ab0ff430583d3809a0f4a969c3f50c164312968c61707d91396361814509c94b3e29392cd829a05d2965c03b08320f02964c605258f00ec1e252c58d9243aa961cac106862802960c039257f181c125426380ae098a95ec5dd07d64aee27a8554a39f1b4c8e752b98186089c0ea52b78c0a407a95ac6ed0dea4302959c2e305ca0a6412c85e6a56316fc10c8496a3a703ec8e952af88de3682956c4d5084d4aae37f81830a854aa60e0875d0ae14a9e3d786f10e794a963d9873ca54708b403784c123d14a8607e80ff0049452e2cf87b322954a7e1c790d2a53b1c5c19c529b8af610ac2508f76a53308bc257920486431c1c0c38320a52f060c37f8540a52b22a445588e9117a1c9c3ca86b0a52716c4946884311614a467f68552a51f02a40745165845206ac2be91650b594a161a39284a51b0d1c0c08701064145263199148a51706442aa5289845a0682943c6ff0e454a160c0927a9f0f42dc4708f3d08de3e1a0aac15502a208828eccf8323b23532204c63508114a0e20b803b01214a0624d84d0a4ff105c90f527d8836195293dc7ab235f08b48d75279802200640745277836a088293ac1b506fd47ce03791f2a4e709541734c65897212b461c4c5b98b63192938c6a5021a12626afcd5f0db949be0f49014a4db02a4935522fa45e0eca935c669055547b61c891eca30f1d2c8c34c5b989e128462d5269836a4372933c6cb0ded43462d0823321a1211e0d585810fd1195e3a588468cab19542e98656a3c7089c26287ad0b0e478a932cff1023947de0da91f6a4c70fb424d51a9845e46a408f526189d2154287cc18321f216c292fc04b04a5492e352924aa4bb01bc0d0525b82c208940e9518fa31e0762814c2ff20521b542b85259806e023a92bc1890661495643b88aaa4a7052c17c52518322154a927d10f05c949361d383a50add492e08682e4908f0a34850884706d54926108811ea19f40348679108a48f06fc2b95245803605c2921c80b10f549060dd8220a47f450c08f48498f361e7491c4807900e2122423c847105948f60d5855ea4771eec45a523784aa0b8416f87a3246d48e612a82e5246f087c19b5109821a442291ac0cd24671f8442d52318526012c3e08824a45f18ec916c7bb10a548ae033824f0c4e0a22914c2031fa208040998037010247d2913c041222d489601b90f10049488e7968d970a2e3c5a910c21d0271487e01d83bea07f08d43d8903ea43b187c1f6521b829605d27bccf791cc5486611a87b10b7d485e2ea85e10ded48563038246a31b0aac15386732319484e1228247002648462ea82aaa3fb0a6c8fe520f80724042906c8911151482e0b181d0a4132264453520780da047a902c0f50239480e3d8917ca40308642df51ff911a22942d851fd85e200928fdc8ad0b5d47e613d82de836706c40d98fe4a3ef0a54869483781b641da3dec17f02fa0bb441b87bca3eb06c40d98024a3e706040d051f1878e126a8f7c89910e947b60da90d2a3d7019c21151e98b6244940d151cb8d3203cc45288ab20ea3fbc45e90a1239604728f3c79b0f3e1e128f2c687119b1f8446651e3a376427a8f0c7b10ea61e128efcd0719f6114c67f51dd8fc61a5c215887308fd476e3d885baa3b3115c73651d78e221e928eac42b23a71a6c23f51d18eae0df48e7c6cf0f49473634d82d2a3970adc35a51c9808609328e3c03101a147168e2846d08b639828e2ce6908ae3a0a8e1c671055d47063ad837ea37f1d442c98784a14f03cc34c90a6a37b3fbc45585aaa37722ac45e8fef114a41d4079869920be4354139811ea3731e841bf51b78c0a0f0a8dac2330f62) (q (ReplayFast.packedGroup 6 0x6043d585b111521fe442088e9063e067418687228f9b1f3403b549d8462134409c549b82ca1b6c18b5499846a1342a4bc79d0f461d02a4ac01300320242a49c05700aa0ce2a48c4cb0d4d523e3d5948d845a16c2a45c4cb027152261c08394a90f50ec04a5043830246ba431c81b10c6410aa42c161062d520e19c8352a903029c0f080e886e70dcc156545f8f56517aa3fc1f7012951f605482dea8f707e429d547982c251de89385b0a8eb0f242a141cf833a08340e74f5d890a1a247ae54738b46039aa38c21f026151be4628076a8db16743bf5467a8ce03a2a35c04d28b551a635284d4a8cf007c053922ca8cb47fc583518f82c208948c7546382aa1402a30c79d0f461ce2a2fd3a70b61296612a833690332c041a689ea8fb7059452c40d380061f6c40c40cf8e021c9a001c0d30006033aa2dc02d28b5517620d8092a8b701dca2cd0891181515e87d85b091a71ea438086b10e4e23a4469545582020b7aa29c8ab117a1ac2a28c8592789513e60f8b8f069a289a690c2d90d4d347e69084551a3d349e22b8d26a89b02a40724f8b842a08740984d559eca3e2c22b8d549ebb1a9c7ae8444a897053c17e53e3805a100c02593c327c601daa24c23103f5511e2429060a10b1afc8425445830646ba31cc6390765510e32e88f4a883010c122543f846204c29fcc13f27f1409e2879026a567430495951e9845a47a287cc22d21f150f63358446a0ff179483f48f58be623d2a19c71128651b8e2f686e29107141444153ff8af24ffaa0ec5f10db94d3e2f5934ea6530c5499453558be24d528f9c22b23e55006309941ca4cb08bc932538f8afa500299ac50926694ce6018938ea64b17ac99251d58be64ce28d2c0fb23a9455e0d791a4895312a48ab4cc7831a331a92fc27324bd4aee38892baa3ef0e3c8fb543b8f62443246bc39911ad20ce11d8832a10f00e4843526d858a49b2962c52725894f162f793c4a87301048af54378c1242a2a1ac563088d50ce2f28fed004a0f742a95431a02a05da914c2312451494638c9250a85f184c30a87a4a59717ec965542d8bf6407a18fc701063d50ae2fe8288a85302a405282e2a84f16bc92a8480a84b007c00a812d03de038a843c287210d508e03083e8997732ec20083fb1e6532ee65d83f31965508610d821703f94af600d818b2579507e3358448a83b198c2fb85e6a837186c1f54f6b8f46063c2a98f4780ba0882798cf31098212fc25989ba9e633cc44e184b513713cc626184b71895331e12d8336997b3a2c65ccc91022a3412657c23101fe0882656ccad195e331c1fe8cbc995f32b465c8caf07f232d2656cf3119593cd614180929e63331c7988cbc995b32e46564f31998e10147984cbd997a3d1a663c40108060fdc7b54cbd880a0fec79a4cb9997a331c1fa8cb8997b0ffc1f98cbca2a70a1c8a95419a39e0bfaa0bc103044122761d1862320d9220e22985592676163444e8882954f27840b28aa6a827504ca0a8b8702c22882a0ac16702c62802a09c9cf14ce059453f54118ce602d42cd8446a81f1a742f3526581e61314932909ea81b03d425886970901502e059856b088d502605482aca80f1e743d0877ea80b1ebc39c54038af6427aa00c1ab03a94ffe88092090b554ff611481d283ab08a40ea53fb8f564a1a45bc44f08fa30da1a2c5ed0e3e0d1445b53f98d7e0bb28ffc7ab045a47fc94b53f78ab2116c54a533582824cd29fac6c90a01239e943888d11cd4fce3038279049545963d59164a7e30a0c04853ef852a4a7a981c02b26054fb61c88782a7d718147de53e986264c229f3c27b25814f9613c90a48d0321544658680a7c720543e653e181520aaa9efc7d510c94d96282845326c94f7619182faa7b7180480f53d9a65a42ba7f9c22f1fe5464e0a59193239148b617e8380a18b48b486253d7805223ca9eac01f02ed4f4e00f8170a7a3216c3f092fea79f052c0b850ed8c1243b29e6c2b126e94f2e23e93aaa79348cc06853c7806e439c0ba53c5880623029e1c60d009609cc12853c18cd20ab29dfd2330765138e3da84e31165490e921847ea77b12bc07a91a884ff00dc13f80570121445e0229116a777180c16091c8a773451435a533b8ab24cea9dbc6cb276b052c17f53b3850645a29d8c607275d4d6e365935aa75f00e412653ada5c248cc46753ab80a218441e850278d7a409a9d4c22d0f5616b49d3d0fb0e4d4e962d18a96a03b0d3c80e53a3858e4e52219c65d08b2156421947bf8f7e215a9d0cba514d615f45d1539f8c0244ba9cec41700754e6e2f08500a7331b2c17f5397894212b451c40f9946612e451e40f781ee03e43da53958c0e20aa9c9c36d07294e4619c8356a71f11b41db538d866a42c28e6c0fb23994e2e02190c8a7134e0c2d7538782821af486c53858f5a131484f9383a28a1ada475c04b11d54e060a68500a6ff180c849537d829642ba846c3a721194dee3019168a6f30b248bd537785924dd630191c8a6e7199c22053718eba07041bf51df859a039a8e2d1c523bd4dbe66c8d6d08ae35a28bac06322e918e69168638a2e708548b9536d80a209429b5c6c10d860da29b4c61707d54d9e3a8856ca6cb156461d5027a04e1fc63f888e30dc94d8e334868ea6c3199c222535f8bb6099a9aec673088d4d6e1b682fea6b3409417e4435813a) (ReplayFast.packedGroup 6 0x927c4cf890b5d4e9e3d593a6abb30f5492855c1ab82286aaebc15709fd57562c9877eaba726244d5834d1299574626284bb17f9573e01a808eab9b0f8403241cf844a05840e755cb8972267aae4c14d0a61571e5e493b70a6557161ec8064ab87197c86c55c1869a2e02adfcd3507fa352aadec65f11e94bbe00892eeab774cb417f42d781f60b5aadcceed1e0e0fd477155b7870e2f82adac38717a556ce0a794b0ab63049c8a755af853602da5e8c1bd17a156b611a8103099a04daad5c28304f60cdaad4d39929cd569e2cb8a22ab4b40941ab55a38afa2fe2ad0cd251e3a115c78b559f8c360fbaacec4571b4d566e2c4957eab332e245ba8b8b22022e1aacbc103092956565c78bdf070e2a1a6d6c7ab18352a9e6d68aa6ab2703fc0325591a6fa0e349da558f805200ac671546b88aa51aa6f9c04d009637caac6c229045a273aa57cf291e2e100c6554cc38cda0aba65dccbb295e330aac5ccc31e86100c7c955898bf2544aac3c5fb2a25561611880df0261560e1579581803e0bfaabfc7ad03a555f68aa84d0aaf7186c1f35579979214caa38c21728e155de07f818d00c9556e2e9955aa9a30064008825b1fd60192759c3091d653abe76d8d85061a3aba6d6d4d102ce290a6cecdad1b7211546ce55758f421e743768780aae7331c83f5291aa064a42ab8c5e705ea4662a93c2172a4d55be5128225150955b61ab956b84f20ce2ab4c5ef28b554f6365953caa7354e41ab5567859604d285fd0bf0c36108aab2c2cf06fa0aba602cc052aca300c2518bfaaacb12b425c8bf2aac73ac45c855618b122fd2aafc5f72a2555763d0879d285e544caadc5d50d4d55660b38da2aaaf1bd4a0355558be6516aaa9c7a10f3a5512aa8c66b0889553e08184d0aa9b029c0528220aa9701741f554ff814e53faaa4c66d0555551e0588220aa8b4394135554383b603a2aa0c9dd02ce2832910c215244154fe3359060aa7b4a1429b553b928224cc2508934aa734a1419c552f869a2b02a92c40318dd443611a910caa1f085ca9247f5aa5e1fd2a45c1030116522a5a0c3471681456e2c4915aa03319b4154484b8dfe060c80c872686cf08a40d494c110960d9aa6dc58911e116662cc950e819f0d1c06753a7a9b61bfc9d355378b46213aa9ac33f161954ce3098652aa634dc42d2552f83561f12a96c5dd0bc21a9aa6fc1810e02537aa95c59720b554a619a8333031a099aa93c21f0271549610f8136819f08b4a6d90fb0f56033aa91c4eb0aa1548604a8d8c9b43058c1d58da0aa3f15342918422aa3b189c39c47e983520e1c3f4551b812a365aa8cc3d50a991fee3fd819c907301dc3e98838aa2f2f2481241d3844a16b445488a70ff220040e9819caa2b184c32855138c26193aa88c6630d1d503e350940ea24b1e743d1864d0e713c7e2c381630b563c66892819a9a4f3c7c6938f18aa1f13bc7f3550d8c620eac6d2506b899e022c835550b9e123b8c2378d18a8f30604116833f28f1542612a835126d9541e12a8351051154162a8854d031e0faaa81c3a707461532987d30f16414a4e2058138a50b0e9c36a85e68d73085c35c481d84aa2072915c64d0e81033e94992852456033aa80c011003253fe0f180e8a9fb1b242a854fb806a0242957d02506a5271e3a581af0abd1f6e1f784228f1b1f6c4f489ed02ce271a394cdc9255e338a392c7290f1a1c92a7cc4eb0a9953de2f384eb204953d6008826aa9e7030c69654f1821e0882a77c3910f0153262a994c90a9953b605682aa9ed33e4c7a183f51ed153ae8ab91ef234952ee06494baa9d31c7c7c95129a30644a2a73cbc90a6d539637a946ca9c703241c581610b12068aa70c59b22f1537e80c8722a9bb14b404a54db8f5616c252bc0c314ad46f68de8118a24f449c2d554d983220ce2a6bc1870a812a96a6b8aa514e5535e0b0816317652a960b28aa48fb7535c3ed8a52a9af05840b18b04901320242d752d5809a4b549efd3df00ed234e31888d2a9ab05840ce48ed90c63dc23fdc7fb11da033aa69c4bf296953460b08aa6a99f08542b854cd89ba1502a65c59d0a7552d611694b4a993062c27f54c7878e49423e7c21b06711ee603b87cf0f7153162b9856d0376436aa61c7ab252708b494954c18f5a16c260ac57f182952fe3d685a8a173164c2b94fcfa1723f3aa5ec38b150d52ee0b081a2a63b0134a37931ca9731e8c19c8375044152de266914ea96b1eb4a2985b0a9670f5435354b182a608827e9cfd31a3a344c22a8d14a95f3da41fb8f42a93307040dc84fea6db064419b4ff18f421e741c887849f133fc408c4f718c224db26a9cf891aa6115c7b0436f82a60dba104c131293204d2103c15509fd07666688f5707ee3dc20ebc1610331068e0eb820703b1067e0d18209033d074e10681d29567030c55954ad82ae14caa55d11121060b7a084c3eb02120b7aa54d47d00c61a94a0d4bd183723f925b9d0b11c85284e5098b9116e60d1c5074a1397a20d341a08a1297a32f4419f8a46a2cb2a1c8b28c16a94f02ac07254a597920ce2a51c283206930165fe8c1b09423012a3ec06304cd47ce60284a718354226844807ca0371c0480d91f293870414a3e49c19382270c25089baa8db1e843ce946ca9431b6c0b28dca9f9f333c7e78cb286df0dbc17f548983f25222a4fc22d0e02)))) (q (q (ReplayFast.packedGroup 6 0x1c3c3d2501d845601b480e535d816a4d72b67c0632d9d5b56386873aa67b005499e56d39f8209aa529cd2d1a6a0fd46a5497594a625d4064895e94a7030c0628a5294af031452b56d183924fdab67c62307d55b3638a8552ad97473c17d4da79b9a369c2298db2ad931b4436687a4ad8f18041e056c5820a0b8ab61c2bd100f0a140b942eb85d6201a43fc87f10a95b0636386c50f495afe3a9838085ab03ec16a47278f2a1c9a81ec163033a40f42a056bd8e161c242f356bb8d324352aeec68b2bb95ae626c90cead6f1a5c25886b4ad6b0b0491b56b39e063c2c2858ee2a94b1c64a5256b18b3a16dab57c70d0e715ab61ea904b043e1262b55c3d50849417e8a6905ea4bb08ac92e56a58c825a92b54c7510e9a1e7ca0286f10dde53241ed906cad4f1bc4a02569d8f5a5a72b52c64720d95a8e3a896a18f5e1dfab4fc3d524e15a7611784c50b615a6e11894490efa07f2b4cc6e928095a5e2a3806107d901f6386855280f713dc2ba400180fa000403d56958bea21e435f87f0a75b11bc9d656938f6613242db569199223a742018e66ad1f199c224557b87ce55ecb46c61f0f495a2ea17864ead13174c12556878f6616ea7d3c5050a223e9a9fac53b27ea14caa82c7a92a095a1636484f8ad07398c74685131add5a0630b864e9fc32c5c7f08b869ba7374c7b15365a6ca399ab3fc5dd2a955906b208e691d4e145c6ba4e979cd23a5cb3ec50d1ae959ee02283beacf319bc22056778de259d62d18786aa2f545c81856118f5212fcb0854a583224944812947d294959ce3cc879f0e7159c63cf8761280959be8e691d3109a20c2b36c7b30b7d59ae2fb85db0cca425432853898f5a08a49c45669839207346b34f4987463d22b33c5870af22a0a994c5f126514d5601793549a4319b469056238f62588aaf1c22b2bc5548e38895229b5b1ea46d650b98ea242e2a84c70f2a1153e638894f8accb1a6c8ce52bd8e224af2b31c7b322a116663aa8598a9c31d44a70536d8e324db2a3ec62328f9511e3359446a577062c95d5269872249a2271c39f09c545be258916e8f7b06043de50bfac0642fab2fc0350256597ab0cd619298152a630e94a8acc31224a0d565fa40603a2b2ec5eb23c93d2630d85e69a633d24698846108d2113c694565b95ae2ffc1a78a1cacb340bc1d745bd846a16f29e8d3d107653c661168f189a2f11b422f8d16acaf005400d8090acab184c2fd8652aca7159c0e14b2b96562cc42568b329a7b19ac2204d319a6211442318f3e9a6334c42258d3caca33d0cb27c46d1a8159366a08f7508ae3d0ab25c6130d4d59262fb868eac8f303453f857d18155916300803aac87086c2b84d3788a634da6e9cfa70a1a374a842c03121095906b208d7b0a2235a2b20c5150a2639ba848c235099a42429dcc7ad277252fab1fc1010261451e3d691470d6958f633682ceac77147487654538f5a514c2d74d218c3a348281dcc872076391ab1cc6130bfa194ab1bc5fd2a2958d6234844f1a7131662518c58ac67186c24486a6a24f08b489352f981464be29f1d11526c130fe300951080a3014486c4c31987e30f42568c309997050428690de996318741334c8184e64f8a63dccb118f231ec2858c80996332c428b850d199532c665b850f196158c62309554a6cb3a8428b8d729ae335b46ba8d6926ca35c29a0c015268158be73a8e6707ee3242b12d6251d1558b673a8c9107fa3a72b15cc911d3a09cc6f156298c2617dc329558bab1658a41ff8405191558a664a84011cd53bf634e905d2b2d328e7708ca308063bf2b11c59d0b793dae1f3941b23e6588c2b38f6a989f18dc31a8c4eac4f17ac2f98f54aa930b64aa456259922100473340eb891e03aa844c8c1005a4222b11d41b23e6006c27f55d78daa575a8f2c65f056e026c8f280ccac43012caaa5617ac2e2a12b0fce391c760fdc64348b79d3e39d474e8e8b1d021ab445b561d9cea399c1fa8e9c9ed3113c2308e6087f33da41fc8e6b07e639e2b0dcdff056e396a7dcc2b31f723832987d30f13d558663d69382ac0f581cb0c8bfb097e2f9ab0cc4b9096a2fb2b0bcbdd07122c7261dc57d1875563625191a4a9bf0d1ca6f51b18f5a46c2ab7d58d2add38866a28f2505663882b0ac38917a9584e0aa84faa36312e433f91b0ac2353043189382aa0b18c435b51f38f46186ca82957a9b7f36fc2858da2985f06ac2be93fc97d330bc5f68be917dd30be61791f2ac1f3a6c7338e8126ca3a521fcc3f907fe397a8a2d4bf228a1acab06ce432c173a7438f8ea097d312b45f456098f5a46c2b03cbfd17de12cc60d56059e5a1c7c7944133842e087c099560387460e84211560187460e8420f55ff82ae14daafec5d705fd57ee0dc95b30701453e095914eabe3053436b4c6598ca316aa59c61b2965211e0d485772be1201e1c39051100e211aa2bc39320c94fee3d5945727f557e63ce85bf0b76164c8adc66b090a110285bc5970efd3e1e117915a91c342dc7c388e108e211b479f515b8186456aafbd4131b1957d65e4928aabe7014412955f1a5722feaaf7c2170b7557b62ce8782abd7407c7e74dbd89ba36f262bc4a518ad57a6a96955b0ded579e2ce8784abcb0d5c6c655e3844a2582af0cef929d353a47cb55df8f421e7416582c70f01577634685e6ab97572c4d455dbab66) (ReplayFast.packedGroup 6 0x198c33287a4ac9f593cb2884671a595e8e0c08347251153c6aa694f0af432b74567915715b15e7e86085e70cd20b8a692caa513be059c50740cd9a4a033478b579da3ea08c4110813701aa3faabcdc75f0eca14eabccc76b0ee214eabcbc70f254d5e563879784af27198c334916aaf2303245fe4a57a01a295abc7d3472f1b055c812517d8f6645f2bc5cbc7144e0cfc5c7578989da5e1e0c5971aaf0b1ebc3a057838d9213fa148c10705215e0637486ef0bcd5dfe5dd84bb132d2d4e19f8b52aefb492c344547ba74651eabbdcd470a16353abbcc2ab054e19c41be57778c3e1c341f7577588c600c41d9577385064b02bb8c5630a6d170e33485c29d87178476154f787460f6ca7b576f80660ecabb6cef908c23c22bb5c10301fa111227ac3a307b6062c27a4f0f8bea17bc78744f58aa213d42f34f758bde183431c42939eea0a4ab27c45f2c9d5d9e15f93e09eeb112c22b8d4085273dd42318d38801b0d8400682928b874f0415480ad05c90a4621e8496819b00c404d80cd0fae1f84803885b0522170c1d957658f665d8e3868740aec31ebcb398780aebf04041725729808e0efab8dc70d0aa112a607a84a92b874954b4e54d98cfe12e42c49146881312fca6088a910ce10229afc7b3296d417e37596ae912718d43d684bf20bd102625f84088a8311fc449854080171afc183800a9f730e0c7dc90c6a68f1c64a6c50c5880643149e252fb8ac6575a766c3d509965bea765cead1a1a0adc7074ec98eb60e02761c2992185295eb94911092f3295c4bc4ec1888e3af49af45698cde15a42234ebf89065b3a75ed35d2212110a243c0af090e110a716c5dd0bae193a709c5692cf122162378ebd110a360c2388ecb0c1244ba64dd34709060f04008801325f60faa442cc9b110a5d94bb0488588ba11a4442801319360f047608ebf268e3b0a64dc88521da00bc234845d2ebe147476496e51d9a38b430585f10736025c0a086bd1d863b0420b80b51936384c026823b2b853b26876975f0a523b3a442d0ed08e25d8cbb08ec92e36221432c90ed005e11a422e8471073e0504bb3804d2dca3b347658ec10bd6182c29486731d9e384c35e823b01364362bb4c48307d55c6e2348ec3110a1754b8d4885910a43b4baf851d1d9122162388ecb0c1211a44428ec32e374e7464d488588d23b0cb7283f121da14a40a0850308d21174bb3804d1d9e3b047668447088a182c2ab847b07a22214b8d5767adca5d962058ebeaec71474765576188d23b0abafc4711d955d7620a913eaeb71edc9ab4ecd9d86105476657598ac613fababc25505c948f626e87932479429e11380c3214d234e1a388d29ff30ad43438ff9215557d6afa9030aeab0b247ff57538a5243b299cc51126715d46281974f812a590244dc58b0fd121de2ff868e841710ac3a581af22ae158444d820b10ee11faba6c53b286a14daba5c1910e3240c419c825506b95d2629497478c0a0f12b71c54b07dd4e5e6fe8e2306c238da51dc23103fd048601b96e28237046c10581209113060440540f981f2291451b84a3147503e69cb80f88b5b16b428d8889114d5d162bd842b0ac148fe07a923f28195d0e389920986ba0cda2b0c5af24121582802c45520093e1e25d8f86ae8317bc2019312a3f71eb48fd573f821a081eb648206ae7b0a9caa3c0ad2a8d5cee3d0879d20cf50bc83357398e1e1d029c1c6990f5a5a742629382a3971eb4b4e84c523955cde4998024adc30514b7057358cce111ab99ca1d177e0cfc5c152338c8619242f340cba466032a7dac5f30bde17d47da4f9588de3e52b98c61726555cbe7718f030a1a3632b96ce8b08c2399ab1ad72d2c6a3dd422e8d40ae5b3e546a684511f053dce2ed85d50ca13cce7b98f32ae57176c2ea864eae5340943e554b1831252c4b93c70f06694d368fa81fa84a34d341285725a02a00dc0ba57239b923d5c2868f9eae4357743c042ed8cbe1a1a138d66919b2072c67c400b8c1a0c6c138863b117e205409d825300160bb2b72c0472dc948d611d809b0f69014611c8050966f12e459b48c1a46a230298bc03d262d5c7e25c96dc9ee73dcc2858f6cae3b0504287971b8d7a139ab8cd47d021a5b3ab8bc06f033548f62c0923cae2b1c342a6488f9132223a3fac7f503391bce0b2822d03391bae37986eb0bcd5c4e35187a4ae2308c406f8200ae1f185c1f357018b2605e20dfc1bf2e015b9e01a96e6ae1b1d54b778572ae1717e4327570982c22ec2547ca8f173205845174fe78eaa179c21c85728d8f1b1c3648fe68ebb07048cd84fd0eb95c1e0e0875d8eba0df2b82c70d20954b1e20e92c708492bde3568c4a92e325c425e8af6ae0718141de56ef874a17fcb7756ad8f3a1e6cb565701837600929e9c01327a5406e1a3901aad631ec4b5856ff807604d2b7ec7510ae9466e0e0919a8eab1d543ac85e6adf7040c24c56f98166111ab7bc10321954f5600993d4adeb185438885e6ade700fc12556f18f6616dab77c6670bcd5bb62ed868ea7e300e49f846e386261b8a43ec7b10b6d21ae43e886aadd71eccb57468585721a12b74c05908395b9e0558024adcb18241e056e3829a00920d6d00701420a4c0d687b4adc31b0c17656df805201da7ffc0471ffd4836a60920d0a855b763d685aeadb745a42e99182adb31ba4377940eadaf)) (q (ReplayFast.packedGroup 6 0x22944398481234a0f2449f893d233624542cb839725160c0449d81a504d624a41d587c51bda0c7475d40c7851e008c00e8021002e24b410580c72e6d082e1d183a50996565a063c0bf12820e941d3953b018e24fc8cd8fe9122a165c495890f0aee24ec114820b0b55031e05f953b126a250403889210af6469443988a5297e250a05fc28f0f6211dc063893f051e24cc11a83a3074a0fc41e68749018e24fc147893300e224841d183a5093a13344a189350d3203ec21591a510ea21cc43888d1079617644878583017e1c0433b878b08e61ac41d583f5127616747b345d98e92031c49f893300e224842ec80210bc6168486891f7055e24ac34794eb0726204a1e5c0c7127e24cc3d886c1079615fc827893a8e930a3c49985d90bc60e841d180b90d82480c06f84cf0256250c48f868f125a19fc0ec46c1818e24fc14789330f62243c2c183cb08ef454449643cb818e24fc1478933046a0e8c1d283f107960f36acb9623126a24ec21583cc8797031c49f828f12661ec40388921093a133449a91a5085621d4438847708ea19dc1d583cb0b3a24ea254c3ab1cd10a3e2548941051e008400b91b501c512a62548915127e0a3c05c80711286248447f8023003a008400b92650af65cda254c28f0172250c47f8071124215dc360926512810a3e47f828f12821d243e485a109511f261d083a50f91204e49585e500460e841d2845b08da386c789836105fe3ae23a4c28f1282031c49f83a5074e1d2467f85591a051f268e289328e930a3c4a08d070d83031c49f80711286248447f80f30aee16842ce8933121e24ec25e8227035604743f2880124150a3e4a188ff00e22484147857724ca23fc1d386c1127e3fa425446c191fe1b042ab80711242250c47f8577213e229483a90a10516169c49985a50f9247b449546c18b4612a649980c3121d0a3e47f828f045e01c449089430d3247dc33b9608872f0e941d396fc851f13144a14071928601c449f891512660e941d38597127615dc8cd892b0952243c660894104525c7c105c8a71002226c493407192865f0c49a8933198254ec797828f0efa1d94254890f128215f403881010bca008c2ec85e3002e1a5c3d6868f041624ac14a90e3230a0b7a147c4a9121e06ac66089410afa08a479786772f8624d447e82d10bb2178c1cb83a107460e941d389332a7610ac79e8f7d1ece250c34786970f5a0ac4a29820b2e8a17bc305892b0d821d2414a88131c3a209c1474cc180e21ec411a85bb2f8624d40388933018e24fc21587b119813cbe254890f2f8624d403892070f6224cc063893f0856160c1e58cc18b3a24ec8a883cd92660e841d2892d07563cea1e5c3a107460e948fb85bd1e7a3d9c09584cf19820fdc49640c78b26245205fc8fd072e0e841d183a5074e47dc2ce8593127624fc1d5842b1e5e3cfc79c8d29079a0f2c33c867d09be138406380bf21b1481e254890f2f8624d44a08229240e247c499953b0b12250c34b867f228d481e011801d0042005cb9b89410952243c2c4822900e2481c49597c3126a12842d588a71002229444b91572a05482e905890caa0724fc48a8597249b24ec3f48926a40f04042f280230bb2005c14a838f05be43f48c2c24b04aa0bf2254c4a9236a2502254d7c300e224d490389430d2e24cc8c2849d0f5a12a2903c5d90bc61a3cbe189351266247c4a1867f074a538449f893308563a1a8fbc3a1074a238449951ef8456481a89ec7a901ea12c434b8633227947761958268a31706048c5925aa2df1e8c170501d8f5a06ac0b097ae9cc31ea4319901c922b0e941d3936690bb1a5cb044701a2ee47bc831459587460e9c38086ff12524a2c49e44a9af8624d41d38fe923ee24fc495857b041501c647f97c3126a250c2588933095201c4269892d22de0eacb58893a80e312a44998071122a5f0c49a89430d2e23fc25883a1074a477442e97cb0b2a236435a8e61249a1684802524d926623fc01083a1002e243c07194f28b2b12c407a87eb109a04748bb80c308561654487485d896203d4a81885d023a089c8da890e8b2b24fc2ca924c90bb12c407a845708de45dc42e96b6aa071a5c3f187eb10e623648bb84550d69477625880f50f52251432691b52c06243c03382272f8e047c8ee893ea2df0e8473144a9926623fcbe18935128612c41d083a5128213543d684a922de19dc7bc44a991fe08bc34b892d095243a6b088944895323fc49684a92a0624f2038d0e9128623fcbe183a5074e5efc49f87512f8e15b40388593125a1354b0057bf91fe09b4bdf89432f8624d425880f52f9245dc43d87ed023e5f2e115890caf93008c00e8021002e10acb9b50e984da43a2be3c3a5074e53843a8890f0ada15dc2c9893312825f160618ff2af871a941d183a5021a126abe0c21b042e07fabdfc8ff121a01b448a55038e1a540a7d6cf9b1ea6142c7d6524d836e49327dfc10d1f7d5ef69cc8bc902a605e2368c6d109f15c66b8c82e2af771d44b5384fea837492ca0d82e4af731dc43b287a490ff21fc26349ad88c626b2bdbd6c909fd447e1c6911eaf6b0cdcbd9c61f0e324ba2ad7c1bd2b5d5ec67a18f970a2e36dabd7c2290afa2022550c57b0b12161455057ad8f661d02bd5cab72cca2b62bd4c2352cd95e9e19f8accaf4b4e6419c531987460f6c98c971aaca3) (q (ReplayFast.packedGroup 6 0x5006117811ca5631ecc95845d98b1217627fdc2ed1ff610da9dcc181030618fa9a6c1611ae53d1e0308f46a673191c32085e6a2db1eb48b644ef8dda13bc29852d5816a19cc15552b5a5ea111c33787848b2b1ebc2ca52b382160092950ccff109d4a6e93c8130a49f1dec364949921b915860d582290ac144e6262822f2271493614290928e231534928871105f948ce300905489cf0504273522b8c32185c03280248d371d443c042d78d360b5a914c0a72a85489611494d8a4171e8c3ce873aa40f16442dd821724c1423e115806f211e54128fec3930405218e022814d0a4a05d231fc863004518f630c85f90e624084b6086710bcd170631f85c10c7947ee30d968c921b40247b8488f911e243200bc0172f3d47de00b979ca3eb005cbc051d9802e57728e5c017249d3b0e00b8ec2a0bf005c82f4121802e04828dfc01724651bae00b86eaa37b005cb8651a5802e5b9a8cfc0172e413f9e00b8fe68eab005c3aa519b802e5bd20dfc017037d466600b934c906f005c41b5185802e47d288fc0172d49443e00b96a8a217005cb5e5101802e467a874c0172db1438e00b95daa1a3005c8fe4bd1802e2f420d9c0170365430e00b94d0a183005cab850b7802e503a853c0172451425e00b9400a0ff005c95a5077802e4a82836c0172565406e00b90c0a00b005c9124fed802e46627f5c01721851e2600b87888e8b005c3a24fe5802e425a47bc01711ed3f5600b9076840b005c1024f89802e41b27c2c0171fd53df600b8fec9ed7005c7f24025802e00922f3c0170bcd3d9e3448ebd1a7a5b121d8c03107613bf62eb8efc8fd308a43f444358be610d2449c22d11253d063a890b69a0706e46814f3f8c3e5b8a79ec5f526713ce613d96da80f706ec03d4f2f8e125a62148c69d0521326e2058c9a9e3f005c8874847870e211a789c61b1ed50d161868344901308a44044efd8bba54f2777c2251e3d1ef611e87bc9dbb3bf4b7d4ebb8e2655ca75cc3fd25a938761a6949a9c371c4c83f4ded821657126acd1092955195e1a6949e835f06bc32b4d558f6246fa6a7d6bf0729223e44791009a7f1d443c14d33846a50ea446c70f06a512061e48873111a12043ca947494d7058c0b28a6a9a070bc41c04c4d8d4a554261ccc4d187212b462d4cff802e1bc43cf96a528091a062e4868092f7131425c897a99831c2c3124ca184e63562028c61100a130be01688f484e309c488549538452089c4d349458452162425d80c31f11250e0cb8c90928312f42518952927f17d41da493d87fa3b721facca107ea329a49dc3f708063bba486c70712191fa62c387e8926b1c3cad549338c9a0a22496c7a10f0524ae3d9922a92531c3c19b4079805a01e23fac1630fe9249e7eb8d1a92433a948028e82923f1e7c3c149159aaa34fc7a0845d1a65243e3d486312035243626e94d6863b128418e46b5898a1ad247fc161185d23f6116947691a3168c299489b8b4614e2434c23101be58fa41ac4bb1f0e030c18788f0904f0e2ca5d4813845e472a3e4c349069e2e423a4c22f226d1c0608097568d8347ec46c46b19c7238f422a8e48828b1b0c0a245e589a213642f1c1030935177e25e90a68bb3030c93245958e1e1cf2253c70f254911debbd8d2c85df1c3c1994145828a0d841778835215510d61f9847d2eea21a421a4451897608bc8de428f851e3d62149c2932c9a3cec2288d2c88e75db477143a7a3b20e9c79d845d1a590f362d185308797061426291ba874f11542378d38874b401c85543a38a6e1dec29943a188ae3412180ccb3197e1154668428f9a9e115c7c2420b8bea4c4a063ce6708aa3a0203cd45900f102fe3cf87990e7901c60618d0480471844af940218e7600763cf8780802f008c00e8021002e5cdc05f89410602243c114820b093a031c038892100460e8400b85890b56229443983a7127e469449a8927051e0f2c49d85a502ee0eacaac428f87460a3c08183a509361a444a180bf12820c04487822921d2031a1e5c3cb079a24ac1c7828f074602fc4a08301121e08a4105849d0b1216ac452887300e224841d3893f234a24d408183a50936250c3d687a10d221e8c7ea88ab117a1bc43c086772a3a1ac21e6c0bf12820c044878229041612742c485ab074e24fc49381ab114e20041c3925b12190e9e05f89410602243c114820b093a16242d588a710020e941d3919b122a165c926892a8797247c05f89410602243c11480711242250c49983978d3246c2180c20b093a02fc4a0807112420e94a70893f128624cc34c857b0602247c33f93b8860301c449083a3051e0e5c49a89430d3202fc4a087ad074a538449f820b126615ec24e85a9114a040c24d830112561d2c45c8595128a1e841c9953707260a3c06f8071072e24d408183a3074a126c180892b29c224fc05f8941041624cc2bd849d12861eb42d488a5112e1e8c0118017074e24ec880893d0aaa086c0ba9448860308c401180210bc6005c8f683010556168c06f8175223d0e5e10580bf018e0fc423d84d0863b15eca7543018042178c8f68391036a5c44155420b818e02fc4a0828f07420e8c1d29597126a129c499820b121e538449f842b25363cdc2d183ab1275082e49980bf1282031c1d1828f074a565c49a84a700e2248407d869b0bca008c00e83a10bbe0e9c11485890b56) (ReplayFast.packedGroup 6 0x2f32c09c129302550cec058334a577087c02f82e496a706a4404437381620dca5a0d80b067127fea1590a893f32d044fc834d16a527e64fc89fe89eb50cc27a92baa0fb3e141ac4c238bfa41f2515cb931456308ac09c123202a3daa3abc5f90ec65a2a1c0c3810eae604ac30c5fd2391617eb6096c90a6d6176334877922161dcc39e585baca21a3a914c03d24515c362fb970cb0b3114c7c158578bfa42a2c2ac7a30f3a1cf2bc6d78d2061614ea038fe4ad9b185cb66584d8f3e6132c28c3a729ad613e88587389a77112c69d5119a2321cec387826a906f035441b49f9868227e2c26c6753015612e303873eb0931c2c13558478c4a179ac22d54d01d160ae0f4982ab0873ffc21157f580325fd2889d11304d56106818917497975b2486d4a2b979628ac32b8c26b07360e490e42a7854e0aa40098aa58baa0932520caa51a4a2902c15d1c903ba60aac1fd5172221070ec18954d03854846008801924220932c1ec23103f960ee97b8fceb0730cbc1938288b06f5ddca025835ad7e2382c19c7af06ad33a63b48ce8b06304b40928220b05f602c3d249e593ca29440b08ac4b05b413c26a582b8ba63192c14cf4707d1609e2ee90dab04b0fb47e758238f5e5b5abebc245048e0044beb5165a2ca307ac10d3412081607e87282688e234124388581d98162fd42bd8c0cb037144c6cf58199b3e145c7af5571971a55c451258178cca1d5c2f351d7a3ae1c542f357ed8bc20ab21edc3db0c4956feadf8c6e978b2f14bf68c1cb02b08b44a640e5807e0392c09c75b0bcd420e8fd9082a89b00fca2657fdaffa42a2acec15521b533a63ba87a4868b00ac1a24ce1ab3a36ca66eccdd19d211546705811868e2efac07d1fb07d56036abf8a7eb0171c5c38985e6b01306fc2b958039366600ac03c6a30d3e1baca3058058cde1e92c01c4bb13816006ba4873e9e333c64a4657ffa56e1cfabfec5d528115fee39687330f495fe68ba8fce8b87170c17057f78cd2179abfac01f03255fce3be853aafe3056478f57ef8ece1dcc3d243f787ee3c5a5decbbd067e286abf6c3471449152e030854aafd73dac83b80b697bf2a1c1c48bde8fe31fc40b557e99efa508abf3cbd106fd5f960269554aa4b442c39d4963819203144b14d2d9a9654946965605ac0a3b52005c71f0bda002abf1d51105c95f863128f88afbf0a0c1428426afbb3e2ca2457db8d120e9abecc70f0e755f5e2e98268a3bb18848ee57d586222e4283cc0ab088a03a42ed90792f995f4e8888422afa35bf42d257cf84fa05cabe6c2211f0a5b4abe5c7af0f015d163019744af934b8c09a57c79f0a08820ffc21d043207fabe1c79f0f321ceabdfc1ef03c60882bd7c7192ca14c761fe931caf3f1c3ca02579d80b25b3ca0d45c18b82214a17bc2f70bcd5e068858fe4aef71ebc39e57758ed65b02bb6c49b09a95d5e84a90baae8b5e4c347573f80820392436c86d26755cdeb6085e68c7317bc31c5721849e530a991c04b0c1a4c8ab8cd52d212d5c36b76864eab8357045f856ff829600924aac9552dfe25240b38946adff058c0b2895e92ab25544c8816112c95bee7c4877e96832e445a089f6854b0bc41528024adeb3aec85856e780361402b71c0b700495b6e14e8674adb3176c15756c592520cdc30a864ea6ab39546828ea11d3e4d5474a53fda5524bf2739c39b073e39ca9b5c6eb2d4948d61e48e748faf4bfc91a87d6a43b473c17e51b98cde11227fcc65f1ff1408e0de8f1b837200922e0c7bb0b81152e2a5921c87ef32ac1fb8f1a9ef3148cb814f69995e49e2743d3db0c025bfa41dcf790f7b3da4743844b1cd913960c4815888131a64a82436b820e03f426b4369845a01cc204404f8e9608a447288a5112e418c1ce81ab0abe229c4008845115221043d5938f27fa0dac1b4936b24b602740af815d0f7a13948118887009e20ec94696e085430a840de91b905c559861b68bc8a34f1ec48d3553b8a8a15942b387a51e8e5982a54c48322214fe615f93949b9f00b4231953a966f128c59b4dc3861a4fe243cc51710f21fcc49f4dbfa9525c64a3e4da9806e405a6cfcdbf1b52370c2888d9e9b5314142838da89b7f36fc6e756bf888a110c3378570ad7b08848c29016ad3304a4091969904415ade294975cad53058ca6f5463ad92518ab52d10b0e795a660ed901698cb3d1c1f54c5998ca3162b4ac5dd0bae194ab46c1ab2f5d437e20f86170ca1403e2eb86508dc717d486f431b8d7e0c6c9fc900f0dc5593615f93e10baa20aab01c2bf214558062ee86f6abe70a1485255dd8e6a0d72aedc28506b9571614490a4a48b004492255a38022099a9d6c2b72759565e2fe827d212555ce30b83eeaae30cfc5e2555995aa0d2450d5543806e05c2a9ec6190ca554ee08a88c0aa6f0c34b4a551d8bde00cc1db550391563fbca0054d9ab4629eaa6bcbff143a0d345c154d1913e1632a5fc18311f930ee116834d27f528de0b08a36952b2a542c38c3a952b2a542bc8a90a97717842eb868ea9570044997549f877e0ef400885d307d5526e352973ea49b1c1ca6b508b8026422a632c5a718c9401ea3e92508dcb17f4926400d8d7e17c432f86e511ba401c09d800ca93318248e454778a4a445a388c7110316153aa3ac4711cd951663eb92e0a81f1c3439e52d7902a1eec92f831925ad))))) (q (q (q (ReplayFast.packedGroup 6 0x59ccb6b8352b1e30d2451058ef8e1e5942c76cba7131a13145d258eb8f5e616c39c58e99d3e3a0422e8d04b1cf3a2c74f84691a09639653e91d314bd638e7eb8d12b16f23dc39f55258d1a549231bc637316e307ac70d8b715c1637e3d79524b1bb071ca9b58db8f5e1e0ac6cc01f21b5635e3d796a4b1ab3cbc8ec48a391461e92c69c68d311d1d66aa8844508861d64bfd4c5589423152c68d0db1d31633e7338d0508de3a7a14cc59b0405098614c8260b19b176c2ea8652b037399cc0d8d72add349c43444c4badd2023261ac9b9186a12c462558cb966625ec59858c9a6ba5c1c97e58c78f461e8436b90b6a07340e49d558c59caa0ae4682500f8bba403a7d0c5051f414216adc9084b187392c6b285171c7140161189004a08b411456b58c19d42399c2888e9aa10b33dc7258e39210a388ac47c7af311d62fe2fb86530bb65922b35d66b2c9162f62ee8500b17742dc24c58b9a0360b92613ccfb005e35a2575caed12de13145754ae595ca309c3198c24b16f18d43188ae295332a643198a9ab0b717fc3b5985ab16b398c7158e9310f235bab76c5d32dd9448e02b82630202448a130c2610bcd62cec059100a1cf005487358b18a7614dc2c88500b15f1e8c19c4623a8fa188c6ac4e838a063a0a7fece5510673a8418a8d72886f20cc7fe843687433a041d08e6688af38f467b84571c7162b610b81fa9b9f10046e756a9844a5aa218dc313063515862be8560801b0c2c00657bb8e9a5eeaa3dc1f328f540f6112903c889b127422657fd85865ff2204c4c3081121e60198878a49f147c92744ef8b2e13ba761c5d51d85443e88f910eaa6f145ca9b53ad80624eb277ec5e11df9513615f944c85430414150516189624582c55c4172c893cfe0308f3eb153158c28e85d5088e007c2eb84feab030db42eb82bd0baa560415658a78112020c01247f5844a1fd28c5c22523154c6698c807c84a308e412848c1805a230241ac58910694a563d49294af771e7cbdd41ad847606b281ec183207945263d491488d6b1eb435a4d258a063492b35c6632cd54cbe01a932f01196216c428ab09dff009417bc1b905ed3bb677f8eecb1234dc48464f539e8611947a9581b8a1a3a5292dce9f1cce381c4108d049e2b3c9c78a85171b2945763659890a08b411450e4fc78352496a7a2ca25171a0d2456f4d439f0a0cd2697c44d1eee350c22b8f44889b11346974f959436058453c4f5180863f1a284c50930363d42231c4631a164574680446388c63e54731446388d2118c73642d7a0ea21cc16b91d3051610a433a4eff9dfe117c2328ee895870d2caac8ac2b14b3a6c682845b1d010c765118a15144a27f418e8a1eb1472d145ba8b8b171a0c745c243a3871e2f241d158a1869a304277fceff1dc211ac77d58199a2e60642338d129e135b242a84ef38c0a4e72778c4551de50bde17b837e9ddb3c3477284611df534660598674886b3b8c7768d191e123be421a8ef0a45b007c0de922c9953327c2378ca8b13f38e42318cf6b13b391c1ff8e38b033345c772564f950a2e341c38bdcab6f5b841bd52bd85f24af417d4f1d9e3a3cac22a8f169f23593c6a48f9108c63d4a85ac7870d371a6c2d24a9fab6e2e42532ca652cca2a7a17bc29d05ee0df27afcf7d0aa13d367af98191e9a367a69dc53302aa4fd2697cd2f216a34eac4dc70d2f09626640c8b20809f15f40275897825e049c11051d7a3ae1e92c4ad6cf1f9d47de09b91f73089624e88596a6b1231b240ac588fa216613c3af87a487e73a2c73a83f31ccd02ce0598442b11b00447e094ff29021e1aa32cb09172251944f4437186e25062c45c18f106d62261ad8e42b10f5b0496d56598f421e12341c5f32cb21a0ac42cb21069e27aa132d0e504c9620ea11947d253a0f9ac40c9eb00e62ac2803d007268d61fe2f6887e9a5f3d1485a8d2e889737fc7268e531bb2393c2258e50adc30bcc1a956678402080c01b9184ab47599cb2343b1843602dc7c240cb8062032c1d853cb8712299a991c0d501b63122741c4fd1d3134a61bf81b9243a0dea624cf85004a08840a9833880f700949b0807a987b06fcb7c4aa1803e4d8254acde51d1a38247418e69089639da446c88d0e711136233844d08be34a23e4c715189230f42c08a968e2b2a8454a434b8f921c541a58a288e2b4c8c5c843db8bce1c541ed5323869e280268bcd171df6118c68d44f789ee05e27d2cd011cc63a4c6b78e2b10463a32653d1f50f01328e6518ca7080a10047734ca7993e0ffc6534f01a02a055429b4e178bb60fba23ec44f08f921fe139932290d7091c12285d32b45131e230887f2139064e196819288fb11f4263886b25f1217e7d296e08cc30f74012444b88961984051847d10be4f2a691c36f06710aa633882a899e3348c15c82b519e1348e69182b71c2d01461cd80509a3f3c0468f587d8c0a0f02b6ad7c32daa55ea780c45d1e0161ee9a396cf24a161e62018c96ac37396464482731bb1431e6fe8e49056a38da81bccf7206e39227dccfb92c36431ac3bc5a30a7561d6a1a8e98a62b4c5450d58739d3a0ffc7335871ac1a2e42c37c70d03254c869908000b0db17bc2f58e6cb0d741dca1f58699bfa392415b8cf6b0cf28745ff92ab17ed619671d946ba8d638f2c31c71906ad221667a88851c69604650e8bcdb022) (ReplayFast.packedGroup 6 0x62b201bd00d222100d601b808d29f6015404980352d320234b7288b68acf14ec2b38536916f40d401b82b1057e00dc124808d29f60164049812b07e622da046d153011922de7338d7319ba381c74f80332b790b0e0df857484c730d48fa408d811a644c161408d85860d4c387808d006e048c094808104c600d481a80d718911f2e3568ea4883b567474c43298d5a398a046c2c3309600dc845803501c60234161805518ba014c873826303da5dcc15f967324ea0d4c38783392bfa45a2006ce531d2638ac702800d1d2107b60f681e10441098e01b803500ae0234094812318c63fb4161812b065252c413191230f9649c41628689006e04ac45b432986a6015c8ee8037006a02346318fed058604a4091815501ae04ac19492411d82295c76e841d2306174cb5392c6883b107417182c5116d107620e980728c218149634a5794ae51f2383c70709ba40f2631c2c300ae318ca4b90ad0f5e63fa631c037006a015c046812b024604a4631835299c356cc92b42c3a14a0b0a42fc7a330990b0ea9782c331111a0e17f952d28310b0e81a831907e200dc670812b010204a409180df1b52037c1ae952f1c8e38e46b285ef00660b0c71b8fed02aa56ccb978e411c460ed4184885e858738e471f82b105860b346fe8e4908e6197c3568d250d05338667090349bcf359c72e8d9f861a389268acd6f062a3a4a670c037006a023402b908b1f0a439c1ae97430662440417f879f19c24bbc01b960324e933861c692ee9673128459c4cddae5a3a7a5efcbdf163d318e19491f698c3359c7268e5d10f2389262ed32f006d2bce39f990c8a133d346cf85150a1123de3af90e511ed2b963d9973894870d741a987b313771c3c39c492782c22022457cfd7124e638c2298d148c6f18dcc70441386925e9a1acc2152171024666e8ce108ba11bc6cd4037806e007c009835902ea22bc37880908197643c5c14091806e006400f83592a8626ec845812f002605d4457852d2cce0e0c28181c5012252541f881112506025c065952f082522be01b801f00260d640ba85032a860714048908b1376525420d83f10222006494180970e7e032ca97937b2a15104e67b8e37210a07dc7224359812200dc84589bb292a133c209841b00324a0c24e8067115e2b9496093650e7e0d643888a4295cb024401b89bb292a106cbca990c94874d94b06873f18c231746318a4317222bcc3d6818331e246ba457c9bb006e006494188af25822b9401b801f1376525420994f905fa140c048841b00324a0cb06873f2a5e379a572c9bb006e5254209801925064944457d2c1003e14dc29d91690bae165c28040cb9a0a032c7334091a58202421d7c339037a4e6213fcc35088102461ae83530e1e26ec01b94950836501201bc27f322609fc5728ed32cae550c4dd83af025e00dc048927d2a5e33dc72390f103be3914457908588da11c471c98ab1c9109fe5728ed32cae550c4dd83af024e04bc01b809100aa49dc0ba835d06a61c3ca49827f276e4ed45e481df0bae4e742984ef3a02a05d2769c3af137602045728037025e049c80a802495cb26ec57299191da64b2c779873e9da70d4c57292cb13764e743028ed295cb4b045724fb7a86a1784bac4ae5a6f62b947db50398ada583a7dbd36532353b4ebcf99189bcf21848424c4f9aee3aac1868e3295df0dbc17f8375059d2b968a999190de22b94b2b991913760ebc097853b0a6e1cfc8b493f10bae016402a90f100fa159a576c5370a765d342b1939a95cb64644dd83af024e04bc04380810de214dc0aa8024942356cc7ed48af95ca313c576863115dd159e2b38500913f30d4223435986b258345c88af331e221866b28e4b061a388a1d7ca11006e0234029805500924decc8c93c721ce550c8a581c50a0643d44dd80930826105c1f8945d09aa11ec8b499112ee617a42ea94610936111c7698557075e16367db8cfb28ea39a21d7c58d1cd639e46f39039075d16362c683af1cbe39a445794d110c1163642888570f6e227c457858d1ced2846c8c8a11322564769d68dfcb1e70d244f54a11a6f664641a989bb0126104c928841728ba439c01c9773011a5184c79936500a6135424d8a113237633c5fa4a11ae9a14dc2f084390a010cf61a4833d142164661ae990cb22f19ac33790951ee51cee3d7873a93773a2c85289bab22b6154a8a4c4b945a2e5c0b08a8c9377312c4dd91531c8661cc8024c4b9376312cc8a80873221131e35684c6b22b26ecc86591380726446899984bb09645a2c87c34914396436a978e42aee35dc429d5805aa5a5b0261ac66b300912be2578c349a5734acb2042f585ea0ce24ddd1531375642ea098d729147554445151b9a372507cb6b590982c2067ac83c35d2f3e0d4a79bccfb1cda47947004d2b8ac63a6261bcd6b1cfa0c547274c27984e00cc0188cd893770d4c1ae870f2ee650124d9cd2b08b63cda257c9b3137612bc61b497392e612f4251898e92e7265c2528bac92e325c425d84b912e564165ce8ba7095a2e92aaccbbb09422eb2802d559170109fe13f9005067154be1a589e32a5e2b8ac81d82306a564063b19672b1ff5b5cc0f58fd8de21cfac7dcf2f2036623a802c037200a4f3ac7cd4d71c8557fe0a595fe9897024c01c9133214a312ac7bc6710cda5feac7ac77710f963cea3087b30e7e)) (q (ReplayFast.packedGroup 6 0xf365e493b7079a4f3a4e0c9c12f325e6cc988aa093832704550c427135b32f46828e67135a3a2a4e0c4d909aa108c241848b07b20ec4b5e89c1046d15b6345868d3016622416f821f1e3e57fc19c444d8d161a34c05909306ba1ebcb5394051e5e34dcc47824b0eee1d7c874842324a2004c8fe8aa12afa2f9c222856d0899637672a8d731c5e341475098dd1ccd64c626c980b325f64ac2114fb3864a0c9c7d987a4b25b1e6c9c8518589925f4a4e0c16f02da4614b7149bfa566126a4d9c6d50a61128e4d989bf094627026e7c5f51b9d29865438a612c114ace08392b2b2575944b1987a4b2530c8c36b4ed39da63f0e5c18a7b070e2f52247c48f26e530967988fc31849649e25c9594988f593caca84c5133d311617990fc9867311c6198c44b24b638c26c492d8f3a24b2c91d8911791402692f900926ad6486aca964f2c121a645a28b55070e297a48fc79b123d55f6abe84d2a7c74f8c9b94aa189f2436c55094c495731a6434b8ab8aeff43948ec4b99aefe15424c5c98b098a2e626afc93f0bea357ac8fc5f72115646e9a39913b1c2409296ec01325b942f621390bd083d644630a97b8adc70f6424584832dc5643ea1790bab1e747145fa58eda36a136288ac68d0f933e243c145798f9216142bc8bf89f6708841bb8fd69f5b3e1419c4fa78ea244540bc856d1f0a06fc6f693609b9f026c6e74fa380364d4a7a7cfa71e9d3d2e7a58fac9e9f3d3c2838f629eb73ecc7ad850b1f453e865d7857b173d3d66c6d874528093d2e7ac85111e953d667d08f58982b63b45d1857917492aae3cd977e8f9330545fd457f8f9215fc2c58aaab1c7109cc718422b1db16142bf8bb6b1c70f5c26a58e1abae4dc45e458d38186046ac62c4f92a5a594ac56d8ad05f654b4b6558ad86fe34a410e952d29ed62262ff868b20fe3172c26d0090045612e376875f23f64762bbfc79f0f46475ab7cc6672df13d2e2838f4aa20b47ec2f34c5798ae63b2226d7350b4a113262bcc572efd19be33790609ba72d145b2834d13f937066e991051b82142c6d2512387da120c00d91228aeb1d542ba46c383ee43ca028c6c300a10d065c38bc106823042b0acafd2cca2c52afed61514f53ade4dc80c1152d36669968fba9aff366418983071afd366675b8d98a3a3006c9684eb7860a3ada545d1d12bfa2a2ac0ccf890f01517600d83ec95174744a2e496392c62a2a5e5c01517956036a118fcea68b0f9c1f485db268925e6bbb8740927b38e467b846d1c8924ee1448af287eb24f449d83f492c7258c4bc4bbda5fa0b3a528c01b021e56ca4b7cbbd170125764ae8a51018225bac03c4131c855f8661a905c993f063c64f57a799b204546b755cd9af2358415b8cd8a32350ac4154ee799ee37f41598e36995307d48c84c9f82165732486c90d275531ae6548c6a868f29d44e78347151124f6773893d193d3c3619983313016087c33383b09a3b087c1d84c1d971a28941a68c1c9a27344c68e846d08de3c3268ecd1d08d6346abaccb59051a2f52ba6c7530729458e8e69163291d5d0e101938b0f0d5ce652a80c312ed3bd6869937101653bc62eb824c9dbf0c2c18a8d7c8d031a0476f846b1de13ba63cf8624928f05b40ed8f4700491a067748f0d08a63bd231cc3b30d0218e2114c22f0452251a8b8c77d22e15cb66aa93f4ad9b1bb437a85e6ad33038406c91009dcb5dc48464edf9dca116476f4d139dd23b942388d12acaf0bbc209519b9252104a784d6cd0bce466c7845653ad9213e2b01c6bd02820142afec29d0bcd031e0638e9eab7b02ac14f8674aa8700fc89954fb89d614da209c33d0825448e2d28bcb2df92af6274854504fd28e630091229467598ca7d441388262af24daca3912a325442588a3292cb26d406480c512c926d654880c1136953ee8da80e68a931524ace54f9818233e2a11d6cf284553dead982fc8a97152c24d4aebb18a3a7a4b8c97115d55346b068c40a92b1e94a1786a684df32441378de29287390c4a18d72a16742cc71f5493a85e179aa3ac8d528a3602c19b5423a6da0f9ca11861f066d257606480c512b94f0e9e18c8110360314a2842e78d4a0b9a7bfc4551efd0b9e08682e6a8bb47042f353c7802a0f029cdc7a523f61c6a9bdc0190036594c7a3532fb0160cca963ce6d1c9a0ae467d5283aa52435a93ec5f90ca144f699c86e78cda19c481046e180da08ac89e45c58dce171437052778cfe3922920c1f3304147de30690c4a0e3132cb4f46c1a0e2209a359c3c72419104e20989e286871b04359433d867a28041a18b6aa3bb42dc2658702a3073f048c051698e563f928a5c605224714a41de50f58bf254f2579d21515e5439e34c9608a117185c3295085820253b281ec15306fd3f5ead982fe9e572c04c798ab09dc351c44944d2f85fa4124bc34af382e62bca68bd8191a2e3b8262bc4bd097226525f8ca2128266032319cbf10c662fba52bcf2b1e521ab479049b3897a315a226c44d1a5e295c4d94f8f933e12c45f94f77a80e5f827a6c4a318a130ce2568c32975712e42518baa9c3f12b442e4a618d321a5c53041459f1e387c7bb81451d893b4eaca964f0972514a760c16702ca274a1d7c01f075e088269bd8d50c36623a68cc68b31a5318e1ea8d1929ed31763b5875f305d295e2368d36916f06ac2ae408d8436) (q (ReplayFast.packedGroup 6 0x58bc311828e928f505cc144623802e0fc4142991e8a131ec48aa44ef8202442410443b18b76085c03e435ba68e620a1aac5311e5a1402166c6172c5d0a3eb488016821344246dd96cf0ba6042200bc017236a0ec400b85f71b2a0a3c32a86530e6a1854b1482cd0dca532c5f5428f85960a3a166d7b931810a3e6ca83b12bba0b241d886e5002e36543d8868b29960b34397911f31b6164c147936506aa5c6484a43558992107c3d2848f23050a3e00b83b11b2a1a2c16082c9059a447cc6d85930dca532c8848f6726ca2fd4147936f2b420c545c342cd8dca532c3d885f72c6e4d9453f82710eca60bc1ad40cda186312203dc1e7128d017e97e80b51dfd005e1d88d9f002e0e4c06f86e52fb9005e00b80cd059a0b146ca8d9f0762017c39a87370e5e636c49691151eb21d4488f861725ea01eca938a952b2615fc7968fec80f70494940405f81ba035c83490bb0caa41f430b86152b26107c096812518920d5200bcd9507621d9476987710eca03341668d9f058a36541d8801706f650bcb7091d8802f037406b82c50d1617dc00b805f0f46184c3539097099613d41a99527083e0f64860862280bf1dc43b2942f2ead005e3b887650eee037406b82c50d1617dc080916b22125154a1780170f46017c75a812d00f613bc12fcf01038501ee166807b04be0d4a066cd951b3e1a2c1d885f7026a51c47c580cd071e1d4c94f90dd052a14243cd87370ee21dac85d86550c2e132c344855322b242342988f4b31e51426a178a8b2922194a066cd950762033432a96290e6a1cbcbdc98c10dca419c5f540cd9b3e36541d885090e6a1cdc32080cd05924452066c3b11b3e3654284868b026a132c320872f0bee3f94353956f0d22127408886270cee15dc3be8a9b019a0b0476340cd85a20ac469091330026313470c95a10199142609a84cb1f1651c42fb90bb2a2a403c30a8df12f721b94833850926c263649f14509a2b21422833c53b2f325e6c833450989f263cc37b8508a67317dc3af876b2d153cb6ae4853a99a7334c2858cc89b3f36546cf839307621b94165829904066494796518385262fd2796c6e50eee4d945fa9133170e004cb9a95789e4f4604008913285bb017c16e91829d6b107c27a8d589b3f0ec46cf87531b2a3ad4769c6552c52425275acd951b3e1d4c1c7868b07623ad499c82c12b6d3ad66ca835c8f9f602c17987cf21b9367e1d885f71b2a367c32a96290ca613644d787370e5e50bcbdc87511d1a15fc372979a9b3f1a2c1d88d9506ba4ce435d911f0e6a1c7431386770dca0b2489998db004e15dc9b28353304655bc3488ed31c9a357c72e4d95850a0ec2612d77d25f92a6eaca94532c9d2a5e6cf8f2d1b960c247674a939e3e0b7a4d8cde11d1e09cc64744af895e3654793830d1d6926be61289b1097a12e44d749d395262a6c4e98c3b152d16a6a8185a89b3f635418a8d9eb1ab360c1858d96acff2f2429c5579b26656828c2c01304951c8e3d58722a2df14ec2989039829a42ba732c503012a488a69bc7b3309d1ae68c284268b7f1ae42df45079cca39bc2838e68806f00dc21046d1a2124d747df43b19a6e1b441d887b106ba290cc6a87770ebe5fec350957d0b6d34de36884230d1634da368c2c905961b4274bce970a0b3a542828e668da30ec48da868b0d1a0b0413c86d1312650ec2ce8357042a085cc97980b21a655e419c46d1876245bc36891b50f62025481c85b70eee63ea81cc3b122de1b443d8868b0d1a40e4c6a910b309e1ddc3af957d0d421e9281cd1b5012a0d5cc7d87770dee59fc3af8c5d0d92121481c58fba6ca2faa368d1b50d161a3421384232c6663ec16086d131260d5cc978c5d29951b468da87b1012a1b44c4783568da3646cc05982f18ba5ee43a886d11e9609c453f58fb8846109c3d8993f230945be345868d31f60b048b7593f913a475ac9ed89306b934de3468d36abe33e2caf8944887630b041d8593ba1ce2e3ac9cc183224d64de8209935a7b2051c0a49830b007628c5c1567f8ed6591ec0286f687630b2c1d84d379a6e0d72763d10928aa135238ad175204a4bda2bfc7150afe591a530c27114c132c65c38bd9070e29fa085c4950926042c658407b8e9a24b403d85a49b774424b678feb2cfe0b7a6c0c043243512be2578d81062a3b1a257c309061636ea251c4af3006128a311c3530c460ce2c99d36f062a0a3ac98ce631d1e323c8fb8de08daf47647c486d6b25f602cc714c47ac9e565425c8c46b24b168c8fe4d159a2a394a999d33324bd638e9be90af028e0ce2c44cc751916321443c8c98afe30b7c10e821f2fe161ae00b96bd843a08640fd516f86ba0d5c11f827905eb45bc17a448b884e122c21155f182da05bcc354aa1b25e109a4d6c2e11fd60b7c3d187a11e3e052caf8456d9e3e0b8a1d8c68d0d160ec41ab87af31aa613c2b681351a6e623c21190e909a115b6c71992513591136057936087630b24345868d3016113413c8351047e15b4c8d82f513820ec4a3881350672499cc708e8317d6108c26596332f724f8cc7943b18d1a1a2cc0582f515421a2c346980b09b21354c92842323b2120cb19848b2eea0ec4bdc83391d0663ca4e0d2dd02ea3e140a5833885eb3fac16f821f05ea3c7a2b6c68b0d1a602c2b689c11f1651c4869833917920f3429b87770a65) (ReplayFast.packedGroup 6 0x70e09681c289eb175c27a5631810a5faa8c4c22723111d5e3b78756abfb08b48d8508f8986423a95ac0ab256946f62ff91bc86e31e841b84ca78f5e329aae8c4012c6115e62bc981cab971a4c34a88b289d75f4c14443db89d60f6aa5ec5f7292319142f353cb9802303c42e8c0ca07b3474a284f3d9cd235d443c8e309daf379c0e681cb19b52abe1c38aae9d5f0e2c1c28a7694e705bc0b6802494bb0bf481e82fa845329c4539822914b9379e6c28ed7039234426e7d4bd163d311e71c8cf71bfa321c7258dcf1c7d2afeafe8b1294b7160c52d497b92f6632a248d5d12b9508ce1199375092108a634c82292c112ab65258aad07122afa248c233092245ea114c22d045125fe17e82fb02a6434a248c2331ffe311c9e58c470466180c347824d002a0044b769363241e3ffc4bf94bb1bce12443d896510e3235ec14295309bcf42c41ab82fd1d5e001c6fc8fe10db65242248c2370c061a3c33393631ffe039ca5d8d7b04f212440038de71e634d947f04491b1c2124474c8271238a2a42623c2330c061a3c3338fff12fe039c6238f3121620d5c22b8b829e6308ccb7686031e62311c62b897f2ade1a3c9b195110cee5d5c003975b04f2170c79e575b98ae55bc33b8f3d04aa0cc410f97e2aeaf08cc301824d002a4d8c3478fff29760bfcbab90d2988f311c85883571f1d311e4bf82332dda180c798956f0d1e4d8c7ff94bb0cee35ec13c8feb2eb6001c6f38c4732415d6ebcc8b9aaeaf5e64bd78566adf342c4a5cc3571c854f2e9b28b86a7932dd49e58b009a7f1ec42c98d3e982b0304581495f818a257a248c327064a16943b897b917363054c70937105fe3f5c00f81532dfa12442224fa1aefa4b5260ac2db29723f5a16dc2db29d9223e4478c151f422ec2447c88f170d25fe97193c892fb166c27f497b92fa25ec25d897e92fb25f425e8b3ea79308cc9ba93c8ad6b09549b653c9838a08cca5d83f104060a642d18603049a3ffc9b1801523da13fc17f8c619d323f846305067aeb6214279ecb4532762e32119d1a5046508062d082009b2b54bcb5a90b08bbf3074ae984bb29ad08ce2ef82cb1b2a08cc2d0943b040247f40d8804302e936566ca8f3d1722583420a90669e7b390c75083111ca936562ef82c105961a3434593c9172258348a982b12df2010cacb8f3d259a2e1c6ca90b12d653cf68f681c50b460f347ec8f3d286642c2b7cc94326ca649450453c985820b2c2ef868d0d160ac46bd8043279247b40e285a3079a3f6479e94331fc54f260ba814b028e50cc85895029e7b39146fe8cf71c9638e479e809b08da00c49e456f1845e2622b70c411093557be9b896f9253d4fde2c497c48bbf4fdc2ef952ea1bf437c2134e1bb016179c85b864504ba0f5c31245df8bbe46946bd823f234a57bc92293cf215e495c00f825d1c364762b1bd81706fd177e8d295ef2d6a19dc72194d70bbe574aaf7d1a5059608fcaf78d7b2bde42c49e79502abdf42c45c18a6719ee030c4c44dbb9ebe3df46dd4d7b9af63e3aaeec4d52b93128c71f4d7f9afe3abaadbc333066255e63cd95ee85ef0bf417b82faaa63108c21384c907dd50c60219430aa0738dc725830b1c455246a098d92a7ef469472153a1b22640c29b7c25d066d35ee9b78d7b061e39729b7c3110626359a2efcb91171e1ea453385df1ba53e3e71b8e4b062a35924a8cf8f17f925064a08950a6a718048269924a5eb0f5c35084928ccb19940038d2917370c9cb28498b93164e82537d2752a61262e2bd858914dd125624b84950d420fb22bac57513162e6a958c4d903794a8626492b0a5030c6423351c1a1ca53d28d2c017008a1a2c3d78601214a0a14c2750c1a18213628c1c01f02b213c42235117ab2a451cb27410ba01a51f40854045808a0d720dec9af1d150116142835d002e011416e827906ae0b2414191172dc901968e08007042a08740de832700ca31227e4cfc90049239e37f818311ce150a88bc6010d16602c18c91172d623ff483351178816445c798859d125a189288bc40b09aa11ec233507d979214d2833cc571d153cc63d88f892bd926be79889ae9fef378c74e925f1921223e5ba8b8b16d6223c5c442dda1da005a069c40b24a1011600b939f008a034c83382dd06ba18041e08393254126fe20589bf09a90b7600b80d3008a4e7c83e91171fee1cdc39796f1046e0d4c0b893cf028e052419c874505b9445e83e94611a3141f6069835ca0cf445c00b40d38dca034a804c4931dfd3656c0589c081a70b2400b80450c020f143459893273e24b4a3b83c105620d5c83383191b2a4f3c0e291b505060b2c7e8907d27c611ec0698c9b08cf324474e8de3201239d2069cc911d163a746f18e9b1a0a32f423380d324bd41f683e90c188165db283ec4971dff128c745478982da1e226cac91f06723bfc10d8217043e36541009016a0cf0d5c7e6825d0daf247c36b4eff925a3bfa7acce551d02341474d8e95039a4fda77fc91f0c4a1b5a769c015269617749a94ec783d207748784251813a094275ad2b309312eee6b78e890a1a398a2bac575132e13045dd4575898612fc4ca41bf837e15d26ddc79b1731367ec398e8a9b2b4f6406c807a95375c940fd4a9598920d5a545d32d2349188e14180348117022c01a4017802e00d41418016851f1dacc254017802e)))) (q (q (ReplayFast.packedGroup 6 0x3082762d2f5170136b671692da99ab4374b6c981895f73a84c678bff17061b6c5fa4af99b5a2bec3d68af898b73b1477d83030289316662c8c5a98e331c42378cd4af4309e415f82deaedb04c42c6844d238952ae3bb94aaad131d4cbe543e987d20f9c0089688aec7197c8155741a2fe005a392c6310e495c4e17c82fb1de30054778539b8ebe1dac9cd4aaf8eda2ab63b087a4949b018c0124a49955a29345578a48ac03564c62455bd8d5a5652adac6a71fc95566aad95329857180c3474b2598422c9433f8c2aaa9f174cb0055318ea25312a7acf8931b5518e5fa80c914fd3d3e3188f4ea67f02c41ba97ed1fad3d961f092509ec73ed47b0cf651ec617c47b04f658bd617b47b252b39912376402592b2a5eb56d453c52b39c9a3224ba08e589ff311547fc502f9aee100c63a502b8be21a1c817902aa4c758bc9689690a3f311acc2c515786620cd43109128a2273f3c5f340b38ad602ca841cb0f070e2952833c54532553e0e67f97ca9c2f006470b4f3dad4e3ba63cd879f23ce14b43c04d27a0ce235a68fcd1f1a4d1efe2fa87be91d739b46f488eb192d251e7c589469d5f3e2c6a74bb79dd204d25d5ceaf27912cf6c828bab2ab1296e59e8a5b1661262e4c58bb688b711c422d8f829e4b180434795112dda5b1c333801124c51f26b7687c89dd3553c09846338c6e18ca75acfed28e12ce634c9224966f113c97c4b2b96562cdc59c8b3e994f59cc6534ea78f42611a5dbca71176e160c5d24e358b4e53642c48eb49c433fb40984dd19ba208ac4d348799cda3ab471a88791af1386e10f8159256500367488e531c0a0ad40064dd19b2a289222fc45f1cd933c66788e209b732c3c58a9157163535163c08ee93031339e6a28db9038e3c9263fcdd108de339a633cc7f08de319a6d8d7db059d3626ade829f059d35f623584551b61298638696a68e67007c2768f5e8e234944388405d8e660a0c02e4a338eee31724e9c64d084d25962ff8d7c8b434d8c3478b9b07010b9e12a924a80bb1ccc02e97de8453120c26a405d953201742ff82291afa1d7c3b585ff0e66193439686e91b1108a602e87770ed61de42ff8a990dda08a482796ed2a221a3c9b180e72dde19948e28abf1ca908a62d084d52bb201743768a9905ce1ccc37887770ef217fc36c9375105608a22d0d33f00b908a624e8677040609c411485a11c363a9c4e945a1840655bc1388a611509017654c87332106193402e8f3d31821ebc301882b309e199cc79405d95324dd488990830e661934a02870d0e16108c797835115324d948fc8a330b4254c42da8b17170e259402e94f71b8147e69b291130efa420c399864d280a1c2c2118f2f0f5e2a6426a8bf509065184301882b309e5fdcad086651fc1444e84187330c9a501438694610f5e2a642ce85a30b2e135411b848b28c64dd429b51059caa43747f0508395324dd48418c5d153259047338e9b17ea11b4301882b1a09420e62e8a991e7b4dd429d4ea78cce47126e0ccd91a1a0c3467a4d95845e60526c5cd751c620c34753456fad7e15ba399c733153259aa399c03506ba641c797875f0e5a1ccc2ff8d898846361eb2891049b0b52ec9da417183ba05c26bed4bb0ded345e84182e499433cf47534c7b98f632846e04c5d8efa08ca173c5ff09aa4d8cc2d832b05cd29361c58385149930f600d856c954330f48894a9985920732285c50b1cc5220e3bc91a4839b5db455092f521da3174bb685ff0d161d7c3b58aa1207a2a646ca92f50dee1b243bb97750d4a4f8c36582c10596220c68b84d5039a336e8da8094910708fc13d91f92fe23f4404a41cd8406504c66d8d851b1e35f46c38d8b1b12073444152f58bfe549437682c11fd540f68fa910b2e253e9e01e817495a32b4472a4c3da9ea0f12550d76d0ed61a2c3bb85ff05822a6411f8c5d154221bc87686f12d9a549437685230c8a0a2481e8083081e105c858897f187a16dc7d38e3e9543317454c976d0d1617fc550864d22165e12550cc5d15325db434585ff154252f413e86cb1e734cbc5b94d179a2e42cc4cf4aa198ba2a64bb68aa11e722dcc81ec23f05960b0434585ff301656ac199903d031257bc9cc52ad9c4638dc1848d649f4f4bd42514aa18ed61d7c34585ff051254941028aa098bb2a6411f82cb2eda1dac34587770bfe005cbb9827910de43b410186f10dda148c1ab980b1f4e386c13f8f5895a335cc1848e2e95330b2c160868b2eda17fc89697a104960054852877704e2080c01a876b0ebe17fc54c86f123ea1ba4885864121ca5eb4bb190db15a2317487492ac95a300d42098fdb21fa2b4254cd52f321e39146b28e471c7233dc2368a9913c95e86852801695a340ec9cb972f15a104661158118ade30ccc858518b8352462a9a1d6f117193c6e1bc93431e355e6ebd08ad6aeff42c47c7577db25e0d5abb6c233234a1a2c34698d69eb755cc20f4d9983ea36627a7cf4f1eb55cd63459780a6d7442c3a0864126d54f561eb98baa30702bcc5d4eb5950a15ec5414c3da7c630f485b8eb53176087c8c14fc985e23f22890d3d5224205e4b9a575b8c9a1cfaa92c6ed0ebe1dacbbf54ab8d161dc4a924f699ed252aa545d2ef15153bd63448ef4abdb1ec4af643718f320dc227bc1bb09ed0b6e33682da87971eb41e557578f3660e2991c2312645) (q (ReplayFast.packedGroup 6 0x1e1a2d0c111256514d602f90ed025a04941ed803f200214d412694ff0ba6168426784cd0f62469c63282071a6d168602f827907b64004baf803f0a6a09342ea976729fe60c42eb85d3025a04946538357065a646c7c2818d2646567405597d08a6b0f6c800805f025a049401f82790482035c29a84cf099a1ec43c08d450f3e59cc3a687532fd20d5c7eb83388a6b017c15f80d701be09e41ed90ed025a049401f826d0222169434d93710f361ebc1ab8c49019a4dec74c8cb125650f6e02f943704f209b408883db2b16399c74f8c911bc63374b1043db80be42a42ea827907b6501cbaf976721e6175c163803f280a0d5c29a821b1a4514d6c1883251f0a03546a743db80be42a42eb85e9286e0b1c1c1803f017209e4136833b03f2457c3b485350b3a165c07480a907b60e549168351107615dc0888b8311d629ecac585a10f9d23ae8b28c1a8f9f35bc73187cf191d0f6e02f803f058e0f6a29ac05f03f250dc29a97df2b164d945468a2d269a2e5a2d0c5a10d5a35dc64a87cf1cd516864758d79192e06548c745358ed2017c01f82c703f20f6e85485d7025a6114074948101520e546a783252459017e09a894707b6011cb63840b00be1684a388279179e247c49685352d4e18947ff860304f21a2ca9c4bcf826a011cb6384cf2be255bc20584cb07e2180c33b849d28e23e2c13c826d022215dc3b287710b2e4dcc7ff868b0582624ca2a837f06ae602cc1783390d2254b417f9117027a33e46ec8c891ca2393c6fc8239013a1ee24a3c05f0a760f6c00b860300be04d43b287710b3a165cba294bb2dda1a3ca888667179e132c4a34bcf802e5bb4a5d8135176e134410c849b0a6e419ca2e8500928f14dc2119067128d0f6e02f85a1179e0f6a5f8ce9b1a0a11c474f4bcf8c12011c09a947104f240043c3859d0b2e5d7c1e084cb08163e0cac98bf10f36011c7ff835706723f247fe980295f740bc6b443db80be14ecb48811104da017c28182790b424acca3883db319e57c47c58abf184e14dc28190dd20922c4c18c8bcf258d0f6e29b827904820b3c7b083a717ce40042cb8f832ebe0d5c57d879b06722f24846829d07b53d86bb8935c8b43017c2d082c91ffe5fca5b4c02b11e5168602f85a11f16168cc1e45a18b423bec682805f16d23ffc15e851d026a5b9420582791bf2381c7508d731d3e378c74a8e750cbe026c2f896029df759ccb5047b9873601343dc45a196d21684b724df9805200bc63a4a378be217ac75545a196d20d5c7ff805f28e209e41c785a10f361dd483e83388b4304d45b4840b0c1209e42d088858efe43cc7bb45a180be3d045b48fff071e04d426784cb057a0e0c13c833b110a2e0c2d08d73146e4e92442c35728aa63a413f8327110a3a846b9830d31452da602f8b690a7614dc09a96a70b2e3cbc386870b0a02006c3ed83ed17cb633c88947db89961f6a5b4c05f0a7609e41ab87752d222da4c678be696d3309c7a083190a6e14ec281813528e204442658b690f4634f419c83a72cc22f945e7cfb5076e214440a8ff696d3132c211876923f6617c6748719128f5b9c1f747cf82c242222d0d4d9179e29ec50e81611705017e02f91b51f16017ca24827921da60f4118963f1f1651c41189417195e0e443ba8769176e108c8fd83ef0b4260dc1ab45a1af1e1a0cb6c405fa1da017c00b8603049a005400985a11f1609e43e783512ce65184baf926b06fe0be47c594051e5e1c3486d8e9922091f3e876805f002e180c12680130022168413c8357128e49ac33493c12ebe1f3c80d4947826a3e2c869991b1d422da44a38df927921b6c7f04b698996108cb7683ee80bf1684bb085a104f2017c09a90ed20025d7c5b482350f62469c0988781090e03f43a783a705563ee45894b6986ae43b4a38878720025d7c34d879b06722da496a8ec9874e39969b28bf496d33ee4c8d8e83162d017e1ab85a121da09e4120823f00bd251ea578e6517d5017e1679471026a40043c3975f15f616cca388787059e04d47c5894700bd2bee3c098190e9e1d343a995832539017e800975f0f0e0b3ca388f8b026a1a6c2d28bb709a21e6c3cc82190672017c24196fd09fa2f247b290d080bf564c24d862500bd251e26584230d361694344879b2dfa0ce436a84fd02ae0bfc1ee90d08b4343b47c58279067616841a894612ebe251c00b8603072a0934c4787af002a19a490e8ec8928f5184b39813521da51c47c58afb0f5e501479796a10e1a1c2c5b48f61046a13348d38131128e63142438e991df53d8609a8f8b176e134410c912309364b0c69bce991f9e2faa5b4d4050f5e132c2118b692eee48446a74afba8c259cc09a8241057a2bec11a8d37026219d48d3848695f70af48768afa96d3518439c921d00365dda57dd4612ce60e0c3d794051e5e0e3cb50984f0e1a15dc33a92c30b4a3a6421c8b688b4343b457d86031f16005c1ab83950ee65bb42d04f37962e518c6824c51874e2fd257dd0ed15f52fc68008d4497cb3d8479b4bcf94f62ff4abf8a1c96d32e1c6078bf116d231445f28a3f15462f3c07d918a8c7751bc31d500f8caa63342fb962922165ee263dd00f25b5317e13c90a298a72b5c63d8bf48e431e4439044a198a6128462f57d38ea65f163d88780af5f437476257ada3f60fb2b6cd347253a0fba77dd61d074e) (ReplayFast.packedGroup 6 0x246448b853d0dfe060c585881921fe523ca32920d27f651149d388fd114a17b428786bd10e603dc46e932681ef0504015860b0f6e2204ae588b326ae139c21880f708fd43fe25c8b028a97087c2a545498a92088286dc50321b63d2a848cb1d17f60324542488d80be22341ae508f86a61c3cc755089836600d2841d8991c853ece7d994f69f47175c2e98fa32695409e01985f5204d3dde6c68dcb1b8e1cfc98445bf8b7e3dda83ec1ab21fd208e7228d6519ee38e471188231c950ace30182b1210e41f41f8962f0c2e194c1428e43279a250c159877d0ef2399c6b98e9b0a263a8429d8313141141f6301907d0562091a83ec2b1210e324413e8de3009641f4159ce550562180c4158d0505664d8c703507d8562421c6488e6726ee201c4a180790bea1de47505067adae61ba2b2c565040d417e38687a51e1259c2826c4d30b71411e21587e310e64582817c42b22c140ae10891a88fe31afc09f87f09ffb060419f86f286d30f1c1b44fe180da00d46484fdf81e61a648474fb58e1e24aa7bbc4c907aa5ab49008498890303d482384810fc53d961d58e669ec30f246b54f5b812a35ca256c7ad095a45348a445bf89920f543ce85be9e9f5d6c57948778cce21da79ec2ab1a9d3cee03f80349e6300d409a4f15806a04e2782cf5b084d3bee0fa99369d5f46d4a434e4f8ce21e926a2c41126d134dec5580169a4b0ccc36585e69a4730d4a4a40cb81962b5a68ad6572a5d337601893bf238d33561a492889983022c5f44caf9fbe3c12653c79d2cb131a6323905e989317dcbc0932a9843185c20897688e6f1cdc32a4be58b2213a490385bb0f3e533a591c7a5064e5b2a57ac41500b9258e4b18d0495e363b40734ad3844e030c0e84abb81fe4a6a3fdcad315e22aeca758af486b751f41ad405f80be04d497187fa80bf017c10087fb164609e49ba8603002e4134205912519825cd2591c6490e5e1cdc9799651002e1a3a3fdc05f0dca1fea55fc1f3326d1fee02f87fb16462afc3c381f502692afe55f8b238ff6080402f8135012a312479e47fb8ff65d8410047fb8ff62afe100805f118b07dc77d407780ee23149a847fb80be08043fd8f3d01291fee100805f248a02543fd84cb157e108cbbb96a6957f0254b39852b2d411fee100805f326e025492296e5215e5e24b39916f0eea5eb45f2461b8baa4722283d8791cd9080602f86e50401119e0c082250f521fea100cabf026a017c233937508ce2afc02f861b012a4b749828231040209e40219499049a5bfc5db85d319ba0d5a100cabf00be186c04a82312c7e119c13681112122133cb3d827900860934966943f0ba617a42ea954b29da5dac100947f11c22c8c6348fcf1be6516c2838c208c37186c55f805f06ae09e4af8885c8ce319c415549478b3a1e1a30dcabf00be3e2ca38861b08ce017c021824d0baa09e455f947127a64df44a382ab2ebe62bc1ab494780be4df42338abf1d5d186e6578ca7287d119e55f805f1f16119c30d8017273e0b24b8882790d165df2233cabf28e23e2c02f846704f20b3c0218241128e025496e921b10d264b466a420184623e2c1004947abe2251a66ed3470fb5119e02f846707260252233cabf28e23e2c02f8cdd27a609e412082bd26fa0d5c18c98e318ca1e6c7a0844308f6120c2334cdd995e5614653c0fd14e52cceb72916e965b1e94195954496472c8c5968b351e9e2cca632c85f06712afe9718c6500be2afcc108c9f83ea1e1a55fc05f01be319413c8095128f0d5c42ecee931c512ce259894716450e2655f8bdf0712585c25c885c98cb017c0f98c49858e6082622c2352c452f5e7318e7f1d2635bc748883b0cba40aa02fc28500bd2f3ea889094967f08d408184cd02712cc63ca945e965317ec1e04b2788b23cea516c68f0cce47724a3cb2909722c9a074c3dd01d107ee11881fa91d73a1c00b44b3896623aa0fdd17303f5186e300801681d7186c07544b3896612d459f48eb966212fc59947cf8a3a0f1234dd55304d61884bf74567864653da1d2c325267e0882066c3a5117d017e02f92e301990e2658a8a7d07122f5a29ac58914b50f6e2138be881d33df4ac940cd8a6a140c1ed805f007e09e41368111019a48840748fff049a1754959869b0ace4004baf93e08d37168c51d4567a1a6457c41d8abe81d3033429a83db00be0afc06f92210f0e167494f8e552c9e565474584b91ffa2e0a066c5350a060f6c02f803f04f209b408887870b4603347ff94ff01d202a486992b304bf2eac84193c8819b14d41ed87870b2e017c0968125007e09e412080d7057e097c1e084cb08163e0c83d835710be033212fc05f01ae14d41ed803f0ace097cbb083568acf017c15f80d70a6a0f6c3c3859d200204b4092803f04f2434c3a990fd03725f2cbab8fed06ae0334622856707ba168664f84d084bf1e1c2d18597025a04947c2825e8a6b0f6c3c385352a4e0f6c02f803f04f209b4800975f0d363ffc12685d52ece168490182353089168691090d32002549c3e781ef282e3cc42d08f1501f22cf40b28d668f9f457c38187cf2c2e2eacaca93c9162a12b468a47cf8b423c547e28d251acd1a6e13c83db0a6a488402f826d01be0afc94f90ed2432549c91085a50d361e6c3d7835706726384b7e87cf1a5632c23e7c1111a564aca29ac3db0a6a))) (q (ReplayFast.packedGroup 6 0x2e1a0e6d72308de118422a82df0a1a36dc6d781cd0e510b7e7c68d471ef6073606c81e303de121cbe34087a8220b3a02bc393236a020404381cd00ae134426c81030462037c0d9807f2cce51242d1972480af0fcc8da8081039a0b7c043800f01a21a2c346823f205a005c047805900ae62cc1fc896f1c7d0fce8da8081039a0b7c043800f01a2005c1c980df0366468403f90cb2e22512407e877729565bfcaf0956285bf12745f496f7135d073601a8087859602048da808709b2003c068868d05be073484991fc85bf005c345868d051207ecac595c1216626720fdc7af11ee637a0e6c081236a021c26c89af001e034400b94ab1df2562c5614087810246d411880df176d02061c98a9901be0734bee8231010e02048cc41cd9532022c54c839301be07343b883f2839b07349828a9910d2037c118800f01a2005c345868d072604c4a388fd10eca010c849921b051250ccaa241cd9532037c1c995f0801f0e4c00782df1532037c0e6939f214e5c44c558f8a839b003c16f8a9901be0e4cb5e992525b25612007c1cd091e4b9c302901f001e102c0fd80d1236a3a2c74d8e9f1d3a119457b41fb891e0734302901f001e037c20584911d15003e1c981fb039a123c97381ff0c0a43fc2918fe9194e037c007849920f646d4804400f839a181424790ff0a463fa41c981fb25ce5f048f38551203e0fc437880d901be02e436c80d1236a127420b84af256a4d7422187a708f642940078c1d1c8609e49408356801f39cc6ca8d731cea324474e8e951c0e16c43ef81410056182c02683d1047622ac4328fef001e03bca0047df9312268c4d58c3b129912be24781cd072607ec97381ff194e037c8da90c0891f07ecc9290ec853f406c66141fb90de07361c9967521d9034624781fb072603440e68787053e07d406f8435003a46d413e82852d3242c46bd8c571c7d123e0fd839301a207343c3829f03ea036407080df086a007482c9675093a5d7486684112522123c13e82852d325dfa247d1b5170e3a0c93484ae853f0e4c0fd80d1039a0a7c21ac7af0c861924c0c429f872603440e68787059e504480091b5086a5af43ef848f09aa0a7c86647dfa2a65612247c0d10726073480084352d7a1e1c1679411092e46d42519675056243b45eb4435872607ec06882cf039a1e1ca0892ed074e535c1428e42853f5b8424b41cd8fbe0e4c21a8fd91fa247f40688ca723ce07ec16781cd0c9a09f414282e5066e3f74934829f242e369a14fc39301a210d48f381fb050a1f7c7ec827d066e08fc14381cd0c8a47f424782cf0c9a46d4b66816d21620a7c0128ded2bb91f7e1c981fb039a193406880e101b210d48f387df11c628ac594cfad06ad28ae0fd81cd0c9a0e4c068843523ce1f7cb4c8b728e670474a008dd08cc34a443998660935b12445fd48e38fbe03441c9843523ce17e40fd81cd0c8a3e2436582852d320bda3efc27d03f51b9e62d8f22886b07ec2d181cd0c8a19342fc827d050a485c1028d2516e507362fc80d103f60e4c15891b5039a1ebc32194571f121e1421a80df01b207d40f790cd135e0a1c378913f0e561ba43d79021113e43a47898cbb18f510d60e680d1072607ec36f86e7059d07361c981cd0fbe123a0e6c5f90c9e185c30c972b01a207ec1c991b5039a1f7c8fe8fd11fb236b40b6816f0a5e0a14143945124560b3c85880b509b210d20e6c1cd0fbf168c6d641cd83f60a1406891b5135e1364a1685f90c9e185c30c86152d32073414381fa839b32ec8588eed145503460fd83930d1a1a2c06887770ed61d7c24781cd2d161b7e37491be891f037c8a983f39fa25612068c68b0d1a07ec1c991b501a208c406f915310d256145db805f1fa2040c32687650ee2592cc178b7281a307ec11f80d085bf44148bf40d1a36a0e4c0e689af09b207ec59480170596034415882870582311c72983111d2503461f983930d1a07ec32194f50d16442c8da81cd09b226bc59482cb0e3a46fc35d97b90f5e37bc15881c504fa0a1c16080d105be26b4b5e40d1ae3211ec7318de11d26340470285f50dbe00c404d88dd11c61edc3ef80d10526123c65d93ab1ce10fce1c981cd26561854aaf82cb2f720e4c0e68b29002e4cac30b8619236a26bc26c868b0d1a3f64a2880171c7e0fcc98a4c7b9cc620ec7488d6f1cfe00cca21401d8f3600720fdd5430bfa07ec89a9924895f2e345ba934317164ffc5c441fba2a644d41c991330026005463d84af0c2e194c3288f8908221ebc0fd4c7b98f61cac1c982030ec21db43bb87a5285e58f48fa44af8726409c3d784af0f3e1e8c38597350f0112be1c996bd053242948da87af0e7a005c80097cb113e1d4c88f849b28322fa426884af1a6232ec5c9502787265af414c90a5236a3dcc32a9515088e126c86f97dd09a93c0e7858ee31e06409c6c651138eda1d84b60949283f707ec0e68780a20b4f6c9a950ff81c20f126d3d2dd055d366e4cf8b5917fe2ff47ef8a1c9afb553c3039736975f1e1c3c2954f0c0e3e224f4d40913d12dee6d38d7d1b4611646cd4b4d86ae430c1ae4b0b8efe245c3a7874d237d27a61b981fc835f2c144c88b4d175e2ecc0d78b7a9233392467b991d1c71245ebe1877e91fb622c7ec48198f4624b4c2d8ca68a1f027466e44e7a5c22334176443193d208b43d585a70e3a) (q (ReplayFast.packedGroup 6 0x329a0b7c69f02dd327e89682cb058e327c9ec49b1936264c263dd50306060c447674c4786ae0d7413c89c091fb479c6538fe48ff70e4c53347f3852e0b643d1823f22010ede7d6833901ba51c20dac215043a06d4a18416b8a2600cc0b587f3076d159611a856522a91f2638884fc8e8b040478a469b9bd2375467593ad1bb5178e6b985131d3505c67138d69061a39ba0a4c14902e111b623680630c0652ec347866722b23ffc1aa446d80c60df448f92e30116180c09a94710aa6102c8e4853a86fb4ddc7ff91708403017c1ae408184020b2c100808b0102005c20a81348103080404080630116178c34d891f0e8a1e6409a94711f16104426584152f3214c42a9846d2a561b549b9837d115e30ea236c08b026a10542658f8b01024e042b98ef519ee38dc7228e3908da3f0a3a2c0630d3624b4100868b0bee44543c185dd0ea2022c09a9471082a3c241aa469b859208022f1c2010d1617dc031808b0bc61dcc1c7813528e210542988bc928664dac85845e384021a2c2fb806301161a6c88a936b0c8a51c42f1469b80c6247c100868b0bee022c3d7813528e2105429885e30c8a4a149c645e38bee41a4a3a4389b02238da100c2010417022cbe4420180c608043cd87990ee61ec4a5d905704161054092812d0a7648a42b9983106aa23f4a5d85f7145a4d8c1c4420b811604d4208841528e23e2c2a9857306a908060458201026a018c2fb87c926ee10548b842018bee082c2f1808b0c9a080403189ff0f91178eb358af2841752ec03187450f0618642fb808b0bce082cbc985e30d36105400c80ff22e24c5ca1f92448bc75e4c09a92212a4e3da434d420b8bee1d1484b87a50e1e0b12031c20b00c61fec2f1827d15e5178e031820b0ff61dc42fb85e28ff71d943b890e50502643cb35872f23b2005c1a9851d3251178e345936b058b09f487b40638116018cab3877d0eca1dc410590e500c64764346868b188e63f42d1859d01160b2c1608f8b21a6022ca3884cb058a4e7c9bf952309d50b16265849d0aee19dc16285e30ff62e4262dd0b12a5e60bc12a952c8ff755bc04584231eee58141d495951f86593cb8f88a710e211e40e38a668bc7102ca7d9110858b132c87282c52a5a178c6ac840b29f5178e04584231f1e465485242c5a39e60bc858829880c7022c7ff84231ffe52ec3b8820b0eca018c872808b084e1f6c3018d872e8a1c64135420b8416316c3be85a30b3a022c16287fb28560a249b1951120ae178c1c4d56f0cee022c72a838921a62be69718f8a8ff7022c02f42c584162bccb35820b188e2bca105cc5b0ee21d94045868b0d1a082c162936b321e109424e87650ee2082c162868d0efa1a2c9b5990f0b461674ab785970aee022c2658249058251c47c5945528a2434c46a903b15f22b5c3fd85af114a225cbcd42c58416316c3b885970eca022c00b8c7b082a0b12640d9271f850b16346868b026a3b74162990f285e515439795b498f71dc4446420b8116017c136868d0d16316c3b88503011604441f8936b05120b2cbe49471082a51448588ca51dc63c2c6f9820a98b7316c63d808b05121044be44c7ba6fe316c66198fd2a5e022c0888c7b08162bcc34587710eca47ec8ec985f2c660b446528f071bd632047714cc38bee185cc8a90bb2e6a2bca63dc08b18f532ee852842698f7092409a4c5b8116017c3b88c5b0116005c206888c98b759ac623c77101162232584d1cf1f652c1ea4b988e88632e445848431160d30ee7e18ed4985b408c8694bd79d3214dc6164bcb8f360c9c90e4af78caa333a568c4ad17e528ae856949731fd26ae3e7851d1795268e95d9482933b182401d48f79a3a217c19b48e388de5552466c0ed0129219613e953c8fbf071c52a47898e1e1cea363c27d1e4d16161429132895f0a0c02f449997924a2c95e448f913e007cbdb44659d52325c6938e7a87e73a8c6498d271ced03b60768e42879b485c37b82050d923d7a04ec09d23aa23348e342999afe041676f8eb31b2503b602b80d1072603b485887af020a00820f1c4230906109a0d8cb75230e2e2a082c39301da42c437486ef03621d3c3d780570f0a104c08291b528ae003c06881e3059e50441d3973283c715dc2ed82f72f1655c405c80df01c203640f181ef03ea5ccc25c82991d165e2cab88413090e5f3414480671fe62b444c442999076135485b81cd857e19d20d8c05701da42c437783932cee03440d841058dd21bbc83681050726406cb3b87af28ae034475e816f03630814bc2416f8e9e468a076c057001e0e4c07685a32cea1bd48f386f12a5e331c0d8825d1f121e140b780e101b21e246a194ad004905be1c980570b46479c00799251fb205bc19a8fc9079906c6b4c8fd9066d03b6068979505be46d460e952f00ae003c06883f30532409423281cd0172037c06c95d329ae3e142c283ab2b82123c03398a708a206c407697bf04423e6c0f3967c891f0a242138423222252a424597bf1efe3eaa0e6c299204a11941f982df2a5e015c00780d1039a05d490d925704ba09ec982848e839b11947f48057001e47f40e694d6891f123cc1295c0891f23ecc284299aa5e08fca978057259a090414c848f09f213ec00f8eba891f166c82c86c70ded0a661c993a120620afc14c95d688cb08fca9743f3801e399a16fca213142) (ReplayFast.packedGroup 6 0x10146f38c891bfa38ec23e8e3c9bcf3ab46bc8e7b0bda379a644c405146e4d3c99088bf032e1edc6b6931f1ad517061588f0b1846048c0928f231ca617046444c2384fa308a2e0cc5f1c6e396c72c8fc5080a09d47ff93951c9a3974016909d0e3e1702791c2b11e16317c080964d1e463c9e62f8123020604040928219043a428c7ff9395105609f4ac585d32ab65b4c79384272b813c9ebe198229e47392415a8dfc9e170ac401f90c91e0f048c851882b0bfa3bb625782889c9f0b6c7274ee99fde22acb4e4ee385fa412400d842f217d3b7e38f8dca8a6b00a435685349db718247de4d1b9a36578c4e74ed98e7a193a76bc5ef245d18ee025802d0bde1834201863a9dab18649414ed1a85e1d02767c71f04ea4d42371c1970dc53af638899229567037c559983c99033204b274eb38dee3d24bfd4ea7a57e00549cc4ea3ade60b3a73bc5fd050a1cd4b9d8f73222538c6b448fc28f7f145c3df440188021efe35f802b0f7d38562f98ff89c1300fc15f928e9bdf00fc83d80ab167e038a3f8c02b0fe131b6017802b006631b249fd61b25651efe3df893e8a6b101429a43fd9d561afc719407787fa013403b448f8ac6456c2474dedb0ea59026b3cd67056a358243fc04b04e600b4201887f0cfe516a6f5c6f11f05379e015931c924f1eb40d489269bcb169467f86f100c65f2a2a5d2d52e7a0aa480c854b0f491c863c5872088af034416082cb2dca005c0408e3708ae57bc7624ccfa53e221e7628e368f8f1f1c44348dd84f600d2440c5e71f1259443c247cf8cbe00a447a45cdb15214741e28013002a3eda0bbd9351f7501060208f8108b23ea2020c04102ed0f462d1859b2bad05de0bb8f8085f3086c10b821f2b660c9486982f882ef11547aa40419f02113c7c98041116a333a020cf8108ba352c02083d10a5607d4c9a817687a33e046e3860907a110bebc3935887a311746a5901f08163dbc97380410f9e407c1f88f9d009a00ac1ce81411f5e23743db88812e3a10bc21587b50b9a0f4246ec8dd265250dc7944ddf801e3ffa27ac5e109e91d163a2912888a7144c22940638eee018a6eec58120f92eae1588baa8ce319c48c64d8f8f62363a5e5c7a31795152e3d1854a879708bc1e546398bd618e26e8c5f922d1369e3d197568ccb198c332466b8cd63d724bcd36912f120de118883695df054c5774d9999d643f2371c3130dc53656c2693aa87c708d48d342f3847e090414e90d105e6602c1f14d938de25a82693d1b51a4d363e3a895d49a4f08c406f80ed05062eda559c1b31f1525a63d9874115ca61221f1c2412b56179c1f190c28fff03d40d5842b15a61ffc439889708fe1e4c83142abaa8e0aaa4aec95d14aa2acc4b44d1d888e460c22044a1894212e47a6464b8c96524268dc225044e2532688c05f06a533ae1608c9c99875184c2a975d002d327e39e915300bd32763019362987702a4b2f4b2f9f96179c12e82fc8fbb3b5c6f38d1b038e363a3ecc10131710ace3ec808121da09b41598b128fb30204579966b01031a2c5f38a9901161f6400b87dd082a020491381348103020439a86ed297a0d723eec7d917ce1f7452dca5b0d1a1a2cc9e4a5b85962a6400b80570116017c09a8f8b0a521de429184cb02f24f8c7ac47dd85ba1f6616482c117ce2a6452d87d90c9a535c02b82cb01163e2c94f8c3a8fb32f9c54c808b14b609b402b81110d1a1a2c158828905820b2c16481fb1f16535c94f8fc3193a3b646888e150052002497f8ed10fba1f6487688bb0f76140ca9296050b963b6a52dcbe70196015c1648e371f86296c16090d294b72a6404582cb1f1528c6b728016945f1ebc81e98de817b02f43da4703a16e1c0a4e1c10120d9187e2a8854f0c3e0faa4a7d3db002d114e229951c918f28bc4a784c51461205628198d08d574bac2b185e1090e13fca12815480f3012c01685f3278a100c139860d10a23dd4a2d8079218a2054355822b29be497a432c5fd10c9002620185ef0011230682d8fe68ab3156422c8ffa8013516c00488c0916b18249ce485d8cce158ca1a915b003e1dc4bdb48178bee557cc88864e8d774ddc29d4535822a61fa0dfc013015606fa170ca5514b614d45974253b18e126a0f3c18d0661076e7228e3d08a638e201ec03d27164b8c80593d8828f389472e83071c6d019624584d8807b327c12082bf058e00f466186e50506019412982e1012a486c7d392cd260a076c0f390ff1386051c80a94f12d22122c35d8be30a0a3a6a35dc6bb0a0a2faa35dce571c620d8470442e180ca3662129cc9f198609e417040658596019474f407b90a24b5c429406599861b9474e8c9f19860b2c163806506ae59dc9ec4065850609e4372824104da0afc16582c7056200f418c885d03ea0364539807b0092019411c860d04a622d440b8c8d19d6349a2ccc3f12bd501962f58dd51bba379411d865f0736182c2cc80651a39166635d85e10b32231c22384591bbd22d616382cb057e217406c803d00f60c642f586e50472183492f88171a4e019435d86d51ce633ac45a865f1c05349e16582c7007a036468ecee91f5933ae1cd83c7057e00f42f586e5058e4df403286bb116a197c7034065864a0c9c9da80651d4e49d2661c0ed27b132a61f89262994b11ac61749c3836a0de2170c2bf05960b1c17089c31952)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48348ff87a9250e4e9ca5f91af0d7a18bc01580f70f99174633c85d098534d5c02693de965b097412d8f8916592f5e8f3862511012e563c3974d0efd2dde8ba82888a6b320c6ea8e0d1c1e382c67785351c092da652a822712ed2d1e2c69411074d13a693084e92c850b6616c863c966354b4b6444f7803e485c37b84f708912946341801f14a12bfeaa382ae952708ac8d9422984520e9a526c97f21f918de80d916a821f4c140878ef28c6718cc31b8ad4946f28740368ad6940b604c01a49b1ac2218c425f8b30917f0e4cb3a48398f96546a1e2c38f078920b637786e913850f1608083c48fe748dc12a87f32ebd20a60398c768f9707143e58a351d8228123e5c16102c62e7a3dfc657177d1d1604a8db68e3f1ebc378870d193e5aba373c01505e2350a182d42f21ca0a220b5c13f060a05aa371cd930de21d443a683548bf7120c9a245c7a7b62a64b9f45c19ec6391c6eb8e4b1c7233dc7118e492a1637f411c860d073200c41d986bf0cbe20422dec56f1f8516e60a38b908adf0b3c97e83a68a2b09b4960962a8a1709b401a962a89cb0ae484c44a1804a0a6c126447d84f23e8c1254453802e4dd2225d2f7204a44421dbd0d104b60eda218d1752f122932202c5fb0c2e10343294401a2a604d21fed15b090a164c26843dbadca3f3a1e2c29505c61e840dc43b7853a0a6cc594345a12e482a15dc38f2fa50a86229913b266906e614a82a106fe06e411f802504ae2a4a0a5c7352b11051615d814b007e05142c2803f20ee087c10e915d0c0e048c081812504320d1437b83c52cda0f6a1a2c1230206049410c83450a52109ca1d8be8868b040c09282190b72301215dc14b272a00fc10e80df0202593405181230206049407e82bb21da3a7c97385232d7e0d1474684591cfd0d1694f8fc31e410aee2c282bb253e394cac58ec485775f7c95f414b8202593401f85850146048c092805f2146092c85280df0ba61754bb5814a82af20ec4d8414b80be08643a28103084e552c6568201089620ec71840a382464e8c051805f2281028e9d182c7028a00fc83b810104320874c2b943721523c1c2e996d30146040410e821927460b1c78390a90ba65b4c081955b286e59340a2803f20ee001407f8125043e052c0ab88f92e4e40c43cd879f086252242de414b89ca0cbc74c8b0519d214e20a2c34502890036744800d0a163a4a0a2c145000a0aec1db803f20ee052c080821d2c9a0de41fe8f0715fe3c9c9cb43fd807e41dc0808145000a0aec1db8103024a037c04a8c450296593459e850300190ede01f9077029a052c081812501fa086410e938b2746037c15f80950a5a16e4b5f856f13162cf43734145857600fc83b814d029600140818101024a03f410c821d2c9a0edc9c593a325be037c2dc96bf0ade262c59e81451cad0ede01f90770296048c09280fd04320eda15dc03f20ee052c091812501fa086415d83fd076f017ca20824b0ba61d141a982010e1e0eda1fec03f05761614080964d20ee052c07f8123024a04449f9938b225a4e8c06f8f1b04da025443785032fbe562c97a92b2868b0404b26803f20ee052c10e82c703e6353a15dc03f20ee052c15d83fd068a3c1a1fec1012c9a00fc83b814d029603fc081812501fa08749c593a3119a14bc29680df1e365afc41d8fc31ca90aee080964d007e41dc0a580ff0246040c09280fd043e086410e959705764e2c9d188cd0a5e037c78d958b084e4bd472a42bb85760d16163814798f6051a15dd5971ffe20acac585d32da65c9c81883ef08424c5cae09502800b040410e82b1007e41dc7858c5f184617049d18345000a50dcb2680a303e61d0c6a740a38246049405184212b16087c15d972707f7570443042bb82460494210958b02ae1e24b068bd68147040c051428d894230c209dce8f1c7e3a4c9f48d6e800b040408182b1007e41dc785834518be0014051d78d2221001609281010206048c158803f20ee3c2c2e083451846317c12780fd043e08641469157262e09b410f8111024a04040818123056200fc83b8f0b0b820d1462f824f18460a34b93831927460874002813b014632543058c8c82773a3c3058e70814704440518eab1aee39e4719802b1b860fec02688388147182c73d8e3b1cfa35ac35681970e3e291a002cc2318be028c32c813b047a171c7148e331c560014642413b87fa04ec64b8c8f191a32646428a37264a0e6c91d413b85763a447388e3f1d2635bc51b813a87fb3aa475583fd1aee39e47198a371b860e6c99b42bb857628dc2f68eac857710140028e7b1c7635ac3568197264100160028e491d5a35e409dc1970e3e2da2002c6ad269e4c7445f802b0276372c0028d6281474f84051428d870602e417894372b1610845a38b9516ee0b54146882d10520aea051c13d01450d1610c821d26225b4a051c1590146325c64a8c8f191a32646428c83146e197c1cd9325047a48ea051c0a31d1e3a447388e3f1c563a4c7088e05146e197c1cd923b1d9d028e051958b1ec60d1428a84011ad235e423e8d6a8a2b3ab473e8e6f08fb0134ae84401805611f428b84010dc6388a23ece391cbe1c7c03b44018a2e10021a2ceab1aee38cc3df8e6a81474184b1d83451d0a35dc73c8e0b014600ac1fd823b0f710d1623e86ad18521f2c7248ead1af239ec28a834488fb) (ReplayFast.packedGroup 6 0x168c0f281d3206a3ffc1228247002600542ea85d7088e13fc1d38c5284d305d409b917b04d21da424a90a30a163ffc2c68ad6892b04dcbeb4269826e05d48bd877f0f4a07c40fc859b03ca12543108fc104d112562858fff048a091c00985d5088e0e9c56b41f5826e07d43d78245048e05cc00885d31562142c4dd826883eb07d409b8503092a3ffc12282472c8200542eb897c892b04dc172cfff1d3107d609b8b17026e07d42d18175072262141ae88611ffe59fa0fac137160105d609b917b026e40040ba81e12d7a0b9417181f51ffe09141238b470026175406582ad206e3e8c93441f5a00205d40f096bd05c604dc7ff8b471625078609b90a282eb04dc851813724263ee40b9886b0a162ac209bc39301a203b402b976106b9036e21389ae81ab05d406f9395092a07d409b8175024a035406d812b01be08c43c39407072207840f684992ffa20ac8a0916b0ba65f34a15449982563e146884495a5c605d21bec3531c8507d609b8175024a035406d812b01be08c40e281f903ea166c2d197bf1efa3e14b0990ed25c64e54688801d2ef60abe8588f8f1e0505d66ef8137092a05d42cd85a303ee0df4a1f810101fa126402b80ed059e010c90d9269055e1754125805f31ee485a24cc48726ea11347dc861b210911361d38b1286fb12540ba81f70b4604dc01a8127093105d60ba943f1fa20e44118839301fa03fc080810328e21254bb6837d00865104c3090c923923d4477690f30ba623e21bec103072652ec226877929c20df4875854b9e962fd20bad1b5026e454c045803500fe08c4b338393024e12542a5926f010a05d41c881c509a24ddc51d82a704f6492a51dc58d0a06246486494d72f86364a2a5c231006a01fcb3383932945125624a983d21123e2a24ac1370b36168c24a808b287e3e2cbee84872d361dec76444958b4604dc11891b5176e13448a98035010a01fc8cc839307221df43bd877526ca03a458b82d10a9612bcc34873f05bd06ce0918145051104de7458231236a04dc64f81031e2a04e4a4581b303c207e403f810301aa036c1188f6b1faa055424a8179195906ce03f810301aa036c118981303663f5451d84950b3632b682e8edd0bb64ba264fd1b5046204dc06f8cc1165604e49718004826f04d409b81031981248659389208a2732cc666851318f93266205901e97cb17e430b93308a9f425c99c875f204113a65f2879b09d10ede2a695790a9d06d69db8fdd0c0e44b49c58043036a499c1a883b7253d13a63cc84e8991b2a6443b4c899c2616cc3d24c7f8f66503a63dc0310be64d2263bc4b92c31317e2658a98964f47e45938f569863123c1d340418082354a607cebb23b12a8ec2a866323e92a6ea5890c31fd91236b099653091a134a548ca992e8128fea63940c90d33ef421148379e8e4da20c5c18b1fd920a6214878e8d6715dc284462f947e5c245514579800a04e213bc63504ed119e2338d70893308c40d9812b1535119e3e58a9087c70b7c72143c58f4a1d4413f41d39f82607a0dbd15300be1952074cb5d01d2074c53f8095282606dc58b8c0f18220b7c0808bf5078a2fac1f186311b5a5c0c6d28d91002e0d74bd08c7e878b06dc58b82df181e2e1c5108467078a41ac5ec8c0d070e566a233c2df06ba35921f1ca21044a06dc58b8c0f18221ea416f8beb0c62212c2338c0917825d2c1f18adb06ba00d441443e382020f1417396b509325e7402f41d381d206dc58b81012b0a022c63d41b798220b7c6078a21036e303411689b117d62fd425c867f0af241c49e541b7a36a0b7c6078b8714fe0254a09838b1b2e06dc5fa867f07c6302c2c18d790efa35d20dbca2114fe303c60887a9181a55840e940e9981e2e1c4348b1701d229fc04a94130716365c1ca8753036e30343178c0f181a1eb43a98a210d66608ca3c8bc08d67303c34881d9a44a2fd20dbc7af181e08d4b318bf50cfe4d7c60081b70e1a5ea43d2957d234e0ff43be8c0b085636ca0dbcc0117d63024abd8f6081d303a48da8c0c81d308c44348b1702022e1c0ec808b17ea15e40db963f01b6035441b825701d115e6607867f0972288411685a71812060cafe93cb0f2a132c35941b7981e2c5c0808bf50cfe12e4510822d0b4e08c48388af318020d4c34b8191228e08840db857883b3303c3d68a2117d612fca4688a9103e076456d863500e60d2413b41d9981e2fac25f8a210f5a169c11881011862317c033949d287e1a94925910917ea50a406d825904ae33ac33f8fd507da46b40ec4c5fa88a410c6049509178130c65f58a2106760cfc5e0950905ce508c6049235180121a60808b871862303462f849d10d22fac63b8a7f2b0a31ee693803498ef288460787ad291a22a43fc9479178231dc56d83510fe531de0398349321121a662f849d181e30343d68a21045a2e1c045886917ea29fca0985892dba229c4008c7b01723e2c63b8c83870e3f1a63dd4db034a31ea62fcc0f181a1eb408090cb14fe0254a098c5f0116414c9108bf5017212e4a6d8c7b835231de9f78bd898bf30345f584bf1b6d30c661897a8988b0404b6781092ebe506c14a937b23e530c6266823518022fd48da91a7012a504c6058f670f9b10ac6d746b38d6649c2317c4b917e903de11681830dfe1ea4a60920d235e22a4452804d11d221cc0c186ff045a)) (q (ReplayFast.packedGroup 6 0x41e005810f020e3ffc0908175a3da0e4493682028243002cb2081070c06043c00692e32022080ca108011002a1dcc090889b02ea0bfc2f094512f9e446416f822882eb5904b9382df104504865e49031066a50cc389866702e9041e005810f001a04dc06a81c50f0e43cc1228ddf07220a9cb2081071056615c01f85d7024238e47228e4b1aca391ca9b8e2317923904a5386bd054238f2090c03f024240c419a8d4305be0624055853902eb538428041219792226c16f4107ac820714a10891905be59fc19a400b821e003409b80d5236a07149ba878721e609148058391020e377c8e48243054e16342eb93b50016331c0f792dd0a06535c48c400ba392174c2fe81e903ba5b4c09084d7093e60ac7478e3f1d2638ac6f083f9001504861f890b10b81041e9ba8787055a3b1c0f481dd0722402c06a8137001a09148798ddf239209ec2c685d7276a0ccc0ba8107024229cc2a54175844205d4a6b8268855b4dd43c381e903ba0e448058137001a091408781c5055a041c6ef91c9054e16342e985d7285602dc9da96d3087640c49c094d71e962462156d3750f0e0e44879810f001a04dc02181e903ba47242e985d728564ed46a196d283df5bfc6a141df81aa63b2087c10f001a04dc07681df0f461e74a03869f125a0ab40f79237103a09544f48d85066507be0ef800d0d4a03548da9855216251a4ae441df801a03b40f781de855b1d4c9f641ef821e003409b923904aa43cc48f83910b85077e00680ed01aa46d40ef839103de0ab485896b909ae127c71f42ad83be0034076810f026e091439f83910b8609f409b42458f5e2c2a0f7c10f001a04dc0f782450f5e193448b4269a4a60fc47228e4b1c7233dc71180310a2247242fe86bf2c1a357a122d0b10453003472141ef83be0e4400680ed026e5fbc2e1825903de42c406a91b529761c6c11484d5193a4422114c00d01aa46d4b4f95c883df0034bad813683bf0034076810f026e03543c3891f2dda077c119864d0e75077e087891f0f0e0034076813701aa46d40ef94f50c921cea0efd0b103be2bc49ba820283bf38fc24f857522124eec6bd410f821e07ac806816d03be168c06a91b5038a128c87681ef03e25bb4a5d93750c0661aa0f8cd311cfe394c7318e911a020ae404e41ef807e4cf4971944d1e3e400a0f5c59b282244247b3416d801a03b2087c00d01da077c2d1859b001a04dc06a91b5219a05b43d7884909aa1b4420583d5021e07bc8c9926903d507be0e282ae82db035409b81df219a00340b6975b046505b606a813703be43348da94690b46166c006801d02da48e4b6584d50da20f540f5c147111d077e2d190ed03be07c43ba877d03f207dc2d1859b001a04dc06a91b5219a135488482e729365d6c74c941121623f4c5fa41df8efa07e40fb83910726168c2cd800d01aa46d486784a31ece43b46988b8302e73a4c6b783131c7d036e9aa8d72808b1ab40168638801b01146ef813704f20a1414180db001a03548da81df09aa13640b9839320b208fc3c39675003a07ac06c81ef0846122c1ec8a9483d7135426c82cf011a4d741ab95d906723a0c6284173a36a03546ef81df09b20fc409b8045050a3d8c141800d03d605cc11482451f722d1c73242459bbe00349b28b168453003409b8283008a0a146ef8f6303be46d406a84d907e209e426a924b03d605cc1c882a7045209140f183a6848b377c0068b8317ea2c4c74c8ecb2b9a0f4428b8170845359040fac58d17e905ce6ef80d5038a00fca2694a710564cf48f694e10bae13fc17f8e9918c262240fc8173194247e45fa41eb9bbe0034c3b41df83be5f7c09b407b8c1a01ea0efc045026e0a14141800d01aa46d4b7289af1d2635bc731958b1d22145c5f3846b1d1a168c5f54045826e0a1414180db001a03548da81c5008a180c8088fff002a01744d794bb26c613648f682ff03bd036e006813701aa46d40e2835101b6015c7ff8283100e404402e8015135e52ec26c82fd03bf562cc5a40db81b6034440341739ad239bc71381710fe105b63a994ee821f13ec77884f881b704dc1a887af001a03548da81c528c2501400e90f30e1a0e4c1c881f90b36168cb2996cb1ffe0a0c74c969110f22c94bef842304522fd2006c173001a0e4c02180d12cea0194a028c46801b04dc141800c80cb1b0c00e400d82e604dc00680652ec204dc0b9800d118a019621a86490c861cbc0fb9852801b1b940b9816d003a59d409b800d06ae095402189c0801b46d406a9499001a127406d400d82e605b4b3a91b501aa1e1ca4c81df03d6010c96e92cd24363bcc087977900ca00320b6d86102e607dca0390f303ba0e44805813704da03548da81c500863ffc8098357188e0c64281816d23960a9c2c6869b03ea136426a96e303c20fc423d8d951c0507d629a81e1aeb22c4a0e9c649179d05d602a925882e7114c0079498826f04dca208175026e05ca0bac13702ea0e440fa81d30f5e1dcc8a08245048e004c2ea82ad1a12573476593e906ba61a20e9c13703c23ffc8bd8245048e004c00a85d50bae074c2cd85a3088e13fc0f2c3a71d322fd20e9c137048a00540ba8391048e175c17f80130baa0ab42e9801122f63ffc0f081d301aa46d4a1090f3067223e488484a309aa3e920e9c13722f609a43d08175026e501c0f881f90b36) (q (ReplayFast.packedGroup 6 0x3e74238839b017505ce74e839f1d36116c64880bb1aba5b446fa40bb8472563c6f9925f10361f4c45087c12dbe02ec2c7416d9a9634e46a38d4d19e617ac2ac8d4882d7390cc5294d6826f1b2c09082ff002a18143b78763011a04dc80d90b714a205ac20a83c30de25a2a0b5c76f0ef6055e2db8236826f1b2c09082fb0ec61dbc08396d716461d5c20c8415197a574c7214121871e3ffa087c64d25b5041e0468107071e039a083c6cb011a56ea06ac5f9285e194a068c76f0ec65b5c87491b8810f007c22491b90baa13da007cb4d0c4a0a942f3400b810e003c5798087001617fc3b5800f06a60d74c77868e813b1d7c3b5990e811b021c00792150015021e007800b010e1ddc3bc938b25c6080a043c00b011a003c8da8087272a377c2c68bfa810f027400580d10de21bd4281808d010e003c0e280d5020e4e2c6ef93af049a5d0c00a83910ede1d8c07093990b1a3a7c74d8e671a0a35cc71785f3275a05ac7038e43054e5b0c1ab827908461c6468b410783be3a2a06ac0d5092103863b787630f490346068808d010e003c00593950c0e377c9d7824d2e86163400a876f0ec65b043d286f70e5a1c344a1931b1d2e28d2068c00f2716002a046c09d010e002c3b687610f4a5b043bd85a3001e01943038ddf275e093437b80110e5a5b5c144954503d60e9c5758b12810f03548da808d09aa03840688ff1011a021c007800b01aa46d40e28ddf0b1a041c28186f120fe535c80c88071231041e2c685f909464e2c9d782851ade5a0c6478e3f032e28d2070c08d0f3a03548da80e1305a3bfa070c00b01a2023404380d5236a041c26a80e0820f17e47de40e1994e07cc007800b01aa048499e953f29c25e0c06c40d1811a002c043800f0f3a1e8c2cd827f272a1dec30985f90f4603445898fb9050a09f433690370dbe349485840d1874e5adcb1a408d810e184c00585f9001e1a94874869d216e5b343659269203202343bd809d1f7262640708b01050a4ab2046c09d0d4a003c00580870bf242dc36592690d92184c34e96cd21d207149c58ddf011a0342043c00f00164e2c04340e1a5ba003c3ce87a30016166c44f886f0899021e005808701c21b2c30390b681c3002c04e808d010e1a8487486a5001e1e8c30393af049a004407088f927210236046877b2841038604e80870d4a1a843d1800b01c20a243bd808d11f1034680c87a31d2e0b7cab68918813b002c0079394810f003c0059395010e027407090ed01a103860058607001e4e2c3d0879d0f4607147f89421276243246ef83050512004400980152a924e6419a88f90d3e28bc80d90b10d925cbc48c409d8016181c007938b0f421e743d185a320fe3fc4a1093af049a0c141448011002a4e6447c40878f46003c0058087013a3fc407086f106ae4e2c13c90c928420054bd240e1813a021c007800b21da432400980e12aa25382070c58d002a5e0c9c580d99d2e2fd204ec0870f3a1e8c00580d5236a166c2d1827f01a25d2443780152f060272068d1b501aa128c2cd87a30f3a09fc005877b038a13540f8409da1da0e9c04e8bf4810f003c3ce87a3001603548da80870b36168c96f92e7267a09fcbc184d5013a20ec5fa409d894613545dd408780164e8c6534065a042621a007c06501da015c068800f0726002c04e808701c2036415f93f323da041c65391e7021e1d44bde97fb1651043e30396f304da5dcc158905d08864ad432c847b0f5e32441ab92170632140c08784832b16048409b8c2f1cd60ca45fe41379d5235e47368de930da01eca8e412182423a4422f8ea482433d4c2309080821f3f3c0878465194a0fca087cddb1b2a397a083c59b0b461db482e889f0e5a485a043c06500ae0e4c0438202813b002c032805707260354021803d259e0b3c7f4935c80cb015c00782b101aa0714032803d074e34147408e9f013a399a032c06501b203840768057001e002c30382bf27e647b408383571f0a31945e488d124cd041e03280e101da002c9f997730c0e015c068800f01aa46d438e87af0dd21cb4083810f21d22ab2087c7af01a20e4c8da8ca703fe2f5c24b84d907ae23f2083c4d50946055a032c0ed00ae034400783930016080c167808d324a0e9c30397730ec2019437498f71d665a442118be680cb0d74933921706ae09e41028338801b35a46b684551af1002e0b680650016041c0fb85a3001a36040a34065820e00349ba986100ca0482083c00b0b46166c2bb810f001a03548da81070efa52ec6bd813705ca13fc00a9010826f2ecc5ae8b9f160a26445d880c524c9041e00681370e7e043c0838391054e002c2d190ed03f200340ee4137835e05cc087810707220a9c00581f9026e19340f441738016035400691b5219a26bc0b941e9801a168c87681dd838a4d9416f8918835f002c08383910706035408785a30b3606bc876936482eb13e48768e98820f00346bd801d020e17f4090c73b30e1041e00585a321da00346bd824d1056004c5c1800b001a542c5a383a71f7215a4be598988017002c0068137038a041c0908787048a377c1c897132c8205d429d834082eb38e47258d652a6e388a090cfff021e002c0ba8107001a04dc06a91b502421dcc3b392e32022483cb898011060a208c135957121620a24326978b12de12fc26c8fa48243002c301882b0405) (ReplayFast.packedGroup 6 0x3952007c0ad000a086410b8215010e1b2cc18989701fe04e400787851cee05141ab8fcd0dee0c9c3ec85290f4a42dc3369633084608220a2c087015a03fc09c800f0f0a39dc046937d000a085410b98970d961bc4c7b90ed1d66108c7e787c902e5003e36580870f5e3f343ec876d0f3a1e6c3d38005042a085cc4b9831093a08d410c8223011a003c04387af06ba02349be86cb1f9a1f643b680ad008e08fc96a88e103d5003e1ae828526fa0d5c1788fcd06761b2c36c84a1001e43241e3829d05e6179c1f28271150a16c445488a511d221cc53293fb0e462a745318795233904e607f8005042a085cc188087011a1b2c5e482ff05f64f7400a801f00360c9c3ec829f25fa1e94161876d1eb103fe0028215042e60c405680870d960dfc16782ff002a0932056c005042e0854043808d0d961ddc3b5875f19d60dfc5e482ff2f7a2c8c00f90b72d1e04e4c188f58800b021c36581dd000a1dac3af8ceb036a62b41938b9b1b0e1e94b2580ad06fe0bfc00a80fe82734b8cbb9813481ff093400b90ed14b65b1a056c32319d608740a98fd7015a3e2cabb8fed0d1d00163658087011a06cc0028a112b663f5c2b38327064a0d7c3a98221075e0dd40e080ad1f1604e4820882b007e5bcc7f685852c020d4437b81af01fe2abc69d8c630b4103fe36583510dee140c1368087022242dca0f92b31c0e3a047338e151d3d02b6bf38034800b0514002810301fe06cc3658087059e4ecc0568753053a179c0b687af0e6a5fec8fd8711217e3f3c6d88be682e7606c5f5416d86ae0d7411f90d0815b021c00293b3059e03f410f81b30d960774046811127ba0a7c57f91c325fa3a9cc7b8b2304da0a1437b876d0a0623847e192b2800b087400281b3011a021c36580ad12fe434c19193b702e605b4378873506a21e342858a491b2d05b63658bc9020603f410e86f7162660d42cb816c82e71b2c10e8087015a434c17f8015011a087cc2240ad81fa087c00281b30d96077496a82ab2e7a63dc1ab83271c9e1db43c7882b02e500160d986cb03ba021c04682b103be4b540f480ad000a42141d398f723920d5c1938e4f0eda07ae1388a7a83d30e9450841df856220ac7dc41dd8fb204042b341b38366023404386cb27f23ffc9d9947115de43b4a0b85290a461a240bc8f588367021c365897f05f20c9c19190a51ffe4eccaf9823f059e5b940d980d7252658020dad0b702062c220d7c7b12bcd05ce1ab8b130b1a05b6193876d113e0e9a05dc6f106b9021e36580d102e61de40d780bb0ef6055c04393a3026a10540b64173a7463ffc0688779011a0e541af939302d7140c92d41578ef2021c04580d101761bd40d793ae81a31b2c0b580d10ede1d8c36581572dae05cc17e41578ef21dbc37786cb0ec6021c068815703ba077c0f481b5020e48520f4c6ef01a24eba0eec6cb021e48520dac2fd00364124a25971b084647ec2f38ee311f619d20abc0d11ffd041e37b870f06a2043cbc240d18d960e3c17f80152e8e1b2c1c782fb0ede1d8c06896d702d50346365838f05fe006c00f82fb179240943bd97bd276e0e4c043877901a217e485f808b020e50f4470812081a31b2c1c782ff003e1decbde82fb17924edc1c9836f0ef21bdc85b80d102ae60d409041578d960bfc0a7801b05f62f24812808706de041cc18808b1e09021e36581570dde1dbc3b181dd2dae42dc046877b0ef2364c0da809521525ca40f4858d071e2f24bde8087024107a638790a9048e4ebc1a8978510ca3b820dac1570dde1dbc3b181dd2dae077c36590b70ef61de46c98107017606d41588247239207a41a8835f28461f2474b925a836b1de43bd81570ec602346c981b503d20e3c3c68d7283d31de405d86cb02ae1bbc3b7876303ba5b5c85b877b1b262f24bde80872c1d077e365836d26b6007c14f41dd8d964b9417e838f02e700548644157adf2181c36581571ffe0e3c9e382fe82af1dbc0b987630d961bdc0708717064e055c1b7877b035e571c17881dd22aa1d5c12691c9275e00449fa97ad118255f45f48fcf2b823be20eec77903b905ce3bc81730176041c0ab86cb06de1dec3b7876303be17e437a84fd02f207a417f801f003650f4bd688e12c3a2f9a0f4c36d06be13f474d850524b5077e3bc817301760776083877b0d961bdc28195c706be0db492d41af871e4edc1d1417382ae1b2c3bd87790eae181c85486f7216e05b412691c91ffe004c00a93f5273255443c7416d8222564415e8d051d3e3a6c74e8e071ae600bc238965c82af1b2c0ab816b8c0e1bda0abd02517920e3c365876f0ec6494438c80e10dea42dcc078011219104de6138d791ac233646b485f323c9048674b8466810f1dec3b786cb05fe5ef404340bb8d96048417f80150c0a1dec3b78157017616dc26483c081771b2c09082fb01761dbc3b196d7164604dc2ef8e42826f1b2c09082fb01760384197876f0ec62c8c09b95c5116a3a2a0abc6cb02420bec17f80bb01c2181400f836f0ef602345e483952d7e0af442f40bb8d96048417f80152e8e1dec30286cb024242dc80d876f14a202340ab877b020e1814365812105fe005485b97bd003e507c1e086f10a060fc417d8bc9204a006cacf829f026e0c6409e93b7011a4e7426a85a7072a0ac40b593dd06ba09b40b681731f3e33247b68df71f36)))) (q (q (ReplayFast.packedGroup 6 0xace046809483b7022c1b7842300ae0fc4159813905ca2bcc32686030d1e199c3bc964103b50b9602b808b15e60dbc211864d0c061a3c33394bb19d604e41ba808d058a4e2c41592db28e214cc75e8331216222bc17243758272015c0458af306de108c32686030d1e199c1f8808d239245bcb2082b303b70b7c0ed436f80ae3ffa197d90306b907b620583ef248a14ca02bc68d0d16015c00b8415065e0dbcc4781ed28c10dbe02b8a990116080402b8017065e10540f6432f80ae005c205868b15321a34045832f000a5494378835716820d3eabb818983123ad2197c057002e2a6414cc08b00be429202bc2c902720a641a78057082a0cbcb208a990116250c510432f80ae10541a7868b15321a346758c5f02721dac3af832f23b247d4364980505a2515462d8caf01d1015e1a7805703db07b454c876b19d6022c62f947121da108c19791d90d92601436285511ab107b654c876b19d6022c62f80d701ba489c0f6832f23b2601436284f51ab1015e1658a9902721a343458b070532015c0458374869f0a643458a9900ae1a340458139069e1054583836f25c60dd613889432c1a27821b7d5252b890d3e29d832f2d990a661f8808118be04e4165829928ee4f8cc5242999532022c1658f8b07e2020409c829923b20cbc02182cb00ae45bc89091c4865f022c3b5875f05c50a6634585dd05325b3446642998bba015c9be868d20721b5a09cc139011a0a64031809485331ddc3be80890272022c265829919d61a343b8876500c61a2c53790ed05c60cbc42e930b26c23a64a388019003e03a45cc87db05a25c64a0c98dc865f0a6409c808b0ee21d94675806321da0b8c8ec808d0112169434684cb05963e2cbe88b312d9213cca2a8d5919860b1421142e3a85e47ec21142998272022c3bb87710532017cb35888c853304e40468063012a04e4046877d0eee0b8c0458f4f0112018c30194bb2dda0a643be8ceb0b4a4dc4a5d82c5202220ac00a947105fe0cc48588d8d1dce1e3214ccceb0112018c2d293710c065444bdc808b08463d3c8088011002a1f6c17f87190a8a42c4b598299170d0b8e03190ec8273022454c87771466180c64e877102721c3c3868f4f011a2a6434786672a221d94a5d87710efa135402e90c1273e26ac52e821d2fa20eec70d4089a07e2a640448fff00b90226197834f0e7e40fc54c808d0f62039c1718a330b7616dc10a8219006a180c64e98ab0112020c347960d3182199c05b91c5004a3cb4620434f811a40fc54c87790eee039c7ff8c8d238a0d3c53d432f8bee0fc43d891511532415c8da80e7065e16dc20a8af515e619348e28a7b05660dbc8e4917086df2a64119834fa71609c2197c7b122a22a641978a330eee1cbc7a7432faca2454454c964885c7180c9b187b12a221a3c3339651065e28cc2dd821905c616dc2648af30512610c888854508950cbe579864d12661c34950911130850ca64da8941147a12944ac4327a846430a192c5510a9a063c6a24323a4a24094a9d95d7200e526cc3d42f99a6229ea179c51d24fd0bc61d594f2848b12fca604229845209144e842e58fba29ea157d51721610ab61a68c06854b060ca6641e784b6079a115c183045601bc15242ab844a0d34a6a42a78ba6175463442a589561202150c3b92df50a7eaf6878318ba1362134cceb22d509160b181671405090e63e90e1199108a60b1816514d107c606189ce836f00d464a4101ac72219408082288297017c721410181aa040434e84d08203562430991f481ab454c11a81f1020208d4266879d01aa052c06f81b72d9e08a4aac8c450b7508a6309879d0f46454c02f942b1db106de080814b01ae037409280d5046a13343d19153036e615432a8e2d2a265574948942b05a2095c1229015048506de080814b024a133406f80d5046a454c02f81b72d2a556411482d1048a40548204245846a07fc0748f01316107fe281841c8297035411a84cd0f3a1e8c8a9963f2ab2557402f873c81ab454c080958902961e843ce80d50c26133411a85bb03fe2a8c1228125153658bc123c96f1c85091630991532c7e1a9c336877b059d090e7f68131047e41da114c07d031751c40c7818a83ff1e741f583e723e6006c28f8242820308d426686130f3a454c11481010b7607fc1f583e723e6006c55d904f048754ecbc141ffa2a658bc0a5938b1286286a080c1010bfa544a080c79d02021e8c39e410183fe40048a984cd00be08a4aac810104120b44a9981ff157e4d94a7280e8845308d48a981f1ab0e59540f8873500bd07fe3ce87a32ca259220f9c48509a107c6b4396b730a901561d3866b08c5014e977805500a507beb8a86c9299107b6211860510d107a629896c906a907762f18e6683833b0cc5941b58f4a1d5444f41b3811a039a029c05303d905ce7d083a682db1bbc374901b3045054eaeb924e82732a64b28964931d502b626287ab00da0d3c815927a801f2b045278387159d001630380870d96001410a8217015a003c3a982ff27ba005400f87d9238604e4c188145859e093209cc00f0d961d4c17f8015015a021c04685850289003e0568005042a021c046800f02721ebc1ae93b3050a04d49fc837f028b3a7c74e8e552b7a3a2a09cc0ad010e1e140078005042a021c04693b31cee04d497393f9084e562c1bf80ff9d8a) (q (ReplayFast.packedGroup 6 0x17061c197ae8b43160c3ff41bf803206fa2cdc5f92225163e19d8d148af317749ea45758d1a5cd22b3c6690cc915663d989788a931b342a4454f9b7e142a2a6c5a72c0d152e2a398272d2d14e6b6096ee8a6b30544c64527853e26040648966841b1324b5841d19152229c3fc8801033a08340e8451d8af204d228bc3f12d22527cb1644ff94f6025427f451597fe28745f9916316b11446c7c8505adca42941c890ec89ff1f2c6c644fdae66390a040c45f010107ae046877903d5080e138820314f50ef6085850a81033ffc1de8e8707e202021dece8b0c022a644d796b1077913e6046839489ef120c26880b31c2616d42d98f47301d0f0e09483c2830b061484f44f597fa130c4cf44f3913e2382274d84105dd135e1db92a4896739246438e391c7a197461744ab8f665f6224fc6ef207906d624281b489330a741bd4495817e12048564493a8c21a7435086ea89171c2cbc244818c863742236c83914f50d3e1a7892888d71c3c88044678882385c2214465802e0d1a22fc36f2dc9116e8519395095d114e01a807f27e111362358c9688971814045803a88934ccc46b44218bfa5a0220ec80f105e0b4a20cc2c920210d16281964121d63d2a14fc0c3018a295209dce4302761dc43bb90b1053e1a2c34696a4853f390c09d90b112de1ddca5d83452f721c34301920f049a0044b7292628277180c721808d068e1df43b8877702761a2cc7780e70466205cc4c94d72b82574c06296e5241e34b209dd80b198e0d1c3478a990eca1dc4c178e43011a1ddc20c859d135e136420e98df2b8204ec9cf9259053d1076c2a881688331d943b8982f068e1a3c721808d0eee0254c2a8a9922fe4d9416f429f8efa1dc43b28777012a0a7cac543d98c9a1e2201bc421006e4bda1a3c76508321dc43bb83470e7e390c20e98552dae1cf4384862719d61df4526897f12de5e2c046877d0eee15dc33b83d90b3a55c425f914487b3025454b83d8868f1064721808d0efa1dc43bb844b0cc659441a3859d1a7e52dc8bf90b1012a0b7c1348719318a3a621a3c44b0cce1064b9587712ca2198c2f085d50bb61074721808d0efa1ddc1a38719089217949749175127511263818be908923e5ca7497d48897180c20e868e868f09a41a3441d883202343be87710eee1a2c34696a5102e58345c8814726fa35ea20cc7710eee1064345868d2d4a106434581390116018c72190ed084e42f432591a10802035cb7a44199c861ddc7a786032a22180c04680892ade04e40318ceb0efa1d9433b97b904d20d1c3898a6f145a112c2248bdf08321072225d61708933014790441db13246c470f8bf2868f0d1cc0844198d2e1a645ad43f3a826365a1f5c22918950f9e53d895f14a90efe04a95f682af1e34a90413782ae04dc907808b2c0e0efc5c18b8f0cfe3a440958d0b01920f960468a66877f055c90781371d3e02340459607006a019c1df867f14f62fec50e81610f5a3c648f4973302f624d4a6b43bfaade2ff45438a271836162436085aa82af04dc0ab83bf011612cc4f58b01006a019c58f87ad011a29540b094791e322c340bd8934877f04dc58e42a1811a29520abd4a3210504dea5187b1229e483c3d8808d054200d4042807f072a408c1df8d4f02ae2e542ce8d8f0ea60f9411a95ad154a022c90f8035010a01fc8118111088258c4afd812705f234c43e58136877f00d4042808d0f620f949079153011630ecad686891a66487c1df873f074e4d94a6843bf806a021486442a1806a021404687b107ca483c0458d55077e0fac9ae8d33276202349079153006a00743c090010e761d3c3a982a907ce50243808bab05410fae0458035010a483c1df808d0f620f9403f9153185a4ebc3038947003a1cec1f38bab24460b7c86343e78f1a62646c643bf877e0f04302894687cb08d4ad8901687bb1c3cc2d878887b34f2472a43d18402390a1e1cf6b024656ca188c311061e372a1ddc1db09450ede2a786e91c590ebe71b81cb1c890e8e7f68132858b17f4162438989923222150cd1f0711034ea1d82171be20e8c15086f1076e535c06992512971034e1db83a30b3a0ebc29984ed2876085c6f882a101121bd47c481af010e5b340698219042a5ac43d891b50b7e15141ee8d45157a1e9434f866d1a9e4e8c05b802511f208fc28a89e4876f0e8c2ce83af0a6650ec10b8df10542022437887b1073e16fc1db9251157a24821dbd0b106ae344c83d8680875f50ec10b8df107460a84b58859d0816148c1db43a3a876085c6f891b5073e16fc04493d308860e8c37a85272d9a3e242a881af0f4619d415e938a874750ec10b8df10b3a1ec48da80892df60ee48b740d3a876085c6f8808905421bc437a8f89035e021c1d780d307450ebe85895e481a75ac42ce87b10b7e0224928902501a62af45bd43a3a9ae36341ab835d0e3255aa150c59d0f62022415094ca873f164427443918c9a63f21bac7af1e810b966cd8be683c31054b7241db953248cc61f849280af015c301951104d2015c1b781db05ca180c3478667027247140f0434793f24c3c1a38a1316722f12172c41101162bcc265812d011a24ec27592f7007e0644c2241e18272015c1b782e5011a33ac53d827126fa36647e181e11c310b963bc937722e259045fa41db80ae022c172877903b62be423641db83b6) (ReplayFast.packedGroup 6 0x45da391c08d0b491ade3d896468b6f1ea435b4595a34e53222b3c5f92115159630c85fd0c9d0a0613e828089cf135405998308503435c14085fd0b2a43da140c281230200442c2414da1b63d2c0a696408393072427345459d3203a229ac38f23c114060368cd4892716242d443bd802e390a1acc22f0982523429a8f18868b023404a8a411ae50c960618bf484b31ecc386832504a715943d2421d845a58620dec359234d02ee3c587930d6d017612c924a80931e3c8bc8394802f005c02e80490a89005e00b8049037a012400b84d88093015c518825301760d140e085ff19d6015c10e801709a24424081808d022209b4b76877710ee616c3bc95110ed6001487e849b0e5a097c1ab97b3165a4d1c79283ed1e2e32ac79491c5295e0124ab4425380ae094a1a2c21d0176017c69b8136843b015c10e8253929e116a10ec13500ae23ac09b41d38c1a3b5a00bc60303a61a3c8da87b1002e159c12f8e5483a713a451840178176074c27480172c8a220c3bc805e83a71ec43be85b70efa14243bc87230d1e199c3be91b52976477c26983950f1e074c8bf834531e5074e34786670efa1de48da83950f1e4d8c3d887672a2252ec05d821d03a65bac7ff81e8843b0e54b28866706ae2e6c38c8d031a9e140410e8253261a5eb205dc493077a469424983bd01762a421dec35d077a62fc84743bd8112124c1de84d90e470dbc02e43bd9d16124c3918a992cd61c8c02e860109262a6424e905509460ef44b84723935e124e1ae805722f6005c391894f1e62015c8bf84d103c2124c68c4723846a1c8cb43835c8e47015c8bd80171472403c521471b8ea6097a382c74f0e9a46fcbe140218f5e10d40104611812a25546c645438e0a18442a14713871e4372375c50513a51b7e2648e8a8c8b243c50e4633924241842c645398a162b8a1dbc6072de507060e083b6875f25bc71b41c18c9a02343bc8777038218cc36f8539212e1bb436486cb1d2e0b7c9568d8d075e29b229cc6df0c66015c54c808d0ed61de43bb86450a72039c8e282028dbf015c54c938a8c67015c2a2ca991ffd070631381c089d3015c54c44c3a0922f249b6989087df3a6416f43bb9466205a191c1a527dd0b7634f98550d461baa147c32306a5082ea2784b9183907b625e95d28383070402e83b71d39070674e81e11d160edc39a81c103c2015c04483ba83831034b98405d80ae01720b4c1690982130c522416992b212fc4ab4109861e05a2031d237052e0702030cae100ae00d424e8ceb021251f41e3867713c62adc34c806315be1eb4a4694b5114a18cc43997ab0206601c49484e9042e01840f6406393c6015c266806328462b320f6c14f1c41018e24e8057323e19dc2668ab911a62b8cbb287b32daa1d7cabd405780c6015c1054063851e018c0f6808b00be5e7c1ae428f811634440f6c063011607b400b836f21da0a3c21241ed99d600143bc875f06f61ddc046806301160b74265836f2dda616c43b84231e7e07b493c86df07de15149b341ed81161ddca5d96ed03da3e2c8de41ed85ba132cc2d808b06de018c2118f3f0ebe1de43bb88192ff652ec002835703da0cac38c96e72db107b604582dd06de018c211875f0ef21ddc40c97fb09965bb4046896506ae40940f646dfa682070a16ec06301163ffc213406380c61de416e92e306de100216ec6df0116017c00b966a80c71b7c0318735050a1c4a031c6df0116017c2fb87130c8253d4031966b05ba1b7a389c35d0dbf015c971840087b7289c5438161171d091630a932a83cf1e6c88681e7011a1e8c3cf90b12b8254bca2787170e261c046e983db3132467c1c191d9289e42c43d1952f0e02374c34c879b221a3074046956f1e82091445588bd097e1eb4b0c95051d424fa4544968d1831079e3cd86df221a02343d190b12b8254bca2787011ba61c8c0f3989907b71c6ca6b41e78e2e1e6c3cf86f52d161bb48ec91e7010e079cbd683db010a0f04b0e4723a1621e8ca9787011ba61c5ca2795c10f361e7c37a968b221a1b7c04683470ef614a4a6b871b2d9a62646c487232f662dda391cfcf07f2049c0978f6b11ba338238dd56f072e307236fc719216110ce436843288fb11f40088ed28daf492493d4535842244da1f3c3e712ea14d2082c1051afd1ace04686df15be1acc527858b15b6278c527871b0aee160c56e80930ea225b456a806f0e460dd436b884e8e472b544b6806f012618cc57b471b8b06162c56e875115b61994c8c46e799fe199236bd1df0dae1e8c3858c6f0aea257236fc589149d1b5ebf796292d4d0b4e86a923105a51b462628eef042244e2366cddd0f220a92020c91501223f4c9f480408d87466ca9746c1a7fa4d72353c42517d11a8642f8fac8d375d2c1ab468d89aa576426c468199a632ca336d28721f62392230c4d51dfd0ffe1ff84611ee919ae15c87de84af009412b91ca8cd31bc4be546658b3a02246c9449f8f5e127a31dc75b2db50f661a883d882a7147c0a945ed84e618ea2d0c5ed1d9d15e63858ed0862312942d04105862204122a5c5d30af105460a8854a87870f0c01a44538116114a24cc75b09310dd6378837480a73cec02940d5899e0352312c2251439188600f86e682df1a2c0b7461b8f5e417a302c9bf09b1178e04587da8bbf419c3d244e7856e139a2e1d7752735))) (q (ReplayFast.packedGroup 6 0x5dc07e813082ef005c07f84cf099a02140bb8735319a0784b878681088a0e9c50e8be700e63ccc57383c915d105de1ae801701fe133c26680852dca0fa45218fcf0eb244b48da822901222f9a097c0ff046a0214b1f412584c25d7a07fc0ff049204bc06e858481ff133c07f812f04921cdc11a85bb03c2133404281252c5e20dca809368824b34cc267812f01fe092439a81e1046a46d432a969501aa0494266825902ee07fc5f54249a36a04bc22d8d3301ba0214124962d01fe133c8d6817717d64afc9b24249899a133c07f96cf0a16021456a8d330a2d04be07f8249099e04bc13586272ffe021426684cf01fe04bc135862706b2321c3d9871d022238e42f68dd7007e2bcc856949715ca28ac15f8c3d04c90d661ac962d15ca356a1acd7650f660c9e856957a84d73a74097826b01fe133c266808503c20c1c193962f010a133426780ff025e0c1c06a87b31ab65b5c57980bf21ea0d3a193c4cf010a392471e961f1c7211545f34307ae1e159c63f426b8f6603fc26784cd010a511c055866f088a30d4b6b85d5319a1c342fd85991ab6391a097d90d01ff021409780ff232209ac07f8c2284d7133c042812f2dca03fc1368125046a133414496cf007e0c1c83c92e310564e542e985e9046a04447e7826b064e12acae04327990e38e4c328e4884d762341354307899a133c097808505125b3cb7280ff04da044412a92e31f9e20ac4b785e90baa321c71c8e491c764184a35412f88b603fe0928235099e133404280df025e017c39a92b71c125e841638241060e1ecc1a885bb300a34cc3b08a4d2ff63c4c7e780fe860f08d4a1d86b6825f037c26784cd010a5b940978289057e0b1cb678fcf060e2b943d990ad292e25bc6948886860f0a24b678fcf031f5704721412f899e219406a84cf010a5b9406e80d701be0494266942b13fe3824165812f00360c9c0c7937120f618ec183970f2b26086c1bc837f0f324872183cdbb1efa3c24261879906f5063e04284cd099e0494b7289ff01be382409782cb046a1d94a158125046a133c00d80d52dca469ca1d835903861774321954f031e07fc1f1412f81ba035c06f82351fda04bcab995b319c23c6c183962f1d890d6632787b330321dbc8fa430787ee0eba179c06f06b10ab630a86132fdd0a7602196fe8507458492a909e84df129490241ed9d165b9404592cb0c124ecc2888e4304de1cfc0f6944e84df43b42948fff04de0afc16085230c124ecc4ce840f0a221b04b1a426f8de24f9c30496b12766377c3768feb133a022c2888e4304a73074a2782431ba61764ae941558eea5e2a0a8d36d195104be06e8b3f046a38847be81550c3d04ae079913881b3218418983071ac5021601a80d9095e021406c91530e7d049e1568b8481632a140b08b8c810b036401a84af011600d4046813701620364042812b024e04bc8a981112dca405c613815105923d8cc6794d719ee37f48f28e4882a30234167846504de390a058c127025e023401a81371b52036403f808501620b4414b802502aa22d429b854481630a74093812f011a00d467581371b520364042808b25fa151c0aa8f6b0162551c179828302a215241e085e50f62094a141d4cb0a76165c14185e507830af480042f38782487c17985d32876501cb4b85e48a8f0a7497e8127025e02340958ceb1b52036445a853703c90a7609b803500fe0214093812f17a21c4c14d90e285075a5c2a398bc81b31aac37480d90ebe005c3d7920f0af2476206cc035010a022c35586f1236e049c097808d22a60a0c14e877b01b21ba4378989b2b390366095858d024e04bc6d480d8853b04ac093812f011a36a401a808501161aac37891b711ba1bbc9d786e90fb21d5c03f82cf0ade128414d8bd1053a56ccab2456f82561aac37793af0dd223743ec80350506021404586f1236e049c097808d1fae0bbc2b7973309fd1d5e3b087530ec6166c61282ce8d5700d414187570d561bd4376808b006a049c097807f010a04ac09b875b11ba390c85881e706651d6e0438fd72b66128416747578d561bb4093812f0ef200d4042807f19d630b47eb80170dea04ac09b8e432a4a3c3485846ab826e00d490b824124ce0a0c12088dd1e71166e47082028a275f846724251873a094220dcb8731e22b6a16cc7a501d615ca09cc13909b10b1653389cf02d70cfc53a40d181a2008c39a8e430bf25caca89808d0eae166c0b5826f84e2090e53389cf069a2a220b5c5f90046544cb95859b0e6a1d5c6d6864f0c322f940688e43225614cc15f8ebd0eb5034601180d10bf2193c30c87351c861e4485840d18e561cd404692a70129008e20a824300461cd4721864d15e609bc27485f9057a092c00a82c51c86163c9cc80d106be05aa162c6c70bf21904395876684df13a4326872b0e6a0b3c89e86cb0b1e0b6476a424380461934aa140238e6a390c1628415083610441f8873504de42c418c952f03821e4473a8de31cce35cc019802310361f4c42c930319a217cc63d976f076a31bc22a85030a26090c3558cbe8f231e44046937c8f23495c04690ae8f17313407547838c2e0f5432746c1add21b023bac96f097e55c23b9d0e91fc91dc6aa0816302ca29c23b7d72b0e9e40823b3c6e920363f9239ac7352bb51d9602190168eb74cbc85845b78d2e16da3aac69720de) (q (ReplayFast.packedGroup 6 0x4be066805706ea390c24e808d067e05acbc58bc307164072066c49d163e1eb40668b0d28f20a82066cb1f045a1274135870f298222a445288a7111641d44398801025e2bf434c96190c4e033413483511562142c449824f16220b542658b1484d31cec378821d811a0efa066c62715fa1c7419d808d06921cec52a86d90de21bbc3748161162e161c28d87e9161e1d4c13490b7162a58548e691d3019a4b4a097c26b010a04bc19d8f2b2a0e1c0412a8933020104be1358b1f010a12740978b1104ea1a44080821d2a0e18d45584275825e2c4458f822d093a5304454881f0e022ac4c408276825f2c7c116849d2982229444b826b0e1e1ebc02b84cb162a2c4c34b8c770c4e09d4c1183c50ea21d4c0978db884eb1e8434f849f280909ae18c8b1f045a015c0008085093a0444c4c8b211362523c58888ab099622f458a8b130b6e12b43138ab104d61c0412a828908b61a8c02a426b845a2c54256948f114a21cc83a88a90ff226c448d891d15fa585416a93b90c7e1bcc07b4269b1320cfcc118b0c84cb0234c10426189962e0212cc05724ed04c6241813084930fc427b8fce84531a4438042099926113464541978412542c0cb8d6884134c4c0268209032e542a104cdab08de337a0fdcc6b03f6082463393e918e1082666b846f18e507ee65b8cb527d231e2065c02d076902de06b9470801302dc0658e5f001239e2065c029073601343eb88e31c0102de67d97e519f90286c1f92f6813f39b464b8ea90012342a030c73500bd015e00b83470142018404f81c10bee032c02b80010a7614c4b8694bb2dda415c38f870527020124a7a40a180ae0184080809f04d217dc00b808525c61b1ca3896c50d1631243218b72813f01842fb8057002e021432a991f2a7a45ec04f834f0825027e02b8061323e000404280172c3e015c03085f72a7a647c04280170caa0d3c9bc809e80c34b8c000808501420184b4880572009018605b80a100c202147c5820919d6015c00b9379199d01861048ceb00ae005c000808507ea153c03040a1877a021402b8ceb09de082400b82c90512180c7c5947100b602844b795c104ba07ecb9396370cc6199c5e487150bc9028602b805b09a208240428f8b19d6000411480a109063f3a050c0170512097411f80a1181d08a6042805719d613bc00b8289000260ea104c209077902de02b80b68413021400b805700025a444b783dd2b81018600b8001010a01841fa40cb802e082404280cb049209a424a82290512122c2ba90110f5e608c8e04229802e08240658249092a08a400b80850c86180c12497810cce070413480570002016c2f283473046636c97b973313fe4712124c057002e0404a4b4229811a005c1df40cb802e015c02d808515e613440819585077e000420d90051eca032a104c0171c860b7c1048017000202341a3974e8413005c02b8e4319d6000404285ff1b5a1d7c3b5921721620814ae0952f246e64ac7e741ff94d62872098c001018d04be0008b26821319fc1a140b78462016c0428bb681430dac05b409f9ab6115a03bc2dd22d500ae8738e1f16b50006b728001053243b4205805703c202140888e430a063a7c7508e9d192239d4b0685f104ea168403b88c3005622ec6b985251d2a1af4a0e4001adca102c02b81e1010a04444378e9f00021c74852826d1d3a32446b98e750bd600ac03b4001a1da044404281e12dca015c2058e9f10de132c1f8805b093a14a4291800108521a2474e8c911ae63a5473a8e070bd600ac0a0823b214a3ffc1368ab3263a30a43dc8eb90d52027c050853f2ade490a000c08503c214a474d85230a0600049f2800506ae0c6474a8e2f1fee3a043e3933a820f287407fc16114f50006288886f2dca015c1f88085022243b428185290a4642941368e431d36324474f89431ae63a5423880010056050468287d1286e39543f7810881ab041c550405b81fe02147c58235099e133406a883703c258bc02d40d5899a0214267812f01aa016c14496e5312904be267812f0caa021426680d500b60784183962e825f133cb72822900b6035426784cd010a04bcc0688d4825f016c06a84cf099a02143d99765064e3f3a02dc4cf17ce04bc26780d501fe13340428131045209240ff82890412016c4b495c083ff092411a81c103fe205c8ed41ff83fe4a92124c2351586356cb43900f15c908a606a8e4283ff1c3c4b74131899e5b9407f98ce81ab133c04280d500be1cd407f8235099a04c4284914b045207fc7e74229899a133c06a808500be2f9c07f85092296005c11a8229074e50ec90b91a7088108a626684cf01aa021402f813117ce03fc284914b0b66005c11a83510e5a0e9c13f8c35088a5fd488141318262133c04280d500be13341ab800530f504c604280d500be04bc11a84cf099a1ecc396968702621e94114851f23e65c52114d8051e261652098c05f046a5a1c39a967081ab04bc11a84cf099a0d74098822901aa42541a994a524a20d6c1bb88368453133c1ae82352d0e04c43d996eb255e147c1474131899a08d41ae87b3026204bca1d91a7318907fe7c5982882ef384c059844322b6121c1108019003e177a098cd33046a0d74b4387b3002e03fc26784cd010a04c45fa8beb02ee03540f090951c260e9a0bbc1772e523f3a0bbd6712af504c611a80ff010a) (ReplayFast.packedGroup 6 0x132c02d857719d209840f99413045103de046807300ae016c04290b50f5e0f42039c02b00ae22fc0158057010a01cc09783d080e701dc26580cd093a03dc0398a7917ce2f4c5f78ec51f2a1624135407380b655bc0668057093a01cc50e8a7b1f862ff413a89b10aee38d4b518bfe80e703dc066805701fe06c4039819f1f6103fe042871d07a101ce07b805b2ade01dc06680570002021424e81b1033e076403985ab07b6058445488a510ce225c0a5842901fe073c31a805f149d076602d956f00ae12745148a27139e28541ba87ad2e3e0e1c0d48a23114e1d2c400856108ba07520cfc05b2ade015c24e819f1452289c4e78a1506ea1eb4b8f83870352288c45288090e9644c20cfc05b2ade015c24e85ab114a2114039831502c20c345448a7720a20dd45414073893a016cab785ab114e200445487f9224e067c0c1807303b2320c5448a810e3e293a0eccbe117b61c7c56741b19c6a16241ba8a8882972a2453b8375230e2a0a07fc4cb0206127421484551d3a101c08091f081ef016cab7850300ee132c066802b0562015c000849d17022e0c50089251246299c5ba8b8f0b121eb4b8f88a9114a22b4433889701ee2e441ba8b8b0362271c3a5842d01fe052c2e281d911be18ac34a88cb0f2e534c8ea860f080d052e06680771706299c2c4805b2ade2e3cb8f88a5112e015c24e850309962e045008925124603dc5c88375036210a40008085039e052c02f8455158201cc65b41d98b8a1af4839414b80ae3ec207fc3ad0cfa3d5a07bc8a911d21c9431893a9252a1bec37e85f10ba101de0a5802b00ae076403b87872002384c19780ed01ee165c1df40f78882110c2ea918480ef07640a580cd0056015c00080850726096407b87af00ee344438783c504fe55447a0801327a6092caad82d11a5603a203bc38300560e4c1c782610d12015c1df837500ee03fa130c49d143a09d453d425980560e4c0ec814b019a015c0008577280e43cc1e287990f5e0cbc12c82c71a25096602d956f15ae2ffc5688bfc83b3016c26880cd0056015c042849d03b208040978259143a09841c1839314f609d42bb85872d4233fc5fa427597062ff44938bd484d71eb45a94261943a1e1c6f597cb0aee2fd48878b8317ee0594c9c425980ae02140ec820100b61344000808d074e64dc114941304b237aa0ecc05700021ac402d802b09a20fc415880570002021425941cf9e223bac22a8ef6829702140a540ff8852016cab7849d08864f4c6c69803063a0f6c0b094c124aa6392066c0cd00b62fea06eca1d01fe2e92066c08d019a073c0ad81d91c86015c02d802b010a0804097964f01ba400400083a704b30b1c0154189831a062206ec0851a22015c100870f06ea000402d80dd0a7633a46f240dd810a017c19782010f5e344400080dd0ed214ea06ec05b09a2040c2f2870f0056015c0008d1f025a037406b8b0908623eb20ecc1cf02b603340009771039e0234000805b010a456c721805f1a22080419787af0e1e59e444f84cb0906004c54791331f9d073e72180cd011a00ac02b800100b6021468882010e1e1ebc1ba812f2c9e073c0ec96a12dae456c1148efb074d08a602b8001001907661ba87af0ed214ec55f93d309e5073e02b80010f0e5f2c6cb8efb27a615a468f412f871e5a22066c057011a016c04a8001019a303207bc08507a103360469751019a1694695800c819b1dc4317402b80b600ac512808d0162306c58e805717f619fc6bc805b00562c7460d8bfb0cfe023484880573042342a015c02b143a033415980cd005627ac513867f0f5a015c24e808d02b628044f589cf30420e2c2c480c91aa25a34ad340cd805627ac513867f1402015c000805b010a1274066808d2ade273c91285890d2e042450f84cb0a0e3e52066c9eb144e19fc02b8d78805700ac5c1802b011a299c5808b8f045a015c0008085093a19fc91285891cda325c34b8109080609845c2402b811a03dc3d78057005615dc5ca812f0e1e1bc404a94130452038434881cf019a08b48d88a7b0b0e0762114c7850e36365a015c1cf01ee04bc066822d00ae1274b6e88a9114a222c83a887304520e0c38d838507165f2c334982314fe1b64874816d2826146c53e802b14be639470a91cc845304bc07b8e9b04521bc43bd809507e508a638787af1376201c39e41cf845a12740e78c17011a373c54388ff0afa46aa0e7c05701ee0dd41a240f7819a127407b944f183e523c45488a70ff220040468dcf150e5e440e740f7819a08b424e94c1114e200413580f7045208b424e94c111521fe44d89909011a2a2207bc22d093a530445588bd114e2004452887320ea22a441f812f06320334042811104d609dc265825917fe24c44978bf30b6e12b470f862715ae09d428a8b59056a0b54b328e1d01ee18fa13ac255011a3bb453d86d90716521212cc49d0cfe46c412c8275005509de5f38397236209645ab82758d221c041ae4229845a1274a6088a7100204bc066807304d626c45ff8ae3072e46c41148b6484d70234a6b94e3048504be066849d025e0d5c7f1827504b209aa13acc1f0cae2f1a135c7bf17fd0766378808d068a03a453f869903b104be042812f1a2209a6378821d811a05ae04a990a825f04bc066822d093a0874046833f02d65e2c5e094c10b0e229c40088272e65))))) (q (q (q (ReplayFast.packedGroup 6 0x94088964d020202a4aa482d104ae562c0ac84ed0116630c07441118ea6175c046800100fe519c09a408580b601fc00086a6804b000403f9221024604d40519527044208d4163845b007e4e8c046805b022204f44159437214627fc27c87890baa095412d87532ece353c6818743004a02ac04280d708f61ef4a6b8a1d14f6363471c8e471c92057c2634037a2be00da091c00100fe5f2206bcc0500b502865108bc1067e2e1a045c07f00021cfc2139314810b01fc000962480e701cc03fc03504da02840aa813700b60ac48a98001022207b422988dd00fe38e47238cf7313e62746eb8f0f006202140a58dfd19d6392203fc453000207b401a808b0142543c8a9807f07f225bc49a95c0814304dc02d808b22a6000409481231e76035c1e181ed058e114c46e92e31fda281467080a082ab0554045813701ae0f0c95b8f3b00b6454c00082c708a623749718fed140a495c050c0a112de5ccc25a978a8143627423992ad172501fe46e803500fe0004a87805b01165ed405090b082ab000402d817d19825ea4225808b22a6367cae0815482fb56b40458169ac0e016a0aac4531c85052e35683fe827b00042fe882b080104c63c786710552491a097c46f0f9d04b600081b2824b54bc20990ad2dad0406ac0824c81ff00fc2c240fda42e35f207bc27908f903ae061826e813b1d7c3b581c1285e47d404e40e1ac3a258a06ac0c3048502de4a189f48103127405b8081135d03460b488c68103127405b8601002e13a491990ed09460204347829103b6171c20698fd1466629205bc0892d6245fa058c2fd1a5e4742050c1552b5a156204fc17d02fe1f02031c23f04820954031408580624f4203bc001243101ce000813480b7000474540579fa6392c71e8e391c9233dc2f8850e8083293c0b08ac080572d144fe816114bd008e1a8936e801302c45124001804602841ae80b7010a01040118735000200ac050969101a202341ae8357000a015c02d811106560cb438b80730a061bd411f96cd0012035c9d182bf0d42479c49f849909ce132c7624009804602841ab808500821cd401580d100e6140c1958077011a001402b800102223e2c38980090b7a24fa004c02301420d5c38b808500821cd4015835d01a201ccb6686590e320004b48808d04da0ac402b811107061dec15e858d013e035492290af0bc604f41f68009192103562c682b1184e23d47008e6b1ad239a484d986d0391034601180a106ba1e8c05bc2790056008c0508357008200140428189067101de015802301420d741ab8041000a021403b40a18046010401586ef0dd20284020808d0de20254068877b016e034402080230e5a03843bd808d0de2025439a8001010a03ac7e7842303ba2faa068c02300821cb43d7802b00ae000404280d1186a47d406a87850ea21d4cbf08bbc81ab1d8455782e307f90346020808d0de20254011800500b60344a0982291b2e1694b838fc281a3010404686f1012a02da066cfc308d902de02b800103ba24845fa40a1905a18dc80d812506a501de3808255031262ba039d2170f3635f2011c07300466432039c02b01da010437883bf00821ba437780732036008c0158057010a104c03b808721d206247518d210d8501de20987a32a5218742c74073804601cc387980680e700ac07680410de2025437787af0046015c00080e10f4a3a8c3a787530ec201ccbaf863d0e8101ce98092fd0b35008e020807300461ebc3a084810c9a0402011c0730082181c03b80d5004653f437b402380ee00ac0428073016e008c11f80410c0e0a2426586ed2a3e19844e180a101fa035c1c78ef52b5d01de04280b70046132c03b40238046010205bc02b00820344039802b010a010402b80010512181c11f80cd01aa02dc75f96cf09120f841ef889d01c21e943b698090aa2181c36492c50bce07342cd40d5805602140c540b7805602142a980b72521033672191751f9e5702039c041000202143cd879f060a01cc72190b10e320334b8595c12ff20a22066c0410046132c0398e4321621c640428077800213aa039c79b005602143cf830500821b1400086ef0de21c3c416872b0e1a0a2406a91751f9e091a020c02b00ae01cc046821d00ee0334a9780f700821e6c00e8f4104820af407f885f27a6110a07fc02b00ae010400e838f043a1e6c7a080770e3201cc066944f093a016c60e808d0486535c2c4916d114a21cc07b84d107e20ceca9787f31ba602140c4834b0a0600040888241058e0af442f842908ce110c8e9801f0d060cc41408f6303f6065c50f404181ee016c26880cd00e6535c042802b2a5e0cec03b81890fe6087404680570002331c19b833526fa03fc1c78ef50c423f2c800863b1fda192c02040ff811a4df4a7340f7810a01cc066952f067601dc10e80010996570407b81e7198e32a207bc0cd00e6535c2658085005654bc19d80770312023402b903126da4df412e825b0aca09047c4823f01ee0e3c7e4878081ef40c40818057000257d45e484830586010409695b303850336039833b00ee5e5c10e407780e6104c19d90b12eb6015c02d84d112de5ccc0008085026258ba039c02b00ae000402d8085019a01dc039808d012a03dc1c1838f077e3444100870f0f5e03fcb5087510afe0984a098dcd1b462dec237851281ff00ac1c78383012a) (ReplayFast.packedGroup 6 0xe42123c1ef22f5087e4788139841e16a2096c00103de087c09c836f025a63049c581dc825b023410f81ef025a3cda10fce8b010200040f780172dda0234073821f05263e443339057316e09d210fce8b03de023407382331a0a08c40f940df836201fc19f80de8433022c74541ef89d20002098d2d5026101f6386807d221e086cb50857303dd0176167805d2385070e3598ad682db33148a98f9881473b7c6c6409381e6202a02ec0130b0900360068037236a16740e680e70b261ec415d90012f8a5edca0c874f20ba00dc04991ad039a3eec74c8bf500ba2a5c50481c300de0c0202ec0a3151a2e5c1c38be2801b46d4049805d0eda1d848da81d12f5a4b9c39a8fcf236a07e42ce859317ce0fac97380171bde0032090cca717ad017601b805d007e4fe404681d11859017602e83b6819b504c6588d9680bb01740d9808d039a4e6401f964d04f20904071934701560334c19808d039a4e649a381f90e6a00dc00b816d1aaa0d5c378872d27d65edc557892102410336046803f01c602ac02e81f9006e005c3d08ca725ce08640d780cd002e504c0064219aee61cd400082190e6a52cc21142198d3a0184213416d82da1e7c33a8aaa82db5b045578bd711020f7c002405d82da06cc04681cd27321a6c1a9872d0dde1ba43b3906d2036176c02e8219043e186c98c824700090b56211800082db02340e6939903221cd434d971b2f7605b20e7cc051d15014e02981ce8003000495842c3800251ca040c0010101038600080e081a300040684139800204e2129c00104a50ad600084f4855300044d641b3800206ca150c00107750a66000861085230004346428f8002149a140c00105c909de00083e684eb0004519426b80022da2131c00109190986000832884b7000464642598002346a01ec0010079091e000904c846f0004399423580023172119c00112f508c60008490845b0004119422980022542105c00121810806000860483ff000454541fb8002315a0fcc00127b107ce0008eb683db0004b9c41e7800225ca0edc00112a5076600095d283a3000497741cf8002573a0e6c0012659038e00080e281cf000407341c9800208da0e1c001132107060008986836300044c4419f800226520cbc0011291023e000808e831b00044b5418b800225b20c4c00112ed05fe000899a82fb00044a541698002260a0afc0011309056600089a082ab00044d4414f800226e20a5c001137904de000898e826b00044cb413380022632081c00112b5037e000899881af00044b040858002271203fc001129901de00089a680e7000426940618002135202fc001133d016e0008992804b00044d24023800226da002c461000301dc000807f026a001411880df0265001609b802300fe018402f8077002e016c00080732442021400287131902009452b4085810a01dc60d4073804604dc0aa807f00be035c37a807281af04dc011807f0dda017a039c13701ae008c000807f00c201cc38194390205035e03b80d6810b016c0428a1d0972289a042c08502aa052c0b48bfe8297021402d84b902fa307a042c08500fe008c09b805f0db2018419d805b0002053c53d84b9029610940bf83c702be2aa20a7c7ab045a01fc011813700be1b6403980b90676053c472866d03a205840ac417f804601fc03080012d550566042815500fe008c09b805f00b61bd437690b702963b345c184b91769053e042815500fe008c09b805f0db2018419d805b000216242a6857d084a0f5c1ea83c702be310c37a86ed0bce10e4381408582aa01fc011813700be1b6403080770676016c07c8085078e040c291817d029e057cad2815882fb05540b4c07f004604dc378805e82bf1eac473415980ee016c0ac84b918a90556011807f026e018402f807327d6040a09bc02300e603fc03f80011976052a099c023002e016c03f80010265040e03f8001084e052a011c07700b6581c081802300ee04dc721410380fe055400081031ffe274a011c025004504cea9392210a3a505c595402382be13f472194d702aa01dc38783d90dde008c3b980d680471c3c0aa810300fe0004011882b0265057e27e8e4300ee057c0b4870f2f0a055432486431fca1dcc4968347004105a603b805b183a513c25f95c082bf2fa402d41599866016a0aac10315e5053e62c8c38826f082c02d410b8bfa1942081c14b1c8601dc02d8103183a513c25c94d6820701fc00086eb0f5e01dc02d80010826301438781370206152c08582630e79052e03b8168827b07fc5fa413780fe00041998337031a053c1d1412999c611a46e4409380fe4bc202cc12900fe00e4047805901260a1cb72961c8253237403f8f35007240b4094846b048d04a603f8f35031d048e2e08e368223390c9b28e9d1ae6378c717831b1d41040645a81ec81d3583439f853881cb0e644088c7a8153523c4558fef0dad028e04a83eb1b2d022e00084d8808b009416380e6806f0b1c01280e7004a4e8c163803d25c63ffc0fc9641006e02ac490947b17e900de16380e5004b000403f805b0246009409a92212a4e023401f82c70146116c1108235011604f47ff90a313fe09b4022978b006e1dd2022ce391946391c7248c8708e60112045c00100fe04d4163808d3042000403f8135058e116c0468395214627fc4158fff027a4884a93803f2746)) (q (ReplayFast.packedGroup 6 0x3ee513822700b60e1c1c586e90dde037c85b80f920361dec2bb812280b71ba437780df203642dc348857700fa023438e805b1396065c50789f7140e089c07984b101f628343d69385025649948f19609284e17ac9eb40fb832e164c50e8a0b01d6450cac6405b87ca023437880950dd21bbc06f901b216e1a443bb857700fa1b640b18225030e04d409b816901f6016c59e819f0b561eb445285ad10e60ea423f8429026601846ce405b826e164c0998d3d0f9a016a0c3c22500fa058c37486ef01be406c85b857703a6164c12280f3030e2ea45ce81ab03ce030c4028ad2830f1bbc37480df216e406c03e81630b26091413580f3044a1e8c3b0877b0aee1b64258828d17460a3c8f7811d1526097c0608b93125609d40c3833b0e0e08fa147c1ab044a058c3f387e31122222c43988970f8a1464a0686cd02f6136c1e3855517410a3618880eb0fc61f9483a880121422b4c14581a503520dfc5be426b975a2e9c1888bb883a72e3c37786e901be42dc03e86910db21c740e9826d167a08940b18577171a1eb49c491470da2087c2d682f30182030c61785c92189074e37786e9216e2cf403e901b0d2215dc36c871d171a08940b185ab0f5a4e2436888a5043e16b4179806b00da41d40618ab503a6435212fcac9158e0c445624245969e2d2c1888b48847f2dc45b6831116dd061e2c980df0f461dec37486ef0de202345d08fc3160653240a98f49085e1262092ca1f00fe28741888a228247289403f89fd1212242c50a87ad0531037e37887610f5e1e94386877b01be1bbc88596d70dd22934339875d2d0a061c091807d011a2e245c594131b79037e0c381230ec21ebc3d286f920425fecb6b877700fa023497281252c9e390c16280df2b2a1eb4b4e88a5282a37246e38d830d522dd41b188b8824b1d843d787a50e1a048c04681870dde442cbfd96d70eee1dec03e86f10b265a14135825f2ff6362409290ed2e5d04967e1825f0f4a1c3481097fb2dae0b1409280df01860a2411f824501c61ae46968ec484d73f0c2c9857700ce565472182c501be12f4c6987e3112e56620c3c6f10565048e3b087af0f4a1c2cbfd96d70ef61ba437786f1011a048c17b8095077e504c1818d8282471bbc3b087af0f4a442c38697fb2dae1dec03e86e90de2023412f8a4d051619cc151875d02460e2c16283be8247295457e818904d62c3458c8b1b01e6061c0d5880d083a226491e407d851e1ebc03e97fb2dae1bc404680a1077d01f637886e90dde02343d790b720360d1414685770526056453f8c01144212c415087e310e6048c1e3807d17d608ac1d88c0880fb1bc437486ef068a056485b8c012036023453f828d0aee12c415087e310e645842148123078e001c147807d17ea53142c18c0a854305640758bf485271bc437486ef068a30343d6828d0aee42dc003808d02b2568c60095c322c2503421483c72a6201f4a098a2105e62faa146c6f10dd21bbc80d834516ba42dc348808d0e3a0a4c15082ad2ade0a3460681592b86176409587ad270a45b48a3916718024584a0685eb237619749a888c90d0d0ab615082930de21ba4377901b068a2d7485b81591802089c07984b1055a04748c487e3035206ac4398bd9181645842c98828855b1bc40ac832505431bc40468a7e85271bc4046829314fd0a661e585ae85270e0c37886e90dde406c1a28b5d216e001c150808d071624dc658893902b2300425882990526303214cc1591aaa2fd414c8c0a85431bc45c34299a08e03aa149c3cb22d90a3e3a987630de20234066c095019903ae11380ea84eb0d447da400b80164192139c0171d3d01ee139807a84b7211c03b41b5836a228a123c2551659075e11281d6848b011cc00422d946e017a0f7c5f310fd051ec058d2482770184745412396ba599460041059a8246b47a14089898a3ba4a00401b83b20a62003c12d000e005c04492a518fe1c2438591d9046a5b9400d812322a6005cc309011128600446548a02811308d4091801b22a65cc4b72962f1701006e00b801b0112001c16481468113048c2fb80070036005cc308105025a0ab4044932b09f21df4c2e9687042a0e02091c235000e005c39f9871000e005c39f801b00b204ecb4881228277001c00d80170102117cbaa8eb08247051c9bb83fa813b1cfcb0685b8800f08d404e938b25c6006c3bc8fff0eee02342ff8c2b26c621dc101800704be568204ed6e50d1617fc00b809d160e04b4c7a807300361ddc3b585bb042e50cc09d90b1042a1de404695b9024504ee3af876b0bfe12248eb85c2803704b400b8089003608b457291b526fa04ec36586d52dca3bf40f7413b8f62005c0448059003608b45728603048a2bcc808813b002200542dd82ff042e369c00b965114b22cbc19b42458c06005c8ec82c905821c5c12282ff0ea6434c18290e504364822122c717002a007c125825d2201006e301824505fa0bec00a801b049a10641608c2c848b180c2f0868f002e1b3c36592a50da6412404482c92dca57b472183411b023a6211ac089025908b600b822d0e1e135a116c0172656091430c8337042e0a848ed41ef812a0fbc72141eb898a1d24b4e414b851e29ec59a80c1029504b60f78fff03de0004096938b0eee4b8c12d91c503d504b61238001046a04b435d822c848f091c0968001002e) (q (ReplayFast.packedGroup 6 0x29ec0fe80372f8103ae50e809f16b22fec5fe87ad05522b5c11691af208a0644b82808b17ce0da493840df8fda017c44491ef177e542456b409f85522ff402f8bfb125e24c450e80898d3203cc11794c103d6204c873938301122294458806900d641d485090d50cbe026c04f81ad01be516204fc8890f8a497c04f881a81bf03cc0d481a705a5033e11a80cf0041024e11a8093004209a4067d6a1223e6402061c2690e7d024e04980c30a0602541348f2f0b2605d2049c503012a504c037823501261324010804502523a2a049c593008201bc32680930a060254a0987b3004209a406783bf254a1c3c19e40cf846a1cbc022827f01221054b1a40c38a060254a09806f046a1ecc38685bf018619342c9827f004209a463f8353008a49442028090818709a4b75409383162b6452781670622164c56e406f94f601040b385031eb501060468a6700de2e1c0208b8d0b0e2e3c0048697036212c411380f50f5a509c1e38283012611ec5c18061018611446a08067084a189c88d945308aa3d0a020c06f170e06c40468a67001211ec0038b830082030c2c585931aaa504c04a804519c9024e5c0806f170e023453381b1171e0024258847b170601cc07c406f801211ec0208093011a299c0d88b83018600245c784b101ea2e343d6849280132e3c0d88009097a2e0a004cb8500de033c06f84c92d2645f4004859128261d1206fc3e500420e0c5c78b8d0f5a06c45c18589018604e47c340cf836201f45c0406f970a01bc36f8b8d170a01bc5c88b8f03622804056948f158222a4452889120ea037c18c8357019d037e5608b85171e06c45b580df05ce5aec5a240df87e22e145b58d95255657645c440bb8c621ea405d88db11de1c9ca8240bb8fda1ff4549821124b901be5c78b91170218c40d88a011fbe243c0378b4516d60b9c32a81b680132e0c0d88a67018601045c784bd1716002410684c90b7e2e1c04a94131a822e240e684dd09f636d2004cb83171e2e2c5338583170206c403e8b910c622e0c53380c3097a02ec2ce8a0100de05b40048d0681772e045c181b101862e1c1d5810500120bc40f08d4a808306c45c58b8f17062e148178873114a500c5c6887b0fda46d40758a66801307145c1849d017206c45c78041171a16243d685d91fe6087c0048b4480832e0c0e280df171e039c0d88227017201040038b8504de1f8c439902f22c22e2c21480930b26363c0b793eb0c6501065c181c503a2127405c81b10992010408d87e30fd6225c46c80ba808306c40208b8081772e3c2648b81036201f45c8863101be0434352849d017603ec5c5858320c610a424d8e9d25a217f43c140fb9702024c2c98b87235a162c25440df971e06c4113849d01722d14079811d0fc61fac43988d901be2e142648b81081201f45c840df968a2e3c0d891d3205e10a40de8b8a81271d440d88093172201f43328b80812706c41cf8b8914022e3c7308ac101262e141068b811fbe243c5a282e716d5024e2cb8a01073e2e2437f8183036203d42588697287608548ac81790852136c2a0405d871e037a027c4c50dfe48341088088808301bc50040098b4e2e3c3d681b1098a09642d88041170a03d4004404183622e3c3d684c504b216c42d380410013013c0048b74808328040d8806d0082083c5c18b8f0f5a06c42628a011f0e0e0c0108b9105ce0d5c0678b6a809f22ac7f788a510e622c40d4805d05a22e3c3d681b1098a2804a09850321f21f1444491ef171206545b580412a12046408b894504aa2e44ba581c72496013c1748b8506ce10dc8b0405d971e1eb40d884c5140200ac07991a9032a16c404988b0801300245c781b100ba00ac2ec8b8280bb00245c781b1140255bc0968b8301861624b8f88a7100201741c18021172202b402080df1602039c33f8d4c81bf1d4c0dc40d1807e038a02ec05d03aa0c8c580407d81f601f450e802101a200dc06f801707e2022c23140fb87e25b9206fc0d1002e01f413487af1b1e03ecb58943b28da167410b90f30efe1ce43a780df03c207a207dc3f12e52023404a802104d203ec50e8037096e3504bd880c313ad03ee1f8808d012a005c1348d8f0f5e2884b208e99001a16d41318a1d0e1a30c207cc3ab01860412068c07d07e209a43d78007017e1dfc07c859d01a2086207cc2690f5e1cf4384873f000e02fc3bf9855281e0fc4046809500fa287489f84b7144209a43d78e99102a5ec49619653037642e4045407d87e2001c03782690f5e000403e887d0b7643cca0396a1042e1ce43a6874f03c2454c10480df029a1b8c5fa40df8f5e17f4784407d87e20234000859d02d501765c69167036100861348021002e007402e84352809008602e8269000e008202ec7af04d2001cbe5801d20021d4c05f9673223e001c2c2880701fe219400a805d2832268a02dc05b00fa1bc4046809503ba1bc4964405b80b61dec72a405b811a1bc404a805b01be01f40b28d7281bf01fc02d86e90dde037c85b807d01f2164c50e826101f6059c09240fb8dd21bbc80d90b70ef615dc03e808d13be27244ea89db29d6563421589cd10ea59bc0a988990516293486981a50aba137481289d881f31ba437780df203642dc3488577011a1c7407c80fb13ba277c4e489d5045e16ac3d6812b24ca4e0c0799427237600a447985eb2c11) (ReplayFast.packedGroup 6 0x29400280891d16301407c8496811300fc046809914f6038c052806101f2082c0634005817200f416582c7007e0afc06a8241011a02640e680e3014e0744616802f1d3e008415880891ac235b406e83871c2a42ac6b48825000a1f0c23d92f9166e11647458d75040214a4aef40dd811a2e44b2787ab01ba2de45bf8b430bb2070206ec1fb06ca0d844788d630aee40a44c540898082072c0b08387142e28640be926513f500be0468d971bfe394411d839d005e03ec53d8a1d01ba05845d38133169207ec04440fb9ca23a7c2278f1d1d16080400280f9aaea42da017ce9f0b3a395c22c802e81e7035415f803f0ada41fcaef40eb8be640cc46740df9f0a0cc206ac2c701aa008404680eb0c0e00fc37b954f0d9203cc2d280de81e702340df80e281bf037c01e80f281d703ac06fc03f0596023406f40eb807a03ac079d0ed03b903ae06a92e7058e0b2c07580f301f25a443d880cf001a390ca4b95c081f3035416380211b5903ce16380d5007e03cc2c28e43257e1ec4067827d021e19343d186cb2de103ce16380d525ce03ac15f84270b6a16cc2648607007e4afc06780f327e603e4010835681f30d4417a95e881e7390c2759497079a42c40c8954c81d7181c31188dd006a390c14387b1019e525c85892172a9e051a06ac08d0596035401f80df9db602640638bf481ab43b401e9364819f008407e40af8726008200cc019003e02bc0c982208193197c9c340c584d2033a05dc0c50192035a056c26928c102a60938a1e813f03540ec40998156038a049c36d09f101be6a68d471a1e34e42198d4880d71a7433a40699e9607d202fca1d00be00bc7f08ad6805f00248da8a7b005e2fdc02e8bff143a060c034805d17fe2ff43d4802f17ee28740c18009236a29ec31286ff00be4a5c26d806b2e022fe40d582a517ea01bc1068bf3045203d434b92430ab6084a037c009005e2fdc50e805d17fe4a5c26d806b2e02619c1e38bfd00be2f9c140822b121e2fcc5df810d0d4a3efc9ae927280d7002410a806b28762fd2035c215005e2fdc50e805d17fe002437f82a5234e2fe2034c8950ffa0aac020405d801246d404f8be7001201bc3738bf4805f017c0178be700fa01740178be7056a01a202ec02f17ce2b5c50e8bfd056a01ac5ff965b00b901ae02f80f9005f287404c8bf501262ffc017902509b601ac53d8163015a02a4401888b0a321b6c02040a9815202b600487b101322fd4049802f24a208d40358a7b0e3215dc2c085bb17f208543a88d8f1aaa0b64043974a8153024c5ff809917ea01ac53d8163005e002481280a900820254a508dc50b26054a054ca7b0c4a2f547e191068133034c00440938012024c0698bf481270024035809280d32ff45ff8a1d005e017c5f3828101760cecb5a405d8012017c37080bb00b900be00491b517fa29ec0178bbf001202a45fa806901322ffc5fc87a9143a0a04b5482350db2363a054c00900be034c5f3807d0501026653d805f005e2d640798bbf00d22874c0881810fe901a6004805f00fa024c5f3405d80d22f9a017c06b005e2fe4004839f00de2fd2017c009015208a4745807301a600bc054822900d629ec02f80990c4a2fcc07a811d01822c4c5df8bf500ba02b2054c00917fa2efc02f85bf17ce02a43228bfe815b2f541758040815300242df80fa813f01f402f4099801246d404c8bf505a2287453d862517fa1f8c43987e710821fe4017826d177e14f4004805f0302058cb8b8be70b7e2fcca0688ed251a024c5ff409997fa01ac53d8a1d00120e7c5fc81ab0c4a1f8c5df805f03021f1407a8bf30b7e2f9c487807d17fd01ae8da800880d316fc5f9402fa08a0df2004c02f013e2d645fd8bfd0f5a017c0008231045e16c445588b11fde01ac5ff864d01be083c08f80672a0e017c50e8bfb000208c45fe87ad045e16c44558fef005e22c40358bff01be083c08f8069046e0264014800917ee22a4420889104da027c4978931177e465c92683c702861f0440d8f7106420cec28280ea80d728740048bf703062fec02f800104622ff43d6822f0b6222ac7f788a510e622a442088910ff200bc136809f07e21c7495580a9177e2f34a6197a3063e52fc0258543121a01ac09f929904a24582054c02f013e2d645fd823105ce04ea004cbfb00be08c45fe87ad045e16c445487f901522fd40178a1d013e2d645fd82311d16018423d82e7177e3ff400440a9943a027c5ac8bfb046202a45ff8e8b00c20a449259721177d02a6000802f0c9a2982017ca1d00be2fec117822d005e2f9c07d84c117fe596c054402f97f6017c56b8a1d17fa02b45ff823107e208b4117812d125e24c4a6081eb115222ac10880f101de1fe47f781a10336046c19d8505006a00bc6688af3196631ec15885f310a233740ae87b481f7017c07cc07d17cd037e06f8bf7143a03ec07c800081f709b438e805f17f608bc5fe82a92982229443987ad17e6018407a8697277a50341e788892c3243145df8f4306a2141207cc09f16b211ec17383f104da037c5fb805f17f608bc5fe82a9298222a44488843013e2efc8cb890d2e660c82075c64d23d5037e3fe8a1d013e2d645fd8bfd0f5a0aa402f822f01be1c3410880f517e603aca848bbf00025c141ea864d2a32086c10b8fbf2e66410c0ce806702b6010421181610b9a)))) (q (q (ReplayFast.packedGroup 6 0x19ec07286290c5a4d942e5402f802e3a7c158801106761b6439a803d1aee365c3bd802f19b2010c15b86231ffe485418b8c751bf235a457d826d04f220f431c8d5720ea07bc85093c2807b3a7c1c182b91ace4fe466c4011811a00f400840438052163400b893c806317e4b45400b80861db43bd8031001601a497381ff009a00fc21396071d1501a613487770ef61db43b0803f009a00c42cb806b242e15ac30380cf0dee1b2c034406b8876073a021c0310b2e09a490b954f0eda1dec005856b009a00fc3b087770e6a17e48a992db1b5a019493e82050d96010c034843b016a348c6028cf1059e48dc987815680d33134c6495651d163ee41194043a5ce02ac3c5841e80634d743bd877704d201a490b85a30062010c167403184d201a490b85a30a5214b428185d50cb24d74026803f0ef61ddc073806b14aa08cc6a08f4319ce00c423780ea80d71dec3bb81de80d3013403486f50e4501a6026803f0ec21db439186ed00d25b32026c77b0eee09a42ce859326ba013490b84470026181c0a24069a3f63472026c59326ba46d43bd877701ce010e0558068807f00fc0218060807f023401f8047155e1dec3bb8483009a185403882cf00d63ffc26480e0807f00fc04c406b8ef61ddc1678fff00d501c6023876d0ef64d742cb80ce80d7022c9d88422809b181c046876d008e5b043bd877704d2179c877843d00d2039c7ff8fb927620134c4c950b162501a606882ce808f1214023915a809b1cd4021808b00c25d4c0f140438eda1dec2ce85b52bf2033a01ec03d011a5374134860700864fcc311815b0e6a1b6400b804d0dee14bc74f858d19223a746f180791ccd013604686ed0129011e2c980608053024c03a808500aa01ac03480810bd619dc038846908ba3a2c7408ea10b9a326c7398e951cea182c0238029009a18249f28fff225e378c6b980db04720af4703809b0191011e6488047082e4e7400085d50b6a502c878808e810b5d4c03540819d3a01d60f08e8b08d201c60348d0480d701a40118d0480d300147ff4055820201247458e9d01023a7c356873f2c1a021402a803d197101564a18a46809343b422f8e9f0e7e58340248d050a22008c288873f0092040429589430206023403889e08093040401e8005016e00be15881b2804711c474d4011812a0026008802f011a00240008023018a1ebc67f852b1e9e51048e4862330c2404c02191250baa0a9c16a8d17279e05249e98f3c804700bc04680e700460004008812d1ffe510431198612fbe0b540308483074e017a011c011011a039c0118d0502966184b05402381ce33dc0a598612c190046017812d011a039c00485031ffe3a7c750802301b20224008835f29cd008e7ff802f011a039c0118536805f02343d8859d000e2e52011c0171d3e0124046802f00aa14942c68d0500463a6a02ac0010092023402a8dc11b1611c4011c2e114f607cc2be80c1004500be00080490a4200bc02ad08d20921c441ea8291039d00be750802f1ae5002600387870586251c0468055001202ec0f640559a1a33e418a830b19b24df467a40498b2e1d4402495ed025a1e1a024c00700aa012403484f906be140c920925a80d3165c43192a909f1012602a859702621d44021944123924dd42ea95570f0e0dcc0248571016a13c412b40558b2e3ffc29d4003814e000c6bd80370112024c0528ea10cee390c1898d692b9a3364013c0b11ac1004688e83131ad233644108d608007029c00893650006161400a8285002e17f44038ea306e201a407b80270a6e0152034c2852c72425432a40558b0a005414280170bfa201c751801301fe454c20f8c511796005cc8b8069088a1214674402781fe0a1400b8617021614dc84a805517e9000e2c28015014e0a1400b85fd100e004475183710006004c07f8bc90daa0e3401386170ca6179c208991700d63a2c17c816104c1009e38887c915da0e9c08340118006201c15e8ea1062a3952001cea104e617c440382b10b0a009c0098011014e03dc07f801722a6189c0528d6918ea33646ab8c7b08de012c428885b10ae21543db87d50fc222ec46580b11ac20af46cb868509ca17242e786590cb619746b680b900ea000c11282712cd202fc35780c71abe140c97d8e98818f454c63a82850676189c38e884b02160f4c30b8c36817f4e246f6814f128e2fd205ccd6d19b2189c0528ea1022a044cbd38c211bda30dc36e93ab0f521d52058cc7b10aa232c23785f105d9029e8a980a51d422a5c0b880d930ae5b0c2fa880704e637041588c7b08de215446580a705da3582053c30d190a04bc6fd40a59d4202948a980b1014e0362058c0a507e2454c0538d7b011217f400393652c4a250cb1786170842194c05f985501623bf451040b1a37e02c433a84832845029e2fe83f1050a0b3432940a587e20164b484093800e3a7a044c2bd012500be1868e2e800b0b2c163803f01aa0014017859d058e00fc00292bf057e02340e88c2d039a03cc0e881cd007a5bccaa185d30bae099c17f850b152e2b84525818d15962b142ec8ab4805f4afc3c34005811a00140e680f2800b09041638021011a035415f803f059600f404c81cd03a230b40178005128e1ec40d7859d1f861bb43a78f891242407cb58864b1932048412e96f8800b0b2c163803f01aa0904046809901c6) (q (ReplayFast.packedGroup 6 0xd40f08007002a1ec474c873d091e00dc04894d6806f008c0038593002a46d407381cd05760abc27d401f803a003400c8023001600d40f080070b2616d400a87b1236a1e7c3d180651d32594c10397b718fe121c0e680910071007601a800b03c2003439a9364801b00d4003800b003200545fa81e1001a00dc394400d801a002c00380150e6a46d4be980cc801b006400a8d8d05be028413484a6801700540059729002a002c8da8d7307d6008c01e8007003a00341d0803500460024124401d8016030c00e8d8d29ae002c00e8d8d0186007c00a91b52b820b7c121809f145236848d68ce2803f002c00e8d8d0046030c00a804d2296570416f950d289d007601180c3002a46d401e8a41003e0fac3188e4305be027c1d58f55235a352a005c00b0186006e8da8015003600d426480230b26007400f8d8d29ae090c0548311183100768da8015003600d426480230b2600646c694d7048602a41888041069a288a00cd1b5002a504a005c05f0086001c8da80190016015c1d040198086007401a84c90046164c2da80370742011c1c480b30886618c00c4043802a43b200ec05d0052005401185930f6202b413496eb2ca6008401b80350b6a13240bb800703c9002e01180350016011c00e83888047008c00a87b10042001c5d7403b800a0b3a011c007002a336c8da803717e204f46b9401f954e2e4200ac035093a46d42ce804904d21bd400a820d2876001c1118217003e0ceca6b90b103b254bc04f80a900461d8c04395b728660cd412782550f46374c16b87e304dd008e0248269003e54bc858833b2876085c00386f50b3a06bc8f3936f1f11007e02f801528760854024800701a608342ce91b5003e008c983803b039a00dcb96403b800e16742c640238a6607e49e99834803f012413480151c860d743d8859d06ae1cd4a1d8215000e083437a86ed006a102c2919701003e00dc65382470241007e291840b082e14bc39a82730046352c6a48c6f1a8e338c69a85eb08b2563c0a08d392d7e09fc2208097003e2f2c19586591a1e0144676401580b2390c024859d002a010c00385352b8e1ec42dd82170076016437686f5006a01cc85b8269236a42c404f95c100d640c4a19833522ea1dbc8f38fcf00a6294a01dc04900b209a4c7c40158086016402486f50dda09a42ce8503006a46d480f987d0076001c00a853505fe63e40c780071ef20784039847b00b6120c721809f00dd016eadf809f1c85016602180050b3a005c5f8805e80870124134859d236a039c01798990086017a024c007236a167401a804909922cca024c59d0f621dfc3a68f41006a01cc069835503c2102c1dc8885214a09e40244035ad6246d404a887d006a00a48da800700b2015c231405980b25ac48da80951cc9016643e800700160164698805e80b346d402bc00501cd00e68da94d709fd00260048058806b00f46b9400980125dcc721805700b61c7401a80050012181cbb98101007208d403386cb2582021c04186f7059e42c4a2781d921a2018cae38dd30aee16740958c1c80b700d400280092ee600e411a80572582020c02d90b1010e03b4167824321a22a7c72a405b80b6002202bc00900724afc00486072ee609ec143806900ae01ac06190b080d70bbc99795b70b3a485a034d44f05de5e2a02bc08d0012019c13481d9183a090c9fb94d6806b4ec4004c0350012528c843960c8013015c01a94a3210e1cfc0048b9080af00d4a5190870202015c9b298c11b0251fc04e4057806a528c843873f005e2cea026c0a31b8d00d68a98057009a040401a86232eb64d94b068c1080af23740268d810072188c01a92dd2eb6037cb7c404d800a0ac40808039046a019c1f8804d00d2188c8a9873f006a020c03593cf053a071414d80b5052e2f2429880570aee167ca278c1d03b204ac6e9406b80d60132034c04d00d201ae15e91530c460272034c04d020200e4aff80350106090425095a8809b188c0348101000a00e411a804d0a6e412401a88dd04824db477288f6809b0134034810100724f3cac881f7136501a6026823500d2188c8a9873f000a040401c88dd01d20904b7c88f720620ccc92b80df265e1e6c3d190af087e07dc0f440698c4623740809153022101360028235059d012e0178b1e808b00a4288403d8b3a04f2017c02f011a0ac413b808d0562039c682402f800e00bc04682b1007a00245208e9f0cfe041a01ec02f011a0ac47ff9395007a1dec3bc858d020d00f600382b1272a48547ff8fb9008a09e40b9808d005e0ac49d88fff272a3a7c0228735009a485413c92c7073217cc636803d076621440348e25195633e46ec8f29047a04fc0f7804b017901a618482b919e901361588d2d0cd652ba01ec0450e6a00f2022c2b1272a09a4017808d206e0c3c0ec94f9048500f630382690d961bdc158824d002a4e643a981af1fb64ec490a8da7272a3ee4017815b011a07241d282db155e080a017c08d056200bc04a938b001100be00382b1007a4e5466c8fff1ad209a40178d8d011a3a7c2378a1d069a052a01ec02f1d4235ec06c8037000e0224ae6402f811a0ac400b80111d3e00bc004803d008a38246b3403d802e3a7c75082b110663364ae68d970c46201c7ff808918ea313c6b480a51ac611bc9e2823d0d7e215c42988bb0f760d146b48e9f0be2) (ReplayFast.packedGroup 5 0x5bcc01280410496000c009873112862874c7381b531d100c6012872b005b000c0204025adca0094326802d0052535a016d5f31c850096af9990d2be61412011d0b129ae018c129401f8052542a007c01f0462001cc8c8021011a55bc1c1801f025a00bc00781550312035ca60838f114e01040bf88010fd205641ba802511fe01fa007c007011a55bc00f800f005a00c402f857b004500c601685573232001c010808d2ade0e0c00f800f005e083c108805f1c6a00c2016c00732320234ab7801f025a003c0168035182e288c03681ea806b09a43a8805f2d4215dc011c5ab11563fbc08f8023023900b6c8c8007011a55bc00f812d001e00bc108820f00420e0c134802d0ea2017cb508577006316ac45488a70ff2200495c8a55139e14043fd402d982e288c3d6806d235e0d24020402380da07c200fd919000e01dc00f807d17d9007e020801f000e3d14721401f800e289419d800700ee007c60180f5180a008c0ed8c1b001e01b40b091ef06a648fc3f383c70ff249440cc81831825007e0038f4500ee003c512806d1c860d4c0118041005e2c74c8c8021071e2f74aec80c51826096c0c1801e8047001c0178b1d323202bc542401f8fee075a007c00f000e2b7a007c00f011a293a007c023003e07140074023803e0e0c2d3812d005a00c401d401f811a00b401185a7025a00ec00f8031805a0ac4488891303162b8414a8ab703860612016c02f1561008e1c7808d003f2b3c570818b0f5a293c00ec1a91f0e017a00dd53513d500560b2800d809600bc006800713e5003604685a700fe12f414f80e71a82003400a867f14aa27c42ec858922da279c453880110e2006c4fa801d085211d41d4801f0b2e352200fc12d13da16342b1803f08ed006e52a85a7025a0dd401083830f1a068a00ac07f01ce0a7c2d3812d1a9900362d3807f097a039c14f8d4101160fc411787ad0af6500c45288a71156225c4388fef117a003452a8901120619fc0848ff50d6a047423c85ef005a1e4c34a8693041e03bc07880150abd003603f9403114e21c440088a5112e0a7c2bd92650b4e12f40738d4101160fc43d681ab11e24e3c1c1800d0cfe241c48289e7004227d400e8429116e11d4286801a803b19fc2d3807f097a039c14f8d41011601841178fbf078e0f5402789ee803719e433e81ab2806229444b88a911d215ec3d684bd08aa00cc1da8561116e21443a38ccb116620d418a86290e4100362d3800c80330024144401589c621441da84e109be4362006c12d1d3d002e0008007806a008c2da8eaf00461ec4005801d000e09a43b0801b0061001e00f8019003a363400680230016))) (q (ReplayFast.packedGroup 4 0xfc41368e671bc635cc30680331dae005400e4003800200bc00280030c9a420a001ce43000201040028025005e626458880030e1e331c004827d02a100167218001005e030cc4c4003803600060038001000a004c001800f0032001c04680228033390c009c021000b004c061800500320aca002c01304d213a474f8005005201041f88027003d00160098269001213a40148019000a4d942138bf5000e00aa00cc01304d213a4281802907e23d8c00780090039004e01680130676006412784e900120014a27869903b24354418884d008a108c21383c7093a599405484c90056535a013c00506760ac402a8ea11af60c4c15e8cd9004e35a2009c02d06760064020952f00263f8a00cc019001d007e71c8d8d000a007c74f82b11c9635ec15e97631bf900b610e8e430a0613a4014800906ba3a7c1f89627003900a6014805e805700acc74401384aa004a015c1e300c1008639a80250dca00b200ece9d1922399c13c80cb00f6378a009c00716c200841c1815f16c6004c3d68393071e297c00e8b5480432d840108dd3008200c40af8b650f5627f4a478657115222945a887f910e6023452f802b055652fc951817b16be2d5c38c8b63209628fc5ad403182be12ec2628b66802700bc57e4003a2a6193432390930c82193432382350062) (q (ReplayFast.packedGroup 2 0x40208003000a0d5c18c8fff04f20024003800d1cce378c6b98c9102ca1122003c00100063ffc005800904f20fc400b8e9f0bd6399c6f18d73192201ecbb7400580023ffc004800304f2005c136800504ca3a7438e8e671bc63244c6791f6800b3a7438e80010082000c00b8e9f0bd63ffc13c80090016) (ReplayFast.packedGroup 0 0x1e000400188070002010400180111d3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35644 : (runProg 6 (evenMask 217) (s35644,get4 s35644 0) p35644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h88 h90 h96 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z721,(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z721,Z721⟩,⟨Z1831,(R (R Z5725 u32 32) u96 96),Z1831,Z1831⟩,⟨(R u113 Z2573 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z174,Z3697,Z174,Z174⟩,⟨Z1005,(R (R Z5142 u32 32) u96 96),Z1005,Z1005⟩,⟨(R Z2002 u47 47),Z6747,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R Z2774 u62 62),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4049 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R (R (R Z5329 u32 32) u90 90) u96 96),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2135,(R (R Z6952 u24 24) u88 88),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z7672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4797,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5532 u32 32) u90 90) u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2355,Z7100,Z2355,Z2355⟩,⟨(R u126 Z3225 126),(R (R Z7809 u44 44) u108 108),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R Z5005 u32 32) u76 76) u96 96),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1867,(R Z5754 u102 102),Z1867,Z1867⟩,⟨(R u113 Z2635 113),Z7472,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3747,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1063,Z5173,Z1063,Z1063⟩,⟨Z2032,Z6820,Z2032,Z2032⟩,⟨(R u127 Z2849 127),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4328 u32 32) u96 96),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1366 u31 31),(R (R Z5371 u32 32) u96 96),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2169,Z6984,Z2169,Z2169⟩,⟨Z3093,(R (R Z7713 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4852 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5553 u90 90) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u126 Z2390 126),(R (R Z7132 u44 44) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u127 Z3254 127),(R (R Z7836 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z903 82),(R (R Z5039 u76 76) u120 120),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1918 u102 102),(R Z5800 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2681,(R (R Z7506 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z261,Z3794,Z261,Z261⟩,⟨(R u82 Z1109 82),(R (R (R Z5224 u32 32) u90 90) u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2048,Z6859,Z2048,Z2048⟩,⟨(R u49 Z2929 49),(R (R Z7607 u44 44) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4540 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1398,(R Z5418 u90 90),Z1398,Z1398⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7017 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3122 u108 108),Z7747,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4880 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1761 u102 102),(R (R Z5601 u32 32) u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2509 49),Z7160,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3647,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z961,Z5094,Z961,Z961⟩,⟨Z1936,Z5848,Z1936,Z1936⟩,⟨(R u49 Z2719 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3847,Z290,Z290⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z5265 u32 32) u96 96) u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2090,Z6893,Z2090,Z2090⟩,⟨(R Z2988 u62 62),Z7645,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z471,(R (R Z4757 u32 32) u96 96),Z471,Z471⟩,⟨Z1452,(R (R Z5460 u32 32) u96 96),Z1452,Z1452⟩,⟨(R Z2319 u47 47),(R (R Z7068 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u126 Z3209 126),Z7766,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z705,(R Z4919 u76 76),Z705,Z705⟩,⟨Z1809,(R (R Z5661 u32 32) u96 96),Z1809,Z1809⟩,⟨(R u113 Z2534 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3458,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R (R Z4972 u76 76) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1843 u44 44),(R (R Z5732 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7407 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨Z183,Z3708,Z183,Z183⟩,⟨(R Z1021 u88 88),(R (R Z5146 u32 32) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2009,(R (R Z6795 u24 24) u88 88),Z2009,Z2009⟩,⟨(R Z2779 u62 62),(R (R Z7546 u24 24) u88 88),(R Z2779 u62 62),(R Z2779 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R Z5336 u90 90),Z1294,Z1294⟩,⟨Z2143,(R (R Z6956 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R (R Z7680 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1508,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1508,Z1508⟩,⟨Z2363,Z7110,Z2363,Z2363⟩,⟨(R u126 Z3229 126),Z7815,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z5764,Z1871,Z1871⟩,⟨Z2652,(R (R Z7492 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1071 u81 81),(R Z5180 u120 120),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2036,Z6827,Z2036,Z2036⟩,⟨Z2860,(R (R Z7564 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨Z390,(R (R Z4428 u32 32) u96 96),Z390,Z390⟩,⟨Z1375,(R Z5379 u120 120),Z1375,Z1375⟩,⟨Z2179,Z6993,Z2179,Z2179⟩,⟨(R Z3097 u44 44),(R (R Z7724 u44 44) u108 108),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1712,(R Z5561 u90 90),Z1712,Z1712⟩,⟨(R (R Z2475 u44 44) u47 47),Z7136,(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,⟨(R u63 Z3269 63),(R (R Z7843 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u82 (R Z913 u81 81) 82),Z5057,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z1923,(R Z5807 u102 102),Z1923,Z1923⟩,⟨Z2688,(R (R Z7510 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z267,Z3811,Z267,Z267⟩,⟨(R u82 Z1120 82),(R Z5230 u90 90),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2061,(R (R Z6869 u44 44) u108 108),Z2061,Z2061⟩,⟨(R u113 Z2946 113),(R (R Z7618 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4737 u76 76) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R (R Z5422 u90 90) u102 102),Z1408,Z1408⟩,⟨Z2231,(R (R Z7027 u44 44) u108 108),Z2231,Z2231⟩,⟨(R u63 Z3138 63),Z7752,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z689,(R Z4906 u76 76),Z689,Z689⟩,⟨Z1770,(R (R Z5606 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u49 Z2514 49),(R (R Z7165 u44 44) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3335⟩⟩,⟨⟨⟨Z146,Z3661,Z146,Z146⟩,⟨(R Z967 u81 81),(R Z5105 u90 90),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1940,(R (R Z6717 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u113 Z2733 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3860,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,(R Z5279 u102 102),Z1235,Z1235⟩,⟨Z2110,Z6899,Z2110,Z2110⟩,⟨(R u126 Z2992 126),Z7650,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨Z483,Z4768,Z483,Z483⟩,⟨(R Z1470 u31 31),Z5490,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2329,(R (R Z7085 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u126 Z3213 126),(R (R Z7777 u44 44) u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z709,(R (R Z4938 u76 76) u90 90),Z709,Z709⟩,⟨Z1813,(R (R Z5709 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2541,(R (R Z7318 u24 24) u88 88),Z2541,Z2541⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1850,(R (R Z5736 u32 32) u96 96),Z1850,Z1850⟩,⟨(R u49 Z2610 49),Z7416,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3719,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1046,(R Z5158 u102 102),Z1046,Z1046⟩,⟨Z2019,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z2019,Z2019⟩,⟨Z2806,(R (R Z7550 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z353,(R (R Z4209 u32 32) u96 96),Z353,Z353⟩,⟨Z1301,(R (R Z5363 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2153,Z6971,Z2153,Z2153⟩,⟨(R u127 Z3056 127),Z7687,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4819 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u126 Z1536 126),(R (R (R Z5540 u32 32) u90 90) u96 96),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2375,Z7115,Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R (R Z7823 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R (R Z5018 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1885,(R Z5789 u102 102),Z1885,Z1885⟩,⟨Z2664,(R (R Z7497 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R (R Z5197 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2040,Z6842,Z2040,Z2040⟩,⟨Z2880,Z7571,Z2880,Z2880⟩⟩,⟨⟨(R Z400 u88 88),(R (R (R Z4519 u32 32) u96 96) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1388 u95 95),(R Z5386 u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2183 u108 108),Z6999,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3108,Z7734,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z645 79),(R Z4865 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1734,(R Z5568 u90 90),Z1734,Z1734⟩,⟨(R (R Z2479 u44 44) u47 47),Z7148,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7848 u44 44) u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3632,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,(R Z5064 u102 102),Z940,Z940⟩,⟨Z1928,Z5819,Z1928,Z1928⟩,⟨(R Z2695 u120 120),(R (R Z7514 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z272,Z3826,Z272,Z272⟩,⟨Z1129,Z5251,Z1129,Z1129⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z6876 u44 44) u108 108),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),Z7633,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4742 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,(R (R Z5432 u32 32) u96 96),Z1429,Z1429⟩,⟨(R (R Z2238 u108 108) u111 111),Z7032,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7758,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨Z693,(R Z4911 u76 76),Z693,Z693⟩,⟨Z1788,(R Z5650 u120 120),Z1788,Z1788⟩,⟨(R u49 Z2524 49),Z7170,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3355⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨Z979,(R Z5111 u90 90),Z979,Z979⟩,⟨Z1944,Z6728,Z1944,Z1944⟩,⟨(R u113 Z2744 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1273,Z5288,Z1273,Z1273⟩,⟨Z2116,Z6939,Z2116,Z2116⟩,⟨(R u126 Z3003 126),(R (R Z7662 u44 44) u108 108),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4780,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1480,(R Z5516 u90 90),Z1480,Z1480⟩,⟨(R Z2344 u111 111),(R (R Z7089 u24 24) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u126 Z3217 126),(R (R Z7789 u44 44) u108 108),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z713,(R Z4947 u76 76),Z713,Z713⟩,⟨Z1818,(R (R Z5715 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u49 Z2546 49),Z7361,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R (R Z4999 u76 76) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1860,(R (R Z5745 u32 32) u96 96),Z1860,Z1860⟩,⟨(R u113 Z2624 113),(R (R Z7439 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3735,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1053,(R (R Z5162 u102 102) u120 120),Z1053,Z1053⟩,⟨(R Z2028 u111 111),(R (R Z6805 u24 24) u88 88),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u63 Z2815 63),(R (R Z7556 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z375,(R Z4259 u90 90),Z375,Z375⟩,⟨Z1341,(R (R Z5367 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2159 u44 44),(R (R Z6977 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3063 127),Z7695,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z586,(R (R Z4827 u32 32) u96 96),Z586,Z586⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5547 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2381,Z7127,Z2381,Z2381⟩,⟨(R u127 Z3248 127),Z7827,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3560,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5794 u102 102),Z1911,Z1911⟩,⟨Z2670,(R (R Z7502 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨Z1096,Z5214,Z1096,Z1096⟩,⟨Z2044,Z6849,Z2044,Z2044⟩,⟨(R Z2885 u24 24),Z7589,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4527 u32 32) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1393 u95 95),(R Z5394 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2187,(R (R Z7011 u44 44) u108 108),Z2187,Z2187⟩,⟨(R Z3118 u108 108),Z7742,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4872 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1752,(R (R Z5578 u90 90) u120 120),Z1752,Z1752⟩,⟨(R (R Z2502 u108 108) u111 111),Z7156,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3639,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z950,Z5081,Z950,Z950⟩,⟨Z1932,Z5833,Z1932,Z1932⟩,⟨Z2700,(R (R Z7519 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨Z281,Z3831,Z281,Z281⟩,⟨Z1168,(R (R Z5260 u32 32) u96 96),Z1168,Z1168⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6887 u24 24) u88 88),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2965,Z7640,Z2965,Z2965⟩⟩,⟨⟨Z455,(R (R Z4748 u76 76) u120 120),Z455,Z455⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5455 u32 32) u96 96) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2300,Z7058,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R Z7762 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,(R Z4915 u76 76),Z697,Z697⟩,⟨Z1798,(R (R Z5656 u32 32) u96 96),Z1798,Z1798⟩,⟨(R u113 Z2528 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3373⟩⟩,⟨⟨⟨Z165,Z3686,Z165,Z165⟩,⟨(R u82 Z998 82),(R (R Z5138 u32 32) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1950,Z6738,Z1950,Z1950⟩,⟨Z2756,(R (R Z7536 u24 24) u88 88),Z2756,Z2756⟩⟩,⟨⟨(R u15 Z318 15),Z3881,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z5308,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2130,(R (R Z6948 u24 24) u88 88),Z2130,Z2130⟩,⟨Z3018,(R (R Z7668 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4789,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1494 u95 95),(R (R Z5523 u90 90) u102 102),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2349,(R (R Z7093 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u126 Z3221 126),Z7801,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z717,(R Z4953 u76 76),Z717,Z717⟩,⟨Z1824,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1824,Z1824⟩,⟨(R u113 Z2569 113),Z7387,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z722,(R (R Z4969 u76 76) u90 90),Z722,Z722⟩,⟨Z1834,(R (R Z5728 u32 32) u96 96),Z1834,Z1834⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7402 u24 24) u88 88),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨Z177,Z3701,Z177,Z177⟩,⟨(R u82 Z1010 82),(R (R Z5143 u32 32) u96 96),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2004,(R (R Z6779 u24 24) u88 88),Z2004,Z2004⟩,⟨Z2776,(R (R Z7542 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z335 79),(R Z4051 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1289,(R (R Z5331 u90 90) u102 102),Z1289,Z1289⟩,⟨Z2136,(R (R Z6953 u24 24) u88 88),Z2136,Z2136⟩,⟨(R u63 Z3031 63),(R (R Z7673 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4799 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1500,Z1500⟩,⟨Z2357,(R (R Z7102 u44 44) u108 108),Z2357,Z2357⟩,⟨(R u126 Z3226 126),(R (R Z7810 u44 44) u108 108),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z758,(R (R (R Z5007 u32 32) u76 76) u96 96),Z758,Z758⟩,⟨(R Z1868 u108 108),(R Z5757 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2636 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,Z5174,Z1064,Z1064⟩,⟨Z2033,Z6822,Z2033,Z2033⟩,⟨(R u127 Z2850 127),(R (R Z7561 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z380,(R (R (R Z4377 u32 32) u90 90) u96 96),Z380,Z380⟩,⟨Z1369,(R Z5373 u102 102),Z1369,Z1369⟩,⟨Z2170,Z6985,Z2170,Z2170⟩,⟨(R Z3094 u44 44),Z7714,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4853 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5554 u90 90) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u126 Z2393 126),Z7133,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u127 Z3257 127),Z7837,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3579,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z906 82),(R Z5040 u76 76),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R Z1919 u102 102),(R Z5802 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2682,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2682,Z2682⟩⟩,⟨⟨Z262,Z3797,Z262,Z262⟩,⟨Z1110,(R Z5225 u90 90),Z1110,Z1110⟩,⟨Z2049,(R (R Z6864 u44 44) u108 108),Z2049,Z2049⟩,⟨(R u49 Z2932 49),(R (R Z7613 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1402,(R Z5419 u90 90),Z1402,Z1402⟩,⟨(R (R Z2214 u44 44) u47 47),Z7018,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3123 u108 108),(R (R Z7749 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z669,(R Z4898 u120 120),Z669,Z669⟩,⟨Z1762,(R (R Z5603 u32 32) u96 96),Z1762,Z1762⟩,⟨(R u49 Z2510 49),Z7162,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3649,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z964 u81 81),Z5096,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1937,(R Z5850 u120 120),Z1937,Z1937⟩,⟨(R u113 Z2727 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3848,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5266 u32 32) u96 96),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2102,(R (R Z6896 u44 44) u108 108),Z2102,Z2102⟩,⟨Z2989,(R (R Z7647 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨Z1454,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1454,Z1454⟩,⟨Z2326,(R (R Z7082 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u126 Z3210 126),Z7767,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z706,(R (R (R Z4926 u32 32) u76 76) u96 96),Z706,Z706⟩,⟨Z1810,Z5665,Z1810,Z1810⟩,⟨(R u113 Z2535 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3460,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R (R Z4974 u76 76) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1845,(R (R Z5733 u32 32) u96 96),Z1845,Z1845⟩,⟨(R u49 Z2597 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z186,Z3710,Z186,Z186⟩,⟨Z1023,(R Z5148 u102 102),Z1023,Z1023⟩,⟨Z2010,(R (R Z6796 u24 24) u88 88),Z2010,Z2010⟩,⟨(R u126 Z2788 126),(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R (R Z5337 u90 90) u120 120),Z1295,Z1295⟩,⟨Z2144,(R (R Z6957 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3049 127),(R (R Z7681 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4816 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1517,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1517,Z1517⟩,⟨Z2366,Z7112,Z2366,Z2366⟩,⟨(R u63 Z3232 63),Z7817,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R (R Z5012 u76 76) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,(R Z5771 u120 120),Z1873,Z1873⟩,⟨Z2653,(R (R Z7494 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R u65 Z227 65),Z3761,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1072 u81 81),Z5183,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2037,(R (R Z6834 u44 44) u108 108),Z2037,Z2037⟩,⟨Z2870,(R (R Z7565 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z392,(R (R Z4472 u32 32) u96 96),Z392,Z392⟩,⟨Z1376,(R Z5382 u102 102),Z1376,Z1376⟩,⟨Z2180,Z6994,Z2180,Z2180⟩,⟨Z3099,(R (R Z7725 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4857 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1723,(R Z5562 u90 90),Z1723,Z1723⟩,⟨(R (R Z2476 u44 44) u47 47),Z7143,(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,⟨(R u63 Z3270 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5059 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z1925,(R (R Z5811 u102 102) u120 120),Z1925,Z1925⟩,⟨Z2689,(R (R Z7511 u24 24) u88 88),Z2689,Z2689⟩⟩,⟨⟨Z269,Z3813,Z269,Z269⟩,⟨(R u82 Z1121 82),(R Z5231 u90 90),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2063,Z6873,Z2063,Z2063⟩,⟨(R u113 Z2947 113),(R (R Z7623 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4739 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5423 u90 90),Z1409,Z1409⟩,⟨Z2235,(R (R Z7028 u44 44) u108 108),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R (R Z4907 u76 76) u90 90),Z690,Z690⟩,⟨Z1771,(R Z5608 u102 102),Z1771,Z1771⟩,⟨(R u49 Z2515 49),(R (R Z7166 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3341⟩⟩,⟨⟨⟨Z152,Z3663,Z152,Z152⟩,⟨(R Z969 u81 81),(R (R Z5106 u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1941,Z6719,Z1941,Z1941⟩,⟨(R u113 Z2738 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3861,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1236,(R Z5281 u102 102),Z1236,Z1236⟩,⟨Z2112,(R (R Z6918 u24 24) u88 88),Z2112,Z2112⟩,⟨Z2994,Z7651,Z2994,Z2994⟩⟩,⟨⟨Z484,(R Z4770 u90 90),Z484,Z484⟩,⟨(R Z1471 u31 31),(R (R (R Z5510 u32 32) u90 90) u96 96),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2330,(R (R Z7086 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u126 Z3214 126),Z7779,(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z710,(R (R (R Z4941 u32 32) u76 76) u96 96),Z710,Z710⟩,⟨Z1814,(R (R Z5710 u32 32) u96 96),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R (R Z7338 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z4988 u76 76) u120 120),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1851,(R (R Z5739 u32 32) u96 96),Z1851,Z1851⟩,⟨(R u113 Z2621 113),(R (R Z7418 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3721,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1048,(R Z5159 u102 102),Z1048,Z1048⟩,⟨(R Z2024 u111 111),(R (R Z6802 u24 24) u88 88),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u63 Z2808 63),(R (R Z7551 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,(R (R Z4211 u32 32) u96 96),Z354,Z354⟩,⟨Z1304,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1304,Z1304⟩,⟨Z2154,Z6972,Z2154,Z2154⟩,⟨(R u127 Z3057 127),Z7689,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4821 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u126 Z1546 126),(R (R Z5542 u90 90) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2377 126),Z7117,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3238 63),(R (R Z7824 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3553,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R (R Z5021 u76 76) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1892,(R Z5790 u102 102),Z1892,Z1892⟩,⟨Z2665,(R (R Z7498 u24 24) u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1084,(R Z5199 u102 102),Z1084,Z1084⟩,⟨Z2041,(R (R Z6843 u44 44) u108 108),Z2041,Z2041⟩,⟨(R Z2882 u24 24),Z7577,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z401,(R (R (R Z4520 u32 32) u96 96) u102 102),Z401,Z401⟩,⟨(R Z1389 u95 95),(R (R Z5387 u102 102) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2184 u108 108),Z7000,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3110,(R (R Z7736 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z646 79),(R Z4868 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1735,(R (R Z5569 u90 90) u120 120),Z1735,Z1735⟩,⟨Z2494,Z7150,Z2494,Z2494⟩,⟨(R u127 Z3296 127),Z7850,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3633,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R Z5074 u90 90),Z941,Z941⟩,⟨Z1929,(R Z5820 u120 120),Z1929,Z1929⟩,⟨(R Z2696 u120 120),(R (R Z7515 u24 24) u88 88),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z273,Z3828,Z273,Z273⟩,⟨(R (R Z1153 u24 24) u31 31),Z5254,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z6877 u44 44) u108 108),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z7636,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4743 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5441,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2240 u108 108) u111 111),Z7034,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7759 u44 44) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨Z694,(R (R Z4912 u76 76) u102 102),Z694,Z694⟩,⟨Z1789,(R (R Z5653 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u113 Z2525 113),Z7171,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3357⟩⟩,⟨⟨⟨Z161,Z3680,Z161,Z161⟩,⟨Z980,(R (R Z5112 u90 90) u120 120),Z980,Z980⟩,⟨Z1945,Z6730,Z1945,Z1945⟩,⟨(R u113 Z2745 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,Z5296,Z1274,Z1274⟩,⟨Z2121,(R (R Z6941 u44 44) u108 108),Z2121,Z2121⟩,⟨Z3005,Z7663,Z3005,Z3005⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4781 u120 120),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,(R (R Z5518 u90 90) u120 120),Z1481,Z1481⟩,⟨(R Z2345 u111 111),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u126 Z3218 126),(R (R Z7790 u44 44) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z714,(R Z4948 u76 76),Z714,Z714⟩,⟨Z1819,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2547 49),(R (R Z7365 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1863,(R (R (R Z5747 u32 32) u96 96) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2632 113),Z7445,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3738,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1057,(R Z5163 u102 102),Z1057,Z1057⟩,⟨(R Z2029 u111 111),(R (R Z6813 u44 44) u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z2826 63),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4269 u32 32) u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1343,(R (R Z5368 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2162 u44 44),Z6978,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3068,(R (R Z7700 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4838 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5548 u90 90) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u126 Z2384 126),Z7129,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3249 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3561,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5032 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5797 u102 102),Z1912,Z1912⟩,⟨Z2671,(R (R Z7503 u24 24) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z249,Z3773,Z249,Z249⟩,⟨(R (R Z1097 u18 18) u24 24),Z5218,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2045,(R (R Z6851 u44 44) u108 108),Z2045,Z2045⟩,⟨Z2912,Z7590,Z2912,Z2912⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4528 u32 32) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1394,Z5401,Z1394,Z1394⟩,⟨(R Z2188 u108 108),Z7012,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3119,(R (R Z7743 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4873 u102 102) u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1753,(R (R Z5581 u90 90) u120 120),Z1753,Z1753⟩,⟨(R (R Z2503 u108 108) u111 111),Z7157,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z951,Z5084,Z951,Z951⟩,⟨Z1933,(R Z5835 u120 120),Z1933,Z1933⟩,⟨(R u49 Z2701 49),(R (R Z7520 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z284,Z3832,Z284,Z284⟩,⟨Z1171,(R (R Z5261 u32 32) u96 96),Z1171,Z1171⟩,⟨Z2083,Z6889,Z2083,Z2083⟩,⟨Z2981,Z7642,Z2981,Z2981⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5456 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2312,Z7062,Z2312,Z2312⟩,⟨(R u127 Z3165 127),Z7763,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,(R Z4916 u76 76),Z702,Z702⟩,⟨Z1799,(R (R Z5657 u32 32) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2530 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3375⟩⟩,⟨⟨⟨Z166,Z3688,Z166,Z166⟩,⟨(R u82 Z999 82),(R (R (R Z5139 u32 32) u96 96) u102 102),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1977,Z6742,Z1977,Z1977⟩,⟨Z2757,(R (R Z7537 u24 24) u88 88),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5310 u120 120),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2131,(R (R Z6949 u24 24) u88 88),Z2131,Z2131⟩,⟨(R u63 Z3019 63),Z7669,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z512,(R Z4790 u102 102),Z512,Z512⟩,⟨(R Z1495 u95 95),(R Z5525 u90 90),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2350,(R (R Z7094 u24 24) u88 88),Z2350,Z2350⟩,⟨(R u126 Z3222 126),(R (R Z7803 u44 44) u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z718,(R Z4954 u76 76),Z718,Z718⟩,⟨Z1825,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2570 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z723,(R (R (R Z4970 u76 76) u90 90) u102 102),Z723,Z723⟩,⟨Z1837,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2575 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z179,Z3703,Z179,Z179⟩,⟨(R u82 Z1011 82),(R (R Z5144 u32 32) u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2006,(R (R Z6793 u24 24) u88 88),Z2006,Z2006⟩,⟨(R Z2777 u62 62),(R (R Z7543 u24 24) u88 88),(R Z2777 u62 62),(R Z2777 u62 62)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4057 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1291,(R Z5333 u90 90),Z1291,Z1291⟩,⟨Z2141,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2141,Z2141⟩,⟨(R u63 Z3035 63),(R (R Z7678 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4802 u32 32) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1505,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1505,Z1505⟩,⟨Z2359,Z7107,Z2359,Z2359⟩,⟨(R u126 Z3227 126),(R (R Z7811 u44 44) u108 108),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3524,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u15 Z759 15),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1869 u108 108),(R (R Z5758 u102 102) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2645,(R (R Z7490 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,(R Z5175 u120 120),Z1069,Z1069⟩,⟨Z2034,(R (R Z6824 u44 44) u108 108),Z2034,Z2034⟩,⟨(R u127 Z2852 127),(R (R Z7562 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z383,(R (R (R Z4379 u32 32) u90 90) u96 96),Z383,Z383⟩,⟨Z1370,Z5375,Z1370,Z1370⟩,⟨Z2171,(R (R Z6987 u44 44) u108 108),Z2171,Z2171⟩,⟨(R Z3095 u44 44),Z7716,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4854 u32 32) u96 96),Z618,Z618⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5555 u90 90) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2396 u102 102),Z7134,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),Z7839,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5051 u76 76) u120 120),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R Z1920 u102 102),(R Z5803 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2683,(R (R Z7508 u24 24) u88 88),Z2683,Z2683⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨Z1112,(R (R Z5226 u90 90) u102 102),Z1112,Z1112⟩,⟨Z2050,Z6865,Z2050,Z2050⟩,⟨(R u113 Z2940 113),Z7614,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4548 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1403,Z1403⟩,⟨Z2229,Z7020,Z2229,Z2229⟩,⟨Z3124,Z7750,Z3124,Z3124⟩⟩,⟨⟨Z671,(R Z4901 u120 120),Z671,Z671⟩,⟨(R Z1763 u102 102),(R (R Z5604 u32 32) u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2511 49),(R (R Z7163 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3327⟩⟩,⟨⟨⟨Z139,Z3651,Z139,Z139⟩,⟨(R Z965 u81 81),Z5100,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1938,(R Z5869 u120 120),Z1938,Z1938⟩,⟨(R u113 Z2731 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3854,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5268 u102 102),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2107,Z6897,Z2107,Z2107⟩,⟨(R Z2990 u62 62),Z7648,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z475,Z4761,Z475,Z475⟩,⟨Z1455,(R (R Z5462 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2327,(R (R Z7083 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u126 Z3211 126),Z7768,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z707,(R (R Z4928 u76 76) u102 102),Z707,Z707⟩,⟨Z1811,Z5689,Z1811,Z1811⟩,⟨(R u113 Z2537 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3462,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z4975 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1847,(R (R Z5734 u32 32) u96 96),Z1847,Z1847⟩,⟨(R u49 Z2598 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3716,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1025,Z5150,Z1025,Z1025⟩,⟨Z2013,(R (R Z6797 u24 24) u88 88),Z2013,Z2013⟩,⟨(R u126 Z2797 126),(R (R Z7548 u24 24) u88 88),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R (R Z5341 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2145,(R (R Z6958 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z7683,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4817 u90 90) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1534,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1534,Z1534⟩,⟨(R Z2373 u62 62),(R (R Z7113 u44 44) u108 108),(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u63 Z3233 63),(R (R Z7818 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R Z5014 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1879,Z5772,Z1879,Z1879⟩,⟨Z2654,(R (R Z7495 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1074 u81 81),(R Z5194 u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2038,Z6839,Z2038,Z2038⟩,⟨Z2871,(R (R Z7566 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z394,(R (R Z4516 u32 32) u96 96),Z394,Z394⟩,⟨Z1377,(R Z5383 u102 102),Z1377,Z1377⟩,⟨Z2181,(R (R Z6996 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3101,(R (R Z7726 u44 44) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z630 15),(R Z4859 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1724,(R (R Z5563 u90 90) u120 120),Z1724,Z1724⟩,⟨(R (R Z2477 u44 44) u47 47),Z7145,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u63 Z3272 63),(R (R Z7845 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5061,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨Z1926,(R Z5812 u102 102),Z1926,Z1926⟩,⟨Z2693,(R (R Z7512 u24 24) u88 88),Z2693,Z2693⟩⟩,⟨⟨Z270,Z3817,Z270,Z270⟩,⟨Z1122,(R (R Z5236 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2065,(R (R Z6874 u44 44) u108 108),Z2065,Z2065⟩,⟨(R u113 Z2952 113),(R (R Z7624 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,(R Z5424 u90 90),Z1410,Z1410⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7029 u44 44) u108 108),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨(R u127 (R u126 Z3151 126) 127),Z7755,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z691,(R Z4909 u76 76),Z691,Z691⟩,⟨Z1772,(R Z5623 u102 102),Z1772,Z1772⟩,⟨(R u49 Z2517 49),Z7168,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3351⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨Z970,(R Z5108 u90 90),Z970,Z970⟩,⟨Z1942,Z6721,Z1942,Z1942⟩,⟨(R u113 Z2739 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨Z1259,(R (R Z5282 u102 102) u120 120),Z1259,Z1259⟩,⟨Z2113,(R (R Z6927 u44 44) u108 108),Z2113,Z2113⟩,⟨(R u126 Z2997 126),(R (R Z7655 u44 44) u108 108),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z492,(R (R Z4773 u32 32) u96 96),Z492,Z492⟩,⟨Z1478,(R (R Z5512 u90 90) u102 102),Z1478,Z1478⟩,⟨(R Z2342 u111 111),(R (R Z7087 u24 24) u88 88),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3215 126),(R (R Z7782 u44 44) u108 108),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z711,(R Z4945 u76 76),Z711,Z711⟩,⟨Z1815,(R (R Z5713 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u49 Z2543 49),Z7355,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1856,(R (R Z5743 u32 32) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2622 113),Z7423,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3724,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1051,(R Z5160 u102 102),Z1051,Z1051⟩,⟨(R Z2025 u111 111),(R (R Z6803 u24 24) u88 88),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u63 Z2811 63),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,(R (R Z4212 u32 32) u96 96),Z366,Z366⟩,⟨Z1307,(R (R Z5365 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2155,Z6974,Z2155,Z2155⟩,⟨(R u127 Z3061 127),Z7690,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R Z4822 u90 90),Z567,Z567⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5543 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2378,Z7121,Z2378,Z2378⟩,⟨(R u63 Z3241 63),(R (R Z7825 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3557,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R (R Z5022 u76 76) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1894,(R Z5792 u102 102),Z1894,Z1894⟩,⟨Z2666,(R (R Z7499 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z239 65),Z3767,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1085,(R Z5208 u90 90),Z1085,Z1085⟩,⟨Z2042,Z6845,Z2042,Z2042⟩,⟨(R Z2883 u24 24),Z7581,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4524 u32 32) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1390 u95 95),(R Z5388 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2185 u108 108),(R (R Z7004 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3112,Z7738,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),(R Z4869 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1736,(R (R Z5574 u90 90) u120 120),Z1736,Z1736⟩,⟨Z2495,Z7152,Z2495,Z2495⟩,⟨Z3317,Z7852,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3635,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z948,(R (R Z5077 u32 32) u96 96),Z948,Z948⟩,⟨Z1930,(R Z5825 u120 120),Z1930,Z1930⟩,⟨(R Z2698 u120 120),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z275,Z3829,Z275,Z275⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5258 u32 32) u96 96),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6881,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2958 113),(R (R Z7638 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4744 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5443 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2241 u111 111),Z7036,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3162 127),(R (R Z7760 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z695,(R Z4913 u76 76),Z695,Z695⟩,⟨Z1796,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1796,Z1796⟩,⟨(R u113 Z2526 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3359⟩⟩,⟨⟨⟨Z163,Z3682,Z163,Z163⟩,⟨Z990,(R (R Z5116 u32 32) u96 96),Z990,Z990⟩,⟨Z1946,(R (R Z6734 u24 24) u88 88),Z1946,Z1946⟩,⟨Z2750,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5303,Z1277,Z1277⟩,⟨Z2125,(R (R Z6946 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u126 Z3008 126),Z7665,(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4785 u90 90),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1490,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1490,Z1490⟩,⟨(R Z2347 u111 111),(R (R Z7091 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3219 126),(R (R Z7798 u44 44) u108 108),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z715,(R Z4950 u76 76),Z715,Z715⟩,⟨Z1821,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2549 49),(R (R Z7372 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1865 u108 108),(R (R Z5748 u32 32) u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2633 113),Z7464,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1058,Z5166,Z1058,Z1058⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4271 u32 32) u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1355,(R (R Z5369 u32 32) u96 96),Z1355,Z1355⟩,⟨Z2167,Z6980,Z2167,Z2167⟩,⟨Z3071,(R (R Z7707 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4849 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5551 u90 90) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u126 Z2386 126),Z7130,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u127 Z3250 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5033 u76 76) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R Z5798 u102 102),Z1913,Z1913⟩,⟨Z2672,(R (R Z7504 u24 24) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z250,Z3774,Z250,Z250⟩,⟨(R u82 Z1107 82),(R Z5222 u90 90),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2046,Z6853,Z2046,Z2046⟩,⟨(R u49 Z2920 49),(R (R Z7592 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,(R (R Z4532 u32 32) u96 96),Z406,Z406⟩,⟨Z1396,Z5408,Z1396,Z1396⟩,⟨Z2189,Z7014,Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z7744,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4874 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1759 u102 102),(R (R Z5598 u32 32) u96 96),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2504 u111 111),(R (R Z7158 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z952,(R Z5088 u90 90),Z952,Z952⟩,⟨Z1934,Z5841,Z1934,Z1934⟩,⟨(R u49 Z2706 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z285,Z3842,Z285,Z285⟩,⟨Z1174,(R (R Z5263 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2084,Z6891,Z2084,Z2084⟩,⟨(R Z2986 u62 62),Z7643,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z460,Z4751,Z460,Z460⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5457 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2317 u47 47),(R (R Z7063 u44 44) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3166 127),Z7764,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,(R Z4917 u76 76),Z703,Z703⟩,⟨Z1800,(R (R Z5659 u32 32) u96 96),Z1800,Z1800⟩,⟨(R u113 Z2531 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3376⟩⟩,⟨⟨⟨Z167,Z3690,Z167,Z167⟩,⟨(R u82 Z1000 82),(R (R Z5140 u32 32) u96 96),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1978,(R (R Z6743 u44 44) u108 108),Z1978,Z1978⟩,⟨Z2765,(R (R Z7538 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z3930 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5316 u32 32) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2133,(R (R Z6950 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z7670,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4795,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1496 u95 95),(R Z5527 u90 90),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2352,Z7095,Z2352,Z2352⟩,⟨(R u126 Z3223 126),Z7804,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z719,(R (R (R Z4955 u32 32) u76 76) u96 96),Z719,Z719⟩,⟨Z1828,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1828,Z1828⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z7399 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u15 Z726 15),(R (R Z4971 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1839 u44 44),(R (R Z5730 u32 32) u96 96),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z180,Z3706,Z180,Z180⟩,⟨(R u82 Z1012 82),(R (R (R Z5145 u32 32) u96 96) u120 120),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2007,(R (R Z6794 u24 24) u88 88),Z2007,Z2007⟩,⟨(R Z2778 u62 62),(R (R Z7544 u24 24) u88 88),(R Z2778 u62 62),(R Z2778 u62 62)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4059 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1292,(R Z5334 u90 90),Z1292,Z1292⟩,⟨Z2142,(R (R Z6955 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z7679 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4814 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1506,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1506,Z1506⟩,⟨Z2361,Z7108,Z2361,Z2361⟩,⟨(R u126 Z3228 126),Z7813,(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨(R u15 Z760 15),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1870 u108 108),(R Z5759 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2647,(R (R Z7491 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3759,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1070 u81 81),Z5176,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2035,Z6826,Z2035,Z2035⟩,⟨(R Z2855 u120 120),(R (R Z7563 u24 24) u88 88),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z386,(R (R (R Z4380 u32 32) u90 90) u96 96),Z386,Z386⟩,⟨Z1371,Z5378,Z1371,Z1371⟩,⟨Z2172,Z6990,Z2172,Z2172⟩,⟨(R Z3096 u44 44),Z7717,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4855 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5556 u90 90) u102 102) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2454,Z7135,Z2454,Z2454⟩,⟨Z3264,Z7841,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3591,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R Z5054 u76 76) u120 120),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨(R Z1922 u102 102),(R (R Z5804 u102 102) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2687,(R (R Z7509 u24 24) u88 88),Z2687,Z2687⟩⟩,⟨⟨Z265,Z3810,Z265,Z265⟩,⟨(R u82 Z1119 82),(R Z5227 u90 90),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2053,Z6866,Z2053,Z2053⟩,⟨(R u113 Z2943 113),Z7617,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4733 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5421 u90 90),Z1404,Z1404⟩,⟨Z2230,(R (R Z7022 u44 44) u108 108),Z2230,Z2230⟩,⟨(R u63 Z3136 63),Z7751,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z688,(R Z4905 u76 76),Z688,Z688⟩,⟨Z1765,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2513 49),(R (R Z7164 u44 44) u108 108),(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3328⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨(R Z966 u81 81),(R (R (R Z5104 u32 32) u90 90) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1939,Z6713,Z1939,Z1939⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3858,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1181 u95 95),(R Z5277 u102 102),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2108,Z6898,Z2108,Z2108⟩,⟨(R Z2991 u62 62),Z7649,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z478,Z4766,Z478,Z478⟩,⟨(R Z1468 u31 31),(R (R Z5478 u102 102) u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2328,(R (R Z7084 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u126 Z3212 126),Z7772,(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z708,(R Z4937 u76 76),Z708,Z708⟩,⟨Z1812,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1812,Z1812⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7317 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1848,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2608 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3718,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1045,Z5153,Z1045,Z1045⟩,⟨Z2015,(R (R Z6799 u24 24) u88 88),Z2015,Z2015⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7549 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z349,(R (R Z4148 u32 32) u96 96),Z349,Z349⟩,⟨Z1300,(R (R Z5352 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2146,(R (R Z6966 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z7686,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4818 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u126 Z1535 126),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2374 u62 62),Z7114,(R Z2374 u62 62),(R Z2374 u62 62)⟩,⟨(R u63 Z3234 63),Z7819,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R Z5017 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1880,(R Z5783 u120 120),Z1880,Z1880⟩,⟨Z2658,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1075 u81 81),Z5196,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2039,Z6841,Z2039,Z2039⟩,⟨Z2873,Z7567,Z2873,Z2873⟩⟩,⟨⟨Z397,(R (R (R Z4517 u32 32) u96 96) u102 102),Z397,Z397⟩,⟨Z1382,(R Z5385 u102 102),Z1382,Z1382⟩,⟨Z2182,Z6997,Z2182,Z2182⟩,⟨Z3106,Z7733,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z634 15),Z4864,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1733,(R Z5567 u90 90),Z1733,Z1733⟩,⟨(R Z2478 u47 47),(R (R Z7147 u44 44) u108 108),(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7847 u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z917,(R (R Z5062 u32 32) u96 96),Z917,Z917⟩,⟨Z1927,(R (R Z5814 u102 102) u120 120),Z1927,Z1927⟩,⟨(R Z2694 u120 120),(R (R Z7513 u24 24) u88 88),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z271,Z3823,Z271,Z271⟩,⟨(R Z1126 u88 88),(R (R Z5247 u32 32) u96 96),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2074,(R (R Z6875 u44 44) u108 108),Z2074,Z2074⟩,⟨(R u113 Z2953 113),(R (R Z7626 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4741 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z5426 u90 90),Z1414,Z1414⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7030 u44 44) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z7756,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨Z692,(R (R (R Z4910 u32 32) u76 76) u96 96),Z692,Z692⟩,⟨Z1782,Z5634,Z1782,Z1782⟩,⟨(R u49 Z2518 49),Z7169,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3352⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,⟨Z978,(R Z5110 u90 90),Z978,Z978⟩,⟨Z1943,(R (R Z6726 u44 44) u108 108),Z1943,Z1943⟩,⟨(R u113 Z2743 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1260,(R Z5283 u102 102),Z1260,Z1260⟩,⟨Z2115,(R (R Z6932 u24 24) u88 88),Z2115,Z2115⟩,⟨(R u126 Z3002 126),Z7657,(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z503,(R Z4775 u102 102),Z503,Z503⟩,⟨Z1479,(R Z5513 u90 90),Z1479,Z1479⟩,⟨(R Z2343 u111 111),(R (R Z7088 u24 24) u88 88),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u126 Z3216 126),(R (R Z7788 u44 44) u108 108),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z712,(R Z4946 u76 76),Z712,Z712⟩,⟨Z1817,(R (R (R Z5714 u32 32) u96 96) u120 120),Z1817,Z1817⟩,⟨(R u49 Z2544 49),Z7356,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4998 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1857,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2623 113),Z7437,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z194,Z3733,Z194,Z194⟩,⟨Z1052,(R Z5161 u102 102),Z1052,Z1052⟩,⟨(R Z2027 u111 111),(R (R Z6804 u24 24) u88 88),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u63 Z2814 63),(R (R Z7553 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4257 u90 90),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1314 u18 18),(R (R Z5366 u32 32) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2156,Z6975,Z2156,Z2156⟩,⟨(R u127 Z3062 127),(R (R Z7692 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z579,(R (R Z4823 u90 90) u120 120),Z579,Z579⟩,⟨Z1659,(R Z5544 u90 90),Z1659,Z1659⟩,⟨(R u126 Z2380 126),(R (R Z7123 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7826 u44 44) u108 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5025 u76 76) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1896,(R (R Z5793 u102 102) u120 120),Z1896,Z1896⟩,⟨Z2667,(R (R Z7501 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨Z1086,(R (R Z5211 u32 32) u96 96),Z1086,Z1086⟩,⟨Z2043,Z6847,Z2043,Z2043⟩,⟨(R Z2884 u24 24),Z7587,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4525 u32 32) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1392 u95 95),Z5393,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2186 u108 108),Z7009,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3115,Z7741,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z648 79),(R Z4871 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1737,(R Z5577 u90 90),Z1737,Z1737⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z7153 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z949,Z5078,Z949,Z949⟩,⟨Z1931,(R Z5832 u120 120),Z1931,Z1931⟩,⟨(R Z2699 u120 120),(R (R Z7518 u24 24) u88 88),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z276,Z3830,Z276,Z276⟩,⟨(R Z1155 u31 31),(R (R (R Z5259 u32 32) u96 96) u102 102),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2081 u120 120),Z6883,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2961,Z7639,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z452 65),(R Z4747 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5454 u32 32) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2295,(R (R Z7054 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7761 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z696,(R Z4914 u76 76),Z696,Z696⟩,⟨Z1797,(R (R Z5655 u32 32) u96 96),Z1797,Z1797⟩,⟨(R u113 Z2527 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩⟩,⟨⟨⟨Z164,Z3684,Z164,Z164⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5127 u32 32) u96 96),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1948,Z6736,Z1948,Z1948⟩,⟨Z2753,(R (R Z7535 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z315 15),Z3880,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1280,(R Z5307 u120 120),Z1280,Z1280⟩,⟨Z2128,(R (R Z6947 u24 24) u88 88),Z2128,Z2128⟩,⟨(R Z3015 u90 90),Z7666,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4788 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1492,(R Z5522 u90 90),Z1492,Z1492⟩,⟨Z2348,(R (R Z7092 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u126 Z3220 126),Z7799,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z716,(R (R Z4952 u76 76) u90 90),Z716,Z716⟩,⟨Z1822,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2568 113),(R (R Z7383 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1866 u108 108),(R (R (R Z5750 u32 32) u96 96) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2634 113),Z7470,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3746,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1059,Z5170,Z1059,Z1059⟩,⟨Z2031,Z6819,Z2031,Z2031⟩,⟨(R u127 Z2847 127),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4272 u32 32) u96 96),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1364 u31 31),(R (R (R Z5370 u32 32) u96 96) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2168,Z6982,Z2168,Z2168⟩,⟨Z3086,Z7710,Z3086,Z3086⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4850 u32 32) u96 96) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5552 u90 90) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2387,Z7131,Z2387,Z2387⟩,⟨(R u127 Z3253 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3566,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z902 82),(R Z5038 u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1917,(R (R Z5799 u102 102) u120 120),Z1917,Z1917⟩,⟨Z2673,(R (R Z7505 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z256,Z3793,Z256,Z256⟩,⟨(R u82 Z1108 82),(R Z5223 u90 90),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2047,(R (R Z6858 u44 44) u108 108),Z2047,Z2047⟩,⟨(R u49 Z2921 49),(R (R Z7600 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4536 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z5412 u120 120),Z1397,Z1397⟩,⟨Z2204,Z7015,Z2204,Z2204⟩,⟨(R Z3121 u108 108),Z7746,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4879,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1760 u102 102),(R (R (R Z5599 u32 32) u96 96) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2505 u108 108) u111 111),Z7159,(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z960,(R (R Z5091 u32 32) u96 96),Z960,Z960⟩,⟨Z1935,(R Z5847 u120 120),Z1935,Z1935⟩,⟨(R u49 Z2707 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z287,Z3845,Z287,Z287⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5264 u32 32) u96 96),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2089,Z6892,Z2089,Z2089⟩,⟨(R Z2987 u62 62),Z7644,(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z470,(R Z4754 u90 90),Z470,Z470⟩,⟨Z1447,(R (R Z5458 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2318 u47 47),Z7067,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u126 Z3208 126),Z7765,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z704,(R (R Z4918 u76 76) u120 120),Z704,Z704⟩,⟨Z1808,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R (R Z7312 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3378⟩⟩,⟨⟨⟨Z173,Z3691,Z173,Z173⟩,⟨Z1004,(R (R Z5141 u32 32) u96 96),Z1004,Z1004⟩,⟨(R Z2001 u47 47),Z6746,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2769,(R (R Z7539 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4008 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5328 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2134,(R (R Z6951 u24 24) u88 88),Z2134,Z2134⟩,⟨(R u63 Z3024 63),Z7671,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4796 u120 120),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1497 u95 95),(R (R Z5529 u90 90) u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2353,Z7096,Z2353,Z2353⟩,⟨(R u126 Z3224 126),(R (R Z7808 u44 44) u108 108),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z720,(R Z4964 u76 76),Z720,Z720⟩,⟨Z1830,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1830,Z1830⟩,⟨(R u113 Z2572 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35644 ok35644)
