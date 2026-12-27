import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s23696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981891932425502760) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 9298113876334496874550) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 108863060230186) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 13872496543863466164280)) (node (node (lf 79791760605869320014209028) (lf 981901280086278228) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16443187379) (lf 1135043453861691468) (lf 16443187379) (lf 16443187379)) (node (lf 68725987057755) (lf 111063023042616) (lf 68725987057755) (lf 68725987057755)) (lf 1720445434587955310)) (node (node (lf 10403094675) (lf 102262098051096) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 8707854069482969071624) (lf 138001394393259) (lf 138001394393259)) (lf 15369543845) (lf 3506479)) (node (node (lf 270351) (lf 9150485872852442087464) (lf 270351) (lf 270351)) (node (lf 8486466157489772093634) (lf 9002893894868871446548) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 7449731119) (lf 3441009))) (node (node (node (lf 1597579) (lf 95668451278894) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468488) (lf 9298113878533520130106) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995510293) (lf 127555697705016) (lf 51132995510293) (lf 51132995510293)) (lf 2056315)) (node (node (lf 10403029131) (lf 1135030264486920288) (lf 10403029131) (lf 10403029131)) (node (lf 846777896962130068) (lf 7231754255613330292744) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16980353237) (lf 129754989428796) (lf 16980353237) (lf 16980353237)) (lf 8657969249)) (node (node (lf 14295408787) (lf 1135017065582231576) (lf 14295408787) (lf 14295408787)) (node (lf 139101174472891) (lf 111060070252556) (lf 139101174472891) (lf 139101174472891)) (lf 66528037642341) (lf 3440961)) (node (node (lf 6509830161) (lf 9298167911833444024360) (lf 6509830161) (lf 6509830161)) (node (lf 15638012101) (lf 108862657576996) (lf 15638012101) (lf 15638012101)) (lf 16577896691) (lf 3187075))) (node (node (node (lf 11074084997) (lf 981891933633462330) (lf 11074084997) (lf 11074084997)) (node (lf 7315218469) (lf 7896161332227578953792) (lf 7315218469) (lf 7315218469)) (node (lf 1098999269653250196) (lf 127556503011396) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 68727329366109)) (node (node (lf 3154255887) (lf 9150404794865009737744) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 107761266884616) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 9003056050843736145988) (lf 1876163) (lf 1876163)) (lf 3482023)) (node (node (lf 10330428900450345598984) (lf 1135026961187029016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106115490054304) (lf 8117477196528920117260) (lf 106115490054304) (lf 106115490054304)) (lf 9150634525732254580904) (lf 3391821)) (node (node (lf 1351717) (lf 7822347324439237607470) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 127554355527716) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028083) (lf 878307490117713936))) (node (node (node (lf 13355786375) (lf 113262784528460) (lf 13355786375) (lf 13355786375)) (node (lf 130853629149350) (lf 9150539933640156676168) (lf 130853629149350) (lf 130853629149350)) (node (lf 50033349713947) (lf 1900648) (lf 50033349713947) (lf 50033349713947)) (lf 139104664527069)) (node (node (lf 1224988445433233416) (lf 95662612267032) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023577) (lf 8117414143935113560072) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 129756465823826) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 14832328845) (lf 819747498674798632) (lf 14832328845) (lf 14832328845)) (node (lf 97926681079912863791333380) (lf 103364025614356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 3318163)) (node (node (lf 100617059360903) (lf 9298023804341949300790) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893197967) (lf 107763280150566) (lf 13893197967) (lf 13893197967)) (lf 8121147447) (lf 113262784528408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999921246863400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 9298167919530025418806) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 101167015591986) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 136905775554745)) (node (node (lf 92918464454789) (lf 1135023667417153620) (lf 92918464454789) (lf 92918464454789)) (node (lf 16443138213) (lf 963886876006727764) (lf 16443138213) (lf 16443138213)) (node (lf 53332555767885) (lf 120958627840056) (lf 53332555767885) (lf 53332555767885)) (lf 2056439)) (node (node (lf 14161207443) (lf 105558217064472) (lf 14161207443) (lf 14161207443)) (node (lf 846779546229620890) (lf 90169349013516) (lf 846779546229620890) (lf 846779546229620890)) (lf 7047274535) (lf 3309875)) (node (node (lf 1319067) (lf 92366493548584) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 9002956945263654748180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040911023) (lf 3539313))) (node (node (node (lf 872488965) (lf 900827140072210486) (lf 872488965) (lf 872488965)) (node (lf 7181033515) (lf 7822320312737077985344) (lf 7181033515) (lf 7181033515)) (node (lf 134704470319301) (lf 111063291478076) (lf 134704470319301) (lf 134704470319301)) (lf 16980599027)) (node (node (lf 13624270987) (lf 819734300642705424) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675118133396) (lf 90169080578056) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 193520556802080) (lf 111063828348996) (lf 193520556802080) (lf 193520556802080)) (lf 17249050849)) (node (node (lf 1237015) (lf 119852807847960) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 129751768203276) (lf 1581245) (lf 1581245)) (lf 66527500509225) (lf 3547567)) (node (node (lf 1843361) (lf 7084369475098456277038) (lf 1843361) (lf 1843361)) (node (lf 1044945627757707400) (lf 129753378816036) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16577880275) (lf 3416479))) (node (node (node (lf 13221601413) (lf 927848738507571264) (lf 13221601413) (lf 13221601413)) (node (lf 4093943821) (lf 9298113881832055013440) (lf 4093943821) (lf 4093943821)) (node (lf 135804116164807) (lf 1622086) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658419804)) (node (node (lf 5301985295) (lf 819747494782369816) (lf 5301985295) (lf 5301985295)) (node (lf 1107986675685277846) (lf 129751499767816) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1892547) (lf 120959567364166) (lf 1892547) (lf 1892547)) (lf 3293449)) (node (node (lf 1269907) (lf 138546787516440) (lf 1269907) (lf 1269907)) (node (lf 140750441873568) (lf 127552744914956) (lf 140750441873568) (lf 140750441873568)) (lf 7315742763) (lf 3490127)) (node (node (lf 1026913085091496068) (lf 954858786031042606) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551710733) (lf 93469628776486) (lf 59928551710733) (lf 59928551710733)) (lf 16980549875) (lf 963877532305375248))) (node (node (node (lf 13355901063) (lf 119859854393420) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 954876376337989708) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 134155183489116) (lf 138003542139091) (lf 138003542139091)) (lf 9445872513900345131228)) (node (node (lf 79724190736521) (lf 864791188308672536) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 107761266884616) (lf 16711622839) (lf 16711622839)) (node (lf 7852564549) (lf 129757136912476) (lf 7852564549) (lf 7852564549)) (lf 3359007)) (node (node (lf 14832377997) (lf 8264979106917989695528) (lf 14832377997) (lf 14832377997)) (node (lf 954873085387358340) (lf 1212436) (lf 954873085387358340) (lf 954873085387358340)) (lf 8389501005) (lf 3473761)) (node (node (lf 8486322021408760414342) (lf 8265042165009354391606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101190345) (lf 134151559610406) (lf 15101190345) (lf 15101190345)) (lf 16712130743) (lf 119859854393368)))) (node (node (node (node (lf 1335429) (lf 95668450983982) (lf 1335429) (lf 1335429)) (node (lf 101716168319113) (lf 864793388137316410) (lf 101716168319113) (lf 101716168319113)) (node (lf 1744981) (lf 129754318340146) (lf 1744981) (lf 1744981)) (lf 136905641238713)) (node (node (lf 756683911430455428) (lf 1117010368419266646) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443220153) (lf 1135023662652325972) (lf 16443220153) (lf 16443220153)) (node (lf 123709890978005) (lf 8707854095871248138296) (lf 123709890978005) (lf 123709890978005)) (lf 2105473)) (node (node (lf 1220629) (lf 1008911876090232856) (lf 1220629) (lf 1220629)) (node (lf 1126002723126591642) (lf 8707601870102859120652) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15638257863) (lf 3424567)) (node (node (lf 1269903) (lf 9150512894450206359592) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 91270471270436) (lf 57729259986953) (lf 57729259986953)) (lf 13577380161132323242088) (lf 3342709))) (node (node (node (lf 1409392645) (lf 981891933365026870) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715851) (lf 954868679756578880) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510330671253) (lf 127555966140476) (lf 121510330671253) (lf 121510330671253)) (lf 16846315739)) (node (node (lf 7453250302387237781643) (lf 1008885487810838544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512781245968695318) (lf 93467615510536) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 17248821469) (lf 9002956971651933814852) (lf 17248821469) (lf 17248821469)) (lf 17248821441)) (node (node (lf 14429642899) (lf 138546787221528) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 7453331359479384997900) (lf 1581121) (lf 1581121)) (lf 136904835915945) (lf 3293509)) (node (node (lf 1335331) (lf 864786791067549742) (lf 1335331) (lf 1335331)) (node (lf 99740291233316286277107722) (lf 107763145932836) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16309182643) (lf 3359103))) (node (node (node (lf 7231862348606289805445) (lf 981891934036115520) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351139264657915916) (lf 1135012667536048192) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 135254360342726) (lf 120959835799626) (lf 135254360342726) (lf 135254360342726)) (lf 139105067245805)) (node (node (lf 13892722831) (lf 92364077334552) (lf 13892722831) (lf 13892722831)) (node (lf 35737953558569) (lf 7305739390291907379208) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925283) (lf 8707854103567829532742) (lf 1925283) (lf 1925283)) (lf 3457297)) (node (node (lf 12550627475) (lf 6863008542915004121128) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 8707908114877520871436) (lf 614467) (lf 614467)) (lf 15906726091) (lf 3342675)) (node (node (lf 88859811084653856798556166) (lf 9150422830154240180278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59929625468941) (lf 107763280150566) (lf 59929625468941) (lf 59929625468941)) (lf 136905641205973) (lf 1116999919636250640))) (node (node (node (lf 22541666230281) (lf 138551552344140) (lf 22541666230281) (lf 22541666230281)) (node (lf 12282388627) (lf 116555749425228) (lf 12282388627) (lf 12282388627)) (node (lf 1126020867820241098) (lf 103366441533496) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 9335178535360133824700)) (node (node (lf 9731940489) (lf 1008906378532012056) (lf 9731940489) (lf 9731940489)) (node (lf 16711622825) (lf 111059801817096) (lf 16711622825) (lf 16711622825)) (node (lf 16443580645) (lf 134156257230956) (lf 16443580645) (lf 16443580645)) (lf 3326245)) (node (node (lf 14832607373) (lf 7822284270745919422504) (lf 14832607373) (lf 14832607373)) (node (lf 1630279) (lf 134150351650836) (lf 1630279) (lf 1630279)) (lf 16913375466) (lf 3162467)) (node (node (lf 22542605918217) (lf 100063074943030) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034073288) (lf 107763548586026) (lf 15034073288) (lf 15034073288)) (lf 16577781943) (lf 138551552344088)))) (node (node (node (node (lf 1335431) (lf 963877534318641198) (lf 1335431) (lf 1335431)) (node (lf 828755251310133384) (lf 1116994970222952506) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 64327135158341) (lf 111063023042616) (lf 64327135158341) (lf 64327135158341)) (lf 1153058410315284664)) (node (node (lf 900812294115631236) (lf 1117012567442522202) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 12684927125) (lf 9298276029010826690656) (lf 12684927125) (lf 12684927125)) (node (lf 16980353243) (lf 8707746011679214305340) (lf 16980353243) (lf 16980353243)) (lf 8658067521)) (node (node (lf 10182981044251920580612) (lf 109956263641112) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389107771) (lf 101164465455116) (lf 8389107771) (lf 8389107771)) (lf 16577781959) (lf 3391803)) (node (node (lf 2214797329) (lf 9150539916047970631720) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 97867541135396) (lf 13490512069) (lf 13490512069)) (lf 1657395039200706664) (lf 3449251))) (node (node (node (lf 4630683653) (lf 1135014320695902262) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 1116998268757835840) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 990909030104334484) (lf 111063828348996) (lf 990909030104334484) (lf 990909030104334484)) (lf 16846119099)) (node (node (lf 9731940491) (lf 7822176171160722800656) (lf 9731940491) (lf 9731940491)) (node (lf 135802102669491) (lf 8707628889501600137224) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 134153572876356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 116555749425176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664571351072) (lf 8117450174931155845132) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 136904835670185) (lf 3342663)) (node (node (lf 1351843) (lf 7822320302841473335342) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 111061680865316) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 112434676557187077582389332) (lf 3506559))) (node (node (node (lf 4765048839) (lf 109964249628744) (lf 4765048839) (lf 4765048839)) (node (lf 1360147563759845390) (lf 1135017065582264392) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 1108003719927611542) (lf 120960372670546) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304224719085)) (node (node (lf 13892706439) (lf 1116985074618007576) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136297) (lf 7305757404690416893960) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876069) (lf 8707854105766852788298) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 14698373275) (lf 7600878305864728363048) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 93468420816916) (lf 1663171) (lf 1663171)) (lf 16846250187) (lf 3359067)) (node (node (lf 127005338443943) (lf 7822284278442500816950) (lf 127005338443943) (lf 127005338443943)) (node (lf 1504262753983479822) (lf 129753513033766) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 16980549845) (lf 107214866432024))) (node (node (node (lf 79790579942186610048679940) (lf 1008919579315667022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8929061901273685835922) (lf 1117012562409111628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1126020317460381850) (lf 8117450199120411656248) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1056879)) (node (node (lf 3422724115) (lf 864793387331960856) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 120955406614536) (lf 33539064487979) (lf 33539064487979)) (lf 15906676933) (lf 3375405)) (node (node (lf 990895282853200012) (lf 9298023796645367906344) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 98531217821732469624815622) (lf 8117414150532183326740) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211051) (lf 3309929)) (node (node (lf 57727112241161) (lf 9298086854736732602422) (lf 57727112241161) (lf 57727112241161)) (node (lf 15034024080) (lf 127554758180906) (lf 15034024080) (lf 15034024080)) (lf 66528306077753) (lf 107213658619944))))) (node (node (node (node (node (lf 155653) (lf 1008913530189774888) (lf 155653) (lf 155653)) (node (lf 10920940896786378440712) (lf 981884781841825846) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020455122562727954) (lf 129753781469226) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 13872528070710259417144)) (node (node (lf 92918464454791) (lf 1008922877850550356) (lf 92918464454791) (lf 92918464454791)) (node (lf 12685041829) (lf 8265096221399022469198) (lf 12685041829) (lf 12685041829)) (node (lf 51133398294605) (lf 8117477220718175928376) (lf 51133398294605) (lf 51133398294605)) (lf 2105595)) (node (node (lf 12013707411) (lf 1116994970222805016) (lf 12013707411) (lf 12013707411)) (node (lf 102816351084699) (lf 9003074032256896827400) (lf 102816351084699) (lf 102816351084699)) (lf 9003074085041038983332) (lf 3162419)) (node (node (lf 221199) (lf 9298059825442386935848) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 111060607123476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040943823) (lf 3457393))) (node (node (node (lf 1597587) (lf 107214061568046) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 1008908578629353530) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 64327672045589) (lf 129754720993336) (lf 64327672045589) (lf 64327672045589)) (lf 8389615707)) (node (node (lf 11476770955) (lf 136352529055856) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675520901284) (lf 76974940848136) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1135030266232520916) (lf 134153036005436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8657969217)) (node (node (lf 1220741) (lf 113254932774936) (lf 1220741) (lf 1220741)) (node (lf 1548475) (lf 1146892) (lf 1548475) (lf 1548475)) (lf 66528037642313) (lf 3473729)) (node (node (lf 6510092321) (lf 1116985074618597416) (lf 6510092321) (lf 6510092321)) (node (lf 13490495625) (lf 1343524) (lf 13490495625) (lf 13490495625)) (lf 16846332147) (lf 3219847))) (node (node (node (lf 13221568645) (lf 900827140743299136) (lf 13221568645) (lf 13221568645)) (node (lf 4093992973) (lf 8265096213702441074752) (lf 4093992973) (lf 4093992973)) (node (lf 1761367) (lf 129755526299716) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 5301739535) (lf 8265006115321614434320) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 108860778528776) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 9003074065242245660740) (lf 1876131) (lf 1876131)) (lf 3383707)) (node (node (lf 10330428900450345582600) (lf 123152819290136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 140750441906360) (lf 8707773006888699510796) (lf 140750441906360) (lf 140750441906360)) (lf 1117020816129196200) (lf 3359055)) (node (node (lf 10773348921001831055364) (lf 7896161322331974303790) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 129753378816036) (lf 42336231399437) (lf 42336231399437)) (lf 136905641320661) (lf 107212048007184))) (node (node (node (lf 11208351879) (lf 116559171977292) (lf 11208351879) (lf 11208351879)) (node (lf 130853629149326) (lf 9298113886230101524552) (lf 130853629149326) (lf 130853629149326)) (node (lf 12765696388745191374874) (lf 1933420) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139104664527037)) (node (node (lf 1224996691971784716) (lf 954858784151683096) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524279021593) (lf 8707709954294892953608) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 134154512400466) (lf 7852630117) (lf 7852630117)) (lf 3424537)) (node (node (lf 10805747853) (lf 9150404808059149271080) (lf 10805747853) (lf 10805747853)) (node (lf 97926681115941660810297348) (lf 107762072190996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727060930637) (lf 3375457)) (node (node (lf 6715398561535624495238) (lf 900819986133090358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040714439) (lf 108862791794726) (lf 16040714439) (lf 16040714439)) (lf 16712130803) (lf 116561319460888)))) (node (node (node (node (lf 1106053) (lf 1134999476013858856) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 1116992771199991862) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929188018558074372242) (lf 103366038880306) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 136905775456441)) (node (node (lf 110510650499205) (lf 981902379597906006) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443138197) (lf 1008922872280514644) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 127555697705016) (lf 68725987057749) (lf 68725987057749)) (lf 2056431)) (node (node (lf 12013756563) (lf 927847081589604376) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450858) (lf 7231862344203410636812) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 6912794663) (lf 3326259)) (node (node (lf 1319063) (lf 1116985074618302504) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 120956211920916) (lf 1646665) (lf 1646665)) (lf 16040714415) (lf 3178869))) (node (node (node (lf 1409359877) (lf 107214598144054) (lf 1409359877) (lf 1409359877)) (node (lf 3959775243) (lf 9150485886046581620800) (lf 3959775243) (lf 3959775243)) (node (lf 117112149942421) (lf 115461338054716) (lf 117112149942421) (lf 117112149942421)) (lf 16980599019)) (node (node (lf 11476885643) (lf 864770297587499024) (lf 11476885643) (lf 11476885643)) (node (lf 1098981675520786580) (lf 90169080578056) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1585337444088905760) (lf 115461874925636) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 17249050817)) (node (node (lf 3691192343) (lf 123151745384472) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 134149814779916) (lf 16980123837) (lf 16980123837)) (lf 108807456308923179341512744) (lf 3178821)) (node (node (lf 12953329809) (lf 7822239238048180518958) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 134151425392676) (lf 1663051) (lf 1663051)) (lf 16577880243) (lf 3441021))) (node (node (node (lf 11074183301) (lf 954868679756480547) (lf 11074183301) (lf 11074183301)) (node (lf 7315365925) (lf 1008911877164236864) (lf 7315365925) (lf 7315365925)) (node (lf 118211661586583) (lf 127556637229126) (lf 118211661586583) (lf 118211661586583)) (lf 114852675792889672658419772)) (node (node (lf 9731956875) (lf 837761893560287256) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685179542) (lf 134149546344456) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)) (lf 3326217)) (node (node (lf 1269899) (lf 1135043453861691416) (lf 1269899) (lf 1269899)) (node (lf 1597507) (lf 129751768203276) (lf 1597507) (lf 1597507)) (lf 7181262891) (lf 3162451)) (node (node (lf 1368103) (lf 9150539919346505515054) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 97867675353126) (lf 59929625468997) (lf 59929625468997)) (lf 139104933028069) (lf 981891930814890000))) (node (node (node (lf 13356032135) (lf 123158389325900) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 1117005965339246668) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 129757942218856) (lf 121510733439131) (lf 121510733439131)) (lf 9445872513900345131196)) (node (node (lf 9731956877) (lf 900819985864507416) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719529) (lf 8117450172732132589576) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 134155183489116) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 12684796045) (lf 9150422822457658785832) (lf 12684796045) (lf 12684796045)) (node (lf 1026930679425286276) (lf 120956211920916) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 138554371817700) (lf 3490145)) (node (node (lf 8486322024707295297670) (lf 9150485880549023481910) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893181585) (lf 97867943788586) (lf 13893181585) (lf 13893181585)) (lf 16577880279) (lf 123158389325848)))) (node (node (node (node (lf 1597573) (lf 107214061273134) (lf 1597573) (lf 1597573)) (node (lf 128105521160357) (lf 7822320309438543102010) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132995625029) (lf 103366441533496) (lf 51132995625029) (lf 51132995625029)) (lf 141303956185273)) (node (node (lf 900799099506311300) (lf 1135024766928781398) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416491669) (lf 9298276025712291807322) (lf 12416491669) (lf 12416491669)) (node (lf 139103322218715) (lf 8707908139066776682552) (lf 139103322218715) (lf 139103322218715)) (lf 8658067577)) (node (node (lf 1243006692703223812) (lf 105560632983576) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1548349) (lf 91268860657676) (lf 1548349) (lf 1548349)) (lf 15638257831) (lf 3506487)) (node (node (lf 1237135) (lf 7896161319033439420456) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 91270471270436) (lf 57729259970569) (lf 57729259970569)) (lf 1657386792662171752) (lf 3252619))) (node (node (node (lf 2483134469) (lf 1008913531129298998) (lf 2483134469) (lf 2483134469)) (node (lf 837765199679471754) (lf 963875879145537600) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 134705007206549) (lf 129754989428796) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707)) (node (node (lf 1155085) (lf 79172353589264) (lf 1155085) (lf 1155085)) (node (lf 11437512781245968597014) (lf 6936741458422261956616) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15101304993) (lf 120959433146436) (lf 15101304993) (lf 15101304993)) (lf 1157563659344150720)) (node (node (lf 12282159239) (lf 954876376337989656) (lf 12282159239) (lf 12282159239)) (node (lf 35738222010401) (lf 8707709956493916209164) (lf 35738222010401) (lf 35738222010401)) (lf 128108608430249) (lf 3342661)) (node (node (lf 303139) (lf 7822284274044454305838) (lf 303139) (lf 303139)) (node (lf 129206509461643) (lf 8707745998485074772004) (lf 129206509461643) (lf 129206509461643)) (lf 9224480056519836713138) (lf 3383707))) (node (node (node (lf 1105927) (lf 1008913531800387648) (lf 1105927) (lf 1105927)) (node (lf 1351139265865924620) (lf 927851479636213832) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 118211594469526) (lf 127556905664586) (lf 118211594469526) (lf 118211594469526)) (lf 139105067245789)) (node (node (lf 11745222795) (lf 954855485616750616) (lf 11745222795) (lf 11745222795)) (node (lf 35737953558553) (lf 101164197019656) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990851) (lf 115462277578826) (lf 1990851) (lf 1990851)) (lf 3490065)) (node (node (lf 14698111123) (lf 7084369471799921393704) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 90169885884436) (lf 680003) (lf 680003)) (lf 15906726059) (lf 3359063)) (node (node (lf 88859811120682653817520134) (lf 7379562420672666271798) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285601153036) (lf 115459861659686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16712114405) (lf 1135014318145765392))) (node (node (node (lf 40133852274697) (lf 954876383787122766) (lf 40133852274697) (lf 40133852274697)) (node (lf 16308953267) (lf 1117009263874179148) (lf 16308953267) (lf 16308953267)) (node (lf 990912328639266970) (lf 7305793459875714990136) (lf 990912328639266970) (lf 990912328639266970)) (lf 9445872510601273245884)) (node (node (lf 10805715085) (lf 100063074762776) (lf 10805715085) (lf 10805715085)) (node (lf 136902151184553) (lf 8707773004689676255240) (lf 136902151184553) (lf 136902151184553)) (node (lf 15638241477) (lf 9003074085033454960744) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 846764701211852940) (lf 8265006128515753967656) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 47834058006599) (lf 97866467393556) (lf 47834058006599) (lf 47834058006599)) (lf 138554371817700) (lf 3260771)) (node (node (lf 57727112241189) (lf 1116992771199696950) (lf 57727112241189) (lf 57727112241189)) (node (lf 13826064528) (lf 108863060230186) (lf 13826064528) (lf 13826064528)) (lf 16577650871) (lf 878301994170105896)))) (node (node (node (node (lf 1597575) (lf 981880387217866798) (lf 1597575) (lf 1597575)) (node (lf 1044936279962468516) (lf 1135009369000869946) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 46734814781461) (lf 115461069619256) (lf 46734814781461) (lf 46734814781461)) (lf 1121531563521933496)) (node (node (lf 1138699) (lf 1135026965952036954) (lf 1138699) (lf 1138699)) (node (lf 16443220133) (lf 1135043453861691504) (lf 16443220133) (lf 16443220133)) (node (lf 139103322218709) (lf 108864268189756) (lf 139103322218709) (lf 139103322218709)) (lf 8658034801)) (node (node (lf 1243039678052057092) (lf 954873077803057176) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8389140541) (lf 103363488743436) (lf 8389140541) (lf 8389140541)) (lf 16577781927) (lf 3350935)) (node (node (lf 4362346521) (lf 9298113868637915480104) (lf 4362346521) (lf 4362346521)) (node (lf 128106595147973) (lf 101166076067876) (lf 128106595147973) (lf 128106595147973)) (lf 7852679251) (lf 3473785))) (node (node (node (lf 4630814725) (lf 878307492936286266) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1135012667535753280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1098999269653364884) (lf 115461874925636) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9298289549712696230074)) (node (node (lf 9731940485) (lf 9150341744470226436112) (lf 9731940485) (lf 9731940485)) (node (lf 101717107859607) (lf 97865662087176) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 8707854102468317904964) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 31337759285257) (lf 1117009263874179096) (lf 31337759285257) (lf 31337759285257)) (node (lf 1441222253865304096) (lf 8707745985290935238668) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1117020816129425608) (lf 3424585)) (node (node (lf 1368227) (lf 954858784151928878) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 8707773020082839044132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 13724918087124272316500) (lf 95668450910254))) (node (node (node (lf 9597689991) (lf 954873085252239432) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 7822347338732888768584) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 129756465823826) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 13892968591) (lf 1134999473395925016) (lf 13892968591) (lf 13892968591)) (node (lf 66524279136281) (lf 7453331357280361742344) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315726437) (lf 8707908148962381332554) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 10403094669) (lf 7822239234749645635624) (lf 10403094669) (lf 10403094669)) (node (lf 1728707) (lf 6936741465019331723284) (lf 1728707) (lf 1728707)) (lf 16846250155) (lf 3391835)) (node (node (lf 100616656707719) (lf 8265006136212335362102) (lf 100616656707719) (lf 100616656707719)) (node (lf 1504262753983447054) (lf 134151559610406) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 9298276040563618513108) (lf 109964249595928))) (node (node (node (lf 79791760605864921497911300) (lf 113262784806990) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12685090995) (lf 123152819290188) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 8560172056890246201400) (lf 1810525) (lf 1810525)) (lf 1007735)) (node (node (lf 5570207763) (lf 900822184887795736) (lf 5570207763) (lf 5570207763)) (node (lf 67624059232299) (lf 127552476479496) (lf 67624059232299) (lf 67624059232299)) (lf 15906676901) (lf 3391789)) (node (node (lf 990895282450497676) (lf 900812289551695912) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 118211393167559) (lf 7748515297854340235284) (lf 118211393167559) (lf 118211393167559)) (lf 7584211047) (lf 3285391)) (node (node (lf 31338833158153) (lf 8265096208204882935862) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033618231379) (lf 129753781469226) (lf 50033618231379) (lf 50033618231379)) (lf 13872528070710259515496) (lf 927848736896958504))))) (node (node (node (node (node (lf 286725) (lf 92369916395560) (lf 286725) (lf 286725)) (node (lf 101716168335525) (lf 1008906379606097974) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410953392339) (lf 134151828045866) (lf 120410953392339) (lf 120410953392339)) (lf 13872528070710125199416)) (node (node (lf 110510650499207) (lf 116561319690324) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443220147) (lf 954876378217087054) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605909) (lf 8707773031077955321912) (lf 68725718605909) (lf 68725718605909)) (lf 2105591)) (node (node (lf 14161191059) (lf 1135009369000722456) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 81373255860236) (lf 138001260109995) (lf 138001260109995)) (lf 1892455) (lf 3195187)) (node (node (lf 188431) (lf 954855485617045544) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 115458653700116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943791) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1116999921649516590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150593969139103825978) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 107764756545596) (lf 64327135043605) (lf 64327135043605)) (lf 8389615675)) (node (node (lf 13624254603) (lf 138551552344176) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520901268) (lf 8707493781512778776584) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1843297) (lf 8707854098070271393852) (lf 1843297) (lf 1843297)) (lf 8657838145)) (node (node (lf 1745045) (lf 116553870311448) (lf 1745045) (lf 1745045)) (node (lf 16980091067) (lf 120955675049996) (lf 16980091067) (lf 16980091067)) (lf 66528037642281) (lf 3506497)) (node (node (lf 1319057) (lf 1134999473396514856) (lf 1319057) (lf 1319057)) (node (lf 128106595131529) (lf 120957285662756) (lf 128106595131529) (lf 128106595131529)) (lf 16443662547) (lf 3375485))) (node (node (node (lf 10000375941) (lf 105564055633984) (lf 10000375941) (lf 10000375941)) (node (lf 7315365931) (lf 954868681635692608) (lf 7315365931) (lf 7315365931)) (node (lf 1540295949585891350) (lf 134153572876356) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 68727329235005)) (node (node (lf 5301723147) (lf 9150449830861283524624) (lf 5301723147) (lf 5301723147)) (node (lf 828762948696850582) (lf 1114120) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925351) (lf 111063962566726) (lf 1925351) (lf 1925351)) (lf 3178761)) (node (node (lf 1269787) (lf 1117015860944044056) (lf 1269787) (lf 1269787)) (node (lf 1153027620096901280) (lf 115458116829196) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 1117020815994978472) (lf 3408207)) (node (node (lf 11342749829) (lf 8043735274921919152174) (lf 11342749829) (lf 11342749829)) (node (lf 59929625469003) (lf 134151425392676) (lf 59929625469003) (lf 59929625469003)) (lf 16712114419) (lf 927848735286345744))) (node (node (node (lf 13355835527) (lf 116561319460940) (lf 13355835527) (lf 13355835527)) (node (lf 130853629116558) (lf 1135017065582559304) (lf 130853629116558) (lf 130853629116558)) (node (lf 12765696388745191309338) (lf 1998964) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 139104664395965)) (node (node (lf 1224996691971784712) (lf 1116988373152940056) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526455) (lf 9002857859474782650376) (lf 12953526455) (lf 12953526455)) (node (lf 7315693637) (lf 9003002015344788996178) (lf 7315693637) (lf 7315693637)) (lf 3473689)) (node (node (lf 14832378005) (lf 9297978760649094119464) (lf 14832378005) (lf 14832378005)) (node (lf 97926681115943859833552900) (lf 111060607123476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8389533805) (lf 3408225)) (node (node (lf 8486322024707362447522) (lf 7822320307239519846454) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893165199) (lf 127554489745446) (lf 13893165199) (lf 13893165199)) (lf 16712130791) (lf 117658683621400)))) (node (node (node (node (lf 1138821) (lf 837765199141748782) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 1135007169977909302) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206032956583854226) (lf 1458226) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 141303956283625)) (node (node (lf 110512261111941) (lf 1008923977362178134) (lf 110512261111941) (lf 110512261111941)) (node (lf 12685090981) (lf 9150593983432754987092) (lf 12685090981) (lf 12685090981)) (node (lf 68725987057741) (lf 129754720993336) (lf 68725987057741) (lf 68725987057741)) (lf 2023663)) (node (node (lf 14161240211) (lf 954868679756480536) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486450842) (lf 7453223273088327909388) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 16040927463) (lf 3359031)) (node (node (lf 1319055) (lf 1134999473396219944) (lf 1319055) (lf 1319055)) (node (lf 57729259987013) (lf 129752305074196) (lf 57729259987013) (lf 57729259987013)) (lf 1076488969238724782) (lf 3277173))) (node (node (node (lf 2483101701) (lf 927848737836482614) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 9298059838636526469184) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319253) (lf 1540156) (lf 134704470319253) (lf 134704470319253)) (lf 16980599003)) (node (node (lf 13624369291) (lf 79169937670160) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 91268592222216) (lf 1499191) (lf 1499191)) (node (lf 1585337444088905760) (lf 8117513256112264724548) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 17249018081)) (node (node (lf 5838675991) (lf 7516815384) (lf 5838675991) (lf 5838675991)) (node (lf 16980123837) (lf 101164465455116) (lf 16980123837) (lf 16980123837)) (lf 108807751456828358694338600) (lf 3195205)) (node (node (lf 15100813457) (lf 9150404811357684154414) (lf 15100813457) (lf 15100813457)) (node (lf 50033081294923) (lf 101166076067876) (lf 50033081294923) (lf 50033081294923)) (lf 16846315731) (lf 3473789))) (node (node (node (lf 13221666949) (lf 954868679756505152) (lf 13221666949) (lf 13221666949)) (node (lf 7315169293) (lf 9150593972437638709312) (lf 7315169293) (lf 7315169293)) (node (lf 135804116164759) (lf 129755660517446) (lf 135804116164759) (lf 135804116164759)) (lf 114852675792889672658288700)) (node (node (lf 9731956871) (lf 864783491727163416) (lf 9731956871) (lf 9731956871)) (node (lf 1107986125593821334) (lf 6936777487219280986120) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891)) (lf 3326221)) (node (node (lf 1532059) (lf 7822203205952626606120) (lf 1532059) (lf 1532059)) (node (lf 565315) (lf 134149814779916) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3227987)) (node (node (lf 30239724216359) (lf 9298113871936450363438) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458639373) (lf 101166210285606) (lf 51132458639373) (lf 51132458639373)) (lf 139104933028053) (lf 1008913528579162128))) (node (node (node (lf 7305658333200028598407) (lf 13087146060) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11289920815357025861650) (lf 981901273039798348) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 134155988795496) (lf 138003542139083) (lf 138003542139083)) (lf 9445872513900345000124)) (node (node (lf 9731956873) (lf 100060658843672) (lf 9731956873) (lf 9731956873)) (node (lf 12953526441) (lf 8707745983091911983112) (lf 12953526441) (lf 12953526441)) (node (lf 6778560549) (lf 129757942218856) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 14832279693) (lf 7379562412976084877352) (lf 14832279693) (lf 14832279693)) (node (lf 8412670170696942895236) (lf 127553281785876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 138554371817700) (lf 3514795)) (node (node (lf 1384489) (lf 9298059833138968330294) (lf 1384489) (lf 1384489)) (node (lf 15101190289) (lf 101166478721066) (lf 15101190289) (lf 15101190289)) (lf 16577880247) (lf 13087146008)))) (node (node (node (node (lf 1138823) (lf 927848737299611694) (lf 1138823) (lf 1138823)) (node (lf 128104447385737) (lf 9298059835337991585850) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327672045651) (lf 107764488110136) (lf 64327672045651) (lf 64327672045651)) (lf 1153058410315284712)) (node (node (lf 900812293645844612) (lf 1008926176385433690) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443187365) (lf 1117015860944175200) (lf 16443187365) (lf 16443187365)) (node (lf 15101305051) (lf 7453367414664683094076) (lf 15101305051) (lf 15101305051)) (lf 8658067569)) (node (node (lf 10182981044251920580612) (lf 1116998268757737496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362575931) (lf 93467883945996) (lf 4362575931) (lf 4362575931)) (lf 16040911047) (lf 3522871)) (node (node (lf 87971266216078) (lf 8265096200508301541416) (lf 87971266216078) (lf 87971266216078)) (node (lf 1477237857281687560) (lf 93469494558756) (lf 1477237857281687560) (lf 1477237857281687560)) (lf 1657395039200723052) (lf 3375481))) (node (node (node (lf 4630618117) (lf 107214598438966) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 1008911876090331200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134704470204565) (lf 134153036005436) (lf 134704470204565) (lf 134704470204565)) (lf 16846250203)) (node (node (lf 5167521805) (lf 1116971880478343184) (lf 5167521805) (lf 5167521805)) (node (lf 101717107957927) (lf 7231889363602151653384) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589652128) (lf 127556503011396) (lf 140752589652128) (lf 140752589652128)) (lf 3162371)) (node (node (lf 14429642887) (lf 981901273039798296) (lf 14429642887) (lf 14429642887)) (node (lf 1441187618913452064) (lf 7453367388276404027404) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 136904835899593) (lf 3162439)) (node (node (lf 319523) (lf 9150449847353957941294) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 9002893903664964468772) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 2007157) (lf 3408255))) (node (node (node (lf 2617319431) (lf 107215269527616) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 954873077803089992) (lf 1433647) (lf 1433647)) (node (lf 135254360342678) (lf 129755928952906) (lf 135254360342678) (lf 135254360342678)) (lf 139105067180253)) (node (node (lf 13892706443) (lf 1008898681950502936) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023607) (lf 8560117987306438590472) (lf 66524816023607) (lf 66524816023607)) (node (lf 1597603) (lf 129755928952906) (lf 1597603) (lf 1597603)) (lf 3522833)) (node (node (lf 12550627467) (lf 7379517376979811090472) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 90169885884436) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 3408215)) (node (node (lf 100617059377319) (lf 864791189114060854) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 1359910) (lf 1695823) (lf 1695823)) (lf 16712114389) (lf 107213658325016))) (node (node (node (lf 40134926016521) (lf 963883583041880142) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550824083) (lf 1135023662652096588) (lf 12550824083) (lf 12550824083)) (node (lf 1126020867820241050) (lf 7453367412465659838520) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 1056891)) (node (node (lf 10805715081) (lf 1116992771199516696) (lf 10805715081) (lf 10805715081)) (node (lf 1116998273120780456) (lf 115457848393736) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15638241445) (lf 3211559)) (node (node (lf 990879889287708812) (lf 864783494948585512) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 56630687899719) (lf 101165002326036) (lf 56630687899719) (lf 56630687899719)) (lf 16913375460) (lf 3211625)) (node (node (lf 31338833174537) (lf 1135007169977614390) (lf 31338833174537) (lf 31338833174537)) (node (lf 15034073232) (lf 1392682) (lf 15034073232) (lf 15034073232)) (lf 9150697582724241866934) (lf 837761900606865448)))) (node (node (node (node (lf 1204363) (lf 981891932828155950) (lf 1204363) (lf 1204363)) (node (lf 1044928033423917192) (lf 8043735281518988918842) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135158293) (lf 1507384) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315186360)) (node (node (lf 5033517067) (lf 123158389456992) (lf 5033517067) (lf 5033517067)) (node (lf 16443220117) (lf 76974940848136) (lf 16443220117) (lf 16443220117)) (node (lf 15101305045) (lf 8707773033276978577468) (lf 15101305045) (lf 15101305045)) (lf 8658034785)) (node (node (lf 1243039678253408260) (lf 109958679560216) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953559227) (lf 107761535320076) (lf 12953559227) (lf 12953559227)) (lf 15503777959) (lf 3375425)) (node (node (lf 6509830169) (lf 1008898683024703528) (lf 6509830169) (lf 6509830169)) (node (lf 15638012103) (lf 103365099356196) (lf 15638012103) (lf 15638012103)) (lf 7852679219) (lf 3506553))) (node (node (node (lf 9463472261) (lf 107214866579514) (lf 9463472261) (lf 9463472261)) (node (lf 4093992997) (lf 7822347334334842257472) (lf 4093992997) (lf 4093992997)) (node (lf 1098995421161226388) (lf 1605700) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2072701)) (node (node (lf 79174300680324) (lf 7822203192758487072784) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669479) (lf 101164197019656) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 9003002007648207601732) (lf 1925349) (lf 1925349)) (lf 3285391)) (node (node (lf 10330428900450345598996) (lf 1135023662652096536) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1441222253865271328) (lf 108861046964236) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 1117020816129425576) (lf 3457353)) (node (node (lf 1400995) (lf 963865983540887598) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 115459727441956) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 13724936101522781798484) (lf 878301992559493136))) (node (node (node (lf 10134560903) (lf 963880284506996808) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 8265096218100487585864) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 134154512400466) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 7600842263877932630150) (lf 864786790262095896) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 35737953443865) (lf 7748479262460251439112) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 120960372670546) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 14832328853) (lf 8043600163634562908200) (lf 14832328853) (lf 14832328853)) (node (lf 1613893) (lf 93468420816916) (lf 1613893) (lf 1613893)) (lf 15772246187) (lf 3473755)) (node (node (lf 127005875314855) (lf 864791191529979958) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893198023) (lf 101166210285606) (lf 13893198023) (lf 13893198023)) (lf 2023543) (lf 10939367448))) (node (node (node (lf 79791760605869319544422404) (lf 1117005970372755534) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12416606373) (lf 1135030259721961548) (lf 12416606373) (lf 12416606373)) (node (lf 53332555817045) (lf 8707746009480191049784) (lf 53332555817045) (lf 53332555817045)) (lf 1007727)) (node (node (lf 5570453523) (lf 102259682131992) (lf 5570453523) (lf 5570453523)) (node (lf 11585104750433446215706) (lf 129751499767816) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16443547845) (lf 3457325)) (node (node (lf 990895282853150860) (lf 8265042157312772997160) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 113812943986823) (lf 107762072190996) (lf 113812943986823) (lf 113812943986823)) (lf 7584211023) (lf 3375473)) (node (node (lf 57728185999397) (lf 954863184077553718) (lf 57728185999397) (lf 57728185999397)) (node (lf 63227757764691) (lf 134151828045866) (lf 63227757764691) (lf 63227757764691)) (lf 113643749955258445950943288) (lf 954870334661230632))))) (node (node (node (node (node (lf 155655) (lf 107213658914856) (lf 155655) (lf 155655)) (node (lf 92919941079177) (lf 9150593966940080570422) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206034056162730178) (lf 8707908131370195288106) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 136905775554793)) (node (node (lf 110512261111943) (lf 1117009268907638868) (lf 110512261111943) (lf 110512261111943)) (node (lf 12013838485) (lf 9298276019115222040654) (lf 12013838485) (lf 12013838485)) (node (lf 68725718605901) (lf 115461069619256) (lf 68725718605901) (lf 68725718605901)) (lf 2105583)) (node (node (lf 12013723795) (lf 900825483422728216) (lf 12013723795) (lf 12013723795)) (node (lf 138001260044443) (lf 81373255860236) (lf 138001260044443) (lf 138001260044443)) (lf 7047274567) (lf 3277107)) (node (node (lf 1288047087359016974) (lf 1008898681950797864) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 8486466154191170060422) (lf 8117513229723985657876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 3506545))) (node (node (node (lf 1089541) (lf 1135002774548742190) (lf 1089541) (lf 1089541)) (node (lf 3959808043) (lf 900825483691229248) (lf 3959808043) (lf 3959808043)) (node (lf 121510330785989) (lf 108864268189756) (lf 121510330785989) (lf 121510330785989)) (lf 8255135803)) (node (node (lf 11476787339) (lf 1135043458626453624) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476094877844) (lf 81372987424776) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 193522637217884) (lf 108864805060676) (lf 193522637217884) (lf 193522637217884)) (lf 17249050873)) (node (node (lf 14295408773) (lf 117653516156952) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 127552744914956) (lf 16980091067) (lf 16980091067)) (lf 62129453998121) (lf 3522881)) (node (node (lf 1581217) (lf 9298275998224501112872) (lf 1581217) (lf 1581217)) (node (lf 15638012041) (lf 127554355527716) (lf 15638012041) (lf 15638012041)) (lf 16443662515) (lf 3391869))) (node (node (node (lf 11074117765) (lf 107215269232704) (lf 11074117765) (lf 11074117765)) (node (lf 7315218445) (lf 9150539929242110165056) (lf 7315218445) (lf 7315218445)) (node (lf 1540295949585793046) (lf 115462009143366) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 68726792364093)) (node (node (lf 5301723143) (lf 954842291477512208) (lf 5301723143) (lf 5301723143)) (node (lf 1107986675685277862) (lf 127552476479496) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990887) (lf 115462009143366) (lf 1990887) (lf 1990887)) (lf 3211529)) (node (node (lf 6107389979) (lf 136347495825432) (lf 6107389979) (lf 6107389979)) (node (lf 140750441906336) (lf 120955675049996) (lf 140750441906336) (lf 140750441906336)) (lf 1925227) (lf 3457359)) (node (node (lf 15369314469) (lf 8265096203806836424750) (lf 15369314469) (lf 15369314469)) (node (lf 51132458688525) (lf 9003074047650059616292) (lf 51132458688525) (lf 51132458688525)) (lf 139104664576213) (lf 954870333050617872))) (node (node (node (lf 11208417415) (lf 117660831105100) (lf 11208417415) (lf 11208417415)) (node (lf 1071952929991475342) (lf 9298276015816687157320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510733439179) (lf 129757136912476) (lf 121510733439179) (lf 121510733439179)) (lf 139104127525053)) (node (node (lf 1224996691971768328) (lf 837769590141796376) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 12416639145) (lf 7453367386077380771848) (lf 12416639145) (lf 12416639145)) (node (lf 7315693605) (lf 127558113624156) (lf 7315693605) (lf 7315693605)) (lf 3490073)) (node (node (lf 12684894349) (lf 7822257249148155150376) (lf 12684894349) (lf 12684894349)) (node (lf 1026937276696404162) (lf 115458653700116) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7584194637) (lf 3440993)) (node (node (lf 8486285992611741450374) (lf 8043681236124437119030) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071970524325265550) (lf 129753513033766) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712130775) (lf 117660831105048)))) (node (node (node (node (lf 1204357) (lf 878307492130979886) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 7379562422871689527354) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 127555295051826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 141303956283577)) (node (node (lf 110512261177481) (lf 117660831318102) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685090965) (lf 9298167936022699835476) (lf 12685090965) (lf 12685090965)) (node (lf 68725718556749) (lf 134152767569976) (lf 68725718556749) (lf 68725718556749)) (lf 140754267586798)) (node (node (lf 14161436819) (lf 981890277923356696) (lf 14161436819) (lf 14161436819)) (node (lf 1126003273486385306) (lf 90169349013516) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 16577798375) (lf 3408183)) (node (node (lf 1269911) (lf 7822347321140702724136) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 9003001981259928535060) (lf 40136939708425) (lf 40136939708425)) (lf 13577380161132323242088) (lf 3309941))) (node (node (node (lf 4630585349) (lf 954870335600754742) (lf 4630585349) (lf 4630585349)) (node (lf 129205167055019) (lf 927847081589702720) (lf 129205167055019) (lf 129205167055019)) (node (lf 134705007206597) (lf 120958896275516) (lf 134705007206597) (lf 134705007206597)) (lf 16980598971)) (node (node (lf 13624500363) (lf 954842291477086224) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 91268592222216) (lf 31339772796967) (lf 31339772796967)) (node (lf 193522637217824) (lf 8707809066472044118084) (lf 193522637217824) (lf 193522637217824)) (lf 17249018049)) (node (node (lf 12282159251) (lf 136347495530520) (lf 12282159251) (lf 12282159251)) (node (lf 2072765) (lf 7231970430594467725324) (lf 2072765) (lf 2072765)) (lf 136904835915977) (lf 3260741)) (node (node (lf 15101075617) (lf 7822257252446690033710) (lf 15101075617) (lf 15101075617)) (node (lf 58829979639883) (lf 7453367401470543560740) (lf 58829979639883) (lf 58829979639883)) (lf 16846315699) (lf 3506557))) (node (node (node (lf 13221798021) (lf 954870336271843392) (lf 13221798021) (lf 13221798021)) (node (lf 7315365901) (lf 1116998268758130752) (lf 7315365901) (lf 7315365901)) (node (lf 135804116066455) (lf 1654858) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672121417788)) (node (node (lf 11745239183) (lf 900812289282998296) (lf 11745239183) (lf 11745239183)) (node (lf 1515577) (lf 7231952413996934955016) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 134153707094086) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 1794203) (lf 9150368779262130241576) (lf 1794203) (lf 1794203)) (node (lf 581699) (lf 8707854071681992327180) (lf 581699) (lf 581699)) (lf 16846266603) (lf 3277139)) (node (node (lf 88859811120685952419553314) (lf 8264979114614571089974) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551661581) (lf 103365233573926) (lf 59928551661581) (lf 59928551661581)) (lf 16980582645) (lf 107212048302096))) (node (node (node (lf 1122313) (lf 136352529055820) (lf 1122313) (lf 1122313)) (node (lf 12550856883) (lf 1008922871206674508) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 134156257230956) (lf 121510733373595) (lf 121510733373595)) (lf 9445872513899808129212)) (node (node (lf 88520417976457) (lf 954863182198259736) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688377) (lf 108860778528776) (lf 16711688377) (lf 16711688377)) (node (lf 15906709733) (lf 134155988795496) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 14832607381) (lf 864783492532666408) (lf 14832607381) (lf 14832607381)) (node (lf 1026937276495052932) (lf 129752305074196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906717924) (lf 3539297)) (node (node (lf 31338833174565) (lf 954863182198439990) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101141137) (lf 103365502009386) (lf 15101141137) (lf 15101141137)) (lf 16577781975) (lf 136352529055768)))) (node (node (node (node (lf 1204359) (lf 954870335063883822) (lf 1204359) (lf 1204359)) (node (lf 128105521160329) (lf 954865381221695546) (lf 128105521160329) (lf 128105521160329)) (node (lf 51132995624981) (lf 108863999754296) (lf 51132995624981) (lf 51132995624981)) (lf 9445854497302812360888)) (node (node (lf 900812294115631238) (lf 119859854573658) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 16443187349) (lf 1135030259722092640) (lf 16443187349) (lf 16443187349)) (node (lf 14832853205) (lf 107764756545596) (lf 14832853205) (lf 14832853205)) (lf 8658067553)) (node (node (lf 1243039678253408274) (lf 1135012667535654936) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 68723839311931) (lf 97865930522636) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 3359035)) (node (node (lf 1318945) (lf 954855487496159272) (lf 1318945) (lf 1318945)) (node (lf 1477237857281671176) (lf 93469494558756) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 1657395039200723048) (lf 3424633))) (node (node (node (lf 2483200005) (lf 1116999922186387510) (lf 2483200005) (lf 2483200005)) (node (lf 1053937981793255562) (lf 105560633081920) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098999269653364932) (lf 108864805060676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16846250171)) (node (node (lf 9887797105876965343236) (lf 1134986279256260624) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 93467615510536) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 129755526299716) (lf 942183) (lf 942183)) (lf 3187075)) (node (node (lf 14429905047) (lf 1008922871206674456) (lf 14429905047) (lf 14429905047)) (node (lf 1441222253865304120) (lf 107761535320076) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 136904835899561) (lf 3260743)) (node (node (lf 417827) (lf 900815588086579246) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 108862657576996) (lf 981897982089117834) (lf 981897982089117834)) (lf 68727597867093) (lf 3473791))) (node (node (node (lf 4764803079) (lf 1135014321366990912) (lf 4764803079) (lf 4764803079)) (node (lf 1360147563759878158) (lf 109958679593032) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135254360244374) (lf 1720402) (lf 135254360244374) (lf 135254360244374)) (lf 139105067180221)) (node (node (lf 11745222791) (lf 92366493253656) (lf 11745222791) (lf 11745222791)) (node (lf 31339772715033) (lf 7231970428395444469768) (lf 31339772715033) (lf 31339772715033)) (node (lf 8929278100447367282850) (lf 134153975529546) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178773)) (node (node (lf 14698111115) (lf 819747496258879528) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 91269397528596) (lf 1630403) (lf 1630403)) (lf 16040943787) (lf 3424599)) (node (node (lf 96218610196615) (lf 7600923349557583544374) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 127554489745446) (lf 61028197556295) (lf 61028197556295)) (lf 16980549861) (lf 107214597963800))) (node (node (node (lf 40134926082057) (lf 981897981551394894) (lf 40134926082057) (lf 40134926082057)) (node (lf 16308986035) (lf 1117010363385823308) (lf 16308986035) (lf 16308986035)) (node (lf 1126020867820175514) (lf 107764488110136) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 1056887)) (node (node (lf 720655664502898824) (lf 1135007169977434136) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1531963) (lf 8707809033486695284744) (lf 1531963) (lf 1531963)) (lf 16443613413) (lf 3424553)) (node (node (lf 990895282853200020) (lf 9150449844055423057960) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 98531217785703672605851654) (lf 103364025614356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 3260777)) (node (node (lf 57728185999399) (lf 927841586313281590) (lf 57728185999399) (lf 57728185999399)) (node (lf 123159128375440) (lf 120957688315946) (lf 123159128375440) (lf 123159128375440)) (lf 2039929) (lf 900827139132686376)))) (node (node (node (node (lf 1335435) (lf 1008913530592428078) (lf 1335435) (lf 1335435)) (node (lf 8560118005452542083208) (lf 8265096210403906191418) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 64327672045637) (lf 120958627840056) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410180968632)) (node (node (lf 9597722763) (lf 1117015865977405536) (lf 9597722763) (lf 9597722763)) (node (lf 16443023509) (lf 6936606350433440595976) (lf 16443023509) (lf 16443023509)) (node (lf 16980386013) (lf 115461338054716) (lf 16980386013) (lf 16980386013)) (lf 8658034753)) (node (node (lf 1220755) (lf 1117002666804314136) (lf 1220755) (lf 1220755)) (node (lf 12953559227) (lf 108861046964236) (lf 12953559227) (lf 12953559227)) (lf 1908841) (lf 3408193)) (node (node (lf 4362346513) (lf 9150593959243499175976) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 107763145932836) (lf 13490512009) (lf 13490512009)) (lf 7718199347) (lf 3539321))) (node (node (node (lf 10000343173) (lf 954870335869190202) (lf 10000343173) (lf 10000343173)) (node (lf 2885984269) (lf 9150512907644345892928) (lf 2885984269) (lf 2885984269)) (node (lf 9003002017000365523092) (lf 120959433146436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084845)) (node (node (lf 1171471) (lf 7084369458605781860368) (lf 1171471) (lf 1171471)) (node (lf 135802102669463) (lf 103363220307976) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 8707908145663846449220) (lf 1990885) (lf 1990885)) (lf 3326211)) (node (node (lf 10330428896601853558792) (lf 119854284357656) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 141300197728441) (lf 111060070252556) (lf 141300197728441) (lf 141300197728441)) (lf 1049465172316979368) (lf 3244363)) (node (node (lf 1466531) (lf 1116988373153185838) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 120957285662756) (lf 51132458688581) (lf 51132458688581)) (lf 13724936103172250566740) (lf 878304191582781456))) (node (node (node (lf 11208302727) (lf 1117002671837872200) (lf 11208302727) (lf 11208302727)) (node (lf 96218677297294) (lf 954873079682203720) (lf 96218677297294) (lf 96218677297294)) (node (lf 67626072694859) (lf 1802332) (lf 67626072694859) (lf 67626072694859)) (lf 141304224653501)) (node (node (lf 1187857) (lf 900815587817930776) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 103363220307976) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258181) (lf 127557442535506) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 12684845197) (lf 8264961092519480180776) (lf 12684845197) (lf 12684845197)) (node (lf 97926090784102505085681668) (lf 8117333085738890510356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 9224444023324234301610) (lf 3490139)) (node (node (lf 127004935774343) (lf 9150449851752004452406) (lf 127004935774343) (lf 127004935774343)) (node (lf 16040714443) (lf 103365233573926) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 13086851096))) (node (node (node (lf 79791760605869320014209030) (lf 963886881576763476) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12416606357) (lf 136347495825484) (lf 12416606357) (lf 12416606357)) (node (lf 53332555817037) (lf 8560181064089500958776) (lf 53332555817037) (lf 53332555817037)) (lf 974959)) (node (node (lf 10134659219) (lf 954865381221548056) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 134149546344456) (lf 103916399648939) (lf 103916399648939)) (lf 16443547813) (lf 3359023)) (node (node (lf 270359) (lf 900812291967615016) (lf 270359) (lf 270359)) (node (lf 118210990497927) (lf 8117450179329202356244) (lf 118210990497927) (lf 118210990497927)) (lf 7584210991) (lf 3408241)) (node (node (lf 57727112224777) (lf 9150539923744552026166) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834460741651) (lf 107763548586026) (lf 47834460741651) (lf 47834460741651)) (lf 13872528070710259515448) (lf 963877533915988008))))))
set_option maxRecDepth 524288 in
private def p23696 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdbe1aa836e86cf0d541b343bd86b20ef21dbc359076d0ed61ac83b4880f0d6c20341e9837607a20f2c1bb03c907ae0dd81ea847306f411c440f86b6103a204c35b0811078e0dd81e2870f0d5c1c34279837e09e211dc1bd04750e261ab8388870b0d5c1c2438186ae0e021c1c35707050ee61ac83b887770d641dd440d86b61032681c3591a0537fe1ab8dfe9bcb13ec6be4dbd837a36f226ac4d51bc90cb60d3832c9a33012468c4d29837634a221ac04d0869386607c826b1c2f363c08d4e15827a384e3b386e38f321b8a708c11b1b520d8a37bc7990ded1c463cc87109c1f16ec706c3631c171cc43c74e0981f225da703c6dd0f1d381628d85130c2d380e27c836e9c03017c03583a89bff01ac28e83888c5306fc317862904f137f606b80d300490d8e1a683629bf7004c26081c89bf31a942554df5893612d24aac955083a10645be4955970a109465547799bea1de446782d312a91de616e87789bef18b424c866c9beb241c4e982d712d9102e1ad840a9be706e40208dd509760722656c1b90a26360c00581e88eab107465644638d3a118c1fd87590eb61ecc3d487630eaa12ac0bf84449bd3068c6f44463828e189c1fd84629be318bc185495380860db22a0c5130a8123a63b387978f321e5a464c8e912a6233416a88c892a70b8416d895291d30b8c16c82df11d137be289853c9b4f017c01f809099cb14046d34cbd971e32f420d8ce492ef0d3401c81191b520d8a4b1c977062a25aa205c5b1081523d64b188f49bdb0d6c1aa843c98bb31145b8841b18b9102e087840a9bd7245418a89029bd31a942558d5d0675379e1ac855d09ad3796264801b03d1277e020805f0121258e4ef82dd05a6258a4efc97705ae277a6f1c04f06dd23d647a88d905a224526f0c1050819377e009801b012137766e98dd49bb7005c0484dd9977a104c5d84dd784f200941168155061d375602f81e89ba7146c28b868e84d706dc1354dd1849e2c226e7c35b020a102a6e6c62f0619372e35583449b930d6c205477991d60b44483476189f60722364c7790ec21b226e3c2cb026602526e2c1bb0a26079239ac32b06891bfe39a86fe9b87030412c4dc18c5e0c3a6dfc14d02f136f62ae80af047136ee24f83f89b73069c1a04b29962a2c6c1228b289b6f137c2964db584c22d3e2c4858509ad0d7e1a6835e96832d0465a8391194d2d061c9838f19952cb6596813b160d2ce63588348966b2cd45a08b3907822d3a5a0cb3516820efc59d4b438726137c1b14b41878a2cd65a18b4107962cd26d9c6890d0618726d8c0351b5f13941b247318ec21cc236ec7610db936b617185ba9b570d341e68d3d1a9e36a639986df8e361b7a6d3c04f039118ee25e84bf0c75343628e8d0c9b4b13bc2898d729b471ac40d783449b431ac40d783469b3f15fc06082569b3b1a543118563090e193c2ca8d9b8f4e1ea43bf432d865a366635583469b2f1a5c0d18d9586360cea6c9c57f0aca16526c8c6a10959363e38186d69b1b35cc353868e9b17182c309868e8e071e843814d898aca159c53e4bb5976a13ac2738cc2976b2ecc2718bb49b0f043c2074d858c3e1cb26c1c4f50391360601783609aff13d46bec047039135ee0a7814b076d35e62ba8025029206526bbc7b30dfd35d639a87429ae718ac31484d6839306e40e441e78376079a6b8c0a5077134360dd8d0c9adf15641dc83b5003e18c426b4d6d89e2184429e4d6b8c5a12643374d698afe165a6b3c57f039a09626b2c0a50775358e2778d618aa215ba6afcd59095a3576392876b8eda1daa6adc2d11ab3068c19e4d57808a04040124d55893a12d26a9c04d06d535462e6866c82fb033c0d580f682f705ec0c4817c9a9f109407c811a9a9b0b7416b89d4838713840e147a380f61b1e376861f8f461b1a30dc61f0d0a186a6a5c1b3038531c61278c709a93199c2b84d47849e2cb26a2c4c3097a08da6a1c6430b791af635e878d0b7935062f98137059134fe010800d06d534f62748039084a0d9269dc4d3097e0dba69cc41d01f6046a69bc6ef0db71dec36d4d358c0e18343474d3380920daa698c12d0bbe0504697c6031a5b1b9c3b6879c9a5706340c582650d1a0b2a04cc12b0bc20acc301870d0f661e5204bc0990016025a690c3591a4134a6289820d0576019c0f44d218aba02bc1dc4005800a000c6904101820203fc0ca4d27889e17d2692c12516d119ce2c583e68ce319c434186729a4701a40124d218b3a09aa68fc24517e1347634085970f621cd63d9877c8d6f1adc39a443586aa10d268dc3c5187d1d3e35e874e8eeb141c1bb46bb8d761dd2383c6bd0e0d1bd63d186f49a3313cc1aa83a106d510d627e843506dd1bce3d086f29a2f12b40738d158ed21b463c286d08aeb04c409a80248ae315d425e85709a2704cc09780249a2318b40a784749a1f03040724d0d80d607a2361c1a7068d1b062bf86a10182068425687630ed21b0c36087590da21e0c23280e307921652685c08301120092684cb15049a2fea683cc770826321a682c18b031e05e2681c14b029e0eea64ac3cf192934060ae8165032933fe0c6819102f12bbe1c6839315dd33f63418cfb829a0c3267cc06300ce065267bc04906dd33d6127824516292e56122824b17292d1e5a38b4b079a33a25a3c3cf07962d1a19cc1a30671) (q (ReplayFast.packedGroup 6 0x355a78bc5e105b617f2504c09914113c260d58f091e2b0bb47874f138cfa163a77dc2db1df53c4616d812b0bc20aca784c1ab1e123c3e19483409e1b2c9c1268ba69e172c641268b9a9b13362454b856914f53c260be8ee3019e1a1c1328edd05ca375425d84c50ad637cc7824e8f837a08b4747830c9e0f14947114f059746318c781c24d16453c060fe8c609dff04dc22c4efd8bbe17fa77dc12b1dc13be62628238821b05240b94109821a04240ca4e7f99aa39fc5a54ef78ace318a77ac3a300860252779ceeb0ace2522778c3e707e11ec63d88c629ddf14946354eed9dd625242b389309dd715a46eec5651259240e4a3894b1206159418c8c32943329fc50c892f150215943128319033a3772774c14b04713b9e1d18e969dcb0e9c2a14ee383563b6259ace6d16693b8634e8e13833a384a76fc47f0ace33a276ec32b1b313b6e13186871db30ca41a34ed7829a0c8c0b94ed5829a0652769c14d061d3b460398e809d9f1a842b286230902193a766c1a705da372a765c1d504cd3b265ce8b1b047e2fba763c0a30df3154c11b42578afe0c5411382530df21bf46bb872304ae060471e4dc1864e370271ac1a31c6915160a68dcc8a87150c25d85449a2b34540714ec581ae07841324ec38342395c0724ec1880a115275fc05503a53aa62c58ea89d7b01cc0a04ebb8d6212d275cc55b04713ade311864e9d6b00fc0494eb1891606747584eb3826e115a5a1c48b16853ac62558dd10c993abe2a98c329bbb1a5c6ee4ead9bfa0992755c35b06b211ca754c0db04c93a9e0a681769d4b0bac1a48ea38d0a1a1c7504b438aca1a5c6c88dd70ed219f45a14ea183aa09940c982ca9c3f036c70f46cd8d9a1cca74fc06f1d3b072c28f82209d3701247014e999b56024274bc04306d13a56371872106793a4e28c83869d23053c24a81789d1f041c0124e8d8eae1d9a745c75b0ec93a2672d83629d0f1d4c3b184ae9c6f1aa471b4e858292052c6854d79817635e2741c14902960092740c12b028136660d58d988e8b1d6c3a240758a4e01d47074dc1829a370273ac57f01821d8c3b48d770da21e0c6cf8e7501c52c9634286890cdd2c865928b1d077e2c8273fc3c3188517ae2f5868e9cfb0eb473dc58107b139e62d5868e9cef160412b4dbf834e36fa73ac2470b2939ce29686bb0dd939c634382649cdf1c943b584ae9cdb39b41e683c7187139b661f83c318a1364e060857f1b2539ae345830e9cd3154c11a4e678d32399619d864f0ef61c7a39ec73d0ed1398e03980e49cc338a42ca4e13895e384c0a04dd78d42375c6c84e5f80920da272ec25f04ca161411c4e5b8de21cca72cc07301ce395e68a84ae9cab189c1d684649ca7344c1654e5181920f6a727c63908f1393606183db0722165a725ce2d0b2939260a384649c8f017c0f34e45829e11da721c57d07b1390628e83869c7f188c2324e258e361eba33cc6630881166631287b70afe089c3be8d770e2e389412b45938b3219e42c94e3d8d460cea71dc6d30e4938e606782629c6f127c7134e358d4a0cea719c7830b2d38c631684769c5f15f41b983da9c5b1c9c3c44e2b835a12d2714ce21095d389e0d484b49c4b060c17e4e238afa165a710c76b0f0d1b5636a80e49c3f162c1314e1d8b02096262ec95518b9386e27983669c1f039436a85968e9f1d3c3974ddd8956375e3278dd18ef61d926d8c1f9174d36be0d383489a2f068405a8d169b57016c02e81949b4b13bc29e4d9381c6165436ac6d50f11360600a80909adf13a47074d5b89de37ba6a8cb9f09d22eaa6a7ca9d1592091c5584d0f81a6097a5a1c7830b2923d60df8dd68d8311fc36044638bbe118a464c1bb1bb91ee634e84aa8f6f1a546c9409985b602623dac3cf1b611ece0178b428f63092c6e847a9919223d23d3c1bb1b491e861a68dae8f330d346c04793807236aa3bac34f0ee9070e0d981c28f1b1a946ad478586b235ba3b6c0391a9d1d7e3538d508e53067c6874379869e0de20e9c1b503a5073e0da81ce83a306d40e8426d836e09b21b0c34d06c10d961a6836488030d4c2004377869e0dda393c7290e4d1c5639487148dab1ca436a47498eda1d2238dc76d0ebd1b4e3b686d28dcf1db437340098e360022378c71b0de11b3638d86cc8d971c6c365470b8e361c2a3c1c7850f051d1e3c287468e7b1e1439e46fd8f0a1bf23abc7990ead1cee3cc873a8ef71ea43d3475b8f521d6a3a0c7a90e811c663d487188df71ea437d46bf8f661afa0c3c7b3030d1d663d987588ea71ecc3a947438f661d0a38bc7b30e2d1c363d9870c8ee71dec3c6473f8f261cfa35cc7a10d710ec63d083b08e971e843a546818f6e1a023b8c7b50d011ba63dc86808d7f1ec434044b98ee612e235cc7710971061e374818680131afc00446b58d7200221d8c6b500110d461a883b088070d4c2014e0386aa380a6fcc1a31bf137ce1038df2995b0824656495386aa254a4efc20713bd2ce60d78b389bab06ec6ea4cf786aa33da6f1c3551bc5379e0de8de69bc30d6c6f04d91834236426acc6a51ab135ee1ac8d7a9b0f16c46c34d6586b2359269ec34d1a7935560d48d549ae30d646b84d3b809234ea6a9c3551aa534ce1aa8d329a2312646884233837a08ca11bc1bd046d08d60de823486db0d541b6436b86aa0daa1b4c35506d1) (ReplayFast.packedGroup 6 0x15ba7b3c55107713d962ae83ba9ec7053c2514f6189463d7e0a784789dd707fc7754f5d960a2e341268b5486ef141c1c8805706ed3d6e6a1878f0dba34e27acc2b503d13d5e2848ebe99e333c45a64f558a0e0e442964f5387da0e12678ccf1049a2f12786cf0d19d9046636f81189ea3175c3354eff8be63bfa7a7c01507711d3e3a783649e9b1bd43764f4b89d616746a5826b0e061baa7a4c0fd0b3e100a7a3c5ff067a1e7e393879e9e8b1c9c19e4f438e0609aa7a0c4bd099a176a79fc39d0a753cf600e800f01793cee00a80bc9e7313bc29d407980aa04ec03c4d43883a166c6a14f37883216ea79ac281043514ae283852a9cb7352c72d836093a7274c16d8a2a9e6713bc2b74f31805e0d8c6c2807a8e6f1af439b4db7840200bc399872d0d961aec03e82db1b6d3cbe00581c89e5b13142b54f2b8b9e15c2794c5d90ae13c9e27b85db099a15aa792c6610ad53c8e25d8f21898a15ba081c10304f13c7e0968efd1a5b34b409e4dc394461bfc6e14f1d89ee19842ed4f198ee616ea704c4251c113c3e01d8f0f1a953c5602b807c92bf00dc09d81fb12bd3c3e3768a938d762a4a784ce891a953be64978eef93e60b4c16d8a389ce7138473981c28d83051c31386c09dd700b40e148a991520b544554edb8a3a01ac0f54a97806e04ec54b4ed9876a0edc262801503d53abe1ee8d209d1f119c6b24e7b80c20e1a1a8c09d0a960d4273cc4fd085e33da71dc10f0b6209e26d6c04306d534de2798cf693bb293c16d89dc85b3167407c82d904d61c2438186dd0f1636b408c42d985ae0b64691c1191c0e16ea54cc0a304652a5e08c8d3703850de61c8850700ae0de24a9c4fd12a52a4e1c685071b6d10062cf80fd08012a1e3b986ee874b010c1d2836a94f316742dd4a678b4a3782511c57f0b29286631286be941306f40dd82608b5f16bc73c464f8c4a193a502c4fd1a65280e2ef85fa93f3154c2b549a1819239ea4b4c69d0bfd257e03e86c78d8e352a4aec1950212348a4a4c19d128704f43718767095d173635385cd0c3124fe35686188edf032c06680248e331274387c6ad1c4d1bee71d833c8d2317c416645298d0e33e413243d3834212ba19fc1ab05e70bcc29441458356033c0a28eda84a704b42ef8444828b051419f8edd120236220a2c9011dba3c240d58959067e051406780a31e32072c78a8a95152e250c4ae82e5140a3c4438786fb13f208940598a230632094a0a2c9010d222574172833f0356033c78480a31e323c544ac814506520d1c49f876f144905160d580cf1e12028c78c8f1507a61a444ae82e5067e072c19483471292257c788870f0e321dbc112823912d21314312831903d20bf40a28cf892933c240d5895901463c540678f1912ba14944a4823913423b742b88eee9343033c0d58d291da91a461e9833f1e2a3c2405181ab12b23b743488b3906822a644d0831d05c608e42a98c228d230f4c19f81ab12b2033c78480a31e32072c78a8edd05ca280c11c831d1b420d1c54c89a10d2214945044a03867e06ac4ac80cf1e12028c78c8f151dba12f42a98def0652368454c8eef13410f4e0d583d312070b9478743d3920606ac4ac80cf1e12028c78c8f151dba280c11c855306520f4a501c1ab019e3c240518f191e2a27e618e83470edf02ec0a6876e92070cfc78a88d512030ca46d048cb84d216d415443d3814608e448184bd0a4a240219fc95d05ca06ac4ac83d3019e3c240518f191e2a3b74465833f1db1252625e8553120337bc635433f8146033c0d5833f1202252405d89310ae21dbc0a781610ace250423f8c66920306ac480493f85ee0c6475782389203028c06780bb0ae21dbc0a7814d02c208e448184bd1bde3bac6358525120224fc18c84811949232e4ae82e5035625641e980cf1e12028c78c8f151dba236c46b80bb065223442b88347091a158c3b7814d02c2232c18c8ca493ef236c2b288d693e307ec5d3495d83563c3a4acc2ef0a531abc1a443d392b20f4c29481ab019e3c240518f191e2a3b7405d83291b7215c41a382e50ede053c0a6816112ba28642408a7892bb1234633495987a614a42b2856914fd254655e8c2103fe2e6a38ac19d0e291d063b387690f2e1e0c301867f0b1d0f4e2948697033a06ac0678f0901463c6412e81cb1e2a06f405980bb065236e41a382cf05ca135468684af0ece1d8c3b287110f2e1d643a08f1107a61dbc0a28149029e05340ad8dbd04720f9c25e84cd1afa09e415485b50c0a14944ae895112ae25642408e548edf13543418cf9032a07a47478ef887a71a0c4f88569091a0f4c1d583e713ee0eb4501814f08f233e408480248a5306740d580cf1e12028c78c81cb1e2a3b7478e80bb065236e41a382e505de1a0c53389f90a52283438ac4af1e221c543b749f989aa06f402f8dd5004a13140a482391d1e0652294c19d095e14a43b3876907d61c443c18f1112ca27d44fc85250ace15f42c84a678ae206745408a9b0ace03c429483eb150e299c690878718aa1dac1d684ad152611ec7224f1d9dba06ac34886a10d3a0d241778a9a9e37344c012827105913c661328687068e0c7472e4a6795362a1c5408567134f15f42ca45298a8614a44d38a671536149c78c4529833a12bc3b387111e2225944f685291e3301dc5634f1583563c526abc0a3037a))) (q (ReplayFast.packedGroup 6 0x41ee2918ceea0f3173c30c5077899e163283ac68b06463b4c3b88172a0e70dec22850718a9a15b2837c14d064609bc186506d837606fc16347718aae1ce2063c68b0d0e031a3adc75b0ee141ae141866aa0d3143429e50678a1a14ea832c54d0add3e9e2c38fa6a0c709dc1864c9d8d2616dc2ff4b33993a2ccc64c4ea59d4a0b1a830c14d1ee14176173905ca0bf0a54335505d83aa41727e9c28d1fa5417613982c6a0b71154228813507093fb61ad835708a13a96139826f169e008472e4d2b85d63a940ea8d2a9df714e430e4e9f8e2a3bec74f8feca0b30e241d44605837a06ec7f246018c0a19dc30050578d2e415a06ec0dd0329415e24684a6a087115c82184509cfb029c11b47459caa1d1473e4a198bc228647f6505589323912696cd2d0bfd414e34e84aea0a304dc166504f9ffa3972365c0711df50de602b83790d9601ea826c32b0ae1412e76e8570a0930cb42b85047831211d2222c3fb0889282e17082d314152ebe0ce8baea08b38dc2b8504382621032820c1d505ce086a81fc26f1ee140f61378f71031e0b3281dc12b05611ad630f86b4a07311dc23881531b9140de34e8714a06b1a842574ff98d42129a5a0c18507b52bbe5a08aee8133148c04c452b80ae3fe42955033820204e2818c303032940be2f082db0c052ebe3508baf095d2bce0858194954b40bc57983c3154940be1e08af0a05b04dc16540998d360262815c03b1a9540a63cb85fa8a07175c2815011a02203da813c10908193d4657e8cb7071e33320bfc3fb19c5050e34586871ea104fe0a1817f027d409619486c2a0470e1406b825ea043079c035858b1f69407e17f82a6a03b0544685501b85c6244a5ddc06703d1258646b897505a625825d9c0a501792c465d98b1107862eea80cca710aca29d280bc565147529662b2856714b12996532856914ad079e03581e6a00b019c802498d8aca159c4c64d2f8bc234bc768501580aa3f9a7fec0d31ff92bbe57d8aef15d11b16362807aa027162c1f85011835a0fc2807c6870d1a1872806c00d002a0252805c05f00ba0b32804c69d200f06742574a1994321e52802c2bb03d1400e1e483d89fc300347f0500180ae3cc239ec73d095d3ffe1918fa09ffb028c12f4d0f87be34846874fef9fde3fee0c980f686731a9473783389ff31b2403d4ff783560d227fac58b07e93fce343868d0c293fc60ea82ca9fdf12f425d8fdf01ee1f9c067858c9fdb17843014feb84fe05ca7f3c02f1fcd3fa61d380969fcf01ec6c2cd850f313f96067825e975f1da4598c7830b1d2cbe12e858c961b2cc41e08b2e96172c345d783c916152c361e783c116192cce1e18b329fc7028c05e4fcf8bc21c347e74fe1802a024a7efc189032203da687c58d1a1e0ee27c6c02f072601540e88f8d00f53f760788fdb807a02f24d2c1a502e526264c4856913493f661ef8d709faf00e4212859d1add3f562ce80f904d93f3625e84bb1f993f4e13e830c9fa3069407b4e8781f23a1a7e7c7950bfd3f3612e81e7002a08da7e5c0ab046d3f2612e82349f6f0d1c0c4830c9a73107469c4e59833239622dcc4e30b7101e60fa80789eb7138c7ad4dc38afe370a787c4df1e1d3ac634b8eb09da306647684599863216627d8c50d1f6d34560d08d148a53035c2944e7d819239f272ac1471ca93eae0998fb09eaf07e47ab4ecd86523b32748c1a91d2137d63548df48f6b0d343da47b3869a1eca19cc6a50671299e0208faa885b10b45334fc788ce0eea7e2ce5d04653f0e23e8df89d6717cc7594fc18a1a143c34743a589e60e927dfc4f31a650ac62f082b09f7b086427a82209f771324260853a9f7301a41c143bd8aaa0ef27dbc54d09de135a7dac51507093ece03281949f63076c16549f1840227c27d7c2e905e207927d6c27f04f605da7d5c2151b051f9e06881948fcb1f943f384d69f5315740578499077539362be80c30e4a1c8c36987490f0639340724fa78b06135a68ac0c11a2a36427d2c5650d2a165275dc1af1d753e8e056846f07753e8605182389f3f1a9c30a4f9d834e0d127cdc5d50c353e6616a82d312893e5e34e8efc9d0f167413542538d3a067474382529f2b12044984f938422025254bc41109fa33da003c1ff09c22a5c003895e8a8f1c0c0db86b904da151c7b74a87950e352a7c8c61f0db13e3e1058dd49f1b1bcc3624f8b899a12fc2b94f0980763c2239cc0a3046d1b2e365873894db104c1df8a6c9f1313e46994f8788ba28722dcc6410b71378e2808de283a3142402a81f903a13e1614f82990cd536de1c98db69f07178435f4f818aa608e27bfc54b0d71357e0d186a51abd380e0268e029efb38842ca4f4988ba3d2269cc59b1c0e34e278ac8e90c053856096819d0d2e385425546c78d8e3c5235ec6bd0e5d3cb625d8f2c9ef70e8c6d6411982321cca063c32f0cd5031606280c707613de63bd864a9c0f381c2de4e77819239da719ce3306793dde3508d911eeb38842cb4e339c661c8a736c7730eed361e1ad8d868f1f177c096869f05c20cf439086e30eae1e5c0a084470722180a398c63902b20c3a002c4e90f161e3c3818731000a0d8a732c6990c463992590ce6d16413dce5828b6507862d8a720c06b1c813dc61928dcc9b1f363c1364f6f85ee08e27b6c51107093dae316847094db11745364f698aa6) (q (ReplayFast.packedGroup 6 0xbd27c6c8d113160b844b74d6b8f5230724bbc0fb083625da1dec2ab02870ad415440c78d161a1c7c680c7065e19ac73c866e818f050c3438f8d018e070c6be838b01be440c19783eb1ad602e41de9014a2131ea48885103838635f43458687065e19bc0e18517034a05b40b080eb032a40145dd82c105414006637842516dd3e3606390649b6307cc7394d519aa213ac2768c4493e307c488140c793e2175c0634bd797ea09046314b91987a2b0e632842516d127c62eb84c1097a13640a1838b0386037c34586871bca13e42778edd222e095406780f3065e02ec05c866d221205b40b0825d1f420aac154819520de42e417a805300d217dc4f88aad95862b1c5568aa895872b0c6d88b90958707fc0f88bd693e327c45638aa915823c3c56149f18f462e445d38f8d173d25464a889f1158e07f45544ba1974240045cf4b67877e317a5b2cb6516d62d8c5368b66a22f050c1f590a6955b07fc0f98aaca22b166c2de511395922aa41208ab0a223308c5e68abd173644060f89100a02b405480ecac517aa3e660f88ba28ee3312461e838f1589050e80e81c3065e3e640a183f11afa162c3b88b94a21f3124562839118c14076197901ca21b2b1463081f917a9441e13d9106a2171434277853ea07340e42038e88a03b40741f8858b1d8e153407980eb038637942b791098d161a1c2eb866d0986130425f8dc1017602e40b68161055206540838d1304f1441e16682f4a03b1a1c80e868b0d0e127c3364bdd958a2e8c0ff8c6095a72b4c5d681f117b9398617a827b20a125fe4c0896d12fe25f434f81a31cc144162e78f9ea20701543d150d18aae08d486884d69a130904684510180aa43f2273c4e709b62f0287fc6870d1a41e287ec4e70f4700b43d18d4aa17306fc85c50fb97da43e61238b18a1ef00e42128d6e8b630a04335410f8b62043a7c2c4e71a953c5634586871f0915162728bb483873c5404785450b16070c7cc83f0a1e7312461e838d18c13c562a280cf0c0a070c34586870d1a069419780f70cde050c86281610036008c7f681951e2a04e2873cc6321e62e8a862c68b0d0e19ac0a190c4972b2e5487350f597e209045cf4bf3974209045f950f384822fd2877cc6317ea091c591454583860cbc06381a50a8a43ba5cacb9517f608f45d450f197de091c6194cf5848633d45fd50efa12243a280acc63189e4054876c3c1187943ae1238bf4a1d3318c5fa82451859439e5f78c3304822e7284cc68b0d0e426283bc3eb20ed43963508f74a13b1a8484e50e38372071401250e1864a0c3a83ac6a121c1151683a828b0a8910260848408a1c3159c730507fa06a148c7ba505b8a46165a7ccc68b0d0e41fa5c3c68d0a2a416c8554a079472159c52748f19f32281c17088f096ff2e1c20c8b7ea02b2e8c5ea8c3d158a13b480a4b0796462e8c11f8bf4838715340e190df019e18143458687034a0cbc870808f01ee02ec05c856f0982175c277866d043a05b40eb8b06a1c315340e1856f065e162c34586870bae19b424f83f0960f2c1c01250df838e15ba86ec6a30679436e16a82e111d93d2e07c8f4aa087199c14784409d13317c61e8c4f14da315a6fbce210b25070e197854d03da1a2c343868d0ade136425f81c7214e175c27c84ef07c637dc33684a12086101c6308c65187a2e8c6248c570076070c1c684191d1143667378d58a1af307486acc610bf23192869c1bb0372087a868c32504ee3732867c19d219b1a8473044a99efa12a27a3c1a30d4a12bc6ae8e349d3f1a1c34685cf0c2d37c634f85f70bc23e647a34dcd9be23a7c6e650cb8d461652864c35706aa0ea2863caf304f143162e48b4e940f3e6450349d185a62742861c4951c4d389634c83171caa389432750c180b2074a24dc49b0cd942fe2e482a88eb7120c3ad479f8f3e3bf2829c1a120a542f60d184aea1771dec32450b995e60092386c69d0e1942de1bd8eb2821f043c206463f8f2e1afc31f85faa12b09bc84a830c918300f404948a9918222a417082db117d230646288b505a62302082c105086d42d659e839116911c4e0e5871291cf23e416a88e6a03b19847154feb829a3fac1864b0785522bce0838af28e7b055480e43958e7a0e52525c69d0d3e292a036c0cd00d9282e014802b160d23ce47982d51225277650589dca167139c4af4be380ae01545f14fab9f563c6a858c4f120cd42be2799066a15b38ac1f850ab8a2a0e027fdc18b1ff504ce066813300d9429e25d90a69993006400a800b03b6344c0364af99992339c1c88af8a1531a2c3438fc120ce429e25e858ca0ef132483b50a58aaa0ee2851c0d107e10286050809f0329019603283849683177c1b98b41088d42862ab8236a13f02ac0ca509d8ace12242c78e211ff1426e6e981eaa13319a414d866ea12f09bc7b89095831e0b22849c39315453ac631283191d6142462ab8234a11f005406b8e5c911f3fb4447508d864609dc67d48e985b623a278ac1d505ce3a92389c51f04391c3682985df1e291b9e15887130e1a1dac37387950f7204f421185fea11706fc166508985de2ce2843c7490e494216286853ea10700641c25081837606e410c507f893e0cbc337475b9caa189c3ad4d2d825617846965075829a41d27e5cfcb06193a7e0aa823691d3067482988e90d3a3a7a83ec53b0445) (ReplayFast.packedGroup 6 0x36ba37dc19f0df518562f386148df71bec0724e298d5e3fda6b4ce291ad13af60cc8ebca19314bc86450cb8d420f4a864c5351ae5020633f859680ff06944d2866702e90006040800100fd4316274876d0b3a381a855c3231da501d62bf80c100e9258e5628c61072630f2334c66912c542662be8116a1230e04855908d8a321a3a841cfc10a754086810854286db14041b64e419c8209942c590aaa0ff1ab425a505f941200946fe805f04c9099e0dd8266a0bb067c88d505b833e0cea82ac19f0d46393419d42598afe096437f8b40a07715fc2ca86ff04b12d0634d905a823b089c08e47578afa1a6c29185970f021e1c3ab8749168140b62d28406a0430864289853a96e3132c8414065898e01925b5cb71187e31a42128b6a9877108461d49639842258c5cd4c59987e316420d8b6a9fb301341b443b58ab20ed27e6c54f0ad93f2625086709c971a6c83f49a18d061a2430a47018346436208ece7713421d2438041178d46392c19b4003823a000c08b4f5b89de13142a78d8b0a793c561d6857d0d2a158c24386230b1e1e1c38d874908ca3c060c183d89d4b149c2c94c5398822c9c1e18c5280f300ac03c4d4389c6350a74fc0311eb5118e23e84628b63155c2d845458ac21512728c62f21c1292e34d8a4a9b8f17b482e4bcf85b640ea503c5811ca12576319908c8a2f18b482a423f8be640b20f3c51d03cd070e2aa8fd8818f0d5c4ae4005800a43fc11f9111018e070c34685170086025402f8dc71ad5145e0e190c5000a43fc28b911118c6307461e8b23079e3e324bfd0e52069145e71b8005038608fc063911101e203d4881910b1d3e41ac2b0868d183a145c3d48dc7059600fc0c78a0702e9145e2bb8517204243cc4bf8f0117452f361f18fb497830a8433182a6940f199c33082aa92c707cc5e646698cd207f40fb8b928cd32f040f78be48a070b7416f893a847f08fc1d180c6847f0fbc11f80c7000a43fc045838b2222070c77285030c7a3c540e485d7183a435c3348bce8a07031c07880ed000a43fc0e18ee5047e4444281868d1e161ea48369097161e155c7e48ea5212119a634586870cd619a486b831308f6258c6f48a069e173c2c6114f8d9f1a3f3484c8a389f9b0b7c171890892c729344cf82dd128908fe2a6800521fe08fc0e189630a1a36924b1c1c3018e41ac19791031f9a031c002911103861a3460e87a921ae425c1cf905f0f26258a7e6cfcd1c59431607880c6a1330b744975077801e005c04a506b80821d8282fcc31184a2e745a58f0f184d1bde28684f30a7d080e10186f70e410016002905f018e39860788f04979f2dbc62185bf18dd0066008801901292cbe0308fb4800b419427d81c3000a031c1978e3707e2162c80686f91c59001676e80c70116070c3b08004856b106462b40058a9a3ccc15a8005059e11ec1f78561038615dc3c98b2e879b2e8c591824918590ad6343854d0d160f3415a4793974631840f98bd4879b15340e1868d0cc60f3417a8f331f3d0f36147827b000a070c34682e91cc21a34166812f031e198c2a6868b20ca12ec25f84f90882372423a83cd07d616321e6c58b1fca348474440059f9a00143338e2c800b1a2c343854d000a0ad6336823f8bae15ba002c1c30d16031c34388c905d2145c6d282ad1f9a0ad41c5863d0cc60a3c62f80f122061e4c0028d51047e0f345e74e5b89f236b2622c18f08e92fae276803b1cb516fe2748039084a38342df4b4b969630c2002cb1d164e2c5c5958b0509be10942ce80050b7908fe0198c4506c21ccc11f86df16b22fac3b68bfc988b08fc5f84bcf97e208fc58e4b71979e2dc420f8b62979f108c2108c4496972e740f98bce961f2c3c5a54fef85be25127bec6a11efa3fe27a2c0cf01ed260628b81e489531a84254496d884e378a467c96d13020b844674bab97564372597cb2f12e6267446a90cb0d46066c7a28788965f357c46690cf12e916c628b8b2e818f3fbc83b905f038616c484c8e9f222241ac063868d1ff60b246b550998a1a13d429f5077818e3fbc782506992da357c4be501589c20e4402b87a292af23444b782d312ad16c67f79077213211ec83581c3202a16c488880c70d1a3fec1f790ff059241a43d48c21157a441c0fc8bcd1f9a43ea83bc5b121fe44441c58fef018e070c06f868d1ff641dc7e682cb221141de0638fef161e40562d88fef202a41ac83b506989ea41a283bd111018e070c3468ffb21fe0b2483b506b8d161a1c144906aa02b16c48888fef018e070c34690151f9a3fec16590ff20ef1ea46114fcd837a070c28b8fcd04ba41dc86850159fde031c5a545b187163fbc06381c301be0fac82f90c9037a34842d8814504ba3fec86283a1202943267f7905f2192031c7f78b0ea20f447c2b389751abe2672864cfef18c534266848c6aa18b1a348649105220e431282fc68b0d0e0a3482f45b18d161a1c2ab9091064a16c46e64d09959207fc5d44b0f9a122e5c1238b0ea2432bf45f381f11785447e4b78d5f130d2d2e6018b4b047e2f0a88ec51507c6163288dcbab1c79235e4d1897505c2235a88cd0a720c9445e03b81408f1f066c3c74fefa0ca031c0d28fee9c5b2fd45d1823d18592eae71690ca96a704246e4479396122e7c5cc8b5317561e4c5d251118356372e1958dcaa20713e483241438286)))) (q (q (ReplayFast.packedGroup 6 0x120e2478483113519be3e388830cde053c44084c1099e2214432856f1dbd1f1e337814d107e1304267888510ca15bc4a18567062a30ca337c66f11061f1c4a1cda1109d1f1e4328eab11021f1c444848719491f1e3378e37110519be3f18ecf0cde20fc81f8f71105e1f1c42790e51b5e1a944a14daf8982133c2b78670928716d42e788871f9e3eb23e3c6ab034e36ba337c7e31d9e06748cd866f109e3b34867901f0ffa221c08882e30d3a250a337ceab110219bc23f88648cdf1a9475588810c4e051c17b87e31d9e06748cd8e15233e12ac3b18759030e39248a48687000a19bc3e38d9b0182030c40b8e1f10e5466e1ab835b025604b48cd519f8c4e051c0ce835706b61a2434584ab0ec61d647249149030e04a4096845910fd45261ab8359017e0f9c43983ad10c93b3e7558881111212047678887219e32944274ecf9d56220444484810fc606743dc87650ef63b3a339c0db0ce53b3e8a4883f1d56220444483191d9e22128a4ceab1102222424087e3033a452442790cf110e1ee43b387111f5a467667e86c29f5b09a41378bcf105d36be7d68daea2933aac44088890902329644484c1099e21942b9831b0ad23292872ce15099e0b3c17082d305ba221c41787fd0bd209bc163830903aa1ce270aceab110234140bd81790222065c0d381a503521f8c42787c71106439441f919d1112120470a82cf05c20b4c443882f04de452270ac35706b63854229887ea33b220c3f1903f105e0b4c39a8884a1cb05e40d48883034e213c35281a50f8e4394392876b07a5466e4178eff10fd46660a4811f02ed05d672f8fd902e9407e0d3832902ed2c4680f82aa96172c2c5884fb59d523ed413246558cba195434751978ba6186a8cac5a908190e5635085230729464e18b864e9cf714642f38e7aa32315342a7868e8b4b1694154518f8316064c7388346a31b2d3c26b855304c5462e34185b2a313196432e84408b9b17a42e651878d4e18728c2c54d0aa638e2130cea9214a09828c1c2310b0a38e2130cd2104c146062d2840c8b8317042e584d6968b2d1420c8b4ca2ff14642f383889c1b38342de40a78aa6029a704c4e91c1145f61948db8a2f7034406583b8921b22bc48640a79f0208d405382649e1313b47844d4183ce343470f8d411bfd45e635685e70c3945de0678264a0a3179c22a4d9b8aa63e826b4c5270d4235a22c8cd9b0b2133d61898cf516512ff62f99050965731bc595824717f945d614a82891a810f8627f81c8815302a41f083b688db131c25f853a876b11b41da517383d237140318262a2e310c47ec516f8742386a8b6c1d504c945ae1698baa9d030b4c7404e5582ee39e40b9456b89de15aa3aec5af04f11d1e27b856e88cb0eb431381471caa11943ae81810e8e0f62691c59b01f6348a8b4c4fd06dd30265f68c0905f2304a8b3c32f22cb06940bb40e793ba251a070c0e10302039a040c69b0e421c8c3cb87830102180a8b1c18f06193a2e23f83ad08cb12b474584649a370f0468d50638c66418a5ddc1ab12b122be45790cf127523fe0678fe504c606542c48bba915f0cb449e88af11fe0c6419485f7034e0d04176893911a6159461985251e5a369461848af8652069c1a082ed11a6053419485f7065a24f40d389390aca14948128da10d0633f449b8ed31fd63eb423d8df7115e05142b8873922a631aa6fbcdf71b21409e2d49026a2c308cc84fc0a7213d457e2e7861aa2bb17a430e515b8afe1a847ba90ca9ceb1a8473a90ca908b211c42280248fbf1f7c3ee80249d2b04fc0cd8e9484d703f413551598aa20eea819c5310a6e135a366d033032902de36680b694370c6c18a8a1a885b043c21682a2a2af06f45874cf389ca137c2748cf299df137c2748ceea0370b7c80d4a4f928e0b7452751558ace15a45484a9b8ace15a454d5153898a12f429e5141a282329a8a8c4c9098214f2265c4cb098614f26b5c2f51ad5453e26884c30ad5453626284bd0a75099e0de8266a2973acc0f3823ea29317a4164514784e20b128a2c68b0619450e741817299c32e3465b841b19c122c60cd819f116144be0258d82a22b013c8974a8789d62a1c88a5141999e10646634f1381f610742cd84029abb3c4c3254735a196357486e45d185de1cd22e1c5d10b86135a89fc2ed1b45055e288838082a7055c0a95131807a44c289ec289061944ee0d58340a273056431c830ca26f13c42ed513389fa0d9a727c35909ee44ca0a9c153004934be16d8d2e8c6b056472746318c6218d426b5135815a0eea899c55109ad3e4e0208f928c2b1ab430a5131814a0092897c50106d509ae2cf826a9d1b1aac1a14db78a1201543958db70de63afa223d0351d1a111a896c5e90d1d0ace2ee868d0566072c13240758d4601d27b2c0af1ec944460359110a2570cbc33851298022007c05e512799f207aa892c4cf098215ca59ecb37167a0e345a451118a3a0e1275cc3011d7134c688882608b5b06640388d308b5316b42d4868ea24713e41b5511f9ece34840698262a223034c11c510b8a2607a22d1c5a30b421a3a884c20d0a811e7e0cf869f0f3e0cf2883c623090a192287fc19f1b2943ee08f81231bf943960cf8315067538760648e1c8e031a9438050e18bca178c26b50d1867a061439086e31d793b460cf82d31d2a3b42867c6af05de) (q (ReplayFast.packedGroup 6 0xd5c1aa83a90fae1f3c0cb845f0691124e5a683c319ad117e26084cf0ff615bc63143498a72147c435886f0bba1a6c1a4845f224a21c42cb8c630f0218fc3be445f8bba124c434835906b6315c627845f1a39065e3e7835706aa0ea428f86a1032e17743018f750d4242f419684608c071f3c0cb835706aa0ea43eb853910de1a8428f802300360084009860320121f7a301c87106921d9c3cb85fb0b6a16dc4328601824a37b22eec57f0afa204c6d78860869317742ef8fed10cd065e1ab835507521f5c29c81970f9e147c1a48ff90ed21e0c35086010ace163a300c57f0afa21f46d78824869311ec246847f114e334444c41978f9e0d640cb879d0ed6415c7fc900908fe1fc428b87e8832f1f3c1ab83550752147c0cb85dd0cfe177c7f68349213a21fa1a4c1970bba3fb42ef87cf0d420d5c1aa83a90a3e0d6c1a486010b6a10dc23d8ff90e82158c2508892869317747f685df0cfe1f3c1ab83550752147c26984c1099e13241678349030e118440c915b0fca1f245d78ff70ac61aac44943498bba3fb42ef84d30982133c26482e10fc9065e3e786a106ae0d541d4851f06b6180c2fd82cf0b6a1fbc82b90bd206a3fe4230819708f612241a484370d5622223fdc35506b21fe661e83c1189d1fbe1aa87ed0ed21e0c876835706aa0ea428f85930f9d1fb61ac8c4e8f9f0d5c1aa83a90fae14e428f838b06b20d6c43688a30fde1fb43e783eb07de21ec401889d0ff6225c23f83ad094e2bc46548cd3198a1d9c02b87970ff217ea3fdc35706aa0ea43eb851f0a721fb43e783ef113a200c45187ef10da0d6428b87c7114a125c82b88850ece16dc81447f989d2106479847ed90da0d643f6889d07d221ec62783ad1dbe225a3f7c5dd0bbe223a3f6c0df114621b425281a120a60fd43b48daf0da2208c060835506b230f462783c301c51f866c2807c8f9317742ef8fed0f911f5e26084cf0ff2201c2b78ef68fab1a2434186188f831a9c83c47bd8a1643023a2c35506b63172367c29b053e05ea365c6890cd51b0605a80e08b5b20e477f889288c30d5c23086c110920d642d6885701a200141f346c18b5a215c0c386c10d9620ea360c187101e0d642d688570a2e214436088530046006c0108013108a11fc3a246cb8042133c11b8dc08d831b042d686cb10ad1b0623088470982133c1aa835707de03c442a856f1086159c7a844618b5a215c2308e3710a511862d688570d82334442884610166061c42a880f0f82008c00d80210026345423f88448d83118405988550f82061c407847b0d82345442944618b5a215c23088530d97127c1aa83591642211a360c5ad093e215a230c4610b5a215c1ad86c11a222142360c187101e21543e0847b1b221d8c6bb8d9f044a16b442b88470d82370441d44618f8206840c3880f10aa15fc230856121991b0e25085d90ce116b62d68569108d16b642a85ad10a61b0c23d8187101e15fc7be46c38b5a214c31e87c710a212048928c668c9f068425445ad8b5a1274423863d10aa44942b1884f06aa0d641ad8ce102da39fa2d6c8470c7a2154892856308c202cc76f8851090e061c407835919b20eb442483ed07d221543e088430d2a288c65d8eaa8927124c6684187830e0514361885710aa15946d788490982133c2b6835906b6193c31a85ac8c9f215c42a86950afa20ec18c88471f4a36743bf88510ef61f1c23d864e8d871304267856f1b5e061c0a28849108e21542b383590a2e16b64288847075a3152230c35506b22cd442341878d9e339c0c387d688b30c7c8ce41878faa1ef423d8329219e04ac0cc82ad1b5e006c264835706b20d6c6d08db90d86200c16782ed0d0a1a0c34381e91ebe463c1328459017e16b425687630ed21d0c0c386d108c2201c36588a288c303943fd87ff10022024721846104a503960cc807101c91f563de847b1b5e433c19487e10fda1fbc2be8da11b721fac1768f150fa91fce34d89008faf1b3c67387bd0fae0cb448181991b5e20b441c90cf065220dc3498db905da1fcc03888351203030c2be85251c1d1f5e48087d69e2b14947bb490192061b3a3e9c2bd03d11f460d382f28f9b15bc58747cb90663bfc44647c59dfe20aa3dec7bd12021f323dfc28d161d193e2b2864e831306241a247bd9b5e1f1423d802100260d641ad81a712061ef486787d10d3a17843e7857d1ed61d8c35f86211e2a3d7c3df87cb063e188c3e98dcb017a3faa7b5c69d094d3c561ac835b0c42189c7af87ca9207069c4814ce78d9e36bc75d83f4996b0d541ad8ce719be104c65a48039006227c35088a290071a6c34e889c8b5b200c44f889d0fd6223429285ac9d9f0d541ad81250871372e0d38dca9c2b1304267856e99a30d641ad8f6a99770d541ab8cd1071e32ea6bac125087d30e613782a28d9f36bc1f98e15108e36bc42488550afa1f041aa83591d9e1b3c6ba87870b2a158c42b8c39093e346a6bac0c30e92390c1d68f708d9f030c1aa83570d9e35d4070806f075238dc28f88571e2a3dc64288edf892a1f1a6bac0c307860f3c7218d75134d1b3e2be86cf0da61d0c3c38e4307821652767c6951c6e215a755c7870da6038270ac3f51b5f162c1ab835901b60f9a675c18f031605da66ec35506b6250a652c5e71fd9250e66e8cb3083233aa41fc35506b631623e3c14f1d55) (ReplayFast.packedGroup 6 0x15cc25cc1cf21cd10e618d8de888670d6c0888355087100ce019812508661f1c34b85b50042133c25c848111321fa40ce84d505c2061c230881d0652407c0a68841044e08dc5ad44d586ae0d6c78f8d2d0993222c77f883089732de41948de908c110ce3e386970b6a008426783190636061c2308237203e053442087d90c4612040ce8b5f09560914142d0bb0ec900ce01084cf0866073c0198b5516e60a145bb831b047a061c11b8b5c88bb15f488d444581a20f9a1fdc373140d0d463518596869715f42bf88791b5e207a136c49d10e509ae250887083fb008c00d802100261f7a09fcda108c103f61218b96813b073c01084cf027d00ce13481cf09820084267803301fa15cc04e813f82e20c8c11c8b0e81fb073c01084cf0cc2199483082391729027638380338a82073c01084cf06aa0d641ad803317722ef45df83bf01fa167c22e8dd908061d443a6870b0e7e09b41a882f704722e5a019c03306b6317c2098c568067317c3f6835b18ae00ec27684d48013073c1aa81fd001200cc04e8bad18ee13b401d8704813b073c0cb835509920d6c04e8297052210e444382ef05e20ba430885cf08c21ff47c7888906362d2a04ec29706aa0d6c363883f012b105c61d4033801207f41aa835706b610dc3e4803322821d1466e81110f8e025477f82e9112222641fd8cab083e338a04ac1970026006c0e7835506b6376409f80951bbe0274418847d07de20ca04ec1cf06aa0d6c6ec81970036004c09f809d012904fe0cb835503da085c65a8f0f187902760cb8ddf013a226417a847d1d76227a04ec19700de329417783ef08c202743f4847d0fd50276095813f1d2a1b8433b86a50ea62254222888c8067065c037801b0026221c3f182ef05e20ba48cd84611bbe02543fe882f03360fbc0a088830dc61c843c64009836e073c0cb802106960d54264835706b20d6c3de87c90fca00245d88bb9177a2edc5e280fd09d212e420c85bb055a1e2c7c78b930a161ae42a3854b172d00263de87c906b6002412480330a8213b404e8745051e327c20c8ca2813b1f240cb801b06aa004c1ab809d0716025410b90f2813b0d6c3f2809c80130d6c3de87e50f9206dc0cb8021099e0d2c1aa84c906ae0d643c88009194e32a46558cb901fa13ac2dd878b0e0609ac13682ad05ee3e3c11c8be117fe142c7bf40098f92065c1ab835b09da00ec00481ed042e40ac3a786ed198e2a4c66f479186aa0d6c3a2816d168a2cda004c35b0fca1f240db81970042133c1a5835509920d5c1ac879d194e32a46558cb901fa16ec3c587910e0609ac13682ad05ee3e3c11c8be100122ffa3cec35b0fca1e7404ec3630e561ccc381809c8fcb167c2ce8ce2813b1f240db81970042133c1a584c906ae0d641ad8d6f19ae338c66780fd04d609b415682f71f1e08e45f48c050013016404e80088f9307f40e7835506b62eb463b8c87191e13b401d859f083216ec6b787910de21bd40f6879c8f7b1ef40fe8c1c8f7b0a44383474f80420d5400983570e9e0d8c3e480bd16791d3e0e7819709921cac39987030de209ac37a82ad1f1e1e4a383c1cf174613042678c2d04963c94631470586aa0d641ad8c77190e32046448d0709a91b1e1aa835906b62df421c8b83170a2e2c22e84130d8d13561df874f1e9107f626a81ed039e065c26084c9174607f463083a70a7d1bd6276902a89ab15040e7819706ae0d6c5d18c57189213b4787902b18c21bac381826b055a0abc5ea820f09a912e6274859d04d61c2c3c88f36845317a416341cf8e0a1ef40e7822909721c1a0e7c7bd0e0a15040cb8a670dea33bc6fd820706ae0d6c66f8ccb17ca142c0e747bd832e299c6fd82110dea186c86b8c0d050e1f92382c1971bf6084460e46f5832e37ec1088c1d1bf607b40cb8a6706ae08a43e78707055e12e41358ccb0e0a1bd43de4707832e37ec1038bd48973150426f8509039f0abc0e7422986b6315a0e7c1b51bf607b401084cf06960d5c2cf826b0e0a1c1c37a84b90f7a073c1148255046e30023f2c7451bda221a3edc4e909c632da3ebc14d06111f3e1448c0c8f93065c1aa835701e22cf23cec19700260e2c00d80948d8f1f1c4404493892632e231fd12507fb39fc1fe8ca907922cda301c41918c90ff61e083fc8a830d5461e441b800a38e21fec3cf167d0d26357834283e309bc16382c50d12458a0cbc197158a0d541ab877103e22e8c1a48c65053e0a545b483fd18390ffe1e18b2287fb04ec3ed434986b6315c1aa8c3d0b6a1064300885a83e3065c562835506ae1dc40f881ed187a00bc624805706b6315c0e084ed0692307410c895f16d2106c1568eff10ba0ff463284191e110ff61aa8c3d09da0d6c62b8f091a960a2c1fe83ff0dd63d0c606441b8036132441481eb030e0b4c363434986aa30f42768197158a0d5c3b881f103da312402b835b18ae0b3c17882e705da1e8c784885f105211843ed841908361a7c0cf8d2c83e3006c26084c90fee07c45d18f9903fe07ec5ea8c61183a07a4174854083e30d541ad81f1052a0a4c6328955087a216a0f8c4c10fee132460e82010a7e31820cbc35506ae0e2c1d4819703da2b140f88dfb174507c61aa8c3d005e07b400d84c903f607c460e8bd506923d64606434986b6315c2cf8355187a13248a88d6d0bee319420c8d6e832f))) (q (ReplayFast.packedGroup 6 0x67c03a44618d4a42f222fc6af0ba111760d188b086db067c86e412f825e451a027c04f06d910ce0048255003e37f21bcc39106f10f5e0ff901487632c5411e8b0883fb1a840fe413da0120b6c09e8766868b15fc3508d9f0dfe165202ac18b0689007e00f81bb037a3f9402a415983ea2e4a02ac01f02b201541fa43638d3243fa1adc0c30df5099e0cd82dd039d00860cf86a3004108ae0cf845c83630c5c82d415981b6162c1334055803e181450486871c4e06e40de849f229e0d8a00fc1bf0372130c00f84d1036206ec0de87bb06b22044410856f0ace0d6c0b5817107ae209c6338ba917f62f646088b6f090e123c01b80f91036046c0ac86d7101a08ac1d880551fba2b221adc4d1098615bc1ad43d7865e0d621d6c4d1098615bc0dc81bd06c744a4587435b8372455a1acc1b9037a2e5426184d10add0b2e34a85650c9505660ac82ca86af06b46fa43558d320cda0c4c6890d0a0c740c4830c86430c7c398413d8bc204ac37187110f2e04f45e785ff0222232a16cc03909d20b62188c30d0612156c39c42ff85da45f2165c1bf037a18e4188426d82762b120e7c6a31c65008672690dc802713a41b140099c2a004c2fb8009039e008426784b904722e8c6318c0d04960bfc61641fd8342364a0e6c39118e5065e568838d15a905fe1c7839318fd051e345866c827f1ab477d40338bd20b2a009c5ad02fe004c01982e1032d00ce22f803310ca004c09f906104d205fc0a385ad039a004c09f862f08be41bc41541cd833a1a742f0812b0dcd004e22f80131079065e09f84610642151a0a3c1470399061e01787e082ff117c0fe4147827e117c009883d0c5e1aa4193849f20c206a40a6866d051605da09fc45f10e20d640bf81870b5a16dc349814709a6130401985db08be0d5c1ad8623220e04fc1aa87a507ae065a0bfc17f030e12141ac417f84da05fc26984c10066176c0c385ad0b6e04fc0a3835507ae1a4c22f835706b619343d28197832e1afa1aac35506ae0d6c8a0426d89a6130401985db030e16b42db826c839b117c435417f8c460d620a3c1870b5a05fc0e6845f10d6061c2d6869d028e122c1d68f6b0eca1dec8838358875b0eb41acc45f00260d641ad883d0c6a21a21d6c5ad030e122c7b587650ef61a7426984c10066176c311864d04db073c1258bc4839b07341c5818709a6130401985db08be16b443885b710da3eec83d41cd88be21841f48858830f117c019886482ff16dc0a3c45f10e104fe1ac8cd6813b319c68d8c5080371a24336401388c6006c2b4801b08c605fc01981870b5a1a4c0a38edf1102121c2608021099e0d540098359013a19bc194857308c22cd471280bd07da21ca04ec4c1099e04fc2b9809c827f3b7c44084870c4a073472487590f4a464c09f41cd9dbe22041d6826d1b5e205c2cc8884830f05fc019801b0b5a118c3498147110612342b48433030e118440b83290cde128c23886831f3a0b9417687e3105e1ff40e687148867464c6e88df882ff006c231848f09a6130401981470bb6337400d84d3098200cc0a385db0865006e2d6846309a6130401981470bb60d5c1ad801b1dbe219443485b708ca3bfc0bf886688cb00cc43284630b5a20ac2f086930c4a07f416d8c9d0f2a1afc2ee886c80470b3c59c401b88c616b401988650b6e21ac011801b0042004c75887de88c7051c43881470066222426984c10bb611942318433886605b43a2446588f61f1c241446389a6130401985db19ba22220a3c14706b6344217dc6b500f9051e71b814684d71a6c2918d2e8477066c86e41978bbe17843e28866828f200c2d6803306ae0d6c0a3845f10ca21ac43685dd10d21f0c231847d0c4e36442328866828f0bdc0cb823b094e051c135857d0b02208a135c8030b5a00cc1358881112a225c40e84891ff21d8c3b58d7709561ba419684611bd20bec73b44ab86ae0d6c2ef85e10991129e40185ad00660d5c1ad886510d621b42ee886908c611f4313886708ca3fe20a3c8030b5a00cc1ab835b030e051c432886b10da17744348463034611f431388670f72119677f87631f0620aa0a3c18705ee065c11d8803028e09ac44a8897034641d2135c26b08fe1192135c5ad006612ac3ad8882828f19f42be889d112e068c0a38e8a8477200c2d6803310e621e443d887708c611f4313826b094e17843b586e90afe20540c382d51abd065e2608021099e36bc11d8197039e03c43e6447186b20d6c23c8f6308e116b622f886e8b2f00148bb454b894210fa2a3c2cf1d19150626e87370ee900ce01984a106aa0d6c2ec8d748a172fb45cd8241184513ae0d08e7489ab033c8b6443983460d2e34b8e6f1b2d00ce01984390696225424b87c6869700cc21c889d006610e444f84ab11421a4c767847b069621aa255c35706b6177c2f087ca8697188c2b1834b0d7e1ba43be84ab10f236bc511881e89571d2438d83ad1e0238fa24ec3231d4d10e624e8ece88670d541ac863e84d70d5c1ad882d1dfe21d2019c6010b6a00cc3f888a7033a1a7413587c7113610cc255847f10e110ce3b3879708660b3c170917d08c109ae34e819d0b6a1304267835506b211ec13584ab0ece1e5c2b98433013a0ff416782e102d20d0423044338d3a0d5c1ad85ff1f2e17842d64033806610cc23d8439098200842678187046e) (q (ReplayFast.packedGroup 6 0x33324f9c235046612f469f49f197da308c1228c1293d72c646388c2293bb33d48788b2893b743d462149d797462b1463089d587ae31224e9cba917b227c456449ad8a1e17d24b2ca1b14220c6451d4949929228b418c8a0e92930c6c18a8a1491d7318c1258ba28763252448f88eb05aa241a07ecec90762092407e49558f622e7458d824d186525264e982d305c227aa485c4df09b6310a481cbed21f2308a480cb17049a304247aca6f1abe28c23f8cef90fe2436c48447f18fe23bba479c1931a520992465c2991e09231645882188a8b464479944ed89d213b42a28bc6917f02941f348b18a26449a453d1910add195e2778f391e5a197c32b9082914b056c444480d89de2032451c3bf19a922861918a98913f097410c46e78d1a1a1c30c46338c6618dc373489d8522110244dc1210049157e344855e9133114c2fa48979352237416d89b4912b35247154893a32215b2448ce050c2e17a40f546b581721ad22afc55f0bd9223e3b786f890af005442b488d8e6e0e1a063c0c70751222e67c81e2910f0634443488981e603ac0ca48879cfa1314893488585d21d4c30b45ef802a17ba441cea907e92206191885a90ff3394782487d9a1a0ea243dc5e905d2461a43cc2d312c921de21087e290471f8c2128cbc8bdf002c41145eb8bd617bc24a48758822465462e4873a16a2a8a427c9db109e2932438c8c3117e231481b88aa902b2054782486f833a22aa436cb2d154521ae0238fe290d316a45a947f18fe20b6c4ea48678a2a0e122f8c4fb1ed117b62f885ed0929219611c84cd04f121862ac868e90bf400465b485d899a17d242dc4bd1f411826304860f0d1d21662a9849490af007409c45bb8a0e16ea42ac4f91ed1214e32b865f0d1d1fde3fb8c9690a31ce425e8d7c909f0b6c48848498b0a135c4ae8238908f001483847fb80d21fea422c9ad05a62392421c3dd1af52106703811a907f129c7dc483190622bf21a1cb4921262cda1a0c34106860634738483d8bea195241dcfdf134920e618786370f7520de4148689230d20d6051831104651f4e1ac8191031a19340b9451b8a361f4a419cf9b1bc5206e40d856c906304ec5c6482d905a2b7a417d19109290ee605283b9098a35ec41545739bfe0ea209bc5f3026e02842b9482d82762dda415c1950956449a414c5cf0d4e19aa413c22f0f770d640e387ba904b07a435784ab0329208e00b86be904306440c68176903f05a40b081948fb303cc3ec4639872214aa313c5a30b5e0aa2077c68b06b200f407780830c4e18e418647d98fb2056c67c481d8272065240dc66f098120661f383f4902f012405e481580923f8a409c5a3092920460a69126901f0b9c76d480d9e4214ea404c0a10179201e51f89d705b6242a401c2750049191e320864718690c0619283010d663f02400c0050981041e083813881cf277447980e68fff30b45918c6518c63a7c62b47fd97e63132120cba517ee09046334353869e0d4c62345c38b861f1a0a8c15100491fee2278e928fef2b7c1c78c9a8fe30b4c17089f28fdf0c547a347318e62043a02ac26f063a01523f6c22d02aa39ac131446b89f20022224c44908d211ac347873717991fae1c981ff1e1101f602b8201072204ec015807c8fd301041f047e5884a1db46d480128fc71f8c3f28b89083e2dea3f2c413082a2e023f1cb7f171d1f86178861a8fbf296453245dd85ce177223ac3b9076e156423a47d981e6151a3e6cc6b18860e4c1c68ac9165e31323e5cb27163a0e4c1c68a9d165e2c7a3e4c42f22dd1f1e33786188f8b1cdc1c245bb89ba16ec736852c8f870b84380403b8b3600ea3dec4bf0a791eee83184948f73007411c41199a7a1cac38180f90b3a3a1c2748d3d02321cbc16d8f188f4f144c29f41159f22045208ccd3d007204623d2c0371b611e86092901e8f3b04b44a447959f2a24a23c8c4cd097e15ba3c6c4f90add1dd60058f3a8b0f1a3434385870b061d4c30c4189a08207546e381c5038e04bc26b86e880ab0b940c4909505921a0c02a476f801a36023adc03d1d311d6614d913c8ea7174c2e284948ea3084c67244198276348a01dc4ed00761064706474f89d2107c1e586410d7a1e823a6c3d118851d162f386188e7f06e40dd821d0c22086239ec1a101c51cde0348fb2815f02bc2ae8236864f053419391648e6b17a43e0471b8afa159c88d471581b20092385cdd303d11c1e05d89a48e0b13e46b0440381f6100a37fc6950ac63ada376c491096a062c76046d5833201cc36a8b408a2b14548464009801246322e0c0090b811ba60048eac8dcf002481945c38012170a370c009226118c6004863082a700240a946c78012450a35fc00920bd1ad60048d788d5f0024741467780124322337c00921c1193600490fa8c7f00247294639801242e231ac00921c5189e004873c8c03002474245ff801233222eec0091f5517460048fa68b5b00247d8457580121dba2b9c0091e35151e0048d5689af00245a744d3801223d2267c0091b69132600487a6898300246c644b9801235ca255c0091a25129e0048574893f002468540258012009224ac00909ad123e2918a028907125475d41bf837e06ec174822888fb1494040435f806a0d7a0d8c69903610d5618d835486a315fc1a84471833a35a2232c1f51b6d118e0d1873480eb) (ReplayFast.packedGroup 6 0x74c02f808501160bd400c8571169600dc1ac81f701ea03b41f58101004a0abc69080fc855f0bd400c8571169600dc0028b210caa0afc50a80ab01f907de2b8800503ee45dc15c8b210cc20aba15cc0af01f90abe15482b90ca900de17a82ad052209ec1478a09057a00da02fc01900be074e61e8b23079e318a02fc76f0ae2074c58f83ad05b2009402f82ae85b30bd43b7857103a6002c01f81f7055f11ac07e41f78ae2146c59441d3864a3e0458341558f9a31046368b6d05b2303a053c87912f1024670f8dbd0ce500660aa80188083235c80d8a4e803300643de80411dca38a47f4404180321ef40538041012e403489d8145063a08cc8774041873e0e2c3de8019014e31845918c63189230f4782890b006a141c1b0872b0e5a1bcc35d80412276051418e8a1121d501060208c61183a277c0488bd500a607dc29681d321ae0abc3e747cd83ee2f2c5e88b5705b22f6a3e5c4c5097a14fa3dec95b14ce256c3de80190fd2186a3dec019169117be2ad8eb9104608e200cc01902ab33944ad401982aa17dc053801914ce18444aa827b051e2e446a88f5d19e22d1469e872f0ee629e44808b9880331ef483b900d0032025c0aa82ef05d217dc0538b7f170a01043f4829304fa3e4c6f9857500c2233c4ee8b171f8a17bc754868b000a0c3458687cd049e1f2a3d2cba90f4a2f623dec3a30716256c3f4829304fa1ef20aacb7f16e205545c2827d05261fa42a18f9300c243cc3de4b7199ca0f32578c38b0f7b30f46068c650dfe2da20aac15505ca2dfc0538b85008209f46f981c9097a1ef40a280f5068e1a0c57889dc8f7b1dbc58f809100b62e2c5b88e5c82ab1ef45bf80a702aa2e125c5c23713b9055602081c9097a0a4c4ee8235046e1dbc0aa89a48f7b0bd45bf8b8500820a4c13e87bd010a03d43634b89985a093c5914b8596fe029c4aa4b83815e2c3a5c0cf0317452dfe146895b814e3c123decb1f0ede024435f868d2015131e26387bc92af104c67142d792b62cd44ec82d71219233e6188c25184e0e3446742d185a2255a5becc65187a107c62f48cf984a30d45b08fd71815029e05384ef074e233a447c9bb14e228c44f788871249029e053888f1e56186a447d06b014e0ba444780f501da15c43539105000a23242f39177160e1be4734801d02aa2072447c0a720d615c435388c9160e223c7548b7b9c6e0fd25bcc4ef119f14fc2628f3291930ba402f851b1192375488284bb1f9907ce0f98c40814f029c82580a7119e2dde6e5857096e7135c1324b63963a00c45b14b718d7e1a1c3458fb6919f029c17288cf014e41346d080a70ede1be47c085710c5e1aac4648882919f029c8358571065603f216fc2df119d2ca61de88a789ee1964453446b85ea1dbc1d685531f0211ac27b8b290ad907ce5e881f3173d2d7e53989850a4a29c25aac5ed0c7d029e0538b4896972d2c7994249a0d6092258fc00f1bb51e4e220843d0922103a01bc79317463194606803716d12826002885288d71dbc83582f5111e3e0413782a9007e11ac048868d1d89029e83582f50ae2282400283cd064a214c15e80a7160d2826835876f049315c45918ba3160e09247c08325185911ae6d3846a896f12dc2848b1e87ff313c1ff8c3c88d71dbc01f80910c7e09fc805441d8c0a11aa20cc41d08310626173818880131814004488783362d52363c3590d8d146628c8d268a570e44295425b84b6221a41fcb71107d1bfe01c87e4890f121c37f42d9884a0b62247c69b091d1ba650486e8969b1a8c5a647ed884a4312267c605099d034e06987ec96bb0e8c72d46058c0a0eb25adc08d010e023c1d680248e831a6c3a04b558afe45aa5a7c69b1e0d2d362938e22969715347ad4b499f1a30723d2c5090f4923ae4758c2c968b2e7c621824d16392cfe01e8f3b012125ce21e8441092e103a168cd4d05a123566998aee90ef25cc46a4417882e21dc6584a9388760dba526c99912e20b84469497395260b741718a4c91ab25cc4cf82e111a918fe836863e91e33efc88a8222909f23c442749fb85a627ea500ca49127a0b4c5004b3d8782320a4adc95b11a50b4648482d111d92cd616e82d111dd2cbe1ac857492f325e448b487990f2236a411c30505511d560ce8908895b32f441187550fc50a1634b82850959283e507823e942b03d407681948bd717ac34741e583ca28540f143b7854e0c9413c40ad815a0eda596c0b901760092557c1350d6928ae16e8700923f047c0918024866f1a7c19b41ef83f607bc55746919f72079c348838085bf28ac48382df123d2ca62f6903c86bf0d640bc817b007e1aba05bc035016e0d7a593c6af0d99042e2558025032a042c16649e182a644d24bcc97905ae278258fcb5717a243dc5ed495b92e20b4c4ad481d9b56207258cca311e8e29ba01bc0371e951e8e3d18b9e962f002c00a8d4503912c560808109087914ae270852a961b05344a4452b805a14aa584c4ab05e92bc67e58a1095ab12ec26385da8a5707fc2954419805610624d6c4a7095626b2515c2e305ba28aa568c7331a792a4e7f789108497304c5cd824b184529960af87c49447288c5864a598ef230724c3c4fd06d525be4c38f4712dd28fe2ea913294470f2464a4a1589763cba508c235046612f400681c8941f44447594a0795fa33b45e18a0387ae))))) (q (q (q (ReplayFast.packedGroup 6 0xaaa1c4c00707de04da150c3ef0a8504de0038e370ae2001c09b8e911b46142209bc0071c6e15c400382a10352368c1ac85cb0f5223ac6728d7d008e258c25d80bd05be00541f483a9026e0e222e5c24b10d627c2150c0271afe368c2878b950f523f8c02282a104de454c7d0450992aa277467285088a7b3f046d2450f8496304c6118d7f1a8d14264f58f6509bf0ff47c6439ba1ae2df44cc43418ff60f9a195cb8918c50c060de87ef0ea509b61ce881883eb2b140fa8bd4847b30741368b6883df07bc60e412fa01238845a74007800e3074097861b0b9e15c45628c610402062e1858c62825f001c097853d0dce0c045fa818b19ca3464583418b89de307461e823d03723794897818b16462da41c5824304da2184616423d987a07bc5d1823d185a143c1c58f091a922df2180c53d0dce13bc0de8300825f2b1460e812f19ca07bc7828fbf1746318c1c5839b1892015c40a80df21f904be60e812f1e0a44bc08c412f987a318c60e8d7f03de2e8c47590e7025e2fac1c587cb1ffd05660ac8ad28603062c2a985ca83a325543f18879225e0744650883111b60c6c3c241d1905a27da097c3130ace0f2c185899d1bd20cac4ba4007983a2b140978ce503de07441808c610682001c42a8b06800f33940038ba2868304bc60e8ce503de318c428830b1b963e32180c4f31bdd07466728ba3183a2f540e8802718c2142477586eb0de63afc1568b770f5107465ea8ce5174600b4631834121ce3c147c283010dd6318437981d104aa2282097cac5183a30f409784891ab63184100860309be1fac2b886630cce2df2301cc1d185a180c59183cd04861d8427d8bf5001a27e47c08dcb0c5e41bc3d44603985a30746f28ba3047a2fd42b88d9b1ed2372c27b8c390f51122661e8ac5183a318c232886d091231844b1820110a22fac26fcba305360a6486b8b6904da2362244cc1d0a8635fc1c581ef174621445f5446598c62b1460e8c2d11d6093c5918d7f09fe318486b820110a2262a097c89b11262f5461e8ac5183a31844b184df08ca1e643d984110ae21e446e587a910ee08fc09784891b92317c62b8f1d0c05226e0138893958a30745ea81f5187a318c272834110a221b41808c6112c61e62436cf0505320462428c5670616372c02043019afe439c0b583008683318c60e8c2d11d609141278bf5164621446be8341097a1ea40f88fa08f3311943cc482d90da093c416487990f2224c1278afd03ea2f9a449cadf03ea2f7a43ccaa303ea2c4a003ce9b1f1210441c580071a4920565d1881517ad04665b48b23187a318c0e9824f185a0a6c1418c6517220464606486185360a0c6328e091819214e3ea912c90473c24554481b8a2645ca3f9c31b062a24122f6c68f0a2a17d2163c5ed058d183618e81451531155e2ab875289ff13fc6be460789be1394649453d89e2181c30685cf1125062e2a187cb03150c068a98fa1063a2c4418084f10a791fbe2ab855b1a691f8e41486890f811f3680b8a368f7b01c40cc87f28f0b433c466476f8e4607ee3c186be8393012c0e44127824e226a0f7cac503f62e8a0acc1ef02b11d3633e8f788e5b13f421783668e57148c63046bf8aca164a35dc57f219905660ac8aaa8adb1594489450f8f9613bc2b6853f0a1e214a334c0cf1cf90c2e4c6898882a30c2c186822d02a118b686e833d14962a5230bc6290cd918268c8856a8b9713bc297881a84e709cc85f45bf946229bc3f78a168abf1754220455982ce057c0ca452d92e21c044ca451b8d1a157a20bc0391c21006620b80f100311306631824517e912de4538570895b04042b8446b96c2309461a86ff1815105e59f801887ff12b43f18423082d0eee356915c875718bc7e04361987a2da42108c5e86b707f41dd43478a4a24ba16ccb47163a1d3461f42b994d21a8c1ad42af8aaa15646c5915284c31a9c30b41fd8aaa218201bd0a5006d00d65b18039006a2c120f9c2cf0c35025e2e584c080bb156c2ab8608804f454c7994019812e07cc01380191dea3dec25e805d03fa318c59183d1142a3e8c62f424988a6115c21386851c5507f66318c4f07922c8a04bc0970746009a0f9cb5d004d062e0f9856a810b0b7c60e4027810a009c8068248823b1a9c336408b873e2062013c08520d6009c042c1d30031009e00c802707fe15441d5818b010a022c2b88d630ade001425d84c309ee27841f5919721ae447c6908e471ca219a44b5894f023a26420f9c5cf0d4e1f1a0c5c76f0ac2009c00c83a703161be40f985511ece15bc1f484bb09ee465c72390d70cd2268c4a788bb133e02d40fe41f380322c846a480fc83170e7c3b78027031615447b382610ade024470f8da709ee2c420c5c39f0ae219cc5bd405fa2723d92013c01903a6009c825839f004e0bbc17280190ede1e442b8832b0d5636841a383f503160ffc2a8915907be15bc316868f097613dc33685f51f8e114a013c05f004d00de3c2868e804f00640e98037004e0f341748f231baa07ca0fbca090ae107ce2b88005064a45dc7348b06804f017c00c802703a500fe8ac83fe804f00641c580370ede2c7c1d380270df22c1a013cf2b1fe61afc01f85f70ae218f42e786a71fe6232435f8261004e314c7b98493096e16fc5cf81f31ce504060028654806f00dc02fc295052609f457840378032) (q (ReplayFast.packedGroup 6 0x17b41f1860287cb0aa401f802701161e442b883e505ca023407e43e585ea006415683bd18c22e8c56287411e9a3baa187c2a905ea0ef41378ea91cd100fe2b88e37011615c431e803f061e0814109827d1bc610441c5839910f20fd2187c03f01160b9c15484f90ade15447b490651e461e442b88479061e064432e8e5110fd00fe04582ed05ce3c8c3c885710ac20eb401f84fb040a084c86f821120ca3da425c84cf0aa20ea41fa8b9106f617d41f2888f187a313c32a8b6687cb46242f6408d9e7a370413c403f8552022c17682e707ea00fc7b484ef07ca0ea40468fe307990f961fa8f230f2215c41ee83e306f617d408686550d06462481c403f9c3e2e443c885710ac2370471d82790a96344400e8f3d007e223a086c6030d1d022e155808b20d6001a045c5711c6e15c4766808b07420aac04584fb1ed215845ae83f51c3e08840e5823d21ae24544a288b511ca1a944a3408b87ea0aac04584fb0ade1544832810d04d9022e15584fb0ade154483282a507ca0fd4045810d838a0eb40c6819301aa202408643e587ea0ea41f2837b09f615bc2a88f6920ca15c428b8d8704c608842a588990586195474446eb8d3a1baa2f6c3a907ea0f8c1bd85ec9177075411f48b98866135c131489b88fe250244cc3f504da022c1f38edb0441224e1ce83e682b325446f78158910309e406981ea8b1f1a6c2c740b1829602c243fc2791c76003c549430f8a9e0e6423c819103260c3c8c88e3b113121f65b48c650846317a23cc47907f121e61ea854197aa312402c8c6118923194606859d0a81078e686867303c5126e35484b909351d065ea8c611eae2b12348c3ad07321d041fa4479873220620a9c15308f1023e0478018886f08343d3438397fa1a42082c437020a103a032ce1f00c9035e72080d701b60e0a032c065222212ec811487781d63bc2436c6510cb2420a082c1050881218643e8aac90ab10cc12f48519fbe449a416c123164d205658a8972901f3aa48bb83f28ff3387c7b28672812b025462c441398b2315c2098c3c8dd71bac257466f8202197433746a58d4a370a205c40b0b520aa23f5c80f03cd037667c82bb01b9019670f9111099e019412f47e383aa08723dccaa715822aec37f8aca8f5310cc13147a596d2303463287ed1879078e0f381e31302018c1f3479f83c63714700474181aa0f9a38ac7410d1d035606a87148f3317441f941478d0e051a3c9caf30eb9006e342801a8f0b42b41f947419ba61632320c2a90c82317233ccb210cf11cc671b83f88e1f12e43364081810208ea2d4c5a91b9d199e4a1870f083e199a387c95719710c5e53a8a31062e285a385c6850cdd1bce29285928cf319e453746eb8a4a1d0233cca711462118c463466f8d121a342f54667882a32aa320c7311c75169608785a508190f0e1e183cf19b518c609181631011180e2ad83050f721d7223cc63108f1087e10f80068bcb12e4335441980ae42ca113c5f909ba10620e6c381070613147a74197939a089c510417f839a05fc0cb45e3933222e44b8879f1325143e4ff82d3148d142616d82e113b113fe51d89f505a624c2270ca2d12420b4c4f644a3a272128a26fc9210636241a244cc351866190461741fd83fa3592232c09f117d091e58e824717e10efe5b78b59048e2c1209ec19d02790ede10c80068737088400341cd98f607345674389854a2bcc31a42df820e40c20e4c2df03920f2c59e42df98fa32441df8c8485af25c46af89948543199c33c42418fe6245c18c88f883a30edc15541c998f20f1463a4155949a140c48682e3148d040e1518103055504663fc8c628097012c3b040cb833e2eaa053c43521ad014e3968e2a808317541b34007800e41140208053014e186c0658a0510fd032e0538963000e010405383bb00a62ce452c40a7800e014c02080a7127e179429f84f50195029e053829b0197029c0aa8f04814f014c3e5800700820d64065893f0cde13d405340cb8a1e014c02084f10a7e144c0538d7f03a1029e08c895480a7032c00380410c361ab430e81c912a22ce46d983bb071617dc475824105423c2c78689610b9e0a740538f5d0aca1e945648ba90e161384029895e854339e43874241800e0104065861b0d5a18740e48b39201e0eec1f783a907d245fc686800b002a005c37480bd17063c2c1fe82d0839333941f083a900160fa48bf40cb8082001c0658b390392339414c8d830536003c49f8b91183a178c2f385e90f260b5a0e4c0cb02aa001c59c80410a5e3c2c58783e9074234841fe82d10bd20c0449f41558082001c0b8870e8197010429a850f0742032c08ccd7f11d5032e4aa81c9023101060209045000d0106020887f0911010602080071672032c2a1815521ce3394284415582aa22046994155800e2ce42a185088083032c020815512062c3c672886c82ab010443f8041000e2ce41f48d2109be3072020c0cb054201048738ce5053213fc14183a91a8230740aa817108820e6a020cd19000e2ce41508d7f0a16032c4ed83e902e23e348a980410482159c6b888a28543032c150800707de21ac4a88e3703150a868a98ffe826f159453140cb800e368c09b81ad05420e2407b80cf01960fbc2328c1d0df20b7c07e8ce512c514264b180848713001c09b82a11b460e2460e82df12c6339472f8a05024a) (ReplayFast.packedGroup 6 0x211c5d44015958e312c02b8698801310ec10e8239021a001400482a905ce04c43c88f2300a207ac00a80170df218a40be4051843a3c8c3c882a906b2075c71c82df110209e401280bb00a10b7e00e82751f0108e621d800905520b9c09884f90f1a153c7b48f230f2208748c281eb002e05f67698278821b15c4098400985ce002421d821d1db620ba004c1310ae204347ef817d230a1e346a48009064a28240028e391b7a08e4718801d0ae2133c1508b210b7d043609888270ae1002609883ed0876218400491190ae21aa479181ad05ce0aa4086885104390436075821d10221e4a004c43b043a075c1f783ed222204c44308791019e3c8c00484d9083a06b47a287e30ae21aa40f680df055200143c98e3901560b7c0868889089a31741eb4861826215c432f8894904f0c940028d9b1c71189e54d8a810aca29fa098c43b043a07b4413862702620aa403581bb01e603ac5798b2c826301ac3f581bb02622e444b182b490b30fbc7a941318732057c59680d702622222313c43b105d0f5e577862703d22e8478483d7186d211e5018ac8905f037c4eb48279e0a10ee102882f10c20b9c178828d008e06e407580f30ae21e44413884722460e642508865007610ea423c79101e603ac42c482789f615bc2a887910ae2211c02381b91bc6145c4138161029221be2068e88904f02e42b8888922ca129c413486184fa071c146882f040a03ac43090e890cb02e435a84a700d921860518fc5029a0c3c8bb831090b302e440ac441103e129c40a484995de21163ef82cc8c8f19143238c6e907b319c3218c68805300a40188aa690730fac82c482f9fbe0a344d244a3a0c2128a415c16f165e3402335c6870d1619aa413c7911e4620f2409cac517462f548808c628c1f19ec2fe451589fa183c02e8812870f14541c347a594be28a43a087a4904b43cc1fe8a54810f2a94043482397f209146354803918a088a3dfcc2b185e30945368c288f4b426452d44ed89da2ed2085c06d02151d8685390848e8329542b38a5e860713bc1f88d6320ca0f9a055c0ab15e60c0c432410ba116042a1e4c3c915911c3e679870f1982138c65f470f89b6137466146e18fbe30ca35ec3cb114511be10e8ea9229a1ce2056c46f01591aae5118b328d4b13a435e4699958e31ac87e8ba6878f0f441e38cd48d2315c4791870e88e7428c07b445d88ba11ca33cc45d0cf2066446142cd988631bc60886ff16dd03761d684ab01ba0b3233cc45d08e624422fac7bf13b915361fe896487932ac41228abe810f2bb457383c9154100d62fa8035010e084417882911e523c9c2e48f270cb21984713839f0a9919de0f6865d87160ad2313cba71e123102304cba317d630f22f9c1691011153627b83ad1e460fd48328f691c9e03f41f3809f1fb9124e0ea8ea888a72f8c79840878ae217d414b8291092600d417882e70b92198432886590bb213dc1d68087098a15342a88e2707ea33ac0bd85170be63cf48ca837b08a5021e04384951ba608722fac493006a0bc4013828f03da0e2c5c882b4892700d41788295051a009a239c1a110dd102e18d8e66856b30f47848ba283d3208c560409588ea11ca01ac095006a0eb430586130c1219dc27790651b1500d604a8f2b208a15c419781e9012a15c488285e705d20bbc00c8ff30d4e18f4167838b006a21842058c65187a0ad42964035803200d20f4c571208602542b891050942006a01ac2cf09f60a4c13e8de50ec2002c007817b006a11ec3c88f230ade37240f48551092517ce31385f5105d10fe01d843e812b15c400c85f30cc6194414a86590a7a197479e80948be715c42f1c32f004d025619687911e460b3c1d682f5065e009c2da8661052e194472785d9114e391415e85f30b4a2ab45b280950bc519760138661052e05ea249cc5d05ae23d462984931ee613743dc8d3903f22f4a32ac21b074e0862301c5390c3516ee2cd85ba86fb06fc1be430f837a0c3a2f6c60516e5062630281888af70c7c6df45798d32365212dc19104b515ce17380188a9706f442c44cf8d0a21d2207c51114c90ee60dd83b887cb06ec412437d8bd22212187c849214109de0dd882a81df209c41c40e981d203ba0a8c27702a109b62bc857b0d7104862b98220810f13bc299849480a30aa40288802809b21144da404b8d5e05e201fcff103263b2a01dc1770292053c20740278ae20cb42b88b7b007e0494701811f009a0064013804b0ae218f43c8838b07520f741bd8517081e315c6328ba3007630f2026c03f0f2215c41d6804d0b5a358c04340b19ed203f2043c3ad1c6e048c08f83f501aa09b2026c5711c6e00fc2b8879107ea013404384fb21be41947b48551038a0eb4092811f0a2e03546f083e706fa18d4744816d016101360268e030f1a440c09085510d21022e2a98dcd1cd1021e1fa803f1e4615c43c883ad0246047c06a808b061e0ea40438b5b07ca086c754827f20c239a407e86e102da051c1f343e584162204151430f875a047c1fa812301aa04941ee837b06fa372409c86311a02199c59087f10cf1022e1d6811f0246035409281ed07160b9c85b82a31b92086c1608d01174630f43338f08807f411401f808b0ae20c3c13e8ce50c7a1e921f1c44f03290c3e1f28f6909f20aa401f802701161e442b883f5061e1aac17280190752))) (q (ReplayFast.packedGroup 6 0x11dc08240ab894211bc2778f3309a21a4424d8539011e02ac10c829907420a8224dc08f1696001a237c4c909420cbc336446d811e11a2235c857213d080e03b819b0d46149c1018302888b072c11f44078e161142201c2090f4d07fe01581ff150d0f662338f64875f0844229437799f2442a071c0e30e7a19e213cc02503b609e20e4c6850d9505fe0e4817f14a90d064928a5514e6231c15d8a30860b22bc5388a6914e6231c3de898484db086c00c41e186b22abc68240c581f600ac28386b70e9609b435c837708060ebc06283d882f3064c1a0414982060a8c13a830509a503de2088dc90ccd01fe2b880f703c2130c23680f700fe07840d2832f02f103de03f904903c213ec27b84ef098615c407880bb017211a407b815b02d6006c7cf810181e2114c584888881ef07842b8807f09f213dc25f84bd0882459c0a781491a0621ba03fd04903c213e427d84f709de130c25f84bb0ae238dc24c84a100fe05b40b080f1017602e44448469094e0b3c2298407200a3174556852c80ff07842b88e3701ee01fc6a484fb0986047c09180050aea04042078fd1011e0fc43fd84451f5203f207bc1e1034a130c0c8846b01ed11b67ef846b8c0200620f0c4f903c215c427b84ef0c3638dc2f183f888d3088c0034459854a0aa401a843f9bca03c4229441b807213a469c40978376025a192c4fb0c0a379402385710836366c2a980a30c5e0c940a88597017905460eb81d902a2125220dc04709f6106c79e90650f510f563f48006875711a4813437d8c660df21adc1851d850cf62ce80f910810c0e16e833c859b04b475e40c1818215fc36a42bd825a445a040c2e101010aee0cc80730d3e0b8486886fa84f72eac39286d30e92400c07142358aa21d1a10ac39d1ed903b600c821501e203b47824217842e28d40cd892a842f068c3aa40ed8ae2085c04780ed046a1a9c79983031cf6464211ac019011e03c48a68f33042a3c1210bc08f046a45347998216846b006429b823501e208547b48f04846b1ab400c83ed01e20854047878501fa352458742178a860854730420b8032001a0fcc217003107a6309854283cf082c00c41e58922101437684b50d12411a058c49507563e8201ac0b103ca0e8401a41e581622de405882f1101904364b287be81b3185c15440b1821a036427b8295052202c206cc0d9021b04f401a839922061c1440b809f07ce41141fa40d9827a00d40f283f522061e342a8847901b20e6433983d50ae218f42a9854f071604340f38d4904f6197c43e81e90a81079e01a802705e2339407e41e5827a00d43c6855303ca0a3458341e5806a15c43c685531e4613e41d6849b1bc603f2086c10d024a3a6c0f0c035027b41141fc41338d3a04f2086c28f05260f32028c7cd0ad2043201dcffb01ee033c8b04015857620ec15d8359034a114c05d80eb0172005417284ab1112207c76a814f0d5e19c4028916103c21acc0998b9504fa33946be84bd097e18ec0f28bfd087e00ec74441e5857a1fac38a8aef07d621120f0c3ed07de2e5413e8ce503ce2122028c1e1209d005605c80eb01760aec1ac81a508a6037c17a9025028a368419686830d0e07940a690ab08b23b5413a888b1fa602bc2538069155a21dc1c5830b00a200520f2c45305ea0cb415d8145017203ac05d8359034a2a645ca827d19ca07946be84bb097a12fc1ad881f02c2129c11a838b0f720b342358823061609140fc8bc8846b223411a435b817203ac05d8359034a45948cc814f1a06205443742bb88a60694194828d065e0c8c17a82bb1fa23fec06791610be90aee05d80eb0172156415d84ab155a007c3fa880b0b322012099c14f10860d6c15e81328707021c0ff8b0a83cf079c1c1445385e202aa03dc07b0d923d52226c685231510ee1498954883b08dc119855b19f507a634782bd213502ae0558293051e07a41e6440f834a05e408f8123105508d62b88aef0fbe318a0f4c0ab052607a41ac804501d603cc11a840f043a3464277856f0ae21e446b1914d073a05b409288650a2e373c744440f81e603ac173815b0fb215c4791841b224d08d6055829311d607a614780ab85e20024106821303da037c0558f33229a0e2c1ce83a1089902ae00480ab046a084c4aa40ab815600241ce8d19042608341c581ed01be1132055c009229a3ccc0558235041a084c21d40ab8012084c11a82a905ce3efc8a6840f1e6613b41f681ad08da08340f680df01d612c45798279083a02ac1828fc10f8a2e440f4441d80123efc207823505ce084c07583ed096207b405d80b91aaa190420e883f103d07a63b881e888770fc42378b94881f002407980eb046a11b410982e705522bcc24e8278846b0024106821303da037c178840f000a0c948bb843b099e114c8a68657046a2c3a267c00522ee0c941d0865713e62c3a21dc00904260834178840f1a3200148bb8325153207b406f843b08a70e2c1ce844d972235440f4443b8cae439a0f4c1e917c6114c3d1440f8012103c1c5820d0426037c2b88812881f0024178914d0ad6084c782800905e245342b5820d0426103c1f8846f21cd103e07980091f7e0bb41898213059e0fb4207843b17221dc43d2443b83da104420ec77105690b7e1e28ca8847320d40a68a9882fb1e4413c406980d204e2098d155203104362b38a5080a3) (q (ReplayFast.packedGroup 6 0x279411387250ed63f0c4f48e3713da1214732856913c5089e169819b066238d42bc89e91c6e1382109c4a50c9506de5188a490ac6291208dc3a10ded044e30890b0818f08246bf40a9959231ac6378c5b044e2dba052c0a50a1223bc16a890c814b143c49d40878c3214ea02fc0f9022500c62fc82011ea9004e009875100be021c018405f810e004c27a8213014a134402f802b0a0e13e41c8835d0fca0e2c29f85111ea1021e2688507014a021c32180c70fda02a2063c751002502a6043801309b2093c59b4013836e134402f80a50a0e1674043811b0c8609c4063802b05ee004c1c8828d04fa0a541498cb305f2104462e8161087e21ac05484a319fa0c447e980cf0d16041217cc64309c60cf2138c087014a046c321850709a21fb413842f78c86138c211833c84e331040dbc08700260e4414a850109a6130208dc013010e141c1c882950236140426981b705f2300a0dbc11b1bc6104428380a509a2017c01580f91c2e3f5208dc0a50a0e134401883c90026141c052808700be0e4426882f705f202a460383930dfd00c61c88cb680270e4400984d109f2141c02f8087014a00c414a870f196e06dc07c8425082e09c408d8aef07260f0c7578c06836f03e45a88b3b084a0e4c20b40138062141c052859d010e13e42688643049e0d0c0098b36818f0e4c009403189a2141c05280c709c6378c20880870c8600c459140c78722318a052c29518c9021e1468c2c80bf134428380f909f20e44146827d052a031c88a808707b22b942748ad7084a02940db8a9f00be2b6c1e08270836f109407c83cf04e1029627c80c7222a0a341ec8ad7052a2b942688507084a0e4427480f904e2021c14683d909f22acc2a480c7222a2b5c14a8ae509a200e4283859d0e9e2b841c884e904fa0f3c1e08a9f15b6029456e8ae515ae10941a6859d036e05a40b083af0eda1b5c3a586b9080214142218375111a2b62052c04709f20f6414680c7222a2b5c043829515ca134401c85070b3a1d3c5708293037202921ecc4f9052a0a342688507018e021c1ec8aff222a190c3f684ce87b313e414a8aff010e031c88a850709f213442ce84e30c860f643c585bd084a2ba21ecc087018e445428384f909a21c0c7ea82f7015212f432187ec810f031c88a850709f20e44268828d052a2c0c5718aed081a2ae43f6876d0c8a1b5c36d8b010e061d2c3978fd51a7a0bdc05480871eca0f6422d8f1315ed103614a839109f22c0c26880c7222a2bb4283828d15c60be41e4cfd50e121b743b640c7872213e457e84f9051a2b7c1c5850709f213441468293081a119c2ce86430026031c1e484bd849e2a821e4c96d02f5004e01c84250025031e233840d0716141c27c84d1051a1bfc1e484fb099e011c27c82950372136426980a310d612f40b081690cd2031a27dc64309c6141c27c84d115d6108c27d43c989f20e4414682950a02134c1e4446789f20a5457f40a9852a02a2206c50709f2134414a8aff15ea3a7c6a1824515461e2c55b870309a6028c7ea84bd1edd00c6018833c8153216c26940a582d202942338e8f081a02a426688148a0f09f460644fb8fda0cf40158ac089d3138c2748c98823700c407c859d05f2363c08d44f98422006221fcd1f196d0ebe5728ad70dfe2b321c8c46d075e0a341c88de520d62a745588243157d0ebe01a8295087e01bc14682931075004e352801287230a541d7803480f70e4402b807a89df138c2de8e0b0f6913661098d7e89a721ac1d78d7c80bf157402f8fa089a30a4c5b444cf95ae091455a4383870631821bfca1714ea0dfc53844a58cea183a244c1251dcd043e2508499021d06fe0df84888607066c18143d5852a0f520bcc68d02f1117633c84a508b90e261c482aa89933564316415983da0562261c5551a1d12760d286b480970d64025449b86b21792244c5e90bb911de34985e10d0111be07a804306b2012c8b886c688db01fc7b44459874e001a22bc1ed0031038e0d08e5701c510367478467099a02a420681690211100e27a8402881f362c00343e38a023dea0cbc03d176502f602280bc832b056c1438299032a0c4441a829302da0a7c22c912b024a378c6dc8b7d081e28845248315032d0656149815b02c611b40e3811f024a05b41438299053e0eb4022864d032a0f8c22b8547004a082410381d50f5222e442b861b0d1a1a2c2d98de308962df44b190d707522982236c75b000d1166149829902da0a7c2b8801b0f82009c09e4457823e058c0ad80450c9a0f8c2a38854881f1224323883c832f2fbc6128c35185e107c0cb43e399f2423c8a286e8875708146dc437f8b3226ea163c795091a226a160c38b11a90a860b6867084f337bc8a982c684e300e408d8da906c905ce27b886c821720ec7ef8ffb081d04160d683ab1c5502ae7d08ee902e502861f1868e80130cbc055808f020a028414980091bc902863c88f2301e603ac0828d99094202ac13c801b06b2023c22982f50542049422c82b704e2028405d8b2d02160dfc1cc897285434014452814284f326843af410581560d6404780eb01e63c8c3c8846d09f637940e28f69097208847698105024a0a92082caf3218e09e416080a08157128405586850d06197c3c88d6305420e8407580f30882056c23b888903c20412150c08f073a0e847fd8fdf08ae) (ReplayFast.packedGroup 6 0x5040c283db0aee45da00ec099003e062400e804f0156019404b82050ced025e06980cf09fa33dc7e840658156034c009821d09e2033c12f9177016e3ff4187404f81a602a404b8c1d009e01948bb90b100260872032c20d2266258a027c611221e258c032804f043a076412e8514812f034c05485b514be246c351823b0e421c443cb8133012e0bc44f2891b14c2004c78887131e2d025e05480d30266279452f891b04761c843cb87110d4616d404b8a611e223a7478b40978152033c52f891b04761c84388813313ca04ac15980970b1216143a9409794be38e48bb846d03b2308c04b813681a7023c4a9808301da02a406780ab052a079c8bb825f1f6a11b406990f30626023c18a87b1142602e407440d3819e079c041808f1f6a3aa4069808f12a603b487940d3811e0cc43d240ab983a02a619880a90266029418d85cf140102a605480ab016f06947a240ab82660b3c19880a50b8a174c2e7815105ed02a616780cf0662023c07680830112254c09980a5015217148bc85d3035a0bdc5a980d708d617b418381d90aba054c8798227123500760c48099003e0072054cf47039d012e541871b14dd007606781a50096007404783eb1fa2114c05d904f03aa075c24e8b2d0d5e1b3457982a71bc6031c090401d8096033c00e825f209e423c7da846d1b7a3f440768e97104900760eb81d5003a012c0d280cf01563f4422980b90ab205c40b5849d165a397c0af810701ae0424048847507e238dc2b882a7038e031c0bf857105821f7c05440ab83aa007407681e7040e03c406780ab08da098c34681f681570cc4785861b0149007602581a5003a033c09980ab03ae0dcc05c8fd106be079c10382a3020616ac25689548157033c06f825f209e423c72e8fb508da36f458d8c271fa211bc04d86ab01da3094618838d016d012e067814d0096075c19180d30691012e19180cf04be08b48bb85850b121a2c0a681a5061a2bcc24f84530f76227a00ec0cf062600748bb82e50b12161402580d3029a1eec1b9821b0106114a025c331034a033c12f846d22ee1614189904f211e36f40558fd106be023c8b8854c803b0c4c06781d503ae06941b68373001a00748c180b90296012c7e881e7040e207408184bf06ea19bc4aa437586263e2c4aa4373834a247c1a483890c02114a1b6c1d70626033c069814d0693069448f870704e22bcc01242e5819e45dc12f846d0cd5086e06791770436097a0e7c9fb126d06260c481cf138e26ec04c88e30336272438d83ed1381073e7a380988313026418d89cd039e062404c8313062a26bc17888370c5e11b476941cf839e0b941f789c685cb026447187c31395073e4e589c91372148c4718081013106de2b385928313147c04c88e3033627240c489c707da27042be82e5039e238c04c801f036d0b964e48189138e0fb44e0857d0132238c0cd89cd0aca07ee18d911a831306244e6851f0132272423081fb0ed106264718099003e06240dbc2e105a6272c4d585310a6e17a440041898132272435188e303364362097c0ed08a6150a04cc09906922eec4d9812f148a062452485650ae2318a0c4ca451462159c1f683ef145200140678a3d031229041b9826301ae11b462641898b9e001435680cf0bce1854347893f020a23cc828412f81320d245dd89b3025e28f44868a45148606742be9075146104be4868a43033a291409785cf1462159c81a87690f060fac2c9851f14523a943f08970825f291452485651c3e11b4631412d8aca12a204cc90d0132051417f894d05c62724292869b1dba2734097812d138e2ce46d083ed05ca0c744e089ab135e15f450c412f828a3b744e689c90ac626ea096c19d129a0b8c37589c8813317dc48689b3148a1a6c0968a290a4604bc09989d9205e02643cd81cb0f0645dc2cb8577036e163a099c0cf03aa371c173818922ee097c2f680ed09ea227a097ca29121a05544b8854300ee322c57d857305e904b62fb812f148204b40aa897102660fbc5214133921a2914292819d0e1904b6047838b148a033c426884b0bee243406f81ed07de290c09980c5833a04b42ef869b206a111c70987670ec6015c3cb8743018904ce16780a503aa371c7de85ec818b04b42ef819d088e094c34d8efd0e1a1e74709859b0a4200ac06286c4825f023c48683eb06da004c09783ef05ce114c52189d9052204ca097c97107de291451e812f12190db652283eb147a24341b6897107de04be0978a4286db24341f788bb148623a44ec4349948e05144e5431183b20c420ffcc6b15922dbc62d8ba903fe31ba13ecec1080a311212dc15b123e058c39b415186da054411141bd829a1d620a8c36d0512028c0238151037e171414f829b04420d2412d8307098a156c2ae8553083a08bc0eb886b037a1abc1b681a522ca12745a9827d1ec220e442c8aef0fbe25246504307837a08dc0ec875282a30db405181bd15aa3d047d082370446071c0e2829b0f760c1c0a8822086db001c0de836d0fde14c43a9436da26e3d044ae8fa0868714343a9433d8332398a188cd310bd90be60cd8e8084f7067c2be80c304f60db217bc4d71c710aa6834898312f612344be421b8b1616c444f80ed04350a9630e85370b8507361ee81cc8527115c886427d8d5e3952138c2a900260a92127c2091bdd089e169819b13ce)))) (q (q (ReplayFast.packedGroup 6 0x33ac193807f034a466405d80f10012114c2eb85d906de4604209801d04aa45840098e2c8013023c19781a52332025c06c9165029e01fc05d80f1065a0bd415680090bae1764140836f230230f45628b690826315c606802f0b3e3862004c07f065a03ac0478097065e0d640d2919901b20bd40098273059e02e405d8e370ce2050c7918da500120a4c5b588150a59036600986a70b9e0ba406c409780fe0cbc1ac81a5011e4664596800501d602e405d80f101be0cb40ad812504b6222467c81e1012e0a5c0098453020219c45a586a71d36354414985a90cce0f5a04bc07f017202ec197835902b6222425581a5011e03ac0f09199165a33e409280f1065a001c10c8de3053e19c400d87910f8203dc074408f80fe02e405d817106b203ac40f84ab094212640b681611c6e025c1a48271011e005c314846d215605f204bc0050956129c078865b0ca6168c2e785d70d1e26b404b851900ee21da047c32d00fe05c40b684a1017202ec1ac80eb103e12ac0478499034a129c2048161069209c400b8629105204040a5cc5d01d1023e0788d191cf23a6c6f1846903923e7c00a407f82a6052c0b7810b02a6052c0b7835902ba38dc0478019010628541f8891f02e63ea41d9807f13b905ce0bc84ad0655052e0b9814b1fa105ce0d2801901060cbc1af415382a6023c197883a82a7069471b847300320224041832f0d8d052e1978cfe828305ac15040e584e2043c62e409d81ca027209bc39f00c22302099c4f10a223cfa090c1210cc604cc1ac85ac8243453c7968120826705cc3288d34824316b42788f3902421252095c1e50d0a1a0c13e41218a9e34d2083c5cd03a101fe03f856e82071ab43a240099d3600247c440e9814a3072072c6bd05be32da06bcd891e8e0142069c15b055502de0768f451161025e6b284c5012d02a60a6831f02ed025e6b2885d03f9013e80e818a8097238c025804f059e025c4d982d3135617a405487c1139902a6054851f1392007445e8097136602ae3b783628153025c4d989c90d46013c47182d31356007445e8199009621ec4e6831b06c61594054871f223616d43a640a9809607cc0274097809e0b3c8be404f9376013c4d98097065a273204bc097138e013c4d9801d117a238c34b848d015225340388d1681531f44025409985de372a04bc04f1366012c0d7809708be273204bc04f1366025c00e88bd018606bc471804b1376272434a8563134e1e1c17986d301ca253204bc9c11376007445e804b009e26cc1f489b911c606bc4e48099139a158c04b89c3059a1b943c18ea505e6253204cc1af08be012a04bc563009e26cc75d847b0096120c4e28623012e1a543c387af0b26192428f85b50c29025e00e88bd11c601cc36986c0809f007445e88e30332012c02783350e3e1dec04b86ad137638dc86189cd138a121c4e4409791c6007445e89c703320ce4027c31300960c6c18a804f139a26bc4e385cf0c5e047423d8d5e80ef33dc1d4404b939601dc4d9804b05c2238a025c077003a26cc4e4804b117a118c4e389bb04f60fa44e040779392238c03b89c7003a22f486587690f061d943bd89cb012e0b6c4d58055135e0cb44e686bf063218942fc82ca812f27244718077138e007445e90cb0ed21e0c3b387970096272c194832d139a15947d286f30cfe25344b482ed0b6a009c6464077803a22f44e58b3900ee27043de82ed129901de1f4804a80cb1cdc7b6404b809627244e589b90a46271c00e88bd0d3a0f4c3b487830ece1e5c39d81a111c601cc1ca839706e2019413589c31d6626aa032c01d117a148c34e8253091e166c35f8e5909de164a027c31b009d012e02589c8809f38dc4e6404b9372012c4d9804f0a861cac4e5404f93962ce400e88bd05d626ac13588e28097007445e89b913960aec471401f8a3e0a4a00ec01d0132007c469804b132a013c4cd806506260c544b3862f1b8211b441487c3133101964ca88d30336265c3518e6f1c79013e4ca88d303360d2a025c099003a007c469819b00961c8c3c18e371336265c1f68fa50afa263a025c5791c6e266a00fc099003e013c1f7806500ee025c547831b07d6012a04bc077013210e4515893c80ef01dc04c801f009e0fbc04b856701560fac05440ab859e1cd459a40a980ca1a8c86e8bab0e4a15f43b584af1505025e04c801f07de29bc515892480ef026400e801f009e0fbc032833102aa132423e87011519013e00f83ef00ee026200fc099003e013c03bc93914562a2a027c099003e019402782cf166a140c16e891b0a4e1cd449e876f0af101960d1819b126d013e04c801f009e1c0452e404f8132437439187830e4a1dac00f84611d4a159c537401f8132007c47189c91372066c16e90dd07da1c8c4e087831699007e00f82dd1272246c02780770e461e0c1f6806480ef15e471b893c809f0b7449c85030d5a0ccc71b893d1dda2494752877f0ef6121c8618934803f0fb400f804f033601943c48e370e4e0d5449e404f8d4643743918783009e43743918783169a149c0db8a6880cb246c5a68932809f296c2be87410b29007e49c8a5f0336013c39086e3003e0af4544401f87da007c49c819b009e1c843718a5f00ee0be475989fc803f24e40cd804f0e4a1d243908a5f00ee007a027c5791c6e2a4200fc6e322220dc449c819b150a) (q (ReplayFast.packedGroup 6 0xe3c3fe40b18d0e028434686188143024405281ad07da143407680df0026114c09784ed0ec241fc0679011014202c45ca866b0b621f7c4e940b181da0fb40d68453025e41fc3b080cf02e24042048c1ad01da42bc37b80910c22114a052c6870d1a1512050c77102c21f1204fc50d0d0e1a3485782a51c35025e10b896f012e28d453d82671255025e4bf8f47146d024683f87c90dcd023e26183fc80ef0ea427e8076811b1a242f3838680b7016c1f3408b869a0d3c653407f918201be0af81671b55009e34e807105c60d6c770401b89e23f0429f4009804e002400d832f0b9e01bc00c807f011611a414090611b3638b2045c6510cb214f203fc32f004e23aa037c01b065e002400c806f0cc205ec14b800680df0cbc4aa802780120f5400d40098036002419680270cc21944331806f053e05ec02383250b9e17640de801305122ecc74d8517011619843318e9b1d8e01fc20980a5183e302460c8f871835022e2ec866122ea40b4744406f8036009c331866100de05ec07e828b004e006c27b86630ca2196400483ad20c2022c046868f0b92135a046c55309ee1a342d083110a9501be00d8027001238dc0378045176602343ba8f3d0c62064c09c84b7089e1a3440c408d803601bc01380091c6e01145d98631096e0afc0c9868d011901be00d802709ee198c33080091c6e20840379065046a0b9c046cf3d027a0fd4046889308d101be0378dc10036009c27b865900123cf4832875d006a2f02037c01b004e13dc32c8009075a3b1c6cd855320c2169c2a580b103b23cd2013c01b0bb2009a026c8eb02d63c1201ecb6f084233a2013c097011e00f41978b250036175c2e785c900120cb471b809f004e18bc8308dc1212e09d40de828b0496029420985a50a2e379c0cb82230a660fe2013c09f011e00f41978b25004e006c0268ea115322e5414f828919d60b22026c09f0036173c1978009065a38dc22e804d00de304c7a3884e80df16d418a806f0e0202444e88dea81231f0c473406f944a37c44e7404d813e025c047801b0b9e0cbc01e8009065a38dc02681cb00de27c412580a3053e20847e2406f8166213c07388a909d61a8407180bf209e225a026c5cf0166117443885cb109e039c052903509d61a843b480e30da2030c070806f100e0284048804d135240dc46e40a18266088c14f8360813f0cbc00988ea812f023c00d85d719ed023e01e832f00361b3c4aa403d80361994195800900361994329816902c2009c24c865b1e7a023c04b803d0bae1dd434783ad172a011c31a880917661194227851b10ad02365ad813708c900f67f1886b007a023204bc16102d2036c3fc8493103e0284034408d953220d483782811005009e00d8009075a009c047407f9e7a4602031c26d043d009e2e485d70ba1006e00d802702da05bc195801b004e05b40b7808d185a2c8c1e68243050e022c5fa40278036128403f80271bc60cbc138810f0c7a319462b8c3d08362da2013c32f0555006e895832f00fe018c004801b004e0024398408f80122dea013c0270a720982046c08d00c60cbc8958147011e071c1928cff012d023e03f8063011a0cbc0a3801b1d4244ac00483ad05560a8c326811f024618a41328263023a07640eb8149123e12fc0138fe120f9023671b80091fea0cbc250807f00c60eb41968dbb013e07146f1808f0fa609940ec81d703aa32b435780ef01aa09c471d8ff504ca07540468837029503560318009065e36ec04f81c7075a38dc7fa808f0fa609940ec84b903aa075c131849902ca0a1c680891f105a08c42f58495089a0fd422587f8813f38dc0048ff5065e128424c807f00c60eb4155842d013e19340b2815d0d0a3a8c29483f520e61b3204fc2ab054619340918d010b5e0994131806703aa052204bcf6904c5023e0238f3d064a21ac219866b04c50236301802680ff0cbc03f809f02f609c4087808f0ffe2da203fc09f065e09c403182e7001201fc04680970d8501fe06a8063002607b4004807f0cba36ea03fc00900fd035604f832f04e2018c1738009082202345b5809f065e0392046c0491fc634ec046409f811e0504197843a80c7082c031808f801200d2031c01300c60cbc4aa4063865e002471b8063011e003c01e8049008a011c13882ab0c5200d4895882902c205a4087809f06ee131c8a9808d11061ce204fc009065a317423d8fc9059e38dc31e81ff172a3ea447a83f50ace078c1498996811f0cbc04782710416004c0318009012e3f8c5ca409788da1e44046408f8416002404b4063865e00241d6808f032206340c980d901aa03a404f832f02da247c00d80630c7d035606c808f013e06340c8832f00120eb407b816d023e09fc326801b01aa037207bc0d9011e064c0c68191065e0024074c5f302ed0366047818d03220cbc1968e37007a0124022804704e20ef40bb810f08f6128480e82ab059e317416b408f841600240478097806a0502047c32f001209c415b881f00ff00d48954009865a38dc0d2807f01e202ec05c80eb011e0cbc8cc8359165a025c193916519d6053c00480d90ce209c400d82ab0f22431c2ee8de481b317242e785d70bb246048b484130b7e007412a916101d203641f0815502b214b2074d0c7014a302460f8a1d08fe287a06cc1db0bfe04cc1104009811e0cbc04b9165029e) (ReplayFast.packedGroup 6 0x248c49780db0ce616dc76a83f908f20dec0348b151249023e00d892b001224c4496806f115a159419082c71bee0bfc46890cf068d021e00d892b001224c4496806f115a15942bf83450b32193c11288fd06420b1a037c2ff028a23440048931125a23843db85990efa23f46bb806f124603246b3805511d901be0048931125a23842cc88fd063e0fac047401b810e008c00d891900de0b3c7c682d108b20eea037c06f0122021c484801b123224b41f780cb115901be00d8919125a15f40374091801237744984087801224c43588d55124a021c2db90cf125d021e00d891907d2248c004892d12621a542b289a70efe1dec3588d55124a441c24189288047008c17f89088047006c48c892d001224c42b2831b004622b4115806f87d2248a011c01b07de246200dc38b001224c449685710aca006c46885270046150c67640238122433c484401b803606bc179801b00460c4c89f4023925a24bc2918009126201bc49285b700361594011808680370024498892d0aca01bc492869512120c6c048892f0b6e148c00d87970bf619ec33f85910c9502460048931063624b42b2857100de0e2c04888ad07da248c2be80931f4a446c70d80ed0f0e06043a483db06e23d42049c00912620c6c49685650afa3e9488d81170f0e060416787491c5e45e449340918d5a06a40048931063624b42b2857100de24941c58695033e0d8c11580ab20ba1c7c491851f0cfa15dc2bf877b0122192c470847b090a16d420f841501b624a430a814f10d205d4657406f801224c4496806f115a024c48480ab0a461c6449740938d623552037c38b07da01bc48486b1011a0282037c92d07da248c2be833100fa1c6449787571682249c3c487830e4e0cdc1678f8d0fe222ec037407d80120c6c49840778d623b8a037c00f12520d5c498862308ee23b4759914b047e07740ed8858808701dc88a80430912025a021c077222a02c404b8dad008613f478282ab01e201bc049407787460e6403b80971bc610440538435085208f460e8c5718c22b145b48a0b189203ec08a807c814f0e8c06a90d7019e435c1d180971bc610441cc80b1085610c460e8c5718be31845628c6518c6312426d80310b3639b42dc409781aa02cc05380d880ef0e641d180d5012e378c03b90d701b1025e1cc83a30716104404b84350856435c00381ed18ae318463285bb1891036611189511315025e1d180d5047a02cc49790d7053636e406a823d125e02cc86b829b185a176404b40d581a20e8c006861b086a02cc00688328167088c05940d1801a28fc30d40cf847a24ba059c951047a2342056c3dd07e202b41da84b309621cdc4334097800e071c120895d029a0c4c0e081b90b6a0a240de8cfd0fae44e43108225012e176c6aa80cf0636034448a8911121e1a4c24086490f5a1bf412880b3134a242405a88aa819f090400381b9037a025c48b894b019e3072068c31b0ad9033e14d87f305aa06f40a688f70c6e1eec0ee81f0817f0a5c229408f9b42023c1fc40b78bb2378a047d13b011b004c046846d11d6023430682ed0032023423681ab12aa0c7401d408da096439a030c4f10a75016e030805a808310f46c382708023083c00c400f892204aa006c0cf001e02fc35683a109e60d9c006836b002236b468c85310b86133404780d1008206b47158fdf016e1cb44294041874213cc1b58011001a003c05f86ad06ce14c42e184cd011e034400583f300821f5430c80d5225a02346f3867303d501061d084f30082003a047c3a109e60dac008808f0f31034600683a1222a13cc6d68218819f003406740bf87420fe41f880d109e636b468c8fd0801f00341d080d8801b13cc68c83a106d6003406e800f0a7613142869109101e445405f40e18522255206ec2f1074213cc21b800f06d6003488a8d1902361f2c40780bf846e2c3a007c3a10ae2003c40686a70c161512007c5710f220e842798367017e0dac00791151aa6041c06cd11509e636b481040d587f20fcc49f86ad1c3e17a484d40d3817212ac2ac40cf874a001a061c45508a204d410a40bf8242171c7c540b1801215c2054c1a7015102962b886e081433fdc59c83f680d7147403583e4812f18cc6d940918aca102a043c69500361e5c10985fd0f5a19fc598401b8d2a1e043d58d5c800b1434343868d0036021c00b9013012e03cc076801b012202c42a189590f960294002808f002e44743738771059e0aa43ef9120812f03b400d8091002e023c00280a107be3f7c7fd85830ad61f9c0d580bf016215dc28f83fd0f62025a05fc50d0d0e1a34043c4f50026021a058c4530431028600b83f0812303b400d809108a6100c00b850d20260fc40d280d11fa202ec04fc0b904ee057c0694091802e404c2a1850d1f5e06ec3e585870b19006e00b801b0b060fc200dc0ed0d161a1c00d90b10e7e0d0a047c01701da42bc37b808f02261cfc37b83f10b06027a047c0ed0dee42bc343868d08a6186200bc1ad07da1434345868701da02440508113003642c425a80b1011e0e141c08b87002e35542249180816342042ab408f81da1dc434381131fee0294286868b21ce100c14f8fe5047a237c48c891d120e023c2b380b30536095c76988fa8143024405283ed0d0e03b40508ff70162150c83390a909ea3ef444f91130a16276c88881d50762))) (q (q (ReplayFast.packedGroup 6 0x2e438c886900e60dcc036818f00be05b4143809508ea08e4184809d0219017e1f7803500e223c403b805f0ee208f426f4073a1020a7c69a863300be08f4120405f8fee0292010c01707da040c2ea802080b302ec02c805709e2144c063807101d606b404f405980ae144c063803500e203ac0d683ef204202e413b816120fd015e1f7803500e223c484080eb00ee0fb4110911100ae2bbc058805903be06b471b80b9165a1f7c48f8109184631ac621883116de316c485897680b3088488888f115de088c02381ad07720164893881102be058404e800912ca029202cc2210446011c0d683b9038e420402c80b90bb9016628d82c30146228420e4057806a0fb41f78071044244444788aef044607640ea908103da01dc0e380570c36017a02bcaef064a0a7c14d805707621d4c41b85d50b8a0164047405795de037c55e8c151842308c60b8b750056181c02b86390ace3f9a038c0350096114a02ac53b0d5a126c02a85c080df1dc41d84069803601740498a77147229fc535819b0d460cec84383fa80bb0b8451b8a330eae28ba02ccf4100ba05440034035806a03b402c87e10031017e1d88c1c80b300242b88c630012158402c80f10bea189c01a80ed21ad016601a801901da11b400487e100b2084460e8c6321aa189a02cc46d1cc100d607880b1006a0a7414f8954806b0064041808901e203d401a80b11cc100d614d86c6805f00d41d3804b183a001c0588539005e01f47824035874e012c02c805f02da012c60e83a1074e0e2c01780b100fa07bc01a405f809630741d3839d0716017c01780b100fa31246318ac5174610645b4405f80960e9c02cc539000d00d66318c3d18be0f2c304402f874e07d41d0839d009600bc0588035187900be1d383a1073a0e2c017804b076d00be025808b09e206e414f828900d20b140e284ab013630f46248bd5158a303411e8b6900b206d401780f905f500d60fa838b22fa35ac0738655053e31246318bd5158a08f402c84e5006901568a6862b1a69013e6b8811880970a4401fc013016223aa013c0090ae2008e0988c6280431ab42f380c3020a1a3a00fc013160d0076538801d14aa007c01f8a310042008c71b819b14ea04c418d911b0afa0fa45344021807e28c40138020807f0bfc00f4027804e28c401f90cf14e500fe16780271462006c00f82db13de34ac02a8dcb06fd009e19882cf003a295400f801b00120b4c1708a7513de29cc18d85e9027e2c6200ec38b00be00741a0801b003a231c0398a7100be28c43518027003e218c71b8a7500de3b444f785e9009e285c18b81b10c4a4154392871d14d21b4c38b833d0e52060c02582fd0b16089401f406f85e2007a00ec0271c6e017c518801b033629c400e857f14ea04c40fd405f804e017c03b88c680bf006c02f804b14e2009c0d7801f01820bcc539405f804e06bc538801f1a560bcc4f78a7304d6006a013c38b07f2009c537801b033a29c400f801d067e15fc7258a72804f29c453786a10036401c3b48783033a28c40488021059e009c463801d06a21aec28f915f0261009e1c580df07f100863808a6e803f007c0108027130a006c02f908907de28c446382dd07d20ae4538405f8036006400f8027130a017c51882dd14de356439086e3157a006c17482f913dd017e013805f013229d202fc0271776017a00fc027130a006c03888c7003e2eec518401f930a006c03888c714e2007403787230f0601d400f835080eb261400d8071118e29c4037871d1aee007401081cb1c3a0fac5344021930a00845378a5514e20fe400e84710035008652a8027130a006c8448a310042231c00e8a710afe149c1334021a11228c453882dd00ea021c010804b03963aa4534402796be29c4539801b004e02045184027803600640138b5f130a01dc463830500e20fa42a18ac6804f29c45af898514de29cc00d8027033a25fc05388c680bf18f446389850032006c038857102622b2201cc0390dbe017c60680ad015602a41408006815b02a400c40ab8dbe000c0888ac2815300e436f805f00061bc40f686f517460d7408887cf1721016e210800280230e9c0fc80ed1fc23f6c1f98a6701622c3c0088ea901da3f8453382370466016c8a687ef1d6a2c4202dc0af2142016a053c57f003902863c982a6812f0b8453f4093937a006c4d8878f137d02465188a730f8629ba027c32303e209bc83781dd19fa18dc1be404d95de02b41fe4045801215c40c540358ace061a012c025032a00242b8804c804b009407880be804b05ac1ac815b02c6011400c80350122004c4448009016203fc0128cf9009d024605e803581720654051816b006a2e52047c60505ed00c626e8030810f0b74101401787de005a03ec4f5049d01be351830280d3132c13c401b80d2242400d892b00fa3d1a034c01b12560024498892d00de22b42b2806911fa0c643128dd708f60b1c0a78b430f422492034c08711c2006c4958009126201bc3ee808f045a01a423d848b015215ec4928775024d01a600d892b001224c4496806f115a0c7c034913904d2021c47081a7034215946c88df7025a1d9c33e857d0e22433c02a8285124624bc47680db0bf20ac40948ed480d3023c04388e1003624ac0048931125a01bc45681a70342159449482c71eca188c09682850aee15f42da90cf00aa) (ReplayFast.packedGroup 6 0xa7c0058b228007000c14c800e800700445338013047a2c8c0078c6516d200a405880030fb630f40e98b91000e0d92008c00f00260a6c015400f96462e246168c63048617c45fa400b8012004c0588a6718c608f400580b50035002e0058565001d000e001801b00860044465823c801b3464016400380060034017802b003e0934010401f803e00340128b22805f007c2178de3001a2e04012ce790059007e0068025003e00b40248987074610d4009829b002e00bc11e83d5016e0a243eb83ab048230b200fc025005a01244c383a30ac200562348015003e2e52012c025164500be1f18013073500b6015801f007d00ae30d90d70162318c0048626804b0f4462f402382e21102010c0131745007e00f8171004a22740588171003e00941b080090045007e1468049002a02c48734001800201fa00ec0010329005e000886a802b00047f1400f800222ca005c001116d001e01c8732800b00bc0304001801600140008007000600247768d8906160bc431387c300a1001e0468000800702c46314001801215c460e8009000a069400780350006042c191803b161e353c14c829b077e2cac09d80071886217c00040079de6091c01c8ad0800745f460e8009000a002c05d80b9002a001c00b400180721ccc06f80030f661b6436d8c6b0c3e1bbc00080790dea0e2c5ec84031751005e0078035002e30cc191816b02e236f4418809d0035005605d80eb22fa307400281a5001e00d406f8015002e2b246218c3302d6057c0b88b6f106200f4633801b0072016c35e80450e661b640e190810f66187c71c80d318d601e4401820917b1005e004800b01ad005605c80bb00120014005800798c60c2c6c48eed00a21f0c169831b0c4e06fc27f85671419001601a81ed000e00540028057009602e405d80eb001e11040b8881f092e0d642538040800b001400a803f0522005c19181a5006a00ec00f4017801e05c45b5801c802b00d400a4005806a001400ac025051e042a002c1ed002a0014058800f006a3f441fe82af22f5001600a804b016207b40078005025e454c1f5804e800b02e400980b1002a012c0f6803505d2184c3058017000a103c2f7881b2039005e05c800f07d614d429780370231005600980b103da06940078035002a03ac05d80b900120a4c684806b15de0ea43ef4015802602c40f681a5001e002c01a83831dae36f400b8291002a0ba40108473052623fc3cf4021806a3f7a00bc035107500160028ff2801f005c5d1800d18c200d4562800f0732037c4ea4017801e005c0098de3073202c4006803501be30742088c6318ca31845628c4921ae138c100803100f61ddc015877316d210c42158c5f18ae166c2dc401789fa02c400b8cf71bc63c1200bc0df006a003400780b10732005c01683eb0042348400990e6805b004c503402181be00d4006800f073210bc62f84290822005c167838b001600845ee84e70bb231845d18ac518920d4c62781b3005a14ac1e2807b06f2159477680c514f900860098017886a02c4006803508d202dc01a8c63047a3bb2007c017147e003c01a845301624454006803517ba00240c54017801e02c40068035002e00540928fd8802f003c0589115140a0382007d115001a018a005c03507da0fbc00b805300b20084023803300ca013402e80b1222a001c439821f1d66434c00581eb097613141b38407001e109c76c805e8017002c033824906d1013605880470066008400b83ef006a013416c40658066011c010801707de00d403280b115de07341fe406587de4454023805900c700d4234405d87de4454023805907da44440314033808e008402c83ef07da00d402e86ad01a200ca02ec01b00ee019402e8097146d017603b80650fe2006c010805900a60fb402e82e100da01a418d8e37150101b603283ed00ee01643f883ef141d01764d88a2f1472032402e844504b1019602c8c1c808f0fbc0068021002e06b41f680351fbe01943b84033a2f2011c577402180ee0fbc02c8053004226dc1f68a530b0203240198e370fbd00ce52b8a270d46006c0cd88872076446c4f181cb062607c40048a1a804302c41f7802100da00d41f6801700664534808917b07f901b6010806d00b20fbc03b803504460212019c06d00b200d40068223004201641f78077010900860368059002e3c2c00b83ed006a0fbc80880cd1ff61ab4036807700a601645c183fd001a0084448822300661de2036c3ef222a005c0e9405f878e2be202cc01700af004c02ac0b11e09014e00b81ad006a3d12010c3ef00a5005e1f78017004201540f481ad096a00341f6803500ae1dc40b0806480af005c02a802107de07a40d684b5001a012c03b8e37004a35540b88b9114c6029418d8a2880ab0154010803500262f7202ac0170089011e6d990908043082c00bc0eb035a0fbc01a807100ae005c058802109aa203c71c80c70a26075c2a38047229a01845888fa0808f4204356853706021f1c11780a08043015c1f78071006a01647de80210432011c478908100ee14ec288914d01722d540378c1c804301c401a80590432015c00b83ef11e203ac0d683ed0d5a008402a829b02be0a6414188890452215c38c817110d211d41ff809d0039015602b83ef07da03ac038803500b208647de802102ae14c4356801711e242040d6807700aa)) (q (ReplayFast.packedGroup 2 0xd82000c00302e20004001816b004e00342204001800a00640f6800300020e8c1c5800a800b000c0b8829d000e003c1488469076e144c013855f0009003e00180070092346400a400b856a001e003801d0005001e0588003000e0a6c0068b910046009a003cc2d0006318c122801717e9000e02a80110006) (ReplayFast.packedGroup 1 0x90ae2000400388ea8003000c0008411000a002c69b802c8017000c54b8000800b000c000816b02e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23696 : (runProg 6 (evenMask 217) (s23696,get4 s23696 0) p23696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h78 h86 h88 h90 h102 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s23696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4236,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,Z5637,Z990,Z990⟩,⟨Z2107,(R (R Z7456 u44 44) u108 108),Z2107,Z2107⟩,(R Z3095 u44 44)⟩,⟨⟨Z167,Z4656,Z167,Z167⟩,⟨(R u90 Z1318 90),(R Z5816 u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2351,(R (R Z7662 u44 44) u108 108),Z2351,Z2351⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z4999 u76 76) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,Z6879,Z1482,Z1482⟩,(R u113 Z2577 113),Z3542⟩,⟨⟨(R u15 Z728 15),Z5275,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1812,Z7136,Z1812,Z1812⟩,(R u63 Z2826 63),Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4358 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),Z5692,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2154,(R (R Z7509 u24 24) u88 88),Z2154,Z2154⟩,Z3124⟩,⟨⟨(R u65 Z225 65),Z4720,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1335 90),Z6721,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u78 Z2393 78),(R (R Z7725 u44 44) u108 108),(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u90 Z495 90),(R Z5020 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1530,(R (R Z6951 u24 24) u88 88),Z1530,Z1530⟩,Z2658,Z3616⟩,⟨⟨(R u15 Z767 15),Z5309,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1856 104),(R (R Z7206 u24 24) u88 88),(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2940 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1083 22),Z5732,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z2188 u108 108),(R (R Z7528 u24 24) u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3194⟩,⟨⟨(R u15 Z308 15),Z4836,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R (R Z6796 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u113 Z2528 113),Z7767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3335⟩,⟨⟨(R Z590 u44 44),(R Z5050 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1653 u88 88) u95 95),Z7012,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,Z2697,Z3672⟩,⟨⟨Z864,Z5481,Z864,Z864⟩,⟨Z1930,(R (R Z7284 u44 44) u108 108),Z1930,Z1930⟩,Z2992,Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4592 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5772,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2313,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z2313,Z2313⟩,Z3220⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4957 u76 76) u102 102),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1413,Z6835,Z1413,Z1413⟩,⟨(R u49 Z2545 49),(R (R Z7835 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3432⟩,⟨⟨(R u78 Z706 78),(R Z5244 u120 120),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1735,(R (R Z7084 u24 24) u88 88),Z1735,Z1735⟩,Z2753,Z3756⟩,⟨⟨Z960,Z5607,Z960,Z960⟩,⟨(R u104 Z2007 104),(R (R Z7357 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u63 Z3025 63),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4248,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1000,Z5649,Z1000,Z1000⟩,⟨Z2131,(R (R Z7489 u24 24) u88 88),Z2131,Z2131⟩,Z3101⟩,⟨⟨Z179,Z4672,Z179,Z179⟩,⟨(R u90 Z1323 90),(R Z5840 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2359,(R (R Z7678 u44 44) u108 108),Z2359,Z2359⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5003 u76 76) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1494 u95 95),(R (R Z6903 u24 24) u88 88),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2598 49),Z3560⟩,⟨⟨(R u79 Z742 79),(R (R Z5282 u102 102) u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z7162,Z1817,Z1817⟩,(R u127 Z2850 127),Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4432,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1027 22),Z5710,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z2170,(R (R Z7514 u24 24) u88 88),Z2170,Z2170⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z233 65),(R Z4738 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1339 90),(R (R Z6750 u24 24) u88 88),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R Z7743 u44 44) u108 108),(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,(R u127 Z3293 127)⟩,⟨⟨Z512,(R (R Z5024 u76 76) u102 102),Z512,Z512⟩,⟨(R u90 (R u78 Z1538 78) 90),(R (R Z6957 u24 24) u88 88),(R u90 (R u78 Z1538 78) 90),(R u90 (R u78 Z1538 78) 90)⟩,Z2667,Z3620⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5432,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1868 u108 108),(R (R Z7213 u24 24) u88 88),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2952 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4524,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1093 22),Z5737,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2229,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z2229,Z2229⟩,Z3198⟩,⟨⟨(R u15 Z320 15),(R Z4924 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1390 u95 95),(R (R Z6804 u24 24) u88 88),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2532 113),(R (R Z7787 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3357⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R Z5055 u76 76) u120 120),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z7028 u44 44) u108 108),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,(R u49 Z2707 49),Z3686⟩,⟨⟨(R Z913 u86 86),(R Z5491 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1934,(R (R Z7293 u24 24) u88 88),Z1934,Z1934⟩,(R u90 Z2998 90),Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4604 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z5789 u102 102),Z1235,Z1235⟩,⟨Z2327,(R (R Z7563 u24 24) u88 88),Z2327,Z2327⟩,Z3224⟩,⟨⟨Z380,(R Z4980 u76 76),Z380,Z380⟩,⟨(R u90 Z1424 90),(R (R Z6843 u44 44) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2549 49),(R (R Z7844 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3460⟩,⟨⟨(R u78 Z712 78),Z5254,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1760 u102 102),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u22 Z2773 22),Z3761⟩,⟨⟨Z967,Z5613,Z967,Z967⟩,⟨(R u104 Z2061 104),(R (R Z7391 u44 44) u108 108),(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u127 Z3051 127),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4334 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1010,(R Z5654 u102 102),Z1010,Z1010⟩,⟨Z2136,(R (R Z7499 u24 24) u88 88),Z2136,Z2136⟩,Z3112⟩,⟨⟨(R Z188 u76 76),Z4688,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 Z1327 90),(R Z5851 u120 120),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2375,Z7683,Z2375,Z2375⟩,Z3264⟩,⟨⟨Z459,(R Z5008 u76 76),Z459,Z459⟩,⟨(R Z1499 u95 95),Z6915,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2623 113),Z3575⟩,⟨⟨(R u79 Z748 79),Z5290,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R (R Z7174 u24 24) u88 88),Z1828,Z1828⟩,(R Z2881 u24 24),Z3849⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R Z5718 u102 102),Z1065,Z1065⟩,⟨Z2180,(R (R Z7519 u24 24) u88 88),Z2180,Z2180⟩,(R u127 Z3162 127)⟩,⟨⟨Z244,(R Z4747 u76 76),Z244,Z244⟩,⟨(R Z1364 u31 31),(R (R Z6779 u24 24) u88 88),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u104 Z2494 104),Z7758,(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5028 u76 76) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,Z6984,Z1606,Z1606⟩,Z2682,Z3639⟩,⟨⟨Z811,(R Z5455 u102 102),Z811,Z811⟩,⟨Z1896,(R (R Z7252 u44 44) u108 108),Z1896,Z1896⟩,(R u113 Z2958 113),Z3880⟩⟩,⟨⟨⟨Z87,Z4536,Z87,Z87⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5751 u120 120),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7542 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,Z3208⟩,⟨⟨(R u79 Z335 79),(R (R Z4928 u76 76) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1399,Z6820,Z1399,Z1399⟩,⟨(R u113 Z2536 113),Z7792,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3395⟩,⟨⟨(R u79 Z656 79),Z5235,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7034,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2732 113),Z3706⟩,⟨⟨Z940,Z5596,Z940,Z940⟩,⟨Z1944,(R (R Z7310 u24 24) u88 88),Z1944,Z1944⟩,Z3005,Z4044⟩⟩,⟨⟨⟨Z158,(R Z4620 u102 102),Z158,Z158⟩,⟨(R u90 Z1264 90),(R (R Z5799 u102 102) u120 120),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2342 u111 111),(R (R Z7638 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3228⟩,⟨⟨(R u104 Z392 104),(R Z4987 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 Z1435 90),(R (R Z6858 u44 44) u108 108),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2569 113),(R (R Z7848 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3496⟩,⟨⟨(R u78 Z717 78),Z5261,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1765,(R (R Z7094 u24 24) u88 88),Z1765,Z1765⟩,(R (R (R Z2803 u86 86) u102 102) u120 120),Z3765⟩,⟨⟨Z973,(R (R Z5622 u102 102) u120 120),Z973,Z973⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z7401 u24 24) u88 88),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,(R u127 Z3062 127),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4348,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1017 u88 88),(R Z5678 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2144,(R (R Z7504 u24 24) u88 88),Z2144,Z2144⟩,(R Z3120 u108 108)⟩,⟨⟨(R Z193 u76 76),Z4704,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u90 Z1331 90),Z5871,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u78 Z2384 78),Z7695,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z483 u26 26),(R (R Z5012 u76 76) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u22 Z1509 22),(R (R Z6947 u24 24) u88 88),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2634 113),Z3591⟩,⟨⟨(R u15 Z763 15),Z5296,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1845 104),(R (R Z7202 u24 24) u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R Z2885 u24 24) u40 40),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4468,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R Z5723 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2184 u108 108),(R (R Z7523 u24 24) u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u78 Z275 78),Z4777,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1371,Z6791,Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R Z7762 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3319⟩,⟨⟨(R Z562 u76 76),(R (R Z5039 u76 76) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1629 u31 31),Z6997,(R Z1629 u31 31),(R Z1629 u31 31)⟩,Z2693,Z3651⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5466,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),(R (R Z7267 u44 44) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2986,Z3885⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4556 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5760 u102 102),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R Z2241 u111 111),(R (R Z7553 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3214⟩,⟨⟨(R u79 Z344 79),(R Z4935 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1403,Z6830,Z1403,Z1403⟩,⟨Z2541,Z7813,Z2541,Z2541⟩,Z3413⟩,⟨⟨(R u79 Z660 79),Z5239,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7068 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2743 113),Z3733⟩,⟨⟨Z950,Z5601,Z950,Z950⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z7318 u24 24) u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u90 Z3010 90),(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z162,Z4636,Z162,Z162⟩,⟨Z1287,(R Z5809 u102 102),Z1287,Z1287⟩,⟨(R Z2347 u111 111),Z7648,(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u1 Z414 1),(R Z4991 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R (R Z6874 u44 44) u108 108),Z1452,Z1452⟩,(R u113 Z2573 113),Z3527⟩,⟨⟨(R u78 Z721 78),Z5267,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1789,Z7124,Z1789,Z1789⟩,(R u63 Z2808 63),Z3799⟩,⟨⟨Z980,Z5631,Z980,Z980⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R Z7408 u24 24) u88 88),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,Z3086,(R Z4220 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4240,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z995 u24 24),(R Z5644 u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2108,(R (R Z7481 u44 44) u108 108),Z2108,Z2108⟩,(R Z3096 u44 44)⟩,⟨⟨Z173,Z4660,Z173,Z173⟩,⟨(R u90 Z1319 90),Z5819,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2353,Z7663,Z2353,Z2353⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z440 65),(R Z5000 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1490,Z6883,Z1490,Z1490⟩,Z2593,Z3553⟩,⟨⟨(R u15 Z732 15),Z5276,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,(R (R Z7147 u44 44) u108 108),Z1813,Z1813⟩,(R u127 Z2846 127),Z3829⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4360 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1022 u88 88),(R Z5702 u120 120),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2155,(R (R Z7510 u24 24) u88 88),Z2155,Z2155⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z226 65),(R Z4724 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1336 90),(R (R Z6726 u44 44) u108 108),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2395 u102 102),(R (R Z7726 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5021 u76 76) u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,Z2664,Z3617⟩,⟨⟨(R u15 Z768 15),(R Z5310 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1857 104),(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2943 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4516,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1084 22),Z5734,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2189,(R (R Z7529 u24 24) u88 88),Z2189,Z2189⟩,Z3195⟩,⟨⟨(R u15 Z309 15),Z4855,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R (R Z6797 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u113 Z2529 113),Z7768,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3341⟩,⟨⟨(R Z591 u44 44),(R (R Z5051 u76 76) u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1654 u88 88) u95 95),Z7014,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,(R Z2698 u120 120),Z3680⟩,⟨⟨(R Z888 u26 26),Z5488,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1931,(R (R Z7285 u44 44) u108 108),Z1931,Z1931⟩,Z2994,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4594 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5773,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2318 u47 47),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3221⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4959 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1414,Z6837,Z1414,Z1414⟩,⟨(R u49 Z2546 49),(R (R Z7836 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3434⟩,⟨⟨(R u78 Z708 78),Z5245,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1736,(R (R Z7085 u24 24) u88 88),Z1736,Z1736⟩,Z2767,Z3758⟩,⟨⟨Z964,(R Z5608 u102 102),Z964,Z964⟩,⟨(R u104 Z2009 104),(R (R Z7365 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u127 Z3045 127),(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4250,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1004,(R Z5650 u120 120),Z1004,Z1004⟩,⟨Z2133,(R (R Z7490 u24 24) u88 88),Z2133,Z2133⟩,Z3106⟩,⟨⟨Z180,Z4676,Z180,Z180⟩,⟨(R u90 Z1324 90),(R Z5847 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,(R (R Z7679 u44 44) u108 108),Z2360,Z2360⟩,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z449 65),(R Z5004 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1495 u95 95),Z6907,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2610 49),Z3561⟩,⟨⟨(R u79 Z743 79),(R Z5283 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,(R (R Z7163 u44 44) u108 108),Z1818,Z1818⟩,(R u127 Z2852 127),Z3842⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4436 u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1031 22),Z5715,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2171,(R (R Z7516 u24 24) u88 88),Z2171,Z2171⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z237 65),(R Z4740 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1340 90),(R (R Z6759 u44 44) u108 108),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2477 u44 44) u47 47),(R (R Z7754 u44 44) u108 108),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5025 u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),(R (R Z6958 u24 24) u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2670,Z3632⟩,⟨⟨(R u79 Z792 79),Z5436,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R (R Z7214 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2953 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4525,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1094 22),(R Z5747 u120 120),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2230,(R (R Z7536 u24 24) u88 88),Z2230,Z2230⟩,Z3199⟩,⟨⟨(R u79 Z328 79),(R Z4925 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1392 u95 95),(R (R Z6805 u24 24) u88 88),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2533 113),(R (R Z7788 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3359⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5056 u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1659,(R (R Z7029 u44 44) u108 108),Z1659,Z1659⟩,(R u49 Z2719 49),Z3697⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨Z1941,(R (R Z7307 u24 24) u88 88),Z1941,Z1941⟩,Z3002,Z4032⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R Z5794 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,(R (R Z7564 u24 24) u88 88),Z2328,Z2328⟩,Z3225⟩,⟨⟨(R u104 Z383 104),(R Z4981 u76 76),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1425,Z6844,Z1425,Z1425⟩,⟨(R u49 Z2550 49),(R (R Z7845 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3488⟩,⟨⟨(R u78 Z714 78),Z5256,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R Z1761 u102 102),(R (R Z7091 u24 24) u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R Z2800 u102 102) u120 120),Z3762⟩,⟨⟨Z969,Z5615,Z969,Z969⟩,⟨(R u104 Z2063 104),(R (R Z7398 u24 24) u88 88),(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u127 Z3056 127),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4336 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1011,Z5665,Z1011,Z1011⟩,⟨Z2141,(R (R Z7501 u24 24) u88 88),Z2141,Z2141⟩,Z3115⟩,⟨⟨(R Z189 u76 76),Z4692,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u90 Z1328 90),Z5868,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2377,Z7685,Z2377,Z2377⟩,(R u63 Z3265 63)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5009 u76 76) u120 120),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1500,(R (R Z6927 u44 44) u108 108),Z1500,Z1500⟩,(R u113 Z2624 113),Z3578⟩,⟨⟨(R u79 Z751 79),Z5292,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,(R (R Z7183 u44 44) u108 108),Z1834,Z1834⟩,(R (R Z2882 u24 24) u40 40),Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1070 u86 86),(R Z5719 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2181,(R (R Z7520 u24 24) u88 88),Z2181,Z2181⟩,(R u127 Z3163 127)⟩,⟨⟨Z247,(R (R Z4748 u76 76) u120 120),Z247,Z247⟩,⟨(R Z1366 u31 31),Z6782,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u104 Z2495 104),(R (R Z7759 u44 44) u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u79 Z555 79),(R Z5029 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1618,Z6990,Z1618,Z1618⟩,Z2683,Z3641⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5457,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1913,Z7255,Z1913,Z1913⟩,Z2961,Z3881⟩⟩,⟨⟨⟨Z88,Z4540,Z88,Z88⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5753 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7543 u24 24) u88 88),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,Z3209⟩,⟨⟨(R u79 Z340 79),(R Z4930 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1400,(R (R Z6824 u44 44) u108 108),Z1400,Z1400⟩,⟨(R u113 Z2537 113),(R (R Z7803 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3397⟩,⟨⟨(R u79 Z657 79),Z5236,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7039 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2733 113),Z3716⟩,⟨⟨Z941,Z5598,Z941,Z941⟩,⟨(R Z1948 u40 40),(R (R Z7314 u24 24) u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u90 Z3006 90),Z4048⟩⟩,⟨⟨⟨Z159,Z4624,Z159,Z159⟩,⟨(R u90 Z1265 90),(R Z5800 u102 102),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2343 u111 111),Z7643,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3229⟩,⟨⟨(R u104 Z394 104),(R (R Z4988 u76 76) u120 120),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1438,Z6861,Z1438,Z1438⟩,⟨(R u113 Z2570 113),Z7852,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3498⟩,⟨⟨(R u78 Z718 78),Z5264,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1770,(R (R Z7102 u44 44) u108 108),Z1770,Z1770⟩,(R (R Z2804 u86 86) u102 102),Z3771⟩,⟨⟨Z974,(R Z5623 u102 102),Z974,Z974⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z7402 u24 24) u88 88),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,(R u127 Z3063 127),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4350,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1018 u88 88),(R Z5679 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2145,(R (R Z7506 u24 24) u88 88),Z2145,Z2145⟩,(R Z3121 u108 108)⟩,⟨⟨Z194,Z4708,Z194,Z194⟩,⟨(R u90 Z1332 90),(R Z5872 u120 120),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2386,(R (R Z7700 u44 44) u108 108),Z2386,Z2386⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z5014 u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u22 Z1515 22),(R (R Z6948 u24 24) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨(R u15 Z764 15),Z5297,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1847,(R (R Z7203 u24 24) u88 88),Z1847,Z1847⟩,(R u49 Z2920 49),Z3862⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4472,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R Z5724 u102 102),Z1075,Z1075⟩,⟨(R Z2185 u108 108),(R (R Z7525 u24 24) u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3175⟩,⟨⟨(R u78 Z284 78),Z4782,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1375,(R (R Z6793 u24 24) u88 88),Z1375,Z1375⟩,⟨(R u113 Z2525 113),Z7764,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3320⟩,⟨⟨Z579,(R Z5040 u76 76),Z579,Z579⟩,⟨(R (R Z1630 u24 24) u31 31),Z6999,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R Z2694 u120 120),Z3654⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5474 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z7270,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z2989 u26 26),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,Z5761,Z1167,Z1167⟩,⟨Z2295,(R (R Z7555 u24 24) u88 88),Z2295,Z2295⟩,Z3215⟩,⟨⟨(R u79 Z346 79),(R Z4936 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1404,Z6831,Z1404,Z1404⟩,⟨(R u49 Z2542 49),Z7815,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3417⟩,⟨⟨(R u78 Z702 78),Z5240,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7071,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2744 113),Z3735⟩,⟨⟨Z951,Z5604,Z951,Z951⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7319 u24 24) u88 88),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z3012,(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z164,(R Z4640 u120 120),Z164,Z164⟩,⟨(R u90 Z1315 90),(R (R Z5811 u102 102) u120 120),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,Z7649,Z2348,Z2348⟩,(R u63 Z3237 63)⟩,⟨⟨(R u1 Z415 1),(R Z4992 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1456,(R (R Z6875 u44 44) u108 108),Z1456,Z1456⟩,(R u113 Z2574 113),Z3528⟩,⟨⟨(R u78 Z722 78),(R Z5268 u102 102),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1796,Z7131,Z1796,Z1796⟩,(R u63 Z2811 63),Z3823⟩,⟨⟨Z984,Z5634,Z984,Z984⟩,⟨Z2084,(R (R Z7409 u24 24) u88 88),Z2084,Z2084⟩,(R Z3092 u44 44),Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4242 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z998,(R Z5647 u120 120),Z998,Z998⟩,⟨Z2110,(R (R Z7482 u44 44) u108 108),Z2110,Z2110⟩,(R Z3097 u44 44)⟩,⟨⟨Z174,(R Z4664 u120 120),Z174,Z174⟩,⟨(R u90 Z1321 90),(R Z5820 u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2354,Z7665,Z2354,Z2354⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z441 65),(R Z5001 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R Z6887 u24 24) u88 88),Z1491,Z1491⟩,Z2594,Z3555⟩,⟨⟨(R u15 Z735 15),(R Z5278 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,(R (R Z7158 u44 44) u108 108),Z1814,Z1814⟩,(R u127 Z2847 127),Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4364,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5703,Z1023,Z1023⟩,⟨Z2156,(R (R Z7512 u24 24) u88 88),Z2156,Z2156⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z227 65),(R Z4728 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1337 90),Z6729,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2454,Z7728,Z2454,Z2454⟩,(R u63 Z3274 63)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z5022 u76 76) u102 102),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1533 90),(R (R Z6955 u24 24) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2665,Z3618⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5311 u120 120),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1860,(R (R Z7211 u24 24) u88 88),Z1860,Z1860⟩,(R u113 Z2946 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4518 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1085 22),(R Z5735 u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7530 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3196⟩,⟨⟨(R u15 Z315 15),Z4857,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1388 u95 95),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z7771 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3351⟩,⟨⟨Z618,(R Z5052 u76 76),Z618,Z618⟩,⟨(R Z1655 u95 95),(R (R Z7022 u44 44) u108 108),(R Z1655 u95 95),(R Z1655 u95 95)⟩,(R Z2699 u120 120),Z3682⟩,⟨⟨(R u90 Z904 90),Z5489,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1932,(R (R Z7286 u44 44) u108 108),Z1932,Z1932⟩,(R u90 Z2995 90),Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4596 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5787 u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2319 u47 47),(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3222⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4964 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u90 Z1421 90),Z6838,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2547 49),Z7839,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3436⟩,⟨⟨(R u78 Z710 78),Z5246,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1737,(R (R Z7087 u24 24) u88 88),Z1737,Z1737⟩,(R u22 Z2768 22),Z3759⟩,⟨⟨Z965,Z5610,Z965,Z965⟩,⟨(R u104 Z2010 104),(R (R Z7389 u44 44) u108 108),(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u127 Z3049 127),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4322,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,(R Z5651 u120 120),Z1005,Z1005⟩,⟨Z2134,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z2134,Z2134⟩,Z3108⟩,⟨⟨Z183,Z4680,Z183,Z183⟩,⟨(R u90 Z1325 90),Z5848,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2362,(R (R Z7680 u44 44) u108 108),Z2362,Z2362⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z450 65),(R Z5005 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u95 95),Z6909,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u113 Z2621 113),Z3572⟩,⟨⟨(R u79 Z744 79),(R Z5284 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1821,(R (R Z7165 u44 44) u108 108),Z1821,Z1821⟩,(R Z2855 u120 120),Z3847⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4440,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,Z5716,Z1063,Z1063⟩,⟨Z2172,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z2172,Z2172⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z238 65),(R (R Z4742 u76 76) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1341,(R (R Z6765 u24 24) u88 88),Z1341,Z1341⟩,⟨(R (R Z2478 u40 40) u47 47),Z7755,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u78 Z1542 78),(R (R Z6977 u44 44) u108 108),(R u78 Z1542 78),(R u78 Z1542 78)⟩,Z2671,Z3633⟩,⟨⟨(R u79 Z793 79),Z5441,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1873,(R (R Z7233 u44 44) u108 108),Z1873,Z1873⟩,(R u113 Z2955 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1095 22),Z5748,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2231,(R (R Z7537 u24 24) u88 88),Z2231,Z2231⟩,Z3200⟩,⟨⟨(R u79 Z331 79),(R Z4926 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1393 u95 95),Z6807,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7789 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z5215,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7030 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2727 113),Z3701⟩,⟨⟨Z922,Z5493,Z922,Z922⟩,⟨Z1942,(R (R Z7308 u24 24) u88 88),Z1942,Z1942⟩,Z3003,Z4036⟩⟩,⟨⟨⟨Z139,(R (R Z4612 u102 102) u120 120),Z139,Z139⟩,⟨(R Z1260 u26 26),(R Z5797 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,(R (R Z7565 u24 24) u88 88),Z2329,Z2329⟩,Z3226⟩,⟨⟨(R u104 Z386 104),(R (R Z4982 u76 76) u102 102),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1431 90),Z6846,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2551 49),(R (R Z7846 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3489⟩,⟨⟨(R u78 Z715 78),Z5258,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1762,(R (R Z7092 u24 24) u88 88),Z1762,Z1762⟩,(R (R Z2801 u86 86) u120 120),Z3763⟩,⟨⟨Z970,Z5616,Z970,Z970⟩,⟨(R u104 Z2065 104),(R (R Z7399 u24 24) u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,(R u127 Z3057 127),(R (R Z4112 u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4340,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1012,Z5671,Z1012,Z1012⟩,⟨Z2142,(R (R Z7502 u24 24) u88 88),Z2142,Z2142⟩,(R Z3118 u108 108)⟩,⟨⟨(R Z191 u76 76),Z4696,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u90 Z1329 90),(R Z5869 u120 120),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u78 Z2378 78),Z7689,(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z481 u14 14),(R Z5010 u76 76),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u22 Z1502 22),(R (R Z6932 u24 24) u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2632 113),Z3579⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z5294,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z7188 u24 24) u88 88),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,(R (R Z2883 u24 24) u40 40),Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4460 u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R Z5721 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2182,(R (R Z7521 u24 24) u88 88),Z2182,Z2182⟩,(R u127 Z3164 127)⟩,⟨⟨(R u22 Z263 22),(R Z4749 u76 76),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1369,Z6783,Z1369,Z1369⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7760 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3317⟩,⟨⟨(R u79 Z556 79),(R Z5037 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1627 u24 24) u31 31),Z6993,(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,Z2687,Z3642⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5462,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),Z7256,(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2965,Z3882⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4544 u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R Z5754 u102 102),Z1129,Z1129⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R Z7544 u24 24) u88 88),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3211⟩,⟨⟨(R u79 Z341 79),(R Z4933 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1401,Z6826,Z1401,Z1401⟩,⟨(R u113 Z2539 113),(R (R Z7810 u44 44) u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3399⟩,⟨⟨(R u79 Z658 79),Z5237,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7048 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2738 113),Z3718⟩,⟨⟨Z948,(R Z5599 u102 102),Z948,Z948⟩,⟨Z1977,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z1977,Z1977⟩,(R u90 Z3007 90),(R Z4056 u76 76)⟩⟩,⟨⟨⟨Z160,Z4628,Z160,Z160⟩,⟨(R u90 Z1267 90),(R Z5801 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2344 u111 111),Z7644,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u104 Z397 104),(R Z4989 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1445 u76 76),(R (R Z6869 u44 44) u108 108),(R Z1445 u76 76),(R Z1445 u76 76)⟩,(R u113 Z2571 113),Z3500⟩,⟨⟨(R u78 Z719 78),(R Z5265 u120 120),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1773,(R (R Z7113 u44 44) u108 108),Z1773,Z1773⟩,(R (R (R Z2805 u86 86) u102 102) u120 120),Z3794⟩,⟨⟨Z978,(R Z5624 u102 102),Z978,Z978⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,Z3068,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4352,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1019 u88 88),Z5688,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2146,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z2146,Z2146⟩,(R Z3122 u108 108)⟩,⟨⟨(R u1 Z213 1),(R Z4712 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1333 90),(R (R Z6717 u24 24) u88 88),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u78 Z2387 78),Z7710,(R u78 Z2387 78),(R u78 Z2387 78)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5018 u76 76) u120 120),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1527 90),(R (R Z6949 u24 24) u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u113 Z2636 113),Z3614⟩,⟨⟨(R u15 Z765 15),(R Z5307 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z1850 104),(R (R Z7204 u24 24) u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u49 Z2921 49),Z3863⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4480 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1081 22),Z5725,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2186 u108 108),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3177⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4806,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1376,(R (R Z6794 u24 24) u88 88),Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z7765,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3324⟩,⟨⟨(R Z588 u44 44),(R Z5041 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7004 u44 44) u108 108),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R Z2695 u120 120),Z3656⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5475 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R (R Z7278 u44 44) u108 108),Z1923,Z1923⟩,(R Z2990 u26 26),Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4568,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1168,Z5770,Z1168,Z1168⟩,⟨Z2300,(R (R Z7556 u24 24) u88 88),Z2300,Z2300⟩,Z3217⟩,⟨⟨Z349,(R Z4955 u76 76),Z349,Z349⟩,⟨Z1411,Z6833,Z1411,Z1411⟩,⟨(R u49 Z2543 49),(R (R Z7833 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u78 Z704 78),Z5242,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1712,(R (R Z7077 u44 44) u108 108),Z1712,Z1712⟩,(R u113 Z2745 113),Z3738⟩,⟨⟨Z952,(R Z5605 u120 120),Z952,Z952⟩,⟨(R u104 Z2004 104),(R (R Z7338 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3018,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨Z165,Z4644,Z165,Z165⟩,⟨(R u90 Z1316 90),(R Z5813 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2349,Z7650,Z2349,Z2349⟩,(R u63 Z3238 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z4993 u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1471 u31 31),(R (R Z6876 u44 44) u108 108),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2575 113),Z3531⟩,⟨⟨(R u78 Z723 78),Z5273,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1798,(R (R Z7132 u44 44) u108 108),Z1798,Z1798⟩,(R u63 Z2814 63),Z3826⟩,⟨⟨Z985,(R Z5635 u120 120),Z985,Z985⟩,⟨Z2086,(R (R Z7410 u24 24) u88 88),Z2086,Z2086⟩,Z3093,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4244 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z5648,Z999,Z999⟩,⟨Z2130,Z7486,Z2130,Z2130⟩,Z3099⟩,⟨⟨Z177,Z4668,Z177,Z177⟩,⟨(R u90 Z1322 90),Z5837,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2356,(R (R Z7673 u44 44) u108 108),Z2356,Z2356⟩,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z446 65),(R Z5002 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1493,(R (R Z6896 u44 44) u108 108),Z1493,Z1493⟩,(R u49 Z2597 49),Z3559⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5281 u102 102),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1815,Z7159,Z1815,Z1815⟩,(R u127 Z2849 127),Z3831⟩⟩,⟨⟨⟨Z35,Z4366,Z35,Z35⟩,⟨(R u22 Z1025 22),(R Z5708 u102 102),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2167,(R (R Z7513 u24 24) u88 88),Z2167,Z2167⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z232 65),Z4732,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1338 90),(R (R Z6734 u24 24) u88 88),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R Z7736 u44 44) u108 108),(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u90 Z505 90),(R (R Z5023 u76 76) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u78 Z1536 78),(R (R Z6956 u24 24) u88 88),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2666,Z3619⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5312,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u104 Z1863 104),(R (R Z7212 u24 24) u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2947 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4520 u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1086 22),Z5736,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7533 u24 24) u88 88),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3197⟩,⟨⟨(R u15 Z318 15),(R Z4869 u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1389 u95 95),(R (R Z6803 u24 24) u88 88),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2531 113),(R (R Z7782 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3352⟩,⟨⟨(R u15 Z634 15),(R (R Z5054 u76 76) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z7027 u44 44) u108 108),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,Z2700,Z3684⟩,⟨⟨(R u90 Z905 90),Z5490,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1933,Z7292,Z1933,Z1933⟩,Z2997,Z4024⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4600 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1181 u95 95),Z5788,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2326,(R (R Z7562 u24 24) u88 88),Z2326,Z2326⟩,Z3223⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4979 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u90 Z1422 90),Z6840,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2548 49),(R (R Z7843 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3437⟩,⟨⟨(R u78 Z711 78),Z5251,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R Z1759 u102 102),(R (R Z7089 u24 24) u88 88),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u22 Z2769 22),Z3760⟩,⟨⟨Z966,Z5612,Z966,Z966⟩,⟨(R Z2029 u111 111),(R (R Z7390 u44 44) u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3050 127),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4328,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z5653,Z1006,Z1006⟩,⟨Z2135,(R (R Z7498 u24 24) u88 88),Z2135,Z2135⟩,Z3110⟩,⟨⟨Z186,(R Z4684 u120 120),Z186,Z186⟩,⟨(R u90 Z1326 90),Z5849,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2365,(R (R Z7681 u44 44) u108 108),Z2365,Z2365⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u65 Z452 65),(R Z5007 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1497 u95 95),(R (R Z6912 u44 44) u108 108),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u113 Z2622 113),Z3574⟩,⟨⟨(R u79 Z747 79),Z5285,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z7169,Z1822,Z1822⟩,(R Z2880 u40 40),Z3848⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4444,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1064,(R Z5717 u102 102),Z1064,Z1064⟩,⟨Z2179,(R (R Z7518 u24 24) u88 88),Z2179,Z2179⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z239 65),(R Z4744 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R (R Z6774 u44 44) u108 108),Z1343,Z1343⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),Z7757,(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5027 u76 76) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z6982,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,Z2681,Z3637⟩,⟨⟨(R u79 Z794 79),Z5447,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1885,Z7249,Z1885,Z1885⟩,(R u113 Z2956 113),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1096 22),(R Z5750 u120 120),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2235,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z2235,Z2235⟩,Z3201⟩,⟨⟨(R u79 Z334 79),(R Z4927 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1394,Z6819,Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R (R Z7790 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5220,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7032,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2731 113),Z3703⟩,⟨⟨Z939,Z5594,Z939,Z939⟩,⟨Z1943,(R (R Z7309 u24 24) u88 88),Z1943,Z1943⟩,(R u90 Z3004 90),(R Z4040 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z4616 u102 102),Z141,Z141⟩,⟨(R u90 Z1262 90),(R Z5798 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,(R (R Z7566 u24 24) u88 88),Z2330,Z2330⟩,Z3227⟩,⟨⟨Z390,(R Z4984 u76 76),Z390,Z390⟩,⟨(R u90 Z1433 90),(R (R Z6851 u44 44) u108 108),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2568 113),(R (R Z7847 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3493⟩,⟨⟨(R u78 Z716 78),(R Z5259 u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1763 u102 102),(R (R Z7093 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R (R (R Z2802 u86 86) u102 102) u120 120),Z3764⟩,⟨⟨Z972,(R Z5618 u102 102),Z972,Z972⟩,⟨(R u104 Z2074 104),(R (R Z7400 u24 24) u88 88),(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R u127 Z3061 127),(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4344,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1016,(R Z5673 u102 102),Z1016,Z1016⟩,⟨Z2143,(R (R Z7503 u24 24) u88 88),Z2143,Z2143⟩,Z3119⟩,⟨⟨(R Z192 u76 76),(R Z4700 u120 120),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u90 Z1330 90),(R Z5870 u120 120),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u78 Z2381 78),(R (R Z7692 u44 44) u108 108),(R u78 Z2381 78),(R u78 Z2381 78)⟩,(R u63 Z3267 63)⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z5011 u76 76),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1504,(R (R Z6946 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2633 113),Z3589⟩,⟨⟨Z758,(R Z5295 u120 120),Z758,Z758⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7197 u44 44) u108 108),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R (R Z2884 u24 24) u40 40),Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R (R Z5722 u102 102) u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2183 u108 108),(R (R Z7522 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z269 u14 14),(R Z4750 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1370,(R (R Z6788 u44 44) u108 108),Z1370,Z1370⟩,⟨(R u49 Z2515 49),(R (R Z7761 u44 44) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩,⟨⟨(R u79 Z557 79),(R Z5038 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z6996 u44 44) u108 108),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,Z2688,Z3647⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5464 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),(R (R Z7260 u44 44) u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z2977,Z3884⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4552,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R Z5758 u102 102) u120 120),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,Z3212⟩,⟨⟨(R u79 Z343 79),(R (R Z4934 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1402,Z6829,Z1402,Z1402⟩,⟨(R u113 Z2540 113),(R (R Z7811 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3412⟩,⟨⟨(R u79 Z659 79),(R Z5238 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7054 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2739 113),Z3719⟩,⟨⟨Z949,Z5600,Z949,Z949⟩,⟨Z1989,(R (R Z7317 u24 24) u88 88),Z1989,Z1989⟩,(R u90 Z3009 90),(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z161,Z4632,Z161,Z161⟩,⟨(R u90 Z1268 90),(R Z5805 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2345 u111 111),(R (R Z7647 u44 44) u108 108),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z400 u88 88),(R Z4990 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1447,Z6872,Z1447,Z1447⟩,(R u113 Z2572 113),Z3510⟩,⟨⟨(R u78 Z720 78),Z5266,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1788,(R (R Z7123 u44 44) u108 108),Z1788,Z1788⟩,Z2806,Z3797⟩,⟨⟨Z979,(R Z5629 u120 120),Z979,Z979⟩,⟨(R (R u104 Z2081 104) u120 120),(R (R Z7407 u24 24) u88 88),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,Z3071,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4356,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1020,Z5689,Z1020,Z1020⟩,⟨Z2153,(R (R Z7508 u24 24) u88 88),Z2153,Z2153⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z221 65),Z4716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1334 90),Z6720,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u78 Z2390 78),(R (R Z7718 u44 44) u108 108),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5019 u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u78 Z1529 78),(R (R Z6950 u24 24) u88 88),(R u78 Z1529 78),(R u78 Z1529 78)⟩,Z2647,Z3615⟩,⟨⟨(R u15 Z766 15),Z5308,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1851 104),(R (R Z7205 u24 24) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u49 Z2932 49),Z3864⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1082 22),Z5730,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2187,(R (R Z7527 u24 24) u88 88),Z2187,Z2187⟩,Z3182⟩,⟨⟨Z300,Z4827,Z300,Z300⟩,⟨Z1377,(R (R Z6795 u24 24) u88 88),Z1377,Z1377⟩,⟨(R u113 Z2527 113),Z7766,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3327⟩,⟨⟨(R Z589 u44 44),(R (R Z5048 u76 76) u120 120),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1645,(R (R Z7011 u44 44) u108 108),Z1645,Z1645⟩,(R Z2696 u120 120),Z3665⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5479 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,(R (R Z7283 u44 44) u108 108),Z1929,Z1929⟩,(R Z2991 u26 26),Z4004⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4584,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5771 u120 120),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2312,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z2312,Z2312⟩,Z3218⟩,⟨⟨Z353,(R Z4956 u76 76),Z353,Z353⟩,⟨Z1412,(R (R Z6834 u44 44) u108 108),Z1412,Z1412⟩,⟨(R u49 Z2544 49),(R (R Z7834 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩,⟨⟨(R u78 Z705 78),Z5243,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1734,Z7078,Z1734,Z1734⟩,Z2750,Z3739⟩,⟨⟨Z953,Z5606,Z953,Z953⟩,⟨(R u104 Z2006 104),(R (R Z7348 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u63 Z3024 63),(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨Z166,Z4652,Z166,Z166⟩,⟨(R u90 Z1317 90),(R (R Z5814 u102 102) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2350,Z7657,Z2350,Z2350⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z434 65),(R Z4995 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1478,(R (R Z6877 u44 44) u108 108),Z1478,Z1478⟩,(R u113 Z2576 113),Z3536⟩,⟨⟨(R u15 Z727 15),(R Z5274 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1800,Z7133,Z1800,Z1800⟩,(R u63 Z2815 63),Z3827⟩,⟨⟨Z986,Z5636,Z986,Z986⟩,⟨Z2087,(R (R Z7448 u44 44) u108 108),Z2087,Z2087⟩,(R Z3094 u44 44),Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23696 ok23696)
