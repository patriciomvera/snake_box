import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s27597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 9003002015344788996178) (lf 90117)) (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611403) (lf 9150593984532266614870) (lf 15906611403) (lf 15906611403)) (node (lf 7584211047) (lf 666607515668217864) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 131954281660560) (lf 8855337970971087274030) (lf 131954281660560) (lf 131954281660560)) (node (lf 6241820741) (lf 909804096918732812) (lf 6241820741) (lf 6241820741)) (node (lf 2023543) (lf 666609714691473420) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1117012567442522202) (lf 10403094675) (lf 10403094675)) (node (lf 991289) (lf 1135026961187029044) (lf 991289) (lf 991289)) (node (lf 53332555767837) (lf 860288695306485802) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 909808493555843092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127537679366701088780) (lf 9298140877041540218896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 1080969471202066496) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 1004423676336767044) (lf 1876165) (lf 1876165)) (node (lf 3326221) (lf 891810587452342322) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3244363) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 9297996777246626889772) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339913230) (lf 666607518017028104) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 8560054936911655288840) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1089973376620322962) (lf 9298276001523035996206) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804116164807) (lf 1004400583371014164) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 8707664920497642422284) (lf 8121131113) (lf 8121131113))) (node (node (lf 29139004465157) (lf 9297861653864642740240) (lf 29139004465157) (lf 29139004465157)) (node (lf 855786745484361882) (lf 9298023804341949300790) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218653) (lf 860288695843356722) (lf 139103322218653) (lf 139103322218653)) (node (lf 909407) (lf 8707854076080038838292) (lf 909407) (lf 909407))) (node (node (lf 778267) (lf 819740897712701468) (lf 778267) (lf 778267)) (node (lf 98530627489893313900199942) (lf 963880277192114248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161895) (lf 1062958370959122502) (lf 7584161895) (lf 7584161895)) (node (lf 3473693) (lf 990893079265771576) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 59927477723149) (lf 981879282807242796) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843401) (lf 1004411577682149384) (lf 1843401) (lf 1843401)) (node (lf 7986896979) (lf 8707691939896383438856) (lf 7986896979) (lf 7986896979))) (node (node (lf 5301723143) (lf 102259078152244) (lf 5301723143) (lf 5301723143)) (node (lf 65424767508503) (lf 1116994970222805044) (lf 65424767508503) (lf 65424767508503)) (node (lf 991317) (lf 1044940126843371540) (lf 991317) (lf 991317)) (node (lf 1153058410315186360) (lf 9002902897670079692812) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 7379517363785671557136) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 900822185693216826) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 122607895019576) (lf 843877) (lf 843877)) (node (lf 1827007) (lf 882796790993616934) (lf 1827007) (lf 1827007))) (node (node (lf 1564815) (lf 8264979100320919928860) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 9298239987019668127816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1004423677276291154) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3260715) (lf 8707908139066776682552) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1140924423) (lf 3195235) (lf 1140924423) (lf 1140924423)) (node (lf 11745452199) (lf 95663149187118) (lf 11745452199) (lf 11745452199)) (node (lf 133605092909203) (lf 1004384090159480844) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329415221) (lf 9002893888271801679880) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187983) (lf 963880284506996808) (lf 1187983) (lf 1187983)) (node (lf 1515577) (lf 1135017065582231604) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 122606687060006) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 6789203541226405904404) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361547) (lf 900799095949033488) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 7600959383852160712768) (lf 1564859) (lf 1564859)) (node (lf 1089999768121016514) (lf 120952655151164) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249018097) (lf 9002839863767970807850) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813469) (lf 9298059818845317169180) (lf 15100813469) (lf 15100813469)) (node (lf 1044945627757707400) (lf 1117010363385823316) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 1099008059235991647) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424565) (lf 7453376426261984362564) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126455515504774) (lf 837764092583641132) (lf 126455515504774) (lf 126455515504774)) (node (lf 1941701) (lf 9150593986731289870426) (lf 1941701) (lf 1941701)) (node (lf 16175194347) (lf 8117233999950018412552) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 3539315) (lf 5033517067) (lf 5033517067)) (node (lf 63225878454323) (lf 9150512897748741242926) (lf 63225878454323) (lf 63225878454323)) (node (lf 5704818709) (lf 1004423672578670604) (lf 5704818709) (lf 5704818709)) (node (lf 113038991888536552793096246) (lf 6789149493632830849036) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161207443) (lf 1135030264486920288) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 1117024657037197364) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839366271999406669852) (lf 882798991828877354) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131228) (lf 7305793440084505690132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682645) (lf 9298275985030361579536) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 9298122889031309770816) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1062957277017636932) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 7305793456577180106802) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 90068884532266470469812234) (lf 9150449846254446313516) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714439) (lf 1004400582565707784) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200706664) (lf 7231925392399170682888) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 33538661834773) (lf 927841584031383604) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 122605479100436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 8117396131735627300876) (lf 8121032761) (lf 8121032761))) (node (node (lf 85771907383428) (lf 783705505637187600) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738222026805) (lf 9150485880549023481910) (lf 35738222026805) (lf 35738222026805)) (node (lf 794719) (lf 882803389875388466) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 9003074038853966594068) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 927827290380206108) (lf 1319067) (lf 1319067)) (node (lf 118211393167559) (lf 1117002666804412488) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098345) (lf 945866978798223434) (lf 8121098345) (lf 8121098345)) (node (lf 3408159) (lf 7305793459875714990136) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 4764917767) (lf 4764917767)) (node (lf 11611234445) (lf 1135001672419541036) (lf 11611234445) (lf 11611234445)) (node (lf 1843345) (lf 990866691188293640) (lf 1843345) (lf 1843345)) (node (lf 7718199347) (lf 909801896486076424) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 107214598209590) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 105558753935412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449786155080) (lf 1062954525352886292) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 8389615707) (lf 9003056020057410568204) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825377289) (lf 9150404794865009737744) (lf 3825377289) (lf 3825377289)) (node (lf 33538661785629) (lf 927843783457488954) (lf 33538661785629) (lf 33538661785629)) (node (lf 942187) (lf 1044940129259290680) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 1098969576328626214) (lf 8658067553) (lf 8658067553))) (node (node (lf 270365) (lf 864776895999770652) (lf 270365) (lf 270365)) (node (lf 7047028805) (lf 1008919572671791182) (lf 7047028805) (lf 7047028805)) (node (lf 7315742795) (lf 1044956066809110620) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 1062957271447273532) (lf 3359023) (lf 3359023)))) (node (node (node (lf 139273) (lf 3342691) (lf 139273) (lf 139273)) (node (lf 16040452263) (lf 1135002771930906670) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970752647314) (lf 1004396184787566604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329169461) (lf 8117513223126915891208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10805715081) (lf 1117005970372755534) (lf 10805715081) (lf 10805715081)) (node (lf 4362543159) (lf 1080977167783411764) (lf 4362543159) (lf 4362543159)) (node (lf 8191345281055680184474) (lf 1004411579695415334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 8707664924895688933396) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627467) (lf 9298059812248247402512) (lf 12550627467) (lf 12550627467)) (node (lf 35738222010401) (lf 8265042170506912530496) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047258181) (lf 127558314950716) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 8560172049193664806954) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 963856087936303132) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 1117012562409111636) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68727060930605) (lf 6272523563778688778248) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 8117513256112264724548) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 7046897703) (lf 963864884029063212) (lf 7046897703) (lf 7046897703)) (node (lf 1941645) (lf 9298276029010826690656) (lf 1941645) (lf 1941645)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 3309941) (lf 13624369291) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 1080959575597416494) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 1062954524816015372) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130743) (lf 8117315066942334484492) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 6715317483540607893520) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 837769591886659638) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 1004418177033715754) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609204256988) (lf 8707745989688981749780) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 8117288054694580748428) (lf 7379472334386467536924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868501719538221060) (lf 9298239982621621616704) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15638257863) (lf 1099000917779185732) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 8560181060790966075442) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122437) (lf 3162451) (lf 1122437) (lf 1122437)) (node (lf 1053944579064430763) (lf 7896107278036934131756) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1695945) (lf 74771019038728) (lf 1695945) (lf 1695945)) (node (lf 16175177961) (lf 9002812823478508863496) (lf 16175177961) (lf 16175177961))) (node (node (lf 11611119757) (lf 3539327) (lf 11611119757) (lf 11611119757)) (node (lf 64325524332597) (lf 1116992771199516724) (lf 64325524332597) (lf 64325524332597)) (node (lf 6510272585) (lf 891794096455729172) (lf 6510272585) (lf 6510272585)) (node (lf 141303956283625) (lf 1044912086343712780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10470203524) (lf 864770297587728400) (lf 10470203524) (lf 10470203524)) (node (lf 33539064504365) (lf 1008906378532257846) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843423) (lf 1004418177570586674) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 8560054953404329705510) (lf 2056431) (lf 2056431))) (node (node (lf 1826977) (lf 1080949679992504348) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 9150548940839411433544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 1044946177043005514) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 8560172056890246201400) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 9298140892434703007788) (lf 15906218125) (lf 15906218125)) (node (lf 1080987069697294480) (lf 1044957718224109576) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16443662547) (lf 1062924286098374664) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 105558753935395) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 1116998268757737524) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033349713947) (lf 1099000914557960212) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599027) (lf 747678906030800916) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450144256008) (lf 7896044212248988041232) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 95507501207548606221221916) (lf 1135009369000935482) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925349) (lf 107758515421244) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 8707908129171172032550) (lf 8658034753) (lf 8658034753))) (node (node (lf 270353) (lf 9298023790048298139676) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 8265123242996786741326) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 1098999263142862940) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 1044946171204288572) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 79174032212100) (lf 79174032212100)) (node (lf 16174669997) (lf 7084387489496965791790) (lf 16174669997) (lf 16174669997)) (node (lf 7852433491) (lf 105012756185100) (lf 7852433491) (lf 7852433491)) (node (lf 112434676543674628493180980) (lf 8707854069482969071624) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1543675923) (lf 123158389325908) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 119852807913524) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 7305739396888977145876) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 981863889644453904) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288241696) (lf 927847081992372288) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 134155384815676) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 9002920928561263624234) (lf 3227907) (lf 3227907))) (node (node (lf 1867948) (lf 1116978477548601372) (lf 1867948) (lf 1867948)) (node (lf 14698504331) (lf 1135030259721961556) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314358828) (lf 7305541231908302716936) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522875) (lf 9003002007648207601732) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 162734700691494) (lf 7379517379178834346028) (lf 162734700691494) (lf 162734700691494)) (node (lf 1695823) (lf 127558314950719) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 6789167505832317108232) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 102266796662930) (lf 9150548926545760272430) (lf 102266796662930) (lf 102266796662930)) (node (lf 7986667603) (lf 1098955282677751820) (lf 7986667603) (lf 7986667603)) (node (lf 16577781943) (lf 6789167508031340363788) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 702640712344371216) (lf 3557007381) (lf 3557007381)) (node (lf 94905178124558541550600218) (lf 7379562420672666271798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853149) (lf 1044957720505810986) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 9002902902068126203924) (lf 1056863) (lf 1056863))) (node (node (lf 990879889489035404) (lf 783712100559470620) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1026930679425286276) (lf 8265069196502723313736) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 990900776048754758) (lf 16577781959) (lf 16577781959)) (node (lf 3424537) (lf 9003056040948131495986) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221666949) (lf 3227993) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 9298059827641410191404) (lf 1417261) (lf 1417261)) (node (lf 15101190345) (lf 882780300131205128) (lf 15101190345) (lf 15101190345)) (node (lf 2105585) (lf 7453313342881852227592) (lf 2105585) (lf 2105585))) (node (node (lf 5301739535) (lf 1116999920441557020) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 102260219002932) (lf 1499191) (lf 1499191)) (node (lf 991319) (lf 945837291984273428) (lf 991319) (lf 991319)) (node (lf 1153058410315284712) (lf 8560172032700990390284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5838659603) (lf 1008885487811067920) (lf 5838659603) (lf 5838659603)) (node (lf 68723570860077) (lf 7379562422871689527354) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843297) (lf 1062972119552196658) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 9002812839971183280166) (lf 2023647) (lf 2023647))) (node (node (lf 1826971) (lf 8264961085922410414108) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 8855446071655795523656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 1062972121162809418) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506473) (lf 9002956965054864048184) (lf 3506473) (lf 3506473)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 9150666019036560490540) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63227757748243) (lf 1098983321566609416) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 7748515291257270468616) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971784716) (lf 1008913531800387648) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925158) (lf 981894675969933364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139091) (lf 1004400584578973734) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 6789167512429386874900) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 864770298930003984) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 8855446063959214129210) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 111057050353724) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 9002812842170206535722) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 8043681221830785957916) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147913) (lf 9298167932724164952142) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 1062977070374420584) (lf 16040943787) (lf 16040943787)) (node (lf 3277107) (lf 1062970465587003452) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109960827576454) (lf 3285391) (lf 109960827576454) (lf 109960827576454)) (node (lf 16174817453) (lf 864786791604420654) (lf 16174817453) (lf 16174817453)) (node (lf 51132995624981) (lf 882782499154460684) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105330) (lf 9003074032256896827400) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3422773267) (lf 1008923977362178134) (lf 3422773267) (lf 3422773267)) (node (lf 8120639541) (lf 138546787287092) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605909) (lf 1062972118746890278) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 8707691946493453205524) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 1134986279256752144) (lf 33537050976269) (lf 33537050976269)) (node (lf 17248559289) (lf 9298086860234290741312) (lf 17248559289) (lf 17248559289)) (node (lf 16443613413) (lf 909834883244310596) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 9003074050948594499626) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 9298140883638609985564) (lf 1368103) (lf 1368103)) (node (lf 1941707) (lf 8265123247394833252438) (lf 1941707) (lf 1941707)) (node (lf 16980484269) (lf 6124985639985762959368) (lf 16980484269) (lf 16980484269)) (node (lf 3375425) (lf 8707908146763358076998) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 9003074072938827055186) (lf 286725)) (node (lf 127005875364007) (lf 9298275991627431346204) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832722061) (lf 9298167937122211463254) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 7231790284410349322248) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3482023) (lf 5033271307) (lf 5033271307)) (node (lf 131954281644176) (lf 9150485876150976970798) (lf 131954281644176) (lf 131954281644176)) (node (lf 7852499029) (lf 1004413776973873164) (lf 7852499029) (lf 7852499029)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1135026961187029027) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 1080987063388209204) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 105014769451050) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719085) (lf 1044916484390223892) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 9150593946049359642640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 1116998268757901376) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1044942878508122180) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 1044932977064640562) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 7379562415175108132908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644899552838074382) (lf 1004384089891045384) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1657386792662171752) (lf 8707628889501600137224) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997286160605194) (lf 3416479) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 33538930286643) (lf 837769590141796404) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116066455) (lf 1004403881905946644) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306077753) (lf 9002812825677532119052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46732801187861) (lf 7379472327789397770256) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 900819986669961270) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16980353181) (lf 1004403883919212594) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 9003001981259928535060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 188431) (lf 837755296490618908) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 981894675970031688) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 1062972120894373958) (lf 8121032807) (lf 8121032807)) (node (lf 3490077) (lf 1044936275599523896) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 2617319431) (lf 2617319431)) (node (lf 1351139265865949196) (lf 1008900880974118956) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1974473) (lf 909801897895477256) (lf 1974473) (lf 1974473)) (node (lf 7986896947) (lf 9002839845076273135624) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 113254932701236) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1135009369000722484) (lf 30239992635415) (lf 30239992635415)) (node (lf 794697) (lf 1044916484390510612) (lf 794697) (lf 794697)) (node (lf 1153058410180968632) (lf 9002956940865608237068) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14429642887) (lf 7600878292670588829712) (lf 14429642887) (lf 14429642887)) (node (lf 35738221912093) (lf 8265042167208377647162) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 882810542673657912) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 891803990382575654) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826959) (lf 9150422815860589019164) (lf 1826959) (lf 1826959)) (node (lf 7047028807) (lf 9298276015816687157320) (lf 7047028807) (lf 7047028807)) (node (lf 1117024664621465800) (lf 1044957723190165586) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3309867) (lf 9003074058645175894072) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1140924423) (lf 3228003) (lf 1140924423) (lf 1140924423)) (node (lf 11745452175) (lf 1008901980485484590) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970954113218) (lf 747674510333100044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 8560181037701221892104) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9731940489) (lf 1008916280780783688) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 113255335444532) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 882810541465698342) (lf 138003407855771) (lf 138003407855771)) (node (lf 9298289549712696230074) (lf 801722101559345172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550643867) (lf 8265042144118633463824) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 900825484228100160) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 122610311200828) (lf 1876069) (lf 1876069)) (node (lf 17249018081) (lf 1044928579018129450) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329809) (lf 927827290783072284) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 1135024762163740756) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613)) (node (lf 3359031) (lf 8560181070686570725444) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (node (lf 126456052375686) (lf 864785690750517292) (lf 126456052375686) (lf 126456052375686)) (node (lf 1613965) (lf 9298167939321234718810) (lf 1613965) (lf 1613965)) (node (lf 16175194343) (lf 8559955857719852957704) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476770955) (lf 3178869) (lf 11476770955) (lf 11476770955)) (node (lf 63225878437907) (lf 963865983540953134) (lf 63225878437907) (lf 63225878437907)) (node (lf 7852433429) (lf 1044940126306500620) (lf 7852433429) (lf 7852433429)) (node (lf 16712130803) (lf 747674507984289804) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013756563) (lf 1117024662070427760) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 1135039055815114804) (lf 16644513974) (lf 16644513974)) (node (lf 12839492374438441861148) (lf 1004410480452206634) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606975724) (lf 7748515297854340235284) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 121506840682637) (lf 774704901304713244) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1062957271447494724) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 8560172053591711318066) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 9298023798844391161900) (lf 102816082665643) (lf 102816082665643)) (node (lf 13893165199) (lf 828737102455177224) (lf 13893165199) (lf 13893165199)) (node (lf 132507192107241) (lf 7305712368694143107080) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537279629) (lf 3383707) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299827) (lf 100061195714612) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 882810540257738772) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554793) (lf 8560117989505461846028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10470203538) (lf 8264925050528321617936) (lf 10470203538) (lf 10470203538)) (node (lf 35738222026797) (lf 9298059833138968330294) (lf 35738222026797) (lf 35738222026797)) (node (lf 778331) (lf 1004410480989077554) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 6789167522324991524902) (lf 2105567) (lf 2105567))) (node (node (lf 1319063) (lf 85767544537116) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 1135017065582329928) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161865) (lf 1004418179181199434) (lf 7584161865) (lf 7584161865)) (node (lf 3440927) (lf 7453367412465659838520) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 4765048839) (lf 4765048839)) (node (lf 15906218155) (lf 8265105209906579554348) (lf 15906218155) (lf 15906218155)) (node (lf 1974417) (lf 1004423672310235144) (lf 1974417) (lf 1974417)) (node (lf 111830139851395719213236274) (lf 945830694041911304) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11745222791) (lf 1116999922186387510) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 981890277923356724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 1062930883168428052) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 9003074034455920082956) (lf 8389615675) (lf 8389615675))) (node (node (lf 172041) (lf 9297978747454954586128) (lf 172041) (lf 172041)) (node (lf 68723570810925) (lf 8265069188806141919290) (lf 68723570810925) (lf 68723570810925)) (node (lf 942115) (lf 1062954527768805432) (lf 942115) (lf 942115)) (node (lf 8658067521) (lf 8707745999584586399782) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214830097) (lf 8043645193033766928412) (lf 2214830097) (lf 2214830097)) (node (lf 4899512329) (lf 1080977167783460942) (lf 4899512329) (lf 4899512329)) (node (lf 7315742763) (lf 1044957723861254236) (lf 7315742763) (lf 7315742763)) (node (lf 3408175) (lf 1098986069003108412) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4899086345) (lf 3211625) (lf 4899086345) (lf 4899086345)) (node (lf 8781505959233624260750) (lf 6863008546213539004462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 860285394758287372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389332) (lf 8560235080896750436360) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187977) (lf 117653516222499) (lf 1187977) (lf 1187977)) (node (lf 466999) (lf 1117005965339246644) (lf 466999) (lf 466999)) (node (lf 9224371956933029675162) (lf 1004413778718703654) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558077) (lf 9002812830075578630164) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 14698373275) (lf 8265069165716397735952) (lf 14698373275) (lf 14698373275)) (node (lf 70922862567481) (lf 8855337980866691924032) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852630117) (lf 129749620613180) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 8707746001783609655338) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 981870486714220572) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 1135026961187029076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429734148749317144620) (lf 6789032397843495747592) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391803) (lf 8707809066472044118084) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 1138823) (lf 1138823)) (node (lf 7046750217) (lf 1008900880973856812) (lf 7046750217) (lf 7046750217)) (node (lf 14832672909) (lf 9298276037806919712880) (lf 14832672909) (lf 14832672909)) (node (lf 16040943791) (lf 747672308961034248) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 3342709) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 1116988373153251374) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 1062926485121916940) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 8560036924712169029644) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329107) (lf 6862891436130552741904) (lf 1946329107) (lf 1946329107)) (node (lf 67624059232307) (lf 7896044233139708969014) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218715) (lf 990885382885965866) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 9002893894868871446548) (lf 1056891) (lf 1056891))) (node (node (lf 990879889489084564) (lf 774704903452196892) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940559313576148996) (lf 9298276011418640646208) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 909835982755938374) (lf 15638257831) (lf 15638257831)) (node (lf 3227925) (lf 9002902918560800620594) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981860438154) (lf 8265042159511796252716) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1843407) (lf 105012487749640) (lf 1843407) (lf 1843407)) (node (lf 1974509) (lf 828737102253850632) (lf 1974509) (lf 1974509))) (node (node (lf 6346382602072256233604) (lf 878307490117713936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64325255864341) (lf 1135007169977434164) (lf 64325255864341) (lf 64325255864341)) (node (lf 8120967255) (lf 1004411578487455764) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283577) (lf 1098955282677465100) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1237015) (lf 900799095143563280) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 1080963973643927606) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 1004423675128807474) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 9002776811174164250662) (lf 2056415) (lf 2056415))) (node (node (lf 1269911) (lf 1116978477548339228) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 8265123239698251857992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1044946171204460618) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375401) (lf 8707746009480191049784) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 8855446056262632734764) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1062954524547579912) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098953083654209544) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 105558753960000) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1135012667535654964) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 860280998456541222) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 7231871355800711905300) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 8264979093723850162192) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919687724) (lf 8265105217603160948794) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1990885) (lf 122608700391484) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 9003074048749571244070) (lf 8657969249) (lf 8657969249))) (node (node (lf 532513) (lf 7600959364060951412764) (lf 532513) (lf 532513)) (node (lf 110514274869385) (lf 8855419053356566134862) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1099000919389798492) (lf 15906726091) (lf 15906726091)) (node (lf 3522863) (lf 1098989367538040892) (lf 3522863) (lf 3522863)))) (node (node (node (lf 900799099506311300) (lf 3260781) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12953444497) (lf 7896044228741662457902) (lf 12953444497) (lf 12953444497)) (node (lf 5704933397) (lf 76972189777932) (lf 5704933397) (lf 5704933397)) (node (lf 139104933028083) (lf 9003001974662858768392) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 136347495596067) (lf 3422724115) (lf 3422724115)) (node (lf 4362543157) (lf 123151745450036) (lf 4362543157) (lf 4362543157)) (node (lf 53332555817045) (lf 1044940128051331110) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 7748461254658811691028) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537051025421) (lf 1008885487811330064) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806492703664705601568) (lf 8043708263219759530048) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 891820484734795844) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 9002956957358282653738) (lf 3285391) (lf 3285391))) (node (node (lf 15302230148) (lf 1134992876326518812) (lf 15302230148) (lf 15302230148)) (node (lf 8634058124478159274122) (lf 1117024657037197396) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980484331) (lf 7453115184498247565320) (lf 16980484331) (lf 16980484331)) (node (lf 3178813) (lf 8707908145663846449220) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 1333122668064718856) (lf 7084387488397454164012) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 61028197556295) (lf 860264503768612872) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 765686707470549000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053390700723) (lf 8265123225404600696878) (lf 133053390700723) (lf 133053390700723)) (node (lf 7986667591) (lf 1099000914021089292) (lf 7986667591) (lf 7986667591)) (node (lf 16577650871) (lf 8560054939110678544396) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704491029) (lf 8043483056850111528976) (lf 5704491029) (lf 5704491029)) (node (lf 102816351084699) (lf 864791189650931766) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 1062972119015325738) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 8117513229723985657876) (lf 1007727) (lf 1007727))) (node (node (lf 270351) (lf 6862972507520915324956) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 8855365006862502707272) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 1004423676470984774) (lf 16577781927) (lf 16577781927)) (node (lf 3473689) (lf 9003074055346641010738) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 33538124898317) (lf 927836086876094508) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893181585) (lf 1004410478170505224) (lf 13893181585) (lf 13893181585)) (node (lf 1990771) (lf 7748461248061741924360) (lf 1990771) (lf 1990771))) (node (node (lf 3154239499) (lf 837765192699297838) (lf 3154239499) (lf 3154239499)) (node (lf 31339772796967) (lf 981886979388424244) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510256201) (lf 1004418175557320724) (lf 6510256201) (lf 6510256201)) (node (lf 9445854497302812360888) (lf 8707745985290935238668) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5838921751) (lf 1080943082922737680) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 864793388674187322) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1098983324385181746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 828753594928267302) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 7084387479601361141788) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 9150666052579048063176) (lf 1098989367538212938) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522857) (lf 8560280143281303289912) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 9298276000423524368428) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 1098953083654496264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 8117450172732132589576) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784712) (lf 1080971125838446656) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 1008916274136809524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 860288695038050342) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 765693304540315668) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 8265006115321614434320) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 9150593969139103825978) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 122609103093820) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 828755793951522858) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 8265042150715703230492) (lf 6510092321) (lf 6510092321)) (node (lf 15638012101) (lf 981902372551442516) (lf 15638012101) (lf 15638012101)) (node (lf 16846250187) (lf 1099005865245966440) (lf 16846250187) (lf 16846250187)) (node (lf 3309875) (lf 1062977062656868412) (lf 3309875) (lf 3309875)))) (node (node (node (lf 109960827576452) (lf 3375473) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564794618000) (lf 8265006131814288850990) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327135158341) (lf 1004410478438940684) (lf 64327135158341) (lf 64327135158341)) (node (lf 136355885498596) (lf 6272559594774731063308) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570453523) (lf 1117010368419266646) (lf 5570453523) (lf 5570453523)) (node (lf 532537) (lf 1008923970718318644) (lf 532537) (lf 532537)) (node (lf 51133398294557) (lf 1098983323579875366) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 9002839851673342902292) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 8265105194513416765456) (lf 51129237020685) (lf 51129237020685)) (node (lf 1153027620231119008) (lf 963875879145603136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941733) (lf 1004413780731969604) (lf 1941733) (lf 1941733)) (node (lf 3178765) (lf 828760191998033970) (lf 3178765) (lf 3178765))) (node (node (lf 3691372583) (lf 8855446047466539712540) (lf 3691372583) (lf 3691372583)) (node (lf 1663117) (lf 9150566962934502342742) (lf 1663117) (lf 1663117)) (node (lf 9298240007368016167084) (lf 6272559592575707807752) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3408193) (lf 9003056051943247773766) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 9003074085033454960744) (lf 548869)) (node (lf 100067236438150) (lf 7379481350381815316524) (lf 100067236438150) (lf 100067236438150)) (node (lf 15906463885) (lf 9150666042126304673878) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 7305577260705321746440) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3506545) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 9298059828740921819182) (lf 1466419) (lf 1466419)) (node (lf 6241820693) (lf 1004418175020449804) (lf 6241820693) (lf 6241820693)) (node (lf 7986896983) (lf 9002677717688710758412) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 1080987068958376032) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 1117015860944044084) (lf 12886417590) (lf 12886417590)) (node (lf 68725718556701) (lf 122606955495466) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 1062930883168141332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 9298167898639304491024) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 1135012667535818816) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1044942872669577284) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 1062947375842558002) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 864785692092792876) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 13893198023) (lf 1004393985495842824) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723052) (lf 6789203534629336137736) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 31339638579221) (lf 864791188308672564) (lf 31339638579221) (lf 31339638579221)) (node (lf 1108007568553951430) (lf 81368088805396) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 828739301277106188) (lf 8121131065) (lf 8121131065))) (node (node (lf 83418980840616371454885892) (lf 774698306382430224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998078618) (lf 8265042165009354391606) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1135030266232520860) (lf 122607492366386) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 8707908119275567382548) (lf 2105595) (lf 2105595))) (node (node (lf 778255) (lf 864776894657495068) (lf 778255) (lf 778255)) (node (lf 98531217821732469624815622) (lf 1008916274136907848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161893) (lf 1098987168514957382) (lf 7584161893) (lf 7584161893)) (node (lf 3522845) (lf 1062950674377441336) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 1417387) (lf 1080958476085788716) (lf 1417387) (lf 1417387)) (node (lf 1646737) (lf 1004413776705437704) (lf 1646737) (lf 1646737)) (node (lf 8255332435) (lf 882780298319200264) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 138546787024931) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258007) (lf 900825483422728244) (lf 65424633258007) (lf 65424633258007)) (node (lf 991329) (lf 1044957719029415956) (lf 991329) (lf 991329)) (node (lf 2056315) (lf 8560280119092047478796) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 819734302656217104) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311917) (lf 8855337977568157040698) (lf 68723839311917) (lf 68723839311917)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 1044926379994873894) (lf 8658067577) (lf 8658067577))) (node (node (lf 8191210140627507527822) (lf 9297996768450533867548) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528713) (lf 963883575726997582) (lf 4899528713) (lf 4899528713)) (node (lf 1117024664621449416) (lf 1062972121699680338) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3326251) (lf 891820483057057852) (lf 3326251) (lf 3326251)))) (node (node (node (lf 73735) (lf 3260771) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 1080959575597154350) (lf 16040452267) (lf 16040452267)) (node (lf 981902380672499858) (lf 1004393985764278284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 8707754990291166740488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731940489) (lf 1117002671837872200) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 981897974504865844) (lf 3825655861) (lf 3825655861)) (node (lf 138003407790235) (lf 882796792805621798) (lf 138003407790235) (lf 138003407790235)) (node (lf 2072701) (lf 7231925398996240449556) (lf 2072701) (lf 2072701))) (node (node (lf 14698127515) (lf 8855337954478412857360) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 7896107289032050409536) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 127550328660028) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 1098971775351881770) (lf 17249018049) (lf 17249018049))) (node (node (lf 15101075617) (lf 8265069172313467502620) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 1008926169741606996) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 62129722712109) (lf 5460866824533992112136) (lf 62129722712109) (lf 62129722712109)) (node (lf 3424567) (lf 8707755023276515573828) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 900814488306352172) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1941725) (lf 9150666047623862812768) (lf 1941725) (lf 1941725)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3228021) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 981880382318870574) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045637) (lf 1044912086343999500) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130791) (lf 7231871351402665394188) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 1135043458626453624) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 1135043453861691444) (lf 16644571321) (lf 16644571321)) (node (lf 12839492372788973043740) (lf 891817740988891178) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609606910172) (lf 8117450179329202356244) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 121506572181645) (lf 6862963500321660567580) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1062972120760156228) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 8707746006181656166450) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3490127) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 7600959372857044434988) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040714383) (lf 860288693024784392) (lf 16040714383) (lf 16040714383)) (node (lf 16175194345) (lf 8560090965708674318344) (lf 16175194345) (lf 16175194345))) (node (node (lf 11611021453) (lf 3473791) (lf 11611021453) (lf 11611021453)) (node (lf 64324987412501) (lf 1008906378532012084) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 882786897200971796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 8707691942095406694412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10000416900) (lf 9150368766067990708240) (lf 10000416900) (lf 10000416900)) (node (lf 35738222026781) (lf 963870381587464246) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 891817741525762098) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 765703200144965670) (lf 2105535) (lf 2105535))) (node (node (lf 1319055) (lf 981870486713958428) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 8265105225299742343240) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121032777) (lf 990902975072010314) (lf 8121032777) (lf 8121032777)) (node (lf 3473695) (lf 7748515317645549535288) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3342685) (lf 9597689991) (lf 9597689991)) (node (lf 1417357) (lf 9298122878036193493036) (lf 1417357) (lf 1417357)) (node (lf 16175079625) (lf 1044940126038065160) (lf 16175079625) (lf 16175079625)) (node (lf 16577896691) (lf 990866690986704904) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 900827140743299136) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 1008911876090232884) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 1062972117538930708) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255332411) (lf 6567788569145960087572) (lf 8255332411) (lf 8255332411))) (node (node (lf 466965) (lf 7084387473004291375120) (lf 466965) (lf 466965)) (node (lf 68723570810909) (lf 1008908577555513402) (lf 68723570810909) (lf 68723570810909)) (node (lf 106994141370981130044981282) (lf 1099000916973879352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 9002893904764476096550) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346525) (lf 8265006121918684200988) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 1135020364117213262) (lf 57729259970569) (lf 57729259970569)) (node (lf 7181262891) (lf 1062970465587028060) (lf 7181262891) (lf 7181262891)) (node (lf 3440943) (lf 1044943972181000252) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4899086345) (lf 3309929) (lf 4899086345) (lf 4899086345)) (node (lf 12953444525) (lf 819750795330633774) (lf 12953444525) (lf 12953444525)) (node (lf 6241820755) (lf 1004400582834143244) (lf 6241820755) (lf 6241820755)) (node (lf 112434676557187077582389300) (lf 9002956938666584981512) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1319057) (lf 117660831105108) (lf 1319057) (lf 1319057)) (node (lf 8120639543) (lf 1135020364117164084) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 70926889361469) (lf 828743699323617300) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8043618171440365453450) (lf 9150512881256066826256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11806208975238779568160) (lf 9150485886046581620800) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 129757338239036) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 9002893906963499352106) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1008892084881096732) (lf 417827) (lf 417827)) (node (lf 14698537163) (lf 1080987063388209236) (lf 14698537163) (lf 14698537163)) (node (lf 13429788193594314407980) (lf 630578718649188360) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440955) (lf 9002956971651933814852) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 1204359) (lf 1204359)) (node (lf 7046897673) (lf 1116987273641361452) (lf 7046897673) (lf 7046897673)) (node (lf 15906611341) (lf 122606687084582) (lf 15906611341) (lf 15906611341)) (node (lf 16040911055) (lf 8560036922513145774088) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 1135002771931168814) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1062972117002059788) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247))) (node (node (lf 3556941843) (lf 7084252365015470014480) (lf 3556941843) (lf 3556941843)) (node (lf 32439015923739) (lf 8264979114614571089974) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890977949) (lf 1004423674591936554) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056887) (lf 8560181044298291658772) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 8264916049926136627228) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681115941660810297348) (lf 927851480038883400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 9002920932959310135346) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3178841) (lf 1155205) (lf 1155205)) (node (lf 1053944578930204810) (lf 8855337969871575646252) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1974479) (lf 122604673794056) (lf 1974479) (lf 1974479)) (node (lf 17248952553) (lf 7231952413996934955016) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973579) (lf 878307490923020316) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 864793387331960884) (lf 64325524299797) (lf 64325524299797)) (node (lf 794711) (lf 909808494965243924) (lf 794711) (lf 794711)) (node (lf 136905641238713) (lf 7305793435686459179020) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 450583) (lf 927820693310439440) (lf 450583) (lf 450583)) (node (lf 68723570860085) (lf 1135007169977679926) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 1044940128856637490) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 801731997163995174) (lf 2056383) (lf 2056383))) (node (node (lf 1269903) (lf 1134992876326256668) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 8855419050058031251528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803301) (lf 1044957722653294666) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424553) (lf 9002893914660080746552) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 25841409253391) (lf 9150593961442522431532) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618231379) (lf 1062924286098661384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 7305793433487435923464) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082815497) (lf 107215269298240) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 927851479636181044) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 1004396186532397094) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 8707610881700160389140) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 9297996761853464100880) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 9150548933142830039098) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 108864469516348) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 801734196187250730) (lf 8657969217) (lf 8657969217))) (node (node (lf 794657) (lf 900805693018800156) (lf 794657) (lf 794657)) (node (lf 15638012103) (lf 8855446074954330406990) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 1062977068226936936) (lf 15906726059) (lf 15906726059)) (node (lf 3162419) (lf 1044950569250865212) (lf 3162419) (lf 3162419)))) (node (node (node (lf 900799099506311300) (lf 3309933) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16174817455) (lf 8264979110216524578862) (lf 16174817455) (lf 16174817455)) (node (lf 51132995625029) (lf 122604942229516) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028069) (lf 8707908112678497615880) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 136352529055828) (lf 5570207763) (lf 5570207763)) (node (lf 466997) (lf 131948912214068) (lf 466997) (lf 466997)) (node (lf 68725987057755) (lf 1044957720237375526) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8117396136133673811988) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 18143888187405) (lf 1080943082922999824) (lf 18143888187405) (lf 18143888187405)) (node (lf 11806492703664705568800) (lf 8265069192104676802624) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 1004411581708681284) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 8707854088174666743850) (lf 3293443) (lf 3293443))) (node (node (lf 1867908) (lf 8265105201110486532124) (lf 1867908) (lf 1867908)) (node (lf 1663173) (lf 1135039055815114836) (lf 1663173) (lf 1663173)) (node (lf 16980517101) (lf 8559919828922833928200) (lf 16980517101) (lf 16980517101)) (node (lf 3326269) (lf 9003056050843736145988) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 873778601320824964) (lf 3162443) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 162734700691464) (lf 7379535393577343860780) (lf 162734700691464) (lf 162734700691464)) (node (lf 43435743043599) (lf 630578720997998600) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 7231889363602151653384) (lf 1974385) (lf 1974385))) (node (node (lf 80999653353768227677749252) (lf 3219847) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 133053122240658) (lf 9150593962542034059310) (lf 133053122240658) (lf 133053122240658)) (node (lf 5839052823) (lf 860278798225293332) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 9002776796880513089548) (lf 2039929) (lf 2039929))) (node (node (lf 3556941829) (lf 8264843985735028801552) (lf 3556941829) (lf 3556941829)) (node (lf 138001260109995) (lf 8265006136212335362102) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980386013) (lf 1098983323848310826) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 8707809040083765051412) (lf 1007711) (lf 1007711))) (node (node (lf 778273) (lf 783712102706954268) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 9150512912042392404040) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 1044943972181205062) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 882806686598266936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 59927477723179) (lf 8265069181109560524844) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079631) (lf 891817738707189768) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 8117396129536604045320) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 1008913530592428078) (lf 5301723147) (lf 5301723147)) (node (lf 31339772698647) (lf 1008908577555300404) (lf 31339772698647) (lf 31339772698647)) (node (lf 794709) (lf 990873288258060308) (lf 794709) (lf 794709)) (node (lf 1153058410315284664) (lf 9002893890470824935436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12282159251) (lf 1116971880478572560) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977645) (lf 8265006138411358617658) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101304993) (lf 1099000916571226162) (lf 15101304993) (lf 15101304993)) (node (lf 1958111) (lf 7231952430489609371686) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 7379535384781250838556) (lf 1564823) (lf 1564823)) (node (lf 4899528773) (lf 9298167929425630068808) (lf 4899528773) (lf 4899528773)) (node (lf 1117024664621465828) (lf 1099000918181838922) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 8707854095871248138296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 900815587817979950) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 1099000913752653832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 8560172030501967134728) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971768328) (lf 1135014321366990912) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651826838) (lf 1080973869248479284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 1004403883113906214) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 8707628896098669903892) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 9150449830861283524624) (lf 6107389979) (lf 6107389979)) (node (lf 516143) (lf 9298167921729048674362) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 115455096930364) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 8560118005998136262698) (lf 17249050849) (lf 17249050849))) (node (node (lf 10805813393) (lf 8855337961075482624028) (lf 10805813393) (lf 10805813393)) (node (lf 13490495625) (lf 1008923970718318676) (lf 13490495625) (lf 13490495625)) (node (lf 16846250155) (lf 1099005860212703327) (lf 16846250155) (lf 16846250155)) (node (lf 3326259) (lf 1099005860212703292) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1138699) (lf 3408241) (lf 1138699) (lf 1138699)) (node (lf 131954281660588) (lf 900815588623450158) (lf 131954281660588) (lf 131954281660588)) (node (lf 46734814781461) (lf 891789698409218060) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554908754148) (lf 6567707499954620760076) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 82814444134824463330082835) (lf 1135024762163740707) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120705081) (lf 1008926169741606964) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 1099000915765919782) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 882786895388966932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 9150548910053085855760) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 981890277923520576) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1004418178778546244) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 9002839868166017318962) (lf 3244301) (lf 3244301))) (node (node (lf 3154436103) (lf 9150593952646429409308) (lf 3154436103) (lf 3154436103)) (node (lf 14832722117) (lf 9298140915524447191126) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 6567707497755597504520) (lf 1957999) (lf 1957999)) (node (lf 3440961) (lf 9003074066341757288518) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155659) (lf 3178821) (lf 155659) (lf 155659)) (node (lf 126456052433063) (lf 783720898799976492) (lf 126456052433063) (lf 126456052433063)) (node (lf 1810629) (lf 8855446081551400173658) (lf 1810629) (lf 1810629)) (node (lf 7449731119) (lf 7748299118475156291592) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 3539313) (lf 2885902347) (lf 2885902347)) (node (lf 32439284441139) (lf 927837186387722286) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852433477) (lf 990868890211549196) (lf 7852433477) (lf 7852433477)) (node (lf 7986667575) (lf 6272640659568023879692) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1117015865977405536) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 1135030259721961524) (lf 136352328261814) (lf 136352328261814)) (node (lf 12839492374438441861204) (lf 882810541734133802) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 1098959680723976212) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 9150666003643397701648) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1044957722250641476) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 1098976173398392882) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1409392645) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 8265006130714777223212) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 860280996443275272) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723048) (lf 801715504489578504) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887652997286160605188) (lf 3539325) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325255864371) (lf 900819985864507444) (lf 64325255864371) (lf 64325255864371)) (node (lf 999917328870719638) (lf 81370236289044) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8658034793) (lf 7231952416195958210572) (lf 8658034793) (lf 8658034793))) (node (node (lf 85771907383428) (lf 783705503489703952) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 8855337975369133785142) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1826911) (lf 882810542271004722) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 9003056024455457079316) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 900805692213329948) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217821735768159698950) (lf 1080973869248577608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1099000917913403462) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 1098979471933276216) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3178845) (lf 2617368583) (lf 2617368583)) (node (lf 15906218155) (lf 1116987273641623596) (lf 15906218155) (lf 15906218155)) (node (lf 1974497) (lf 1004418174752014344) (lf 1974497) (lf 1974497)) (node (lf 8255332403) (lf 891787497708158984) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 138546787147828) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 927847081589604404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 991305) (lf 1062930883168165908) (lf 991305) (lf 991305)) (node (lf 8389615731) (lf 8707854071681992327180) (lf 8389615731) (lf 8389615731))) (node (node (lf 188437) (lf 8264961079325340647440) (lf 188437) (lf 188437)) (node (lf 68723839311901) (lf 9298059835337991585850) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 1004411580903374904) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 1062940778772791334) (lf 8658067569) (lf 8658067569))) (node (node (lf 1318945) (lf 7379562406379015110684) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 981897974504915022) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 1099000918718709842) (lf 1925227) (lf 1925227)) (node (lf 3391789) (lf 1044942872669356092) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73733) (lf 3309923) (lf 73733) (lf 73733)) (node (lf 11745419407) (lf 1116988373152989230) (lf 11745419407) (lf 11745419407)) (node (lf 1089988771729391762) (lf 860280996711710732) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305913909) (lf 9002902895471056437256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1187981) (lf 1008919579315667022) (lf 1187981) (lf 1187981)) (node (lf 4362543159) (lf 1008919572671742004) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956933029675210) (lf 1004410480183771174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 8560090972305744085012) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627475) (lf 9150485859658302554128) (lf 12550627475) (lf 12550627475)) (node (lf 1581121) (lf 8043681241621995257920) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 127556167467068) (lf 7852597349) (lf 7852597349)) (node (lf 17248821441) (lf 7305793452179133595690) (lf 17248821441) (lf 17248821441))) (node (node (lf 1008911880453062800) (lf 9298086840443081441308) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 1080983764853276756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722662957) (lf 6124949611188743929864) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506487) (lf 9002902928456405270596) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 3825524745) (lf 94563637559340) (lf 3825524745) (lf 3825524745)) (node (lf 1810573) (lf 9298240000213807661152) (lf 1810573) (lf 1810573)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 3277173) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319406406334308386) (lf 1008901980485746734) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51132995510293) (lf 1044957718492545036) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130775) (lf 7453232280287582666764) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 702640710196887568) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 7084387493895012302902) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441811996) (lf 1004413778987139114) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054703836) (lf 8560172037099036901396) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 720662262378037388) (lf 7084324429206577840156) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940565910847266882) (lf 9298167925027583557696) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577798375) (lf 1098986069003329604) (lf 16577798375) (lf 16577798375)) (node (lf 3391763) (lf 9002893911361545863218) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 10000343173) (lf 10000343173)) (node (lf 837765199746654346) (lf 900814489111822380) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 8707664918298619166728) (lf 1974511) (lf 1974511))) (node (node (lf 10537246853) (lf 3506559) (lf 10537246853) (lf 10537246853)) (node (lf 33538930286613) (lf 1080963973643681844) (lf 33538930286613) (lf 33538930286613)) (node (lf 712789) (lf 1004410478975811604) (lf 712789) (lf 712789)) (node (lf 136905775456441) (lf 9002839847275296391180) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85771907383428) (lf 819734300642934800) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311931) (lf 981884780365381686) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004411580500721714) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 7231889380094826070054) (lf 2056439) (lf 2056439))) (node (node (lf 1564833) (lf 1008892084880834588) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 8855401035659521736776) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751488355205487820872) (lf 1004423676739420234) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 8117450199120411656248) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 1941677) (lf 8265123224305089069100) (lf 1941677) (lf 1941677)) (node (lf 15101141137) (lf 1044909887320743944) (lf 15101141137) (lf 15101141137)) (node (lf 16846332147) (lf 1044909887320457224) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 927848738507571264) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 1080969471201902644) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694859) (lf 1098983322371915796) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 6789149498030877360148) (lf 8255135803) (lf 8255135803))) (node (node (lf 466953) (lf 837748701165731856) (lf 466953) (lf 466953)) (node (lf 68723570745373) (lf 1080966172667183162) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 107764957872188) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 9002902911963730853926) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830173) (lf 8855301932278463594524) (lf 6509830173) (lf 6509830173)) (node (lf 7047028745) (lf 8265105228598277226574) (lf 7047028745) (lf 7047028745)) (node (lf 16040960235) (lf 1062972122370768988) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 1098987168514752572) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598025) (lf 3178861) (lf 598025) (lf 598025)) (node (lf 11745468561) (lf 8264961095818015064110) (lf 11745468561) (lf 11745468561)) (node (lf 5704933445) (lf 860288693293219852) (lf 5704933445) (lf 5704933445)) (node (lf 112434528969722038816768052) (lf 8560280116893024223240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1204243) (lf 123151745450019) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 117653516222516) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956382669815962) (lf 990883183862710310) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366109) (lf 7231952420594004721684) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 963849490866536464) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 9298059838636526469184) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 134148203995196) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 8560181056392919564330) (lf 3219847) (lf 3219847))) (node (node (lf 1409156) (lf 1080949679992766492) (lf 1409156) (lf 1409156)) (node (lf 15772377291) (lf 1117015860944044116) (lf 15772377291) (lf 15772377291)) (node (lf 13429788191944845590572) (lf 7231754255613330292744) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506491) (lf 8707854102468317904964) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 162731479318536) (lf 1135001672419278892) (lf 162731479318536) (lf 162731479318536)) (node (lf 1062970471896088716) (lf 107764958093380) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 8707610875103090622472) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3277175) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213598867) (lf 8265105211006091182126) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839151175) (lf 1098983321835044876) (lf 5839151175) (lf 5839151175)) (node (lf 16577781975) (lf 9002758782482003574796) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465171) (lf 7379400270195359711248) (lf 29139004465171) (lf 29139004465171)) (node (lf 94905178124558541550665754) (lf 9297996782744185028662) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 1044940128319766570) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 8707754996888236507156) (lf 1056879) (lf 1056879))) (node (node (lf 990878240020267148) (lf 9297933718055750565916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 8043708267617806041160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1004418178912763974) (lf 16040911015) (lf 16040911015)) (node (lf 3375385) (lf 8707908135768241799218) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1220741) (lf 3211609) (lf 1220741) (lf 1220741)) (node (lf 1053944579064422538) (lf 9150485875051465343020) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1695889) (lf 882810539452432392) (lf 1695889) (lf 1695889)) (node (lf 1974505) (lf 7305739390291907379208) (lf 1974505) (lf 1974505))) (node (node (lf 3154255887) (lf 963877533110681628) (lf 3154255887) (lf 3154255887)) (node (lf 11363716799950966136852) (lf 900822184887795764) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 712777) (lf 1004413777510744084) (lf 712777) (lf 712777)) (node (lf 141303956185273) (lf 7453367388276404027404) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 712727) (lf 79170474770448) (lf 712727) (lf 712727)) (node (lf 33539064438813) (lf 9298167919530025418806) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 1044957721042681906) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 8707664934791293583398) (lf 2023663) (lf 2023663))) (node (node (lf 1564827) (lf 819740899725983772) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 9150566955237920948296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1062960569982378058) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457321) (lf 9002902921859335503928) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 61026049810471) (lf 9298167914032467279916) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033618214931) (lf 1062972116733624328) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 7453367386077380771848) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224988445433233416) (lf 981891934036115520) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7010591510958326464662) (lf 109956800512052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439179) (lf 860285396503117862) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 9298140900131284402234) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 122608834625596) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 8707664936990316838954) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 7896107269240841109532) (lf 4362346513) (lf 4362346513)) (node (lf 13490512009) (lf 9150593980134220103758) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1062977062656868447) (lf 16040943819) (lf 16040943819)) (node (lf 3227955) (lf 1044956066809086012) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109960357789828) (lf 3342701) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953428113) (lf 9297996778346138517550) (lf 12953428113) (lf 12953428113)) (node (lf 64327672045651) (lf 882810539720867852) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982863588) (lf 9003056017858387312648) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422740499) (lf 138546787287075) (lf 3422740499) (lf 3422740499)) (node (lf 8120639541) (lf 136347495596084) (lf 8120639541) (lf 8120639541)) (node (lf 53332555816989) (lf 1062954526560845862) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 8560117993903508357140) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 33537319477261) (lf 1116971880478834704) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526433) (lf 9150512907644345892928) (lf 12953526433) (lf 12953526433)) (node (lf 1908965) (lf 909834889686761540) (lf 1908965) (lf 1908965)) (node (lf 3318163) (lf 9003056036550084984874) (lf 3318163) (lf 3318163))) (node (node (lf 15302230148) (lf 8265123215508996046876) (lf 15302230148) (lf 15302230148)) (node (lf 1810635) (lf 1135043453861691476) (lf 1810635) (lf 1810635)) (node (lf 16980484325) (lf 8707493781512778776584) (lf 16980484325) (lf 16980484325)) (node (lf 3350935) (lf 9003074065242245660740) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1089541) (lf 3195211) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 9150422824656682041388) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 1004379691844468744) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 7305676339897124077576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3375485) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133053390676114) (lf 9298167915131978907694) (lf 133053390676114) (lf 133053390676114)) (node (lf 65426781003799) (lf 1004396185324437524) (lf 65426781003799) (lf 65426781003799)) (node (lf 8121147497) (lf 801717703512834060) (lf 8121147497) (lf 8121147497))) (node (node (lf 5704687637) (lf 9150287701274697891856) (lf 5704687637) (lf 5704687637)) (node (lf 138001260109979) (lf 9150449851752004452406) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304989) (lf 1099000916034355242) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 8264925057125391384604) (lf 221199) (lf 221199)) (node (lf 98531217821735768226848834) (lf 9298086864632337252424) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 1044957722384859206) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 909828284765143096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 963864884029325356) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101190289) (lf 891787499385962504) (lf 15101190289) (lf 15101190289)) (node (lf 7852679219) (lf 8560117987306438590472) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 1116999921649516590) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508519) (lf 1080966172666970164) (lf 65424767508519) (lf 65424767508519)) (node (lf 696393) (lf 1004423673115541524) (lf 696393) (lf 696393)) (node (lf 1121531563521933496) (lf 8560181039900245147660) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14429642899) (lf 1134986279256490000) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9298023806540972556346) (lf 35738221977629) (lf 35738221977629)) (node (lf 1153045214564941984) (lf 105015708975160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1958079) (lf 8707691956389057855526) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 837755298235498524) (lf 1826967) (lf 1826967)) (node (lf 57729259987013) (lf 9150666034429723279432) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992019110461640) (lf 990907373118521426) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244331) (lf 9003002001051137835064) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 927837185984856110) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 666609717040283660) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 8707745983091911983112) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 109964249694280) (lf 9731956873) (lf 9731956873)) (node (lf 9076653868811560468630) (lf 1117002666804314164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139035) (lf 105014501015590) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 9002776801278559600660) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537361555) (lf 9298023783451228373008) (lf 10537361555) (lf 10537361555)) (node (lf 1581247) (lf 9298276008120105762874) (lf 1581247) (lf 1581247)) (node (lf 1990851) (lf 122609640030268) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 8707691958588081111082) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329821) (lf 9150485866255372320796) (lf 12953329821) (lf 12953329821)) (node (lf 15638012041) (lf 1080981565829988436) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 1099005867393450088) (lf 15772246187) (lf 15772246187)) (node (lf 3375413) (lf 1099008059235991612) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1812045835) (lf 3441009) (lf 1812045835) (lf 1812045835)) (node (lf 131953073684624) (lf 8265042160611307880494) (lf 131953073684624) (lf 131953073684624)) (node (lf 64327135158293) (lf 1004411577950584844) (lf 64327135158293) (lf 64327135158293)) (node (lf 138555110105316) (lf 6789068428839538032652) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10134659219) (lf 1008926176385433690) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 1117012562409111604) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1004400584847409194) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 891794094777925652) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51131384569869) (lf 8265123208911926280208) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 1008911876090396736) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 990899676537126980) (lf 2007269) (lf 2007269)) (node (lf 3293453) (lf 882803388063383602) (lf 3293453) (lf 3293453))) (node (node (lf 6912598055) (lf 9298167905236374257692) (lf 6912598055) (lf 6912598055)) (node (lf 13624713357) (lf 8855446079352376918102) (lf 13624713357) (lf 13624713357)) (node (lf 7584211051) (lf 6789068426640514777096) (lf 7584211051) (lf 7584211051)) (node (lf 3473729) (lf 8707854105766852788298) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p27597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da63b48008a1e310941f9431786b20c5a18cc3590631134e29584d2884714bc21144218a5e10821f3c38107cd0fae1c083ea87cb0e041f2445d87061172805c4892015182e1b0860a87330e141cc503b8a6640ea1bdc35f06f543961b090f0815702ac87250fd871643f2848c59d212144ae0ec87d6a0df1d5c83750c58b9a431284cc65d2131412e1be904aa0d70d64835506786fe419a819c361206544a601b81ee84d70d94135442f8a6e10ba273c53309cd0fce1c483f285b30d8c16c42dd86c60b7216fc36305bd118e1c5846286470d84191432186c20c82235c38b08d511961c58464876f0e1c1db44ad8a6a12b2255c535095512a629a84a885af0d8c16b42db86c60b6a1dcc38707710ed61c383b487630e1c1d843b3870e0eca234c38b08d1129629a84a4894f14d4253453f8a6214fa277c53309dd13ae29984ea89d314cc27444ed8a6613b2065c387019509462bd8250a1ef0e2c87b51278afe426a822c535208941461b190508f3322643cc50958b3a42523d4c7a9034d44960158394a247049485b8394a24315cc2de85590ced1ed644c87b48fcb22643f2511f84560c8288ec163031d446e10282072233002c2a781f4a22f19bc1ca8891901e2242046c263011a08ca88ac05100ba0f82065c05d0b3a0ee2064c0cb019200721cac37d0729444e008855503e54446238848b090e3c2a58cc2fb05d62c62233c38b08cd443e0ab8182a21b11fc7f447a5900a1e92305c6d706450e6601983988c13182c3048560a217164c2de51098af6093c0f950b58b0242d2883cf1308e63fb2800cf231fe211f480051058e4e1cbc38444678cba119a881ccd11b8e11f46c84467821e119a4bbc06912ed4406034896684a300d412881f2864b0d8419250ff8062014403847c58fee1f1287ec10508d1005e008801700e143ee017812921f3005403850f78a6614d423150f58b36165c3a1429183da0a42879c38b020a119a878c6d7064943be2e581eb047a41721bdc75f06f543b61c58466a1d700bc03b50e99e9a00a474b502d8b26081a3e4d02d0f91439e05b825ea1cb077429190e0864f0d8419350e386c21b5c19350e182c6065286fc5df012608d286ed0cd21b5088e0f580810445185e30b86130ac10e461be8390a1b707ac0408228a1b30f8421483b8a18308fc86050d79306026c4fe50d5898e2eb2869c4b9096a12dc5dd50d1829e052c73f50cf879a15a41ca4427884e0fca866c86b0ef52ac670c814b1db10b9617290cd154a0bfc55850cd85d20bbc5684127806e049a865c72f0e4a1b02864c0292185431e1b0864f0ca60c8a862c1eb011208a2861c56d072d43062b685cb06fa07ac040802904521ef41cb480f909e203a85fc581217b00ec0fa50bb8afe19da85cc03503dd42de40887958fee1e5285ac03b03e539a67348e7308f6396a859c5570ab21b8a858c5510aa61b8a58fc59d163d42be39a87310e5e080c16f81bb04d542b61af876703ca0dea855c75f0e1942a6302835d016e0972853c8a1114621f2852c74b06e11f5e29487530a7508960f5863f06220a3c3eb8224a04f15ac81350a38faa1e42850d0890eb21d0a84fc3870a6e14d41dc46b78d5e1adc3a1509d8112089a3eac89b0fa9426e01b81f4a133043c23542c986b60b22837c35720dd425e0128392a12b0174849c269041142461668b1ea11f22ac3e441818a5214ec0c0908d90a61e7e451879ea0db1a0c836508b8c4e40b441450898da61b442b050878bae186a842c35f06f5420e2b986b50b7942060cf80d88a371b5428d870ca0ff056426a507d8c0a189a83dc60503f6097a83cc52903b641bc29d880110b3216c42c50778aee41d61269073806a07ca838c7650da219cc385506f83b60dd2836c35b03f6181412f81a3059541ae367815d062d066632e810f0539065e0cb81a9033141762a6905d0bdd41a6156849301e60492833c58b00960e92361c6d70e851afe36187270d7d41960b78126a0c71bbc2f750618ed6201a82fc54d20bb21bc44d885ea0b717242f550598b9608fc2f5505781d601c282ac39320a717bc826c80b10e3225443847bda09a1ef2828c69b028a0b6a827c0eb00e9207640e904d9136201a825c56f0056124c1cb50498cb61b8414f504788fe03d409250458d36051425450438df6036c45088a30f09410640e889b0ef540fe35586b10e8540f60bd80a6a0771b5427541318aee07c2095c131001e04aa03dc08b016501e603d800b00f140e616985f180b2082a2f6c5f10a8617b281bd031024d40d62e485eea037093480d50338dbe0c8a818c10101fe0712388c5370c3210ba387c70f0e4a1c4240dc84f103540be3918627115240b6455887a9027226c40e476b8ed6204a815c103025921ae44d87bc9067205440f47738ee620ca3b7c76f10d540a60828128a04f1bc42f747d98ee61f6240ac76f102940962bb81f2a0470e141cc502187aa16fa80fc7770f8540761c283db0731406e1278ebaa0331d1c31348258c6e16fa3bbc77710491f5e3eb87bf912a1efa80bc0dd202b215c3c4c8830f11404e09f8143003940460a0813d00392c7e02e820a86e70d5c1b9467f811a098c11b467982060a7217cc67f0aa619e2172c2f905e60b9458f500f8ca60a72806c1ab03660652805c46f09023c6a804c37d09120e42803c1db06e1) (ReplayFast.packedGroup 6 0x148c28d870d0e1e2bfc36286d10dae2b040ae84d507c6464404a9194a323105c2be867aa2c7189431186030b56458a861c605016e214442b908f0f12220485491b701b1299e5828b0921862c34533826d15a21d4c49e81d91366148c17d8375113a20044168af702ca468c36a9190a38b1c9c397870ca36717bc43bc78110ed299e53390c3161a2c145848753127a07644d991ad225613c48b8c0b10bf2065c893870ea1872c145848753127a07644d980b1218609b456891b3032e45c41978ac102c6226c1158103064e412417d8aff09ea22728d9c26d15a213c48d950c3961224f453382810ea607640ef90c3238746b489551c1820a04b28dfc6930e8546f6303841e8caf195c3a151bb8c0e09728dcc1df21c146de11f8624a36b00dc0fb515780520292861c4f109ea430c0ca514b8daa144c3865009816e181483c49b3927a26cc8ab8447088240245848adf15a216ac036876703ca452c3a38b0d22eb147429f515793662c148ab844322cb12ec56f5157927a2c148b28b0d16121d4c8ab8ad105060a048ba832d158208ac871816b15fe13dc8d9c2fb113946c639b826aa2af2c2449e91570ea6072c29d8857235a1e24533826d142a026c8cad01701b201b405c9163a2c62b7a8b2c1cb0a061d248d788570f1245945849195235a2b44533826d142a0d3c84651af8a061d2429d51ad90ae22043c48851211e02dc30291aba0fa225c10980daa013111c58481cb0eaa40248b48343065a0d1c50a8ac1161a46a62fc86d70eba469e28e870ca32b0d1c8ca5175927a2c140e591748633055c3658318a34b15f481146fd8e960dcc37e918f90f21fea804c7ff11022004416878b0866463c8044af795fe13cc57b51a38daa45ce0b29172a343076c88f519f8f321e1a8ced08f0f05466e80882dca333030c21051978a0642328cac1cd0a06447a8c9c6e109dd05560aa8182a11b073c04d912b211a215c0cf878901b146462768aeb07c6456e301915aa31f11042198adf15d6180c8c6c0b908420f1c313518b86e6458406c5189a2aa18923d2c7a5114d461e0ae86cf063144ce0c2913301b145962219164a30b057426a518380a208228c0c3ed09d144be897853aa2ff164c104517d8af607c28bdc603083d45e603680daa2ef16741db5175a2ae447a8b9c3ed09d942360e7908ca2e3415488f51678e8e459c895514b839610cc8a58aeb0f16180c4428626a2df0fb48b6c16b0dc213b238bc11b030518a639b84aa8c4718a438b8622a2d707348b4516790a6215c43c888122cd45a63aa8372a2cf1bf438d8624a2cb2b7c03680db017210d4575516388622baa8b0c78b1001457e01881f4a11b44ac8468184a2bb14ec42c87d0a23f1d5c88f515b8172107a8acc8810c4d455e2808af6a2ab200c44351538ed2201a8a8c031219d453e17d836c897712ec57b514d88aa134a8a5c0db017210cc57551498b56451e3018626a28b14ec8a1c8591109450683680daa27f20a43c1513d81d601e289dc5ab20f944e6303825e8f771eec443513781b644d68368626a2671e243d051318d92134a853d0a70df944be37e887910a544b6895901501b5447e1b991179002216429d5107901e1eb2873c037219f15dc0fa50c382ca2bfa852c0690136037284ec04d009e071284bc7750f5942068408184a02f405c895507f834e219283cc0d90c4a41b63c68886805b00b40599069802601c2831c56f222d415627f8af6a07b0ea4255500995d6401e05c80da916300c40f748af821e197414f48ad8016005409744278712109a455c37d20a906060e78180844b0aac11242ed85da41b2454d111220d228e013903c914315ac831489d86ae41e244dc361223d226601290ce912f0d74873489586ae4292447c37d218522261be90969107173484e485b8a5641fa427c02b20d10a360f6828c86eb0d5c1ba425d86ba0972114c1eb0451089e0f582268a7714a429d439f86fe0e7a1d2c37f07490b2e1ad82ca84bf0d7412f425986ba09621f4c38107d10b1e1ad82c684b70d7412d429383da0a4a147c1ed051d210e1ab900686e30d5c1b8436f86ae0dba1b6c35706d90e4e1be8392900b00ac804438f86fa0e3a1cbc37d072d116e1c1845a87430dfc1d043a386fe0e8a1d3c37f074d135629584d4883f14bc20f47a7900a1e9a401c80510051fc640287f08fa720143e947bb900a1eea3c6c8050f19069e42d81a68f47216c3d1482d90b620b23fbc85b10851e2e42d878a80131fdc00447f58fee1fd23c0c7f70f011f763fb87dc8eeb213c3ba477f909e1dfa440c883110120ae441882a8f9f220c3e747b791061eda3f0c8990fc103f645180fc90f3228c450483f914620fa3f5c8a30fd51f1e45187c690c722ac431477991561de241ec8ab107920a645588288fd322ac3f447e391561f8a344c8790d1121a643c888e909721e4425483b90f220ea424c8951091208644a88208efb22543be4837913a20da3d8c89b0f611da644d87689063226c4184723915a1c8a433c8b10e452196457872290c722a43914689912e1a22325c8890c951536432854c90c3218c2a6485f90c215323d8c85f0a991ebe434854c8f5b219c2a641a78f5e069a3d5c7ad034d1e9e3d881a68f1f1eac0d347798f4e069a07ec78f01f900263bc80088eeb1dd400447718ee200223b6c76d0011)) (q (ReplayFast.packedGroup 6 0x450c31352bf8eaa0dba8acd1590ffd463e8c786faa57b014495dc02f20ad4ae629a85330c7618f4642810508d54ade25c8afa90db21b44078392a56314d429992b0a56b040c09352b38af6093c8da50f78ca243da958c10508c94abe2bd92ad849e07c2955c38b21314aa60189108a54f31fc0658c64a54b014c1d945218eba148434352a389ea27aa950c6e102d60c9a93cc56d24f14a7e32386cb052545de02e9176a48b1d8436046c38eb61b0a851d0a3052525ee4bd9244a463159c918529d8b264a3a92ac08324a911762a4845ca53716441da5047856a05e4823529988324a4a94bc08301414a4e0419292a52b161c1e3804507454a4e2e483e8a523172c11f90daa51f0b34105528d8dae1c2a945c2cd05394a261de8392a3fb1a6c8fe4c1ba45e306a57bc1cd15ed4a1e2bc867c800f001c14952858b9617ba941c32f14152d5e5ab8b5d09ee27123eec2930fba1eba3f9c2930faa1fca940c75106e9011e0f48085008e002293fc7690f2149f610882fe99e70d841b18cf2a3c30d841b191e0a4f7172c2f55279872e41342f550c58b9617bc19d90c4a4ef014c039527588fa0e5a939c5cb1141495626683ea9b63172c2e48d1724aa36c2419c83307d1499666b87c30efe337a17fd26505fd49c632890eca4df0c44683526d8ca215826bbc0810106341c92a8d76a4d71254876526990361eb2933c7bd072549961b183652235498e07d8768a4c321a4337525f8ef6027292ec00b24b70054096522986c60d7c914525986c20d8c1b2820d85360a642ac80150419495e04080a0a4ab0d841b292538bbe024c11b52518b961ec2927c36306be0b92926c5cd07d1492e2628bf8a487159c1569242a4931dcc40c5247896a30224bdc4b9098a25ea922c97d096a260a3b6c8150ed9490e31f9230a4831dfc052523f892e2f8291ec587073d48ee04485cd07d548d604180a4873315f41ee8398a4631a84245866ea44f043c32e82a0a44b21ec31347ab8f9e1eaa67dc57f03e533de073827a96430bac5904cf38ca60a6a671c32d1585337e04080a499b709140fb4cd78622172c86d4cd3934a268c19789b4993b0f1c2c3804507492a8e32480fb08b50bfe918836106c6487c66b82ff0afe489c0f88aa3048a337c1888cd285ff487c66b90bf19c633dc918836306be33ec66d8c9d246a124c6798aa50c7e0a443ea888b0cde0bfc9124cf3a43e0ab466b4cdb99f60d841b1835f23c200dc6798cd703ea0a9c2bb8cdb245348a41834cf78ac642fc0f88ce30ada093c67b523186c60d7c1829230a47318fc337523781d609ea91ac36106c603bc079829919ad48ce31b827ca4630bac66d522f86ca0d7c0758637050148b632890fca4570d8c1af830499e733ec1b1835f006e07d42bb8cf3245212ec18386a319b548a639683630e760d7c18286baa44f487c66b836306be449c64e82a5244b0c1466d5223806248862bf81f4a43f0d841b1829b0532154c90ec00f03e9486e3028624a4330d643658862a3cf06b40da91e6a42f1d548c5c1d7231548564d38ae106762ada909c4610959195e32d8656a37b030c8de521182d61b84275520f8ec61a1a8b0d16106e948360ab920b8d960c5a904c74909ea14ea343c1e10a7d146e0ec851a82771a1c09d82caa40f1f943f652058c061892901ce4102963be2900c2ef026a1a0c16550d5897213045ee50d3a1a6435460051ff94aa131c519415f8986057a8a3c5a9228d47f60a284ac82bf12d42628bb0821b057c0c74109821a04240e251fb87ba00cc03b51f9832a43840b08234a3ef130c8fac4bd17510dc60e983410e960bcc1b851f382c60c9a8ecc13b23b1461636791848b8b058c87245c38b86153c2e251ab8c0a02dc3ce87a1211e1e2444091aaa103072c3c587a3210146be8d79015a02a036249ec93d01b11e3e3c7879902a147c608c81c9030547be0e791aea3a7474c0c151ed805e01ca8f5c82b10ad47a60cf8316a3cf02c40c751e5850e41aa8f1c287062d47860818298a3bf051425551dd89fe459a897c749225d476e1c5838909d1476634382c895a3180c3c1878b1052221456851d78f4e20ba8cfd19f02a1475689f80daa3a71e8c3f751678bd2459a84bc043212d474610a8626a12f162484b47a58f4a1bea8e7c3590fd21de418b8133050a0b6a8e6c15b062d472e05091c98f0220420aac22900861dd43e14117822e05528e3c8210ee146de36f822d064d427684e8070a34716641db51958f3e06128c8c1650a2a06528b2c5510aba19ea8b1c57f03e141560f781f1001a15441194b0d8ae619ea584d16120dd2c160e88aff80d2036a57bc373030a1e8c400451b8172036225dc4bb0892146a575c60520f61f243124adf82be058400e451b8a362c12568c4210786189a28dc4bb088a459225dc4bb088e146a560c1650329299e32890f2942b16ac036862320da037249ec7890f55146e49e81d109762c2428d875515a242b41708433127a2bac05c844115be16ac03680db0f0f1e1c4d9c7b50439146e49e81d1127a12ec2198aeb01722c24301844115be13562d5806d226d12ee26a844315be12ec58244d594ce2c1426a9055161a0a0c4d981df0ebe2854208851b15ed2856278819502ca2bda26aca1516120a0c49e912b10ae22043c48851107a1d4c0ec89b322c6178c2f48b0d0ebe) (ReplayFast.packedGroup 6 0xe4a259c457196e12cc2038caf0052011c2b483bf072610346668083101621c42988533105605bc29286e5108120ae2068ccd195e00a40238569077e0e4c408878110560292259c4570966115c65b8cb3008e025429881b1037214cc2b480290dda0e4c2068ccd11de1b940c7852491df202c4388569108340d4415c24119511bb629a853707760f341d98053184512ce2038cae88af02540d881b90dda115c65f819119a2011c39585310e721ae4350848310822fbc27b89f088af1bb422b882b11de12cc958872b0e7214cc35c88f3099a11b45f448f38e661cac29885331b8e120c5f48bef09ea2fdc20487088967115c376882b11de4ac429885350a6623cc6e3846d096523ce350804691df011c6de88f30d4223ba479c72b0e721ae2477cdbd256236ac23b8047256236ac4778ba9079e0f0c62292fb1b2923be29a83d1247e3652475c5350a6e16242c38ceb0196365242ed1d7083d027e034809e909f14d429b85890b0e339c0658d74908b4ac46be48418a662fa2415c095006e442420b44b3899a2f942598bda8f2b14d429b8cfd0196369a22bc6ed08ae007c01480211b020c6662585810631115e6e992b11b8218f402387f10ace36bc04183810e5614d439c85331056373c2e486b908e21a845f08be911e6115c24b87af0f2a0022415c82b08123602415c8412562370431e87f10ace36bc1c0847b072e201c3d885cd105521060f5882b9a2a15ec12591b48fe314d429b85890b0e1e9e67880cb1b351e563c88d9a8ddb449c3764791807a14d429b80cb076633c41eb8043189517562ea85fa8edf17e496946eda1ee02540d881b90a6632fc65b819119761334376846d13d51bb63768cbe8e471bd465446ed82fe32a224cc76f0b5d108e329840382060a7a05eccdf2392223a023cd69017a361c02390f71b861ccc39581b1037214cc203840b0812372c64781951bb21c349788402882b10542988535018303045f044158a6214d42024403808e43dc6e1846d017a361c29a853317b613343c8431987ba408a05ec04721ee370c05e84751b964b2466292e125a600dc11c812d0256040c0b7818d1a6e323c6b48319049e376218cc0290ada0e4c93288111a321e049778795014902f60238319017a00a40158c8f198a093496943198ac615b49568dd883870bac17d8b1a828f012c2c583a2817b4b841ca866f008e43dc6e185310a6a051c5ee84971b3e02f4662814b07ae314205ec1470a6214d429b8bc9008e43dc6e1838311de201c2998be517ba115c05e8499092e203442588110f0204ac0b781c30dca143c2918dca838714c40238af3025614dc29a8d9f01962f242998be521ee370c60c873d0386149c5f886c90632372c2668db525de09ac5478607084620ac39186ed1ad10c660b7818d082a0c620a3c807008e43dc6e18c190a6a149c2998537096a2f144758bdb10822f8c27a8dcb0806051c3f88cc4828f07541c180f5028e02f43d3885d2411210625a853515de1fc4662811913d206c40dc852303251fc689380468cdf14c429a807d974212d45d2404780fa011c2058d86818312d45f7407d9bbe011c6c3807d191e03045fd866f0f230fd46da466f8cde101c6e5466f81064bec6cf837f00660e1429a8533099a370c84c92b11a6e33140f682ad01e6009c0bd81250f221e4c3b4877d007a027c0688070818303046da804707ea361a060cc510182372c5fd814b099a4b8a060c047018101f66ef807d091633122e9c821252501f66ef92b108e2370a023cddf25fa011c01492cd191d011e6ef856f072e203443480470c7a01f42e992f70cdd10569778414880713440ae8db525de10042018d191bb243046474795810636d22e9cddf008e18f42b78397100e20c403e80f50972116a20ac401080634646ec8c8f047e337a03ec5310a6a01f4202c4c521a901f66ef80470c7a4be42b78397101a21a440887810cd619bc03e84051bb21bc46b44405998a372c202816f0255101620a84010633323c6da8083014a0d2c6b4407d8a6614dc26684fd0dde36d46ec92ef080a174c1f98d19191e01f497480a4808f4be46ef856f072e203443488070faa204460c85350a4e14cc6e1838b213234dc97a863f0f2a15bc1be82ad109e03cc338866f0392056494f8293052213f4269833b026a210442287e50fe21e9c900804706312fee39585310a6a1ce429986b92496491c5fd524b8a6214d429984b924954be629a853325f22f6a84fc053213d4bf6249847b25c74b8c66252fb8a6a14dc97d52e1a5c20ef46cf52fb80a60f4c1d952f98a6214cc5f2872b0e721ae42598be8a5ef0ad46b452f5a5623312939c23f24e54bce298853313e62fac27b8bf0a5e31bd40bf89f308aa27e2977c5330a6e4bb604985df07e54bae329829ea5d308ec6b452e78dde27ca972c6e50a494b8e9588dc2a5c314d429b83bb07960ecc0298c508183101c6c340bd817a03043b452df91220e5a839c57f20e54b7629a853325554b6e29a85330a6e0ec41d9855700260fca96cc7330e561c3296bc6530cf946ee06191baa5ab104438652d3806e33ea968c1cf25834b0429d52cf8a6a14cc27a84ff17b52ff629a853317c613cc5fe52cd80563314965c24d225120de41b8808a593124c23e8ddf21ee370a963c7550c06075c962d15906e94b0e3a9912b2583))) (q (q (ReplayFast.packedGroup 6 0x133e122832688bb133422e92548093167c02484cf19ce13446308c2489a3000c65b44cf8b3e1bb42cf84cf0ad201242a083c30a6a2fec1ca880d10d2134467684971741134629a853309a1133e01586ec8093327c6738569191e33ac2a083c30a6a14cc0248c65081e33c4240838f101a21a42678ced092e13345ed44cf8a6a14cc2cf838b213243dc66c84cf0dd9012664f8ce70ad215042cf8c8f19d60f0c60a84130a6214d429385330a6e000c013884117f6201c406876b106221a40248ced09a30e2c84c90f719b2133e9218cfc809303d424b8bdd17b62f141d2845b088a110c26884cf083a106c024864112de2f7c0ec875320fd327e64f8cb78816319264fc59f00060f74612c14b1849323e1fb859f07f631940018cf125de33542a083c317f60fd4673856900560e541fd881118ca1e04040872319c131860198bfb0a820f0c39587390b3e469435c8ba90d4233f25fdcbfb18833104244848b1b2131062398bfb21ee12246be4bfb880e2fec87b84850916374a5fdc48508e637023f8c70b0a4915062cf86ed0a82052c62045418a8233a43cac0eb21fd15061eb88fc8827167c2c185890b0e240c620909f0dda16242c389031882104c2c1915f2446154c3ca82b3055a2fec3f885409207167c0a586ec909f093483947f199d2151e166829d002a4a3a2a0c5350a6e323a209c7390b3e1cac2a086b9082610522a0c5870b12150487b8c608a8315042be90bc8a83213c1e484130b3e1bb42a085470a6203d40158395100e20c422d84b515e5104e2c385890fe21e5487b841318c211bc42747f18b3e122c37644138b0e16242cf90f718c211cc23680030fe2104c4814c8f9a5e032c66c4c618a6a14dc67680cb1b2d310629a85371882032c6124c1982221bb25fdc5350a6e351c0658cdc920714d429b92a691fb14d429b92a491ef131495b488b996e4bbc64f46ed8dda103c0018c61224e011c4458c7f0b0e4abc64a8565192a326c64792b9256232141c187330e5614d42998c750e1643bc63492ef190617245f4905d120623f422a88f691174abc64a8047183214dc29a80cb18ca15949588c8507064ae42388bfb1116323c67cc6a10cd5323e3788c7497f716240f485650f6220242e48c6925de320a5abc1d9202d20260f5856524a11bb6399872b0dda1c3440486ed00062fec5ab4c19a24e326a5fdcbfb1912325437a8c7497f7093401b8cfb17f6378c6478dd297f72fec37786f31ad92fee6e786f11ac52d5e4048003225200dc3998531036206e4299824d048a32241938c69032a31d45ab831118da23be081829f0aa607d2430cdb9099a3712404ccbf0dda33344308cd10dde1ccc39587090006318401a8809197e33340018c61036206e40c98ca911de08f464f80e700f523be298853311de265a430c00318c200d42bf81f31013000c1268c608ddb000c959825118c1000e00183f90dd91c8e11d817f01491bb6001804717f6218439192ef193e15941fe8caf00521bb440483928e47011c5fd886100064bbc64f8cbf1832172c11f856500521bb439188aa998b13f42818be490c32fec00183f710c120262e5823f010200a4404486187ea011c2b292ef198a218468a8d0b06fa4ac46888475219220344348cf90c7a23ca67cd2ef224e347a479c6ef0cd521861fa8047256233e443091271b21218602383f5256233e468785cb047e15941be802911e6218431d8d191b8e11d432490c11a7a0c3c2014d198afe4b6433e4d0f808e16242c391270f292186014837d0b9608fc0f588610f6241743be880719be141486448f383d600dc02385330a6e1fc46e9857f25b219f431d855d10c20fcc3be801911e533e62e581eb0aca33e41be8cdb0fe2370423d863d220e432267cc5cb047e07ac2b28d7d109e33e46c04cc587ea331267cc3830dde18f482e4cc5808e1a846624cdb86fa1234939904d2191331666291271ba5331602392ef224e15946c88d1f00520f2411f85cb1156323e37a8d7098af199c5fa4bfb808e33345fd8567224e378a5fdcc8f008e000c6628bfb0726315a5fdcccd100e4ac46e2838325de346c0f58bfb0a6614dc8938de30c7a1ec42e383f3003220443c0803703de08e44794bfb8a6a14dc2c4858717f533161dd92db0786368a60cc3f5195d1bb637683bf19652f8e408878124ad23ce8328cde91df295c27b8a50852703ec14948eb872e472405248098a6214cc67c449989322022259c02f21f204b222bc3cd1111000e25988f317c6011c60c85652562000c6d588eb19b5000e22b84b311e62f8c60c85c901064ac42038cc50006011c2b285310a6623bc67cc81110161e0443880a50bde05bc9724cc5808e15946bd884f1afa0e048938d910c7a44a41228d53198a342a66dc3832252449c1228dbd1ab6343c31e8cc58de243ba001c01f0052000c6628d7a800700a460c85c9000a000c02385652562101c4278d7d224e364431e905d0de2354a662c58103e9306660c8c8f8052315e85f8d8c9833311462b8c191b72020c1c08c8f100e20443c08037198a04bc0b780a4998b03bc081876903da34e2647c03703ea42fc2b188ef1b19314666d8326988b00bc92d92ba983314d429b804500862fee6d180cb19f12fa611c912897c708e489484b2963708e485a48f3881a115a477c04710830f241c9482ba392) (ReplayFast.packedGroup 6 0x343c99e801508d1418e015849320c54c7632e931ca367172c11f8081236602825d8cbe117614bfe0e992fea5d31cc4394870ca2b31d548ac916aa3d747ac8de4b8da5d22e3297fc1d525fd11960848464a613169c3134bb1a6122ea42578bb0a67b1cdc2ca92ad26014cee39f873d232d3c6e78d847b1e194ce63aa8374a66f1d543125143a286188a75fc3c11d7d4cd60a58eeca667130c51b5331898a47fa997c387070a0f82996d32d065e0d1c4e0532d96ba0cb44ff532b845647ca269c6c902b213f4269507b864e41ec1915329929a257a923c82d248d4c9e4af834d12611c5e2828716929b244c48a833b12994c96199833513a14c8e1a68b5c92270cbc1a38912a643074c0e48914957f0c8c55f531f8bf242aa37bc8790ded4c760878468a637144c38443a780960e9a98cd31906820d1c487531992420cfc49f52f59b8a4bd426384c117492a6625a8a98952f131425c8a96a62f0cd44de49a1a5c6268298ac1ab05b90a4e31f8292a6270ccc59c5311939a2cf419d8b8e858f04d4163530f865e26f2602cc05098a12e45ff530d8b2a0ee256ccae115b613d456c530ba6160f241e78e44a6173f1c1e58e4ea613130425c8ba097c312dc26384bf17c14c1e27b850117454c166bd815ea607006414f53018b2a0ec297ec54f25f9434e1548f7c9ef73e9c77682ad1ef5057e0af90d2a4eb4a9c93a49c586520cfc1a089c4a5ff07244e650d9a1b216541f052fd8aa2186a97dd0c72175280619f834114014be6005800d019d4bde2ec8232a5eb37145f784bf17754bc60a2929f05bd4ba626284c116fd4b965b1811b138d4b8e08c811f136d4b860fd813aa5b720b440052d98b1a16fa967c5590aba186a4c6c98d13160cb4504498d867e0ca44c652cd85b60b640a08208a3af4b348eb8a54a59b13048eb8a42a5931cc4394870aa5774864365833b113e1bea8e9c58d0b7918566cf833b02ae474a308c6150c214ae678e846f1e214ade1a6898ea55b12a4252814307694a9e1c5838709494a7e1c5865d0ac14a26367815d09a549fe2618a42a4eb404c255525b8cc61bea928c51709d933ae2558ceb0949199e5e18bab0cce2b82925c6690975491e1f191bca4870d1c4ca523f8b0215fc7fb52298f161fba909c019002a033a906c14505bd480690692011361483608c811b15e9480608f89ee814f4804053898aa403046408d8a0ea3f70c0c35d49a19342046c5554cdd823233728fbd1f7177e12fc5f951f7898e13045d340c783ba031a675c13f08d1058600c816119d5445e3ab91171085477e25a8bdea3af12f42628a469f7f1bd43788fbe874f162c1d351b582d6059c23451a5828a0b72039c01500e53fe673a8ff307823fe244ac1cd068e22528cbc10908d13f967f28e65077a397a7f2c3cb078a3f928c8c11902a1301660684b51809463645782dea24b44945f984bd18192e365c684bd170545ce37782b6a29f01741045125898a13045f64c578cca315a733ce671cee0efc730511f898a2efa341c683026a41fa027c051009e0b7a877c3c7079a3f9286aca0f1492199452350cd821211aa053c11f1325028e92b90cd19ad00060538001014543261ec805325352886864834106522882864ca1b066a28aa85ed27f02494296334866714b542660ee818ea0f7042c14e429181e60a42839c5530a9e0b349478015054141961209264a08f072c85244278bae109a455c56d11550eb634983ac8e47020439148f38ad623ca81ac02b24e921060148840a04b00a494450178ada0e3a600c4c11801061627b81848cef15a433b46c386c21b0a6efc027208d3766014839697fb4b3c5fe4dcb8ada40d266bc23d19ad371626291f69b870d3c8cb4dbd83b2447a6dcc1d1229d36d61ae907a9b5708fc2af4da38d26484a6cfc33b2419365e0f091909b2b14648b94d8786fa432244cc37d1131220e0f5888290871d5c4214cf580624092024c04919e9115e2b484568abf02042e58226875b157c809801d075a12aa6bdc69b23bd35a62c6858f0e85351e329867a9a7308ac9504d3782ca13aa68dc1b30356064268cc5d707e5344628c84689a1f16541da4cfb80ae0712678cced177a12fc5f84ced898612f45d54ceb825a0642674d127213615dc9144ce78cae0a7a063c537018e071266ec11f13e1336666c811b02322b2266cc9a5023e272266ac329065a26ba600c4bd095e300265bc603017220043ff878b105a22048c680da8c2318442b0489d8eae227264fc5e90e8e1892210c0b90c061082647c1e50ece14fa632c08b046931863ac86b8988f077c8424c258c064b0a0c2c15903092fee0ec9208830b073c0c24bdb9b7a4bbc68f42918c7e0a4233bc3bf2249000e33b90f717b6000c2038dc080072f6c61286770b3e2fec0888003080e32225fdc5410cee125c203859f0dda2fec6128bdb0a6a06c40dc8c89032227a40bc8d6297b7150461286770b3e311c236849709e214d40d881b918c227a40c8811100062f6c26683f51905318623684970a6214d45ed84f717b9311e612867721ee01242cf8c850006311c02891fa988f052c6234bdb8a6a14cc24b846d17b5309620586778b3e19dc3764c15892e2a8a5e2c4af175925be07a80f31a6119de33b8795009119de5fd854107860e6c29885350b3e0f8403e45278ca619da268c653053e)) (q (ReplayFast.packedGroup 6 0x1e9c1108c7684470b9c6748cab01e60bfc0f4836106ca0d7c0218023133622ec1098d8320ee31dc6bb87750f8648cc11c82450446341a4cdc2ff06ca0d7c3d3827d0c6e084c6c142e79a860b9c90f8d270f4e23f617f820f042230dc67a8d828f4f09149378d4e85cf350c1b0836306ca0d7c53582e714e11e4621290c88633009c0bc80a48443063c0bc899a81cb4ae424484731fd501ee18c8d810f4e011c03d93e311fa312a03dc3191b021e9c02385690dda00ac1c9880b10e220443c088072462312c1108daf197e3224072807b1a2a02243c8407b806230640d881b90492064c03d4cbf863236043d380470ad21bb40158393100e20443c0880b10e208846d78031012a020c3c88d15082e092c9b24791863236043d386ed005634cc02384130ad20df40f585cd0ed21ec43c88dc11b36374c0259188844321ac18c8d810f4e1bb401580470ad24bbc1fd83f9197e34546448dcf252236ac1108cdf0bde0cec6b153eb83d602043b45231863236043d380470ad21bb4015839324624e061099188a463374c3d386ed24620ad46b152319ba6370440688690f4e1bb49188046997f4bbc1fd83f91a2a322411f8dce8f4f1e9c6e7824f02611e9e3d383190aee178c0fa8035082d1e9e18c8d8122a2312c01293e30f4e15dc1be92ef07f60fe468a8c891b9e07ac040856d1112201c3b48d33213632fa18cc03b0632011c1ed9380920700ec9c043198076240c18c48fd87760efc47e8d9aa7d3472c44447a78a6a14dc02180450f4d4f9e24b8c9ca03b00e480e53e581d609fa9f1c3bb0a6a14dc1e683c1008e4f5c6cd4d3381ea03cc6994dc18c7e18f4699cd3325ba37029f0c1df03254f7e05b893ca7bb1a3c25253db8c6e1b029ecc1dd015206529ebc59107614f569b38508a7a735846a8848f194d4f4608c8af2a79f0c0c62353cd85c242b269bc64f0ca234da9e5c16b0dc20c92453c8a710060dca9e4c68f20791e9628287a50e2d117e22f86932559464e0b591928dbb14ac2948be48db31b6436e8560a04700e481153c78a5e14a45e453c584de453a059c03501654f0e9da817b1046212c28453c180524ed440e8392a75f0f949d793b8a77f1d841e9c68f0d7101de02983d300ed4ef629585290a32147c5d953b58a5e14ac9da53bb891a4ee629585290dde141a9dbc83b10310f96297852b0b920f9291ec52f0a5a48f29dac08307cd4ece0bd8508a7630f9c9d7c813108d056e02283a0810f21ac043822902b61da28c7c523231d4eb62e483eaa5a3180c28092d08c0f030c30353aba2be153c8c1511783b6445a03ac03100a201d29d3c6730cea18427b4c3630d221d0a2dac7552711017602e93a68b6316d42d885609ecf3d9c7b483c71c394ea60348932a74f16741da53a5947228343328a36a7471a5c25545c18aae15442e0524b8cae0a6a333c6670cc62b5c3328ba88cc7198c92546558cb219543a144ad8d261d0c32c84aca743164c105464d8c9e19343a1539f8afe19f29cec2fb0eaa4e4a9cdc1d722f144e60619138a73307ec44b53978d1a1a2c2b0516183ae45829cad29720824a4a9c9c1d700d245868b080daa71f16cc9c753918daa1b443978c610cea33ac1d59088a71f16dc84447098eb21c229c6c3d724ed4e2e34784aa8a1b124482593670a194e2630280b709a94e1e2ba9022a70b153c2a992ad19d611a400a83b4a7070ec498085998b321d0a9c0c58120454dfe2d592c6a36346c416f405780ae0eca9bec33506822cea9bdc1d706e54db60eb8755196e0dca984c74d2611181e30391bd26da097a9bcc65108c54dde9ba8a0d14460d0451c5375a6ea2b141a28ae0a6eb0cf41a58b6ea6e7180c9a853718a9e155c2fd528394124a0c50b518f8bf21c3a1b8c3410e96463c1b8518d828a35ec822914f23194dbe2da85b121114db641687d0a313000c023436f8eaa46241b7536b8b220f642df52d18ea64b42996c38726d54c46996931097231d4c3a48b909397140427989caa65f16ac31148418ad22102812c56d20494c860e89320a47f15ec91f51998c0e46628d2c69b2349453e2ce914e9b4704fc6d1485d8a5e21723eec1ed0fb9431611e90c495d70d7457551718a4645c286cd32f21b14d162148d0e8c5718ac9a2536b8b2a15825f1cbe30725101601893648183300420280c0a4ff49fc51752f1948612d451f421b84361ed43fe5111a5e241123ddc7bb043916362c6861a8f6f1edc3cd48a991524444244846f1e3d477e8ef8beca6d32dfc4e484f716f94d9e424880aa6cb15ec0f95363818636d22cbc597040d477e25e91dea6c30bac58e51458ea64514312535f82f241928aad15526714d762c6935b8aee16fa9acca23113a28ca9abcdf50422379a7a8c4f10e19385e7a88e750422385a7a8c215041e3d4279fce411e7e084c7e051d38aee474a9aace331e773cec1098fa2a6a71654214861aa6a345548b44df19be20efc6fa4ffb879a0f047fd53378b5a16ac5f95155a2aa4cda926c089249939b624684751cd94d3e0f1837aa69b084c767534b9dde3bec23d8ef2a127165c8494fb9a696124c23e8fb8a6973ed423f8faca693145c0b65347a68e380c703847b1c1d4d1e9a3849308fa39b29a3ce6108fe39621f4c81d07d14d162c693438ae216fa9a0c4bd16c54b063a992c0a67f11bc2438e6ca67b) (ReplayFast.packedGroup 6 0x2b0289ac5a90c4d443e05c8908a1271d4c30191350a35402605c91609fd3180c8aa4f6f83a60bec46f4d63888e0a0a5a0c1d7267124360eb937292170cbc9bd490985f64e4a0edc60303b64d4245cc72711711be63a385e90df1241e0e8806902a1241631b85bc8c27184c13549018b5223fe0ed860311bd23ee5de89db09fa2eca47cc7370e521ae222ccba316822eac5d08459164523d6281889c91e3004436d86df0b6123b601288aa91cf13ec28285011815239619d8ad291c7073c0e681cb12b523864708341067e27ca470caf9068e26aa46fc7552589232e4658e45078e3f1a465c3c1077e393a464c56f072922f60ec9008917306ac84248b7a33a225a3c6c3cd1edd1bde34882dc8aab0cb41b9442f83a64ce21c5c5690cee161c883438985ea0c0425d43878676443a1c2c0b1032d005e37b8852802322e41c3838b0022129c0d58017254e1c9c29f85550712241a171c7630a7d04a617192e0803711cc7f44011802e1e3421788f90022483c45e4011885e22dc00b801b070a00441c588ed0252046c8058f0d117f11b4785442f885e48ca45ec8fb098223b200bc017117312f4849478d8a7248cc93740178f1a10bc00b855511c1005e00b88f5098e232a00bc4c111f6005c45c478d91e248cc47c85550982241a277c74b22c110be22084af096e237a1c4c4c123f9005e1c392a70e6e0e241c584a7037606cc39784ef11920d6c340855523b64a0494688e308861e3400b89071202243448588bf0a521b2443288591ac5005e0e48387071210bc1ad84c505de23fc4738905121214ac0ac86030d921a0c43180c30ff2005c45e48e391c6131447252818aaa110494092b8a3b714748ed91fca573237c26388f4a51b155426184c7120d4a062aa84c1097e2392470d26f11f223b425f844111c149be25e88eca4db074491bc0690e7922e628f88b8a46712bc8fed09311e1232e22088de802f4a0400b48c9870e0e2c2aa91fd11961304464471390b21fdc38951db8aaa130425e851d120d44de364874b0df5444e04d8af6a02b06e43a14e6b8c660a0a671c69105b12fee0b18320938b338c4e248e98882149245fc6050c0623a45fd88be91bb15b411f85eb209a222246dc72f0e4a1af246cd3152109235e0e982fb26712356222828290b71cbc385471390b61c4c6b148cf83b2405429d48cd8c0a451200bc01704de444a459c74d116522d605c8b04916702e430185a9226d20be16a820a8ab707648a240178ab6005a3c6c78d120e1d4c485478d8e9a1d3c482437b83be0dea2adc26d2225005e93680168aab1a3c953401797f6233c46d8603116602e400b88dd0e8e48cc45a88d903a2135422088cc802f0e241c5801723b6235a00bc017116648cc46d8bfb119e02e446a88d90aaa45ec417878d03a2036a2aac8db0aaa156c1c5851d088223342df85ab1cde133473548d5a46e235c0ec80db0f12215c89584f311a948de1c4838b23b71b5428b84e697f7186491b48b58172076406d878910ae44ac5fd91ef09e2235c8ed88b4a4db09c48895237870e0e24066842ea46701a445951db82ca476a849c4c5096a424c47a868f11d9424e25a92a711d91c46066871082830c0c348836305b60b640df814121261d0a918c65908c5338e1a38cd2938b334c4e28ce2a42f1b54234520d89862832903c74309c2349a8ecc4c7098a2b6a897c503039e44ba8eac09107e517461c383ab24da12a22e7c5cf0ba21d0a8e5c3ab22231a6c88851c98ca219f28dfc7590d812ffe25e8bfea33f194423451978e6e1ca436051438ce619d42b043698eca0da2891d1231dfa121c78351238912122c7e550ab869a2cfa7efc68f0d360c2a7dcc75f2519374e78984831e19373e24484871e5137066c38029239536be1dc855707e512a634784a89b373c3c2458ff49b1300c40384461870e0eac09f84a908c21582113c253229d001e188800704510286014808101421dec3c0886b1022089c2a183929b0700ac24791229b0322bc8284d77845609aa6b1c1cf09ee14ea491c06f00d2248a6a7c69b2419135e26b931c88b30cd414391e5240e476212bc04507061dac3b484591939032e12b80ca9a8709148944d33884a0172693c65508d1345631b85c29a0f10941da4cf78aa2157433e4cd399a6271499289ba99d315742344cbf8a6a46fa655d0df216a105a644c6570541066e133820881bb07740c940d781ae066c06e4c778172485a625c0b923aa1082623c6d7215530de3b281e32109305e2a785590cf929c63b28c4694d7450c895499b9fbe08fc7b248fd8eca4f3a45dc0cd0caa465a3ecc7b504311f06291870e8f4f148c0cb473d83f602dc3028897233a036a147c63f06220a3a1b5c7310e7a1ca46b4908286d30c0c34886c086ab0bd403481d10232467c82342e79f724d2a15dc5570aba0a7c966428da392000213ec56d0ad215bc802427b8aae15442de4257a08a2c7a111cd7b229e46920d7c69105b503e656f818e81ef487c69381af182e0bfc1b0835506c60d941af922b1a860aec1118c7704f6093c12287a71a9e36246838b0f0546335c1b4836b04ae09543e087d9051a0a3c07c80f70c8e190c83f427ba45623f46a14223849a33da110c27d089609ea0d7c1af243e349a0d7c36506be088c61b923705ce353c6748cab06c206bc0db8365049a)))) (q (q (q (ReplayFast.packedGroup 6 0xffe2bf8249848a07c204fc249043e2f6c64d809f1846317204fc1791832009c04190bf1b22440c44c88110f02027a1c5c2450261012600481f71ae2194c9c780091ae2488c3a08c348013306429a853311ce4aac44586ed056a012463a82491a0a07ac0044249849242e2004c5330a6a306447392ab11161bb415a804918ea09446b68d5f08fe03d431e8383008e159c209840110121ebc403838b186a008c2a088990012354c04483ff1ab50e2e29985351832239c955888b0dda0ad46af847f0c7a0e0c02390bf22be354c2a7838b213e355a024c5330a6a306447392ab11161bb415a8d5f08fe03d431e8383008e159c2098027009234140f5808108021ec43d688070eea150461a90bf2552354c6c38d6c8803115403d85cb0b9a35b42008d5a809314cc29a8c1911ce4aac44586ed056a012485f8d52809314cc29a8c1911ce4aac44586ed056a4bbc6ad8083004e357c0238567206a012461a8c23848a22c2024c5330a6a306447392ab1116011c2a088070a6614d40fb8c1911ce4aac44586ed056a357c07a83830ed207a402482cd04c2446a473c2091a4a0ad4650488b8aee07d40059249006a04c48a88c19217e30ec44582b51abe30d46a98c751aae4a941c180f508fe15bc0228395100e4fac1228d04911715dc0fa800b249204c411c9151183242fc61d8ca9184632bc6598cbb0ade11ec1e08395101621c444592af1999222e2b786f11b964a1444541f798a207dc6a68d41056a4b4c65144cf803208d20fbcc510412348c3298739037e239c8c481f905ba0a74007829b0afe07dc39981b9099d239e628912719464544473420998a2082415582a925e633848938ca2a5e730646684ce18dda15cc35a8285037e1ce4098830b061a0b7c13c910a8413314497982ad1a8235c49118c3504121d069c08046841343dc6af857f0d6a42fc09881f51aa6002c23e92491aae15fc0fa800b244630d487b8d5f0e821ccc39593ed061a3384136936f04114fb61e28aa2a61f1154203807aa5e732a4969d0e70dd93146969912718a20a941518ca898a331442bb81f5001e4b4c39981b903e2091419392eb224e34941578ca0a5a7314496982b30562439c65452d580160822969cc5121ce33441578d7098a31bb415982af18a246246b84c518dda0abc1598d710dda0a9415781f905c234942bf8739037e0b7439981b90ca60a7414d800f18a1498611f80bc88bb204c418845c85df412c40387d50c7e0a442b7904b101a0bbc9304c3b987600ac0128c22987732bc0118c3aa49314d429b859107712a8e24b907924922a8a2c9c5930b7d30668738c189b0705ec6c152a5986a0f046ab52a3878614d429b8d75079e4a9461d50b78056049485b8390a0f3125c8334d7d8ce21524813491b9242246c27a891c998b4c3c4f04bfd8ad200ac1cb49f9849e42d222ac72b08aa13c439992af0e1927de298853501821ad44738ca3029e308a473c14b029a30ba22ac45511ce2ff497948e78a6214cc47389f709e613e44ff49f78a6614c447389f909fe27da5fec4550a6214cc5fe92a313d92ff629885331989294605c86030bd241e2520c4430505218652484f51481133627f84f314a1115696a8455096a2ff222ac1b909e206c40ca80b10a6214cc4308455099a102c1fd8d5327da356a22ac5310a6a14cc5258a4f08aa290a266d2d510c24fc4399853106960ce46be84cd09f24fcc5a692ef23e535f6298853315f9218696a84f1036206e40c992b1032a02c42988d5f27ea102c1fd84111afa218437a8bf1091a4b4c6e353f58a6214cc5278c0b06962bf29f9c531037213c40d881950162290c6ad834b15e54fc629885350a66300c605845517e14fbe4b884ff13014b5627881b103720654399872b25a94fb6266847517c91f9e35c80c08a83010c0228540825304a48cc882d0fcd4f8e005854f0769483e28f920e9177186429b836511754c3e98789c6a0d3003483453cf897a131454953a7a29e35ea934d269027e129a9cdc5730d6a149a8d7c09b235d4e5e34786bc9e1b402c78653938ea6189a9c8c0b722594e3e35a8b0c81bb14640b280dca6f715cc33e5287a50e1ae42d885710bf54bc697884bd095e292a67dc05b19f54dce2db85b30ac1462e04d918a8467024c2ef8232a6df07e487a859323111fb63f687e5058d4d2e1a191a0a1cb19448da90e4a25b07648965269894a35ec349829c874749a41d153098daa1c2a839d07303e945060e8806b22824c22998c0392381450e90e92ea8b3316542cc40118022450a36cc0110db103e600880f895bf004456f532580224e3a98ac01127214b86008936ea58b00449cb519b8022466a95cc011274d16c600885b08c23004430846178022185a304c0110c11428600890a0a1130044844501180224042809c01120250076008801c8ac300442b052a7866a479247bc8f709754a3632c84d908d51f76079863f0fb940560db901492171a7499849018e96242a17ec2fd12011c4e27b8712938b0d9c4e241418eca0502147c2ab051d0dae39f836a88bf156422f45b583ae16d2940c0b92735494636a9250a4df00c40f94b918eae2e42064c01101911a0e1ad86828e2f072438b523386524c928fed08f112d22f63a988bca2971d748a551db839e1f5a8cec1650a324f628b0c02919bd45560588ac183be) (ReplayFast.packedGroup 6 0x378c120823b1ebd378e7d2823f1eb5371e693878d047e32ea6d7cd27197609044654da78e5e1bb26d1cd4f00ba35ea6c8c15f260a01746a7475b8eb61c2a4e8c33d06920d2c4e84d8d83a2247267dc69505b5338667d8ce09b0313145794d758d2a0b7a230c08f04690eb61d684611b451b6e36f86db26e535c635b90829adb2a5c54e4d6999a23c8a394c7370e521af26afc591274506f639d81bd0955355e3978d569ab74b1435c4d578bc21a526a9c1c5020e2c726a6cd812089350632690ba91331d9444c4d3d8032033a02cc0590409082e02a820a9a4f349c6f883cd1d7d34c63ac86c2994707bc0f8800b194534be2068c8e9a5717341054d279d6a3ae41e38dee9a4b0b542684d23833249a268fc48f08e932fe23a849320011a5e65f86970ac1342e2ae82349a0b33fc5bd84b516fd33fe25e84af170d33f69f784f309ea25e267dd0d1029a3792673c10921d933868688dea97df2fbc5fb850313e127f650184ff13f93346244848b090a3fc234cc6991e1e382c1e08f148d331a641e683bf1c091a6670183c71e111a5634c86950ac132a62ed84d099431ab435984d08d53195c33c44a3829e328202dc05b09451a9665486a90d4a3f72666cccd1f8e0f0c7e24ccd877a0f247e64cbb9ff243bc72f83bf1cc91e367b38cbb0f1a387a65dc3bf07823882659cba5260e2752657d2c50d75321604d89c69197232c6428fc499533e9c3508fa29947153c105482f8b3620ba650c14d1c01326e99a8e32992b1d643854adf84162b7c80881c498ff325463f89c6992b0d141a189e0991316247a14c859f9a0f347234297852e1582641c64d0ac131fe1a78b6e98f7003c58e4c758afa4722636cc6d0236047c4874c6d926e046448c4c69a1ba495a2c7d2eb053604f42c74c5da3b212ea2ddc22d0bc1163e37b82dd0b1e16ea628d013094d31069db84c8987720ec2644c35a4ae4fac3bd4b1d8cae0a7253dca7b16ea4d8c58e44e589ca2932617c62d25b129362ed83f289c7138c80a421b84360dd2258ca4d147212c452b44ed8db213b2614c6d502d923c61b088f109a1307e28184f513b1128e25191a2983347ac8f74bdba5424c722b8c6310ae24daa250c4a109b2136c5e2c4d100064d1257dc75d22e9115628284548193032413549f7848a08ce130823280b3016402a81c492df46942334291855a0a42489c0190259239e017853288eb239c23a8f1f091a3c2a23ac47508ee3c4a473cf1b1e45226634891fa911702e430184d4908b077c88e47f18d1e1b023f3c3d70955000e0018cfa8e8b000c84e4599800616623a1c0032495173e00185ce8e83000c90347398006349a399c003191111960018464895b000c256472b8006339a32ac0030ca91936001864c8ddb000c9c146c380063da235bc0031ad119be00186c28caf000c32b4109800604222e6c00321e9150600186b68a6f000c8504535800640fa299c003206d14c6001903089a3000c3a141c58006071222ac74524b5105600186552199104e96286bc87a7000c67d83b483731d8c1e940038006454400192230dda1cac39c86b903720e346208414873b07ec3034307897a2bea0dcd30f037108262ac85530b7d06e6104872b0a6214d439c87e7041206e400185310a6a14dc8648d7507be19bc18384c317b90c1e298853709620e745e442498b161ec2104d223000506fe2a985bc837331040dc8d9119a211bc9588dc6837331042438471108a32ba0d8caf300f712d45774047897a2f12004c5f90505000e00180090e5614c429a87390d7a0302001d127000627dc02340038012000c1098211185d012612690b8806b18f4404400980121154206807a80130c1c60c90bf187600d437680470e561ce40d886b921ee15fc8c4922103e2002c006800f047201240dc896f048a06fc1248489001214d42998537072242dc104880702f236bc3b58c1f18fe4f9c64242499a56363463d8d0b02f24992104c0090ad20e4485b8807101605e44358871192a31a48628c82837f084c61a41b98afe1ccc0dc92eb04920c9a0d8c1bf006a1ccc0dc8739036215fc8c49221061607c40fc800f09a20b7a0d8c3070362306410440498092011a183c455081e01ea104c1b9031e115403d87330e5614c429987f0817b255c4898968806b15dc60c845500f61ccc3958531036206e4299813103ea002c0078035255e09140c78327017a1ad43f840bd817a07de8bf8271221502f60d881b9031e115403d87330e5614c429987f1037e1ce497582df060e09e42de809f8ab219ea024c3bb07924a8a004c2090012012487b92dd1a7901260048209009234f46988d25244615fc614874118320824650802301ea0e0c85f813103ea34ac11c800b006a49246368d2f02f201140fb824519fd01260048c190e6606e4024809f064e02f48a88577217e04c40fa8c3b0472002c007803524924bac6d38cd11b8e326c68f8c5d1b220dfc02280f502f207de9f5877b22c102f639981b9013e0c9c024800903ee42fc376802702f202f40238c190802371c68f8c5d1b22440c1c180f503d602042a09153113102f660c9223217e22c49548d1f1b22440c11c80bd1bc507de00481f7244622c41268c9a83ef1ccc0dc809f064e002402381f70802326c62e803520e6084c67e44018afe450a04fc04900120e2c02386ed013e)) (q (ReplayFast.packedGroup 6 0x4d8a9b4c10705394d8e46a90ad1ac54d8676d8e81047e3c1272ac3cf1ca94d5e22285c2a69f16449ad4f2b9e563bbc2458fb4a66b1adc2b046958d2a0b72999c619019a09aa749c9630136276a732ce6526ae08541078e92a62b110c97a4f479e8e3ec245cc4a51172129a987c57722154bbe2b4856d1f814b76012802b1bfd3cae24384891df53ab64b792269d133d7470c82131e5539967558deb04263a226f1cde31cca3ab2901c16d0005435e01c938698770a0c61d8220a16f17a45de4ce180d207444594c3b81c209aa5fbc80d0d4230ea558cbb9097e2fb24bbcfc3090e3eca46ac8d508864bba46ad0b723ae42dc46a84bb12ee13145814977a16e0e2446a8bf70975235646a90b72249235685b838917ee2ac4977920311aa4d3c1bd90b919c242dc86b84bd19ba25dc6ff520395624bbc095837b11a92ac65588bf78b5204c489492dc95634bbc46a8bf7225207bc85c81f1001a338442285510af608d4558823f24052fde98784bd216e04ac0f8857b17ee33742f48ef8a61f42dc60885e903e244a42bd9202a5ef099497b4aa585ea0bec1758aa4857745fc00a82ba8be32c7c2f8938aa5ab1ac435592d4a5e713f44bf52efa16e4bd296ece3f02963bda85bd163216d166e8228b1f094a129c2cd85f0a5b30f2c1de8e36a5ab14dc326937aa5a70d7c1b28220a56f17a431152b1844608148a7820702864e8a955c09b0309484671e86ef1c8142de09886bea143041c14f4b5fa42206649e54a4186660d345af47cf8f9e44f40758a408f9f03ac3e7500b957a0cbc5834f0d8db60c8a470c8e1216e2b2245fd0a116de0d344e347cf861a00c4038804d21fe0914911915111f209ac03c84430501096605b81fb04b21f3c3cd401ba016006c24288be8037402c00d8f0ca4971acc326924a9ad31e2c8034cd19ad233422fdc55d0bf542861a0833f13c10ede85083b6a54b2e9444e8b62a5472cf419a8b8ea50717e42fa8282a4ff04d45965269805e06240c38744a4cb2cc4547839d179149865c785e9144d496e25e8b7093eb12bc4fa524b8dc6328287bc7530e8e2fc2850d0b30b313cde0d990f69aaf1cdc6ab4d1f853e4b3c3954107820e4282298c531025932fe39d872d0d81124679b8f5288eb32fc23a84911a3d492634886b88d771cec39686baa3bf28dc2d48a3497ff2ffc8ef52438e021b54526841689c7138c818523ba01e194c784c10b020e3c2414d5233897616b42d48adc8bb7401c83692048baf175c2ed854104f5485e17d8ac8a40f2b5c08c89d4a3ff00c4867915f0afe1afa8fdd2cf0c9932a62eb8ca899d333a41f94d19949a346436151f18b9631a28f5c1dd223947666988304a3970b7c18251c98e02440a8d1c34f06862b4a183c4af060d46363cc89068c531b0c18240778c5201da37ec71b0df932be3ac8caea027404c511518b8ec61ae28c4d0ed11510bbe24982eea2eb136c234515389be105a8a4c5570aa216fa8a3c2fb1a092ffe2578bfea227140427f89e0a21b1bc48d951038e5e1c9435c41bf8ab206fa59cc347167127a64f684b513d117ee2a985faa1f3003c87c4dd39ba6030280fc74b201112662b484989107220c80f923a893312641ca50f78356063a177c2ad05dd3c2e1a1918a93a31b4490b498d9e1626324cbc9d1132d3c2e19e8f0aa1eb1d548a450efa64a4c5286ec02924c123be01b88ee9e2b196c78a45cd83f217322e8c5d127151e960e487a491bb00949f4454b8b96237212bc54b04ad021e0f58086a1a31d348a34fad8686444a6e9d1cb1af50a5e34d918c82cf059c14b4d69890235a2668ccd11ba53bce7798eef08e63eb2866d2a1255535a62438d689de711bc2448ef2a193055c8f850c585f60bd456650bb8ed2201c1ca4d1f88f2347c7f650b7970a0d344e450ab8cba46d445742f3878a3ea2174d36105d20bcc5564297852e0c9a850c10b038931ee63d81f499ab428466a8acd06662cf266accd5067e2af2850c9cd19aa270284fc341067e27fa84ecbf1169a0cbc5bf4325896e27d214bc22d052e0c92472c8e51569420e91990aaa0e7445c662834720030cb45a34f379daa0ab479b4cbfa00232fc8868474a07f269c562834715c1116622c8ad6a063042439c40178e92005c29d40e9898612f45ca40df81d2037c0e246978d2e13424c5ca171316282a515ca212505265e4cb92b71455292e8188a269463292c5185037a4fe12f425f8a32a06b0e6c8cc4ff98c9a2c324c5c3471315292e7fc84b7149540c69218a56a02728e41a38990932f0d0419f89969ff3130c5184ff19fe2393c1078f449fe308541088e12946328cc25a8a309217242c99991fe91e307e410385cd85fe1732357c7610c5a1abc4784f69a74e353a527c4f9149d3d9e7e38f5f9c8a084c7a04f479e7a084c71a49cb93964da27a1c9d1134a0d144da4f23866e269278dc46711513c5618f810b05413c2e1958343134521b61938167163a0c8a2d7c50313a912b62b4886d0b5d01de25693a30ac100ce01980769e130d840e24c1f80221c2a47dc8fb183e4c1c4f04ebf84263cb274dc23f1ec53a660f881ef0a9e4b52732ce99047a3a9270fc30105f62db26d3c7610d721cec6d34d5386c20c6c6a94da78ec21ae49df8da69c0b090411e8e051bd2084c7434e05848208f474d4df19e8e39441098fda9bc7) (ReplayFast.packedGroup 6 0x4cdc71550a5867e283a331c663214a285a17ecb63174a2ea45d382fd172934969508fb90a49342e387860b269115f62be9022813f153c04f431b84d23492047c08f0636342c8504107820e477a9c0c2ad1fb94da613e93691fea15ac7f953698aca159c7fb53139cf20ad47064f439e863c427ded313138d3d0e15a8ff6932f15ac2f7904d2095262e4cb898a943b0cf41a489c693173d0c4c549bd943a3ef44f083391379287650e8a38a3bf4da49678b1c94b3477c2d68a589437336c7ee498f94360ccc4c75301a2ee09ac99993009d7f3afc70d4f259fb63c9415a9004937726ec5054cf98ace33e22a0c5410b854c9e9938982a4d349a487d4f7f9f963dfc1568efca69b4d344a34949929207ec496537d83a2451a9bdce8b1d614dae1f78560a62f3dac0408eba9bcb00a46f24d239af6348a8d1c569071d3d0e8d18f42963b4c5c58e51eb9da20ab479a4ecd85560ad47664fbf8b9e3efa745cded04263a2a89dcaf519c22b8a7f0c37d06fe3f825e7c5290a5a14bc5e74b53895e2d4a57ed36b236a2c1c27c8afc94a31d1c5284b3f8ea644ea510cb3f144113963b187f0815302a48f54091812213929b7c753235941ce1b390728b1f194c2c743ad8aa60eb2899c1cb22650e8e1bf83a298f7487c63d47dd855a1f7260fc759183d4dae9518af2880b101446a52f7a5ee0a6a994c65b02fe05f473f518d881a065a7bdc349069a2922791c24f050539a650789ab069e2be26c0c09b135d26ee1a4898d066226ea59fc33d06620d2c59f465b9dda3e840bd8ea4899f133c1a4833f144d133e4ca833d1399040e08186790cb60a6214dc4cf09a1042e14e829b0216438a505c98d156a3c8c5054cfda6c6360234bc7270d2d11de23b8e68854b0a947bd4955853a059c14d4533806e14ca4a6c10705312486994894d12aa0cb449049d78eaa0dd448487fd03464632192c32526d612d44eb4a0399fa280a947c00f0ab34a2c2ac928ea6471a3c93a4073801e01ca98bc361053138ae5d385a9175135b61df8e2a820304040cb4a9991ee270e4e184c518212a5e6b68a97153140fe00590ce97df0c0c9824a418e364512501cbef12e5270e5208a03066a270a608d03f06664c8a5f7c98509f225fa4fecbef13fa14042828c109b03360425d4d3d801a07d2456c8ad0a6634f40974d5b8256448a0cac7631ab50406096810103292e8e5d18baa841b0b341065215956e2b1419689a688eb2b2459d833313910b7e47088e50cb211d207fd2b5024e03fc16f5083836a06b40c7501588560f82736c913025a404408182de863f0b3c168831f202a0712662c969173e33845e04b47a42a2d1c98b89e0968f0d341998b46967333147368b39061e0cec6624cd396d62f041a389dc938b2f0c1a689de91cb239466989c521050c96261832491cb27144728cd2840b08148169114875f0ebc6bd534d83f624aa993c50313114c5619489bca5df09dc18650cda19a22ba399c1070e6547ee1af826d23f50dbe07b83cb079231320c4c60506dd061e0c4818703894b666a78f152089244e0068912987b0f2c1de8c3ca3e7020446e465b8cb647ca18fc1c5063e4282762c1791d8910b614c87430536041c21692cea0034ccc14040c981920a02736d00116dd02f60378069017911de7368e5908ee3982951caf909ea2bc293cd37d170a0ca45a851b589e613fc5804b5da36a4a8c1a0832916b92e8e27a8ba2a4b301a44b05227a08a03028dad00b15991966950931d06460c8432c91b4a40716a431151af8b5241f22e6d2590b993c5678a931c8807065c87084029e2b4a8445745cd840e016478a85cca28f0d749ef4b17a63a34e44574a7794ee07ec58b503f93fe0cd44e0502b960e26bc19d8abc8d2f1cbc39b873b0d2d3c26784829ca02709dc03c4ffba6662c7c3884bdb97b6489a7dfc5990ac1387e70f85ea9853081c2e686d703f20bfc103820500b21734009801518513ef619b834f168d399e7338ffb1fce0f1c7fa44cf8bba0c7426787329dc73b341088ee694973b8c52543b7876e004c00a92029dc73b8c5c7834f13993b8e1a2834313fd3a4e0ec91ae990b32148d08e9285670884317826a854b0a9415982a71dc50a9678382a51f0d3cfe3298ce29d733ae46fa83c91bdd3ae61e583cf1d7131fe63f9012819f005406781068327064c207818e9a9330b41098d48990b32144ab4c898b0e322262ccfbf1f861bcc7de4b0f85f60bac58746e3863a1b8a50ec99106762872619cc3318b21bc46294915a6324c9c48a48bf917e40fa770c02924f13a262e592789c3f41341c94be1806e40aa4bbc2ab056a3b82360c6330c6e1b0446a827117c24ac44bb8bb097c31d848cb90cb0d8623c24bbc6c10c6e23541f08271229d1b064bb8be10ec218dc360919721961b0c46a82790386387c22684bf1631387e13c868f228d25de31b861d12ed2f8631b861d262a25dc22688d504f209c41728e1f04462f824bbc8d51e8e3cfc4bb84891dee4d346ff497791aa4b647a38f3f090e091412691271d1239944bb854b1c853cfe11c92d9048a3d1c74492ef071e202c438927b1e7d4b6696c8fb1079e38d296cc3c9079638fa179cce3154901f696c82f31c69011e023807ca6d70c944ed5365806e4d9252cc5ab14b14d8e26084ba96430bec59046e38bba1b8a46ac8d50892))) (q (q (ReplayFast.packedGroup 6 0x3e3c7ccd11f17713e3e7c784c523e93e3e68a843701ce03ac1398b99177629fc868887b211e46ec7c791389f2b42dc5dc4f8f83f23e1e11e920c9e5320b481a93049e4f04c48b186b89463242c3478a3094af181412f44e3957a08e44e0811909c642e411c917d03de07c4894800d0aa208d49b044e393820d2455e41718e9a44d2078d10518c10106040856d06fa172c0ba8171004222ac70f888911ba1d1c40380d310d636ac3028627110a069c078804127d506de0db84e2875b15741d646a9a3c21aa22ecc38314ad16362ec858c9e3f15b482d4f1983a64fc2168c4fb229906563ae819483371cdc168405580aa066a1ecc3d927e93c4e1c08fe09e0f07649b74efb8ae64b5215dc2bb2059163e2b9858e9c3f15b470f486d86c221b2271c1a909c506f637f924280ef06f403b4edf84f247ea754d1b525453a1628c9154832b1b5498d41438952050c34793dd255a4a6c9c28c170329196e994865b1d5205e477a4e0f81b641b49c9476d947617a45e6474f8eda1d3c3a88b688edb2eec3ab8b6c8bc3432c8cb85e0811b3a1404681311e4d02360468e0f1e0e1db2742d0bf1e26023470783cb255e3ca42b68239048a093476f8efb1d093c1e76b8edf00924abc79490bf1e26023470783cb0ada3a1411f8efb9f2a3c1a76bc24504c1333e40480870d8e41fa62cc8130a4a132c9d640a187b6240a046d1511e4e333c01891091e52316407580a124de42d413f82830aa2154c7898253227a0eec1eb80491e323a14812880710d61dac6d58edf011a098476b906720f2084424a8f1f1df60ddc67340a1a2a23c9c01891091e52159411c8245049a3c1c76f8e8501423e3c7c38f95a66a3baa050c24d1d0a091476f8f0704724544793803122123ca42b283dd07ae3c4c78c9335014240927c7c031209e014c78c91511e4e0efc7c34c598062442479491511e4e159430e93f307763e3c7898c5911613e4e43591569f1f0f749f94f8792063c4a62cc239048a093476f93350b96387a3b6c2131dad0b6e022876d1939082e0dd82db0415015e8bb933300ae4c0255ac50325e5295e0f69262949f1b0413f42b385660a0a515cc591f4e3e843778fa4899b13345278a5685171b3414591cc94434f2c4728a178a32065a475c02911d517be2b685ee88c33194230818e865728845158ad3142e0cac5614a2b8dca28ac19c834515693df64b991a112b1040e0b1810306413d6648186c088ff3fac7fb847f1e211636132858c8caf4e0c788431f8cae0c7a79cc081004e03cc0bc93eb24bd3a8e2e5905f24f538c631b8b1d8aee164a168c72705a22c723dec06f03a61d542d5821a83e705e44c8418b8d82170a045c7bd1b550146028808b02623e62045c08b1efa014445882151c610146028824d1d4501467c381f31c62014406891511f3200c411c92a9217e457c7cd8f8f0ac600a49ff818a9dd70e4c050c0a5101501460f98e3122a23e64018823901163df410890bf1e723e3c9d58051048a094c8278f59077602820c5c18b072534ee077812e83e709140f949f7a07e45fa0f9cf59004208e47c3824f1f3642fc7c7856d014a202c22b83931f3215dc31b81f2904b164441241f387760f042df85911f25062e40580a5048a3d62059d0b50d81022e957808b1c6202cc85f83cb1f1d02ce0c58f9b0166439c7cc8565011638c40128889101644a49658f870472091475180a51eb102ce0598f86831742fc7c740b380923bac0458e311f363a8c1208179217e3e3c2b6882b010602047ca8f59048a27dc0988f3904263e62045cf9b1a7600c47c39401047208f412081f322523d6475185510116319407180b302c64f840c58744a7c34f843e754019f3645447cc85651f0e42fc7c788b1048a09347ac8ea30052029440580eb09663bac2448bfca7ff0eec1df92771f254ff642287ce8f7f0eec89e40a581021efc3be88712522029419d92849ee3172c2e48f70a7f722bc6a74de5872622246f25335805600a474250d3806e47024bbc97721a63bea42dc72710b5032612280c899071c14380864d2669027e04f857f19054fe6387870d013e15fc84453f788664bb29b3d367072d08be11a822f0aae17641b2853699bf337c43b92848b6316c48814a898c06181454452a581d623525d1d2a517462e9218fc31f1e11151e2a9854f0a8d4fd6075803124ed00d61c18034a29b05648a6503189b240c29f9c44b00f14fc617d8374932b0c0c11149938e8e222a4c8c995132212fc4c949958882265425e8992a7df00dc0f1835f0a614fb61ea85c2a5370f5494d53e986061f3a9f3c2d90ca61582992d3251929455e2e5822885e70bcc1c4482b805220ac8ab45c18b82110c13d53df80f22352683c59107aa341a2f7c6f50bdd2f6e4b3809b13bd25be4b78bda84c3098482a424b849645f2731c3cb077a398a43ed0df082d20fe41f887c9d373a6c7ed53b79be24dec11f93a79d7e3d8a906c23f26f5304e2d58c12a3772e648dd8a7e942307540e98acc811f0b3c04781c49417283425b8a1093771a3c630498fa41a284a276d25126e213b24c6c98d1376263c50546e38cae1b8c268538fa5da0c829c1c1791d752c360df8b0ca62b1afc8df867ca42b11144814fbda42a3ef419f9314a69311c472c51198dae32521d9c3b322320ec299bc0832759477e2e589969c57) (ReplayFast.packedGroup 6 0x18fc1a840fba172282411d8eba80e303ec038818d81be3c447e482a91e8610047c6407180e2397c07d8fc9024a3dac06f828f01a63fcc0c689a307060c441098f8d1e9609bc106407181f63f240928f6b01be0a3c78881eb01ee488c01887cf1e8609dc1bb824d00e243e4834874520364c5c32b803d02da009c0fb84db06d503ee7e481251ed6037c1478f1103d603dc9508293244600c43e78ff71e8603ec1368fb904ee09e41bb824d00e21d1480d93170cae00f40a9802703ee26b44cc89b5136208a427886eb226220fc90d42939cbe037c0a58f10851f42e475d865712150636126865681f7196423f40df82560a3c84d923f225208e48938037024a3dac0f58fc902de037c7c68bfb06220e2c0c68ebb262e230431f91c11fd603ec14983510fb60d9c3e78e5f004201943ba438b9f923fbc38786f31585037e84d8553006e03dc0698ff311de151c33c81631e960b3c06f428fa13648fc2a980371f9203dc0698ff305563e3447785470cf23d2c167812b02c6037e1098e5f01be05ce3e783770e8904960698ff31846397c76b80fd84263d2a069d0bf20ee05cc06990e7024a065c07e81f79fde3f247fb870f1e861bcc4da40fda17e05cc83b813121ce04940cb8fc901ee454472f80fd01a6433c00585770d6a07dc977828f1f1a0aa41c1c069121d04960b990bf01ee18d4098824502e642fc8738fc91e863fdc83b8ebb01fa034c867801f001e002c8a88f6b262e0e0c7c6848b02490e0e7b581eb1f923d0c72f85591e96010c78a836b9fd611fc114c38301ea42f20b9c0fd01a604c411c907722a205cc6fb82451c4602041148e790ade124c475422982e64544867800f003e04c411c80d301fa41dc6fb82451c4639441148e7118a618d2114c081091e1c8c475877b0a8615bc43582291cf20c3c18892eb1c5d0a3e867800f033615dc09882450d6a35c4975939b25de4ba462390e30cde06d45444173829603f683b90e71d0642fc06981310472433c00f800f0aee45440b9808d07163b740408f0501fa150c14790db24821f0a147c30f06224bac7744173a2a2439c83b90bf1e22034c09885770ade31a407ece8304723c4404086371afa20aa069d0cf003e003c0989077217e439c2bb91510b3e36d46648e0d1e223a0c1be8f0502e605fc0bb8f2111ba034c12286371dba35f41b5808d1b9e2324403876b051e3b5402193eb01fa2ca478b428fa1ce42fc6da8f1122a215dc83b8e830c6e35f4867801f19923c140bf8f2106d6373c04688c9100e1f5409882451dba002c9d0929d05720a3c77440fd9dba3c146658cc720ce41e424a81391e3a4a340d387a9110a03f4311828506220aac55f436b8aee1ad41b548dda1ce36d409888dd18d3091476e48dda1ce36d483b8e831e0a42fc78891511c1a04c411c90cf003e0f2c040925711ba1e042a1856f102231a4046839106661ad49b146358aee1ad431a836ba2420dac13d8c828c6b1ad4915862d0c6a3fe26b8c19b0ca64e6c382870109a218246b84db5a0ee45446da8179029637da6dad151029639426bec3bb0b7e16447f24d0b86fa01141e090ba999b08f41208e9c981b15dc41240858c6e4d6a01fc03f010a1da243bc2410b92020c813887706312eb64818fc68ce309043384b9d86223dda0becb9d02fa05ec7584b9d9d8a3f5a575c02715d52ca62c8857720412bae011802b1bdd2a9e09b927e95130a043f9826a94bb077c0c74a55882e10c497647f3848a0a0a1a8c7f306a1265e3d38d0a8ce31bc42b58d7c8a9319c42a48996824b05e401380f30c7e0c448518124941703ac5054a2d80622866029905694170eec93b8ccc924301b4490489180d2245a338c56b0ce222446c34a0584263b4a482c5771209001e378856b0b964a14437886b0faa18fc00347cd87ba240a124c37f04911eae8d58daa8e2b1f3c061c0c300f112461098dfc873b03ac83442ed8bc64d8411e82411cf50b1e1ae87ab1b690166169805884e70d344c8421982ca063a0f1c445018504ee7da82111e99041e64f85e90e8e429a061c2ed186e03849f7810701862a2413982ed086e039c07582771652295450581b9131d041e13b813081872a24139835f03c60bb43b2844b086e0384181810705c2039c0758277216a04c48be905522523a649b48219058e0e740618a3502762b721ceca2d02762b52163ca1902762a9a10cca0514ba04ee09d82191f0e38149d342199e4a37c4109931282772e7424840c3826a030c0fd839d1b6a0e043e687d10f6a1f944168219042e0b2c163813b2332168438a864303da327457588150b92217a5cecf871c0a3afc7984a55a16a04c48be8a54965342d409881ef03e2002c2a783b5164b232c73382b50d312a2613b916294ab41540f781f127c6371a176c44905d9242e11d899085db0bb452a890b0896130c606490b94aa0bb468a80e701d609dc22584c514a616b40378df5121639d4727824b0476388252ac2ed098e0bb468a843701ce03ac13982770b56130c54e8bd714aa01bc6fa890b265e39d44428409105a39741de91989217090472742ed886e09cc4858f8f05da2a0c5ce8bbb1512030c3a9862515d622147948b2885db3e3c4858273086e480c43f888510f61f94416908f098a2e6453f84b905da46645d68b25073635ea7c7c44b1f31242e13b890b0896)) (q (ReplayFast.packedGroup 6 0x1dd639f93390ffe220422484c321ea10dc5e44771a15607123a2c73f088a112c52287551e321ffc4408a2f21ea130c51d843f14851d0e57a8c5717e51d0619990c88e7f078c39dc44916fe130c388c44516c50ea62f49144827f1a3c30c903d07521c4409f854327b91ce62208902862f055c18b4735a0d60c5c0ab89ea8e6724cc56a8ac5258e2b7206fc1e50892358a039c07301bd0166039805882e701cc0b940c780e6031a298c0730a61027e039809e8e5b01cc818472b80e6320a047c073011d0c7e039831e8a6701cc29946e380e61b8a18dc07306351c2e039894c8ddb01cc93446eb80e63efa2a0c0730a811aee03992f6853701cc14d418780e6061a35bc073115919e60398732885b01cc21643b780e60eda337c0731df519ae03990a08baf01cc2eb465780e6339a32ac0731a3d19360398ca88c6b01cc6a0462380e634aa2f5c0731941128603984a08bab01cc5e245cf80e62b7a2d1c07311cd0f4e03983d2800701cc001459980e61d122b1c0730b31152603987428a8f01cc2e7454380e61d0229bc0730e71119603984648a6b01cc39544db80e61952268c0730c99127e03986ec88ff01cc35b410980e6042220ac0730a6d0fae0398534871701cc26841c580e607121c1c0eb21f50dbe02384bf096e2f721b5c073259e1952067c0731a3e0064067436598ca21f21b1c333024d0d8625d913b126d07960f28afa86bf07448bc43518216182a17fc2ed00a20ad47728dfd079a3b9a176c2a905560232153c4371a310a861a482938232049a147c4870912023213ec56322bd091e15a86f10a9108a61209026841b151c0fa41f7848e17520e0c07324960be20c6c18d078a0ef4722418d9f8a0f2c7234127824e42fc77e4127838238040c690ff038238048a881c11c0200c40c68f0303ee0eec1df812683ef3c0c0e08e0103ee3a0412688b083ef06340e08e0100624e3477f92af1e0a15b40148393101621c44088781100e1dac7688589038238046528ca700960e94106823f03ed08366118eda83ef21ac01485890ada0df42e590591b56458492b880927d64a1430f862104aa072c3428139199d07061e592af1e0a15b40248e811112202c43888110f02201c409876b038200946528ca703ee3c042e4808325264a5c78f8dcb07d620ac05c860301aa1d1c27e81590d92060c3ce87a1105220f43bc886311021084898849f193a189a0fbd2af1e0a15b40248e811112202c43888110f02201c3b5886b038200941f181f71da23b5c76d8dab20b2495c9428253016e18143038747229e097c77f908f252a48920fbd2af1e0a15b40248e811112202c43888070ed621ac0e0837d194a329c0f482131e0604c412290cf1db6002c2e58dab20b24a449428d0703fe181436587471dfe1ec4817868520cd07069578f050472070476b90b905d9070611c8ed1042604c4781418da42a3bf422580eb1c0206349578f05242a3bf42b681c10472034412682451d0247cc76d41c1a55e3c1490a8efd0ada112c07580e71c023a040c68de5100e21ac092813104a63c0c6d582131db63b5c768418d87760f341e08f03269e3bfa093d2771dfd049611081e304fd03f66668f7904763b2a07dc35706ba29e2051c62f26a501ce051890300e503de04185c9212d028e03983db07ba0bfc9158cbf249e3522039c073049e4b4a039d2d3014603dc1be82ff03d208e403980fb01fa359c6ea8c4d0ada0094021824d048a33cc6458d171a6a020483280a502de05e43b88cc101de049a07ec0fb245649f40c68c2c81f7488c039c073243e1cb439a870b05fe0d841b18365049a09146388c6b1922325c63386f1062229da039c245014603dc13e80fb00e603f435d924f1a9503f61af87ce80e700c411c80731a2e36c46ed8d67204e1bc443791df10d6330466b91e11a6901ce014823906ca0d7c0398d031a3a1bc407582810c3a17b443a880f07260eec1df92771a1901ce07585cb05fe1624014837d03d20d841b1836506be0a0430e85eb1d46387c437863b07760efc435807324ee03f207dc0f70052028c13e872d0e6a1c2c11c80fb024a07046138c330b960dbc45541c1805208e41b0835f031a345c6d88ddb1ace1bc466f88ab02de24820c6c21305fd049617f8dd50426314a07dc27d05fe034407d812504263752092c02905fe084c68b8ddb221a359a07ec2a11aaa335c69640fb8052309c6298c330ada46ca051d22b01ee03ec9698245049e08e401482ff03f21cfc0e0872d06c61cec1af8637245e2a2406880fd0d7a33cc222935b0b2230f458c8d3f1a9634040518d2081fb1cfc0e082ff03f20d7c31b9357151103ee83b836306be0c1417f8c6f041e306a06fc1b502ca105201ac87310d221bc2b3863d006a168c335409d854e48e2038cd23219901960698ff3024a037c0388065013a09345fd884527fa0c1472f82cd01f90276038806502c604945fd80df217207c484188452132151c1594065824a3dac7e4809d21723aec11d8064813b08e480d8065824a3dac7e480df00e206340328f8d115e10047fb8feb1e2205bc0f58081004e377c1b58793007a1df404e80d11b12018c72f4065831a04947b58fc90622230407d82391f9204947b580df1e22406c0fb8e5f00d2019479c41f781be3c440798fc9024a3dac188807102de488c3e78ff706ce) (ReplayFast.packedGroup 6 0x101c1f383fd87ee35e21f3c52f0b924a4c409886f045235421e1c2411aa10e9e297852d074d0e864bf839f89aa301a15cc03912050896241825080c3020c297852b2762239a019d2af00c2362c12882250066368415c8dd707ea15d41cf8db6857314b429483c30d42310491e4225a55e094424182b880674abc0308d8b044a00cc62a439f81064abc0308d8b007214bc295839e844b4abc0308d8b007208921cfc3e71046212c8118ccb11ce0ae62038dcc844b160495790230296332a030c039255e09442b78029090e24844608dd71b6e0184022c0451b4101869578251090e0ef446488070ed621d489e8c54808b14bc3c8842518aa0f2c5ca4039a55e00e485f8d8b005218c46d083bb255e094424389211192375c40383df0ed6266201cc96b04720eec128852f0a5a14a411283d107b60f7401c80450d42132441a88390ed6204c424923d25264ee42a240458a5e14b46ce8c4f008a0e8440c88171096208494993b9057100e623884830072101c6df4039890600e42978c3f189e312491e83fd102e174c62140398906122c297852d00420ae49499395103e205403083a1196200e41cf45459b260ff46cc439f8a5e4a4c409877b20520e4e0b792348573101c1fa8dac844b08941ef899d1872052c8738cac844b09442b5896b04720eec297852d044a3614014863107264f046ce8807101636cc3b58871073e1514450894c844b22b412883bb0a5a14a41128c3907ae03ac6b9923d0d42206441d84c90916120c4d6422584a20eec4b580210ad608e4109821519ca35141228d511a1207ac2e58081103635cc848914f163e34a412982b90449206e296837f247a161c16d881b0f5a03bc31d863f251634a24b5c99d255e25ac85a8d8a92d726741dd852f0a5a25ac4d189b107b60f746ce8c4f008a0e8440b882125260fd46d949b1826236124d1c3d107aa36124b5c99d04a2268c1e8896b091644a465649a384a2267435083bb0a5e14b429489a31ae626c4264883510264a4c1fa8d929363094424184071b31268e35083bb0a5a14a491e881910761324245848313460f7407589ad995a1bb46bf49a38b3e42d41f048ad8c620eec128856f278200a495789a31b6e3684456848d07ee37324d1c56f278200a41c98807101a1dac425923d1b260fdc9dd8d98933b0944243896a933321d462a496b8a5e14a42208431179118c61dd82510ade4f0401492af07aa24a44648631101a375c6d9884b277225361fb8dc89253121c128463184a200a43184921890e18c2487c0eb183920de29685290d420f2426488372345242e0bf8d5091ff014c87546318a5a14a431848e78a5614a49d948dd8a5614a462193c3189123069da881d1bb122b61df88c9107b418491e463187922fdc464457b82fe23aa276c763272d09462768c5b04a220f46f0841108120fe464c8d8f1b764ed440f8813102a201c43a84571b4a37742c8863126b513b689e8251886220f46f082511932093c1fc8633088214bc2948a3d0a562f442bd840d088a13b44b581650136279241ec52f0a5220f44608dbb07ea10946c788ad07ee11046e88481179122b641e88c11b76109445685e30a5e14ac2948b97173206541fb8b9f1ba21bd46b748c1915a23046c7856d2782012464c48c1907a22be1e88902915b20f41dd8c0d1bba0eec4578c5b079a22b2457c3bb27ea20f66d2883d077622bc6ee83bf115922be6d2883d0776454462d83c1115b240c6c7487d80520e4a41ec83d18b621f43b58807006242fc0f78d8f049a409464c487d806214bc29683a1247a00f46ee83df209d20f6297852d008a0e8440b882110fa20f464c487d8a5e14b402283a10ed6201c40b882100424a4c6dd839307ea363a1c9c56d072520f61f2883c90eb14bc296804507820e8241fc4d50bd920f61fd8dba8fb7446c1368ca28f430b8446a479d85f62dba3c9d27915922ae41978af88efb2d0496d8420889f42b414041c199ee07021e2c3c50792398a1e2c44f078a0f0c72e444f9caa3f8a21fc43f05ea298221fc7a1151e10fc2618a7c887f1e84547877d14f210fc4ce843108862a1c548879309e2140c27b8a95151a1b5498f844e8f270bf449480b90f422a3c034912c887f1e84547877d14f20bf421f8793088609fa3c9d1711d0a1e4a21fc2fd125207443d08a8f0f3a14ec42b878910aa1e6421f877d14f223f4536813500d220f404a84b51516054480381110fb51e763a9879c907b0bf449480690f422a3c5ab879c8fb72a1c79b93c88f431df453c87a103ca2a523d0c83d05fa24a405c844114fa0d7c2238a910e8e2b423bec2fd125207443be836d10021e2c3d087db14fa01ac803883d88662a1a3edc4410f432a3c2618a7d0f4210c454347a18eae0bf488789288f3b110c548477d94c20cf419f8341140e26748b88a94887f1df4221843e8f272a5427a8a8c8efb2a443be93cf151d1df621f877d08722a1a3bec2fd12523384549444f85fa09fa21fca93098e29f2217c3e322d90bf617e877d151e1cfc22582fd05f62a4421787ff1102113c53e843f21ea2a1a3bec2fd0986111453e42fd84de0bf23bcd3d113d90bf6222844b08920bf43bacbed0e8b130c5d342fd8e7e074c17d844b0e7e4ce43ff888108921d141b38775174a10dc17e8b950c0623fc0238c9f0b3e1a3c5d5916318c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4297852913ca4f1c0fb802f00020e349e9422587da4abc20b41f7805e00e40bc817f1979041e0178039199605ec6e64075805e463403a843502de00042958529020e0fdc28c8523180e302c5f28489034300bc01c8001005232d466585e9074d041e03a8437086a10c4000838d0e4214ac0ce81a50e3214a420b83ed07422eca063c02f0002122466540758a5614a42978bd1142e00be01980750ca24e7c01980750ca243cc0fb802f00020e3436a92510a2e06cc20b85790e0617cc34b85610dd64e8a03ac02f03ee00041c68033018e139c20b864f00e9031e0fb802f2326031c01c800100521c8438e852f0a5213c428b8519034227b44f289ff138210d44fd8225074e0ce40834225800200bc2378da8834307dc28b84f1018e0444019865f0e421c7429781a1033a069438c85290632060c3d188a50df6089218cc0c70e4214bc0ce81a50e3214a418c8b4b086210dc21a8b4312a613545ac4319818e07dc29485170e4214bc0ce81a50e320cec112cbd9086210dc21a8bbd130a135460741f7818e14ac29481f7176612fc5f241f78a5614a406381958a5e10c45e840c788661104297852b018e2e5c25f8bc6818f365c095402f805e10cc095803307ee00bc2908cf712260fcc69b939e805f0fdc019852f0a5614a40ca822517922f4401781f7018e1a3c92e812b076a343c0b28c1720761d64082854283ef14bc112852907ee00bc0ca83ab0a562f441f78bc9000200cc063801115ce04ac5ec81f715822dd20fbc0330cbe1c742408370805f14a4112852f0a562f441fb83ef07e22f240ca8001071a00cc18c81f70ca2031c347937324ea00bc1f043198a5208942978bc9097e2e62112c033044a0fb49164225884a0fdc0ca81f78a5614a425293dd094e1cbc0d984eb17ca130460441958a5614b42948bcf07da2fe2063c5290a5e13045eb40758ede4e7a000c00100ea0eec4814001818e35fc03a80390e4206740d28719032a362c6a8817f0dea0904112884d10961e04439883f000106560638d7f007200cc2bc8195187200841fc8d79276a209c41186330f02212c18c81f71a121c8c6a843198a5614a4372890b0a1506563df8074818f0e3c019803907ee35e406391271959031e2979293104e1e0404183c30632354203ac0c708620f9c01c819500ea031c1cb852f0a5614a450b8bd087cf11040634397995a1104297852908620f9c4f241918a2a05940f08190818f065403a8cad0072031c2468d7f02f60e5a246c52f0a5612342198511172d1236063852900ea0654656803913b60f9e0bc8d50818f4ef40ca852f0a56031c0f0819102ca0f962198b96818f065468d852f0a56069438c852917662e640b280c70322258c0ef890916d101d60ca8407032e01d21d3d3b5208248d203ac039080e01d41cb817b02f235821cbc52f0a520e5c220843113c901d61d383f5196a4ed440f881500ea22bc65843a780660e9c1cc8c20874f101c1fa80330732312424288dc872f14bc29489d30866276a1c9c23907250e3e2068d8a857315cc412425187a215f2112c52b0a5205fc37a850a807300e462f8195a24e00ca0adc3c90ad20e5201cc039190e12141288c79032a32341e4815b18fa052c60e83d70c6106560ca83df044906561288c79005600e46438485044a065463e83bd0c6106563c88c81032a15c4649425180660e64112c14b183900e601c840718f100e6244803882b720f433b4039880e31e401583f7190210340ca8c928067089401c8033255e056c6498251080e0fd464393af190108960ad8039006609442038483190d056e205803880eb14bc296815a807300cc01c804918f100e603a8039006609442468049190d01d601c822500ea00941f392af07f60ae46e681951b590ae6128856f072e203442592af0a5614a415c85070de635aa112c03900664abc1288c791b160e3c6bf4075807200cc957825100ea31e46c58d7f044a0e3e9d783fb1af1089603a8039044a35fa03ac04904a215bc2a2803900664abc6498c87183a12349dc884710961dac409880d07ca0e3c64083bb00ea318c1d38c7d106e1e4464645458a8a039c019890e8a8b00e40198545006609442e98671091a039c6434671804a09441f3819505720fec6d642b98ade0ae22e9c033255e039c649454581ce31e21f3c2510ade00cc9578c93190e0ae69b393b8832b0f9440e888e807300cc9578251081e0fdc6498c79190215ac2e483e51026201c4378929072e0e3c0128c1d18e6409c11c8cf5191a28b41df8c7c80670f9c0ca8251006615ac4608039057215141fb8cb50c6215ac46085d28c6314bc2948ba508662e522e9c3cb077a310c47f8d928a8b00a42b58397101a212c9dc8cbd106e439c6e442b984a200cc01c83e7032a00a42b58397101a212c9dc88070ed60ae41fb88371b920ff40a58c4887fb0f6407580751b320e9c67742b9805215ac1cb88c1101621c44068869057219c46ac42b9856a35620cac2b90a8a35e41f38033255e094429783fd1afe1bbc9dc884b10e649cc68485d327ee06541f68bcc8ba71b741f693c687fb0ff42a2c3e704a200cc29792931046212c9dc8039120635fc297852b0a8a14442bac433178d1516295852917ca145c5f886f11aa113265f684d512e50f9e01c8251044a0f9c24389031afd0f9e0198251090e) (ReplayFast.packedGroup 6 0x146a38cc5170e19140e03793a8839f0d3c0e785030bd20ea438d912e8e0b1d348d7470382960efa379c489077d1ade9a48e6080ff01fc42e4497a4d6419a238d2f90d6d014e6e78f1109163fda00ec68f24ea014c00e445b8c7a11c424b845a8dd703ac87c40f9825607742984013801a004c48980f88c1f0dac2344109a4260422306c60f0c1a484a202c239080a378a36ec0f3055242f235dc63905051a5e22581248a0f029c2834683947228cc47a8a228cef1d2c45391368ce3415488d8049255e04c49db466382ae478a318c66321a911b62368aa28c57472464a45f797862eec4ef8dc3177d04be4e284ba81ef00842b280f6820b0414328812e8ba72bd449b926d155516be37b8aa48af304ac1df857587fa481a2b8cae71fd22c0a2b1c12b19b20efa2a3cb9d1fb90ac615882af0119150e22193de8a5f4804295c12b024d11fe859847e8a2b4764186450b88fe158c1f044d9804e008c6f644cd899a2184521400389b2137c2528003253512866bd904509424c747b488bb1b4514260ec8e0e88bf02dc06d913f23790f66013817b07b10efe22f83bf080e3bba1dfc45f077e103477c43bf88be0efc2078e7e877f00a42858dff22a23bdc1df85091161142e7768029071a017c28a852b1dee15dc31b85bf0b223bc41e0850a8a570904014856d08ae202c05282130a55117e0248e7f0a863bbc014845f1df215b477682410a5d117e127854708be3bda2a3d2a91bfe012473f85431dde00a477a845710221e041098ecf1dae3b643918eec8a8727e458d85428a8b18843e981068a873be40508ef70aca012473f87cd1bfe0084297c0491cfe3bd4776865b032e1bd44c88cdf048a3b621dfc3cd077e37fc5168ef08a5b20cc94a452b9d9e3b5c76c4529a53e33ea28ac3bb1dde4b74285c8d50a1308e4127824d048a3be47768e7f1db215b4775450782560232275c66901190b2e0fd88970e3e0b2a017c6ab0c9a00ba1c8c63f055a418a125c2e109d60e4427585f70be617d41c482c705c20dec8b8824b195e11143158593187513ae1c484e78a461326163870e894f1c04382838a891b0e6c9c5447d82621f6c6f8447384560a0a22fccf511a9117623391a503310e3e1c78473091239621fec11b023e269a1c7ce0308de381a097c0370afe4e7c1c7812e87e3283457085e915b90fbe9ee865119d50f3e317838a87970f3c1e583c91ce90f3e7f983cf1cbd0f9e2a3928687cb0eec97a43099b220c221ecc45d0ef648d21e1c91b156a260427b89848757423c3f491e914ad0a5698e90e4846f046419f8126818b078c062830c845f429451240c58cea487406286530cea1ab418282cd25b242fc3ac83ab0f9e4bac36b838b0c2207d400590d9261a0f14110c449008d031632986750d5a0914062410b80320a5411b40c58eb2042c16682210c2e0314361826b0dae4c0c117410b853a042c00c86ba87571ad418643a7a7ca23521d0c57308fe16fa1cfc57f058e351a1cbd17105050e461bd9282871f0b1c33d4161801a0582163c67503e2449c05887a6800300041634041800201021b8c00126f90cee00091468633000483f422580021a0a0fbc0010f1d069e00092ba834b000490c41a1800224f20cec001239d065600087a8832300040d341078002219a063c00110c901d6000886280c3238c642934b16de255c8f78e9310a6067c8ca4045977a258c4ed8b6914661d2c01ccf0b033e3eb2019c033177a276c2828ba48067444c2d78baa805f15cc2688560800300bc83a8000805f15fc019400180c20fdc030802f0002011401c83c9077a0f2c6618cb10f22308201cc039020e01d4297852b07c900e60178045018e018400080390322330c1fc8ccb1b0e201c3b58195196221d48a88c20832b00cc01780450322330c2b9810700c210949eb859108be4daa0c8c001020e031c1e48630808b041c03a8c8f018e00bc00080390e4214bc2198447008a064431889e316e206745e5404580ea111c2198107008a323c030800100721c84297852b27ee2e5c5b98bd3032a06760bc83c922b1065606380010072361c406884b0a5614a428490dd1a25041e2208074808b011408383f900c1041e0638039000200a429585291b9a375c08393d502b501160638061000214ac29483f91b9a041c284884b101a20141de8044818f00bc0ca800080c300bc00080c700c2065624484811979018601c80c7032a4ed44098807103e2054411884b005e0004014819d07220eec1de83cb00c232c41ec8c2080c301841fe88dc832b031c0178001007214ac2948dad196a06540bd8509109620344028bfd077a0f2c6d98d9307b223720cec001007223042b4802f1b92239c66140c780ea144406380750a5e14ac2ba4195805e00042448cb4818f01d40178001007200cc0638cb5276a11bc4098cb908661034403865108d2332c4209025002a330c94d8cb0818f1224000407580ea14ac29480c7176614bc5e8843712fe06740d287210e3210d41cf40c78a5614a40ca80758e4214bc0ce81a50e3214a403a8bc9086210dc21a84c9174901d6112802f000201d42378cb880eb01d41128001007205e423e8d5c80eb08940fb8517081a0fdc03a8039000200a4297852913ca27b44ff80c7086a27ec2f481a1074e11f46d4422583ee00cc3288517273d07de000838d044a)) (q (ReplayFast.packedGroup 6 0x241c1368797087e423c3029398854b049c09a8295120e1e5c84787e3059610fc1368e6905260d2c4c8429592320d3449b41f7860626dc59a8293155504de2cc81f70eca04dc57a85f312ea17344f781cb05ea17d403492af06060a945998bf5261204d436a85eb23224ae43cd87890b4507de09b8631255e452c892413795ea1d0c5f982f70b321c242e689ef17ce05642f98975039648042fa8069255e0c2c340852f06662d3c7dc826d052a10fc1ae80b703ee04dc8228bde8e8717344f78be702b2166457a85f312ea072c90082f50bea01a41818b33026a0d6c0fb80b7087e09b429783490c1d0a9657a85cd054a27ba39dc12b05251c2e4748c8e8e1317344f78af5054a2fd2340c60f0b9a27bc57a83490a5d18c62e6874305f204ac900808c8b9b18c45f6920f0b9a47da318c7450b9b17342208bec8b9b16642188bcb0a7217cc4ba81d100d2401c3c187890fd2215c2628bf317fe173429d84f114e22bd4957830304fa0f0440c8b33169e2fd49538be68b9b1d245fa92af0b9a0b1c992460d816e2bfa2cccb810be616622fac12b24020efa2f9c44917da130c2228ba68b9b0b1c4dd459985f625d42cc877503ae01a42e68bec8b330bec1b385f513de17cc30685990f121ffc44a45f592ea0bec0eb852117ea1d2c1ba88010f1617d2306c9750beb17d403481d7200d17d62198bca8be70bec4ba81d70be61e243ff836d067e2bd22f9c7a912e916664ba806917020bec5fa81d70b322fb43ba85cda0de20043c584310b4725d48038bca8b33026c52291a9169e0cb422084331b722e9c5e588010f164a02052c0a50b171cec4ac40a58c6e2e042cf80d1014a2dfc2c583db08622dc430180b9184a424c9c984f1012a2214416841f07c63c8c20b458b8c6e03442c580a58c6e2e042cf844108662d8c5b886030172029425b835f16f61e0c3c58829110a108480c839b170a4e2c0d58afa8b17162c17d8b7f09862d8a2c5c451083201a42cf858b0eea235c4d987fc8b172dc45bf84c308622d8a2a4c2cd0b99079e1bb81e68a8f263436b898a8a8b334417e450785d62ab2149c34d052510460e481d51b1900260a984e708220dec004441189ce054c7918377060617e413f85210a46114420883f90be647e47fd44b3825631b41df447388e64cca1e0d0ef058e1c22030c06f24b1011663f8033008a4d64030889d138d03f61e080fd1d6512867ab823b1d410f763188506878303f44cd437186e235b4716437187820f347c8433b8afe4b5a189c1b5035a1662161c0b90c06142213ec1df009243820a9c5f509cd007600e85488277128429f40a5970645045b1407384da2a12027d22901b5007614c860d0e150006458803104ee09b403c9057009a02948af880506ee0004028831f08624bf2000ca2d116209dc03c80a5217e00c4867915f0aa615441bb880502e609f482b804d077643e48348795048a09341368239007a04ec027830b003a1104039881d0f5e0002039c12d231100061dd90f9007a10c400083f721da3dc47898773036100060a99069082e0f8c1f98ac10b4610fc932808d154e075463689a1240202dc000404f850a0eec01e83691af6013c340872f0e6e216c19180730a8e1ebc22082c30b960c447e588f706fa0a2425942c386b23d941898a97180a25ec3028545215101ce1dd803d088201cc7bb8c050b522d5425a8b5a80e7172c86d87c3101e21f47e58fe71e9a300447b8a9906fe162c039413b850a201413b817304fa0eec82b826d007a3a5c75e8eb31d3a3b241be85cb0f5e04ec1858d7b009e1cbc39b885b0646110460088f7153201ce039877282773a74759831102e6054c40290f920d223e4881801d27d221b4220813b05860cec9a6837114e90cee25a81d514e60cec4a8413b962612d458a40a5916209dc03c83dd116228b4122824d007a04ec7db8fb51d5e3e9c7b090250ada00a4052413b916209dc03c83bb0f2a0914126803d07be4da440e821102763a5c8748f490f8a3cca40ecec91eee3f747fa80290f8b21f4052c0a510151dce3b9864905123fb476190c11ee51dce0f6854d0f8a1dcc7608c151d851f160f687b1100e12cc43e8f6c8f5f16242c38f4e896707b43d887af100e1f1443e8cd71f9500f689e80eb096620743ca8f53217e3fdc029808d005628b47fe858b0062415c026803d0776056c10888071f861dac8af87cf074a41e42a98377092a195c801481d87be4012251c4a319350836106800b251d206e28c916e8c1f291430784bd14a5183e52284bf088228d2152c34d0a5d038e07182a482130424307481980922b02402c3790f9d055644b815504b91efe6098bc28b5f16bc1c447bd898210fa3d4c06901ad1e9e133914e8d6f4cfc35b479185da0ab409342a98552023409382ab1dcd0aa61548f83056a0142154c2a92701001e1558006884b109420b41f3848207ca2a1c44b0a851e3e19f833d13211cb68ea938e8e570bec39646638666198a2ddc6df0b7501ce0d4807280b306cc02c424983d20922349c7250e5518b617d87bc81c70ac44bb402d81c600b20dbc1b5036d0eb634983ac8b1b18b42c6460d8896183216dc37f05b51dbe11f8cde814b08f4052472d83a6275a33ccd530cf11cae398872c8e4315cc39542f385c20bca38ec23f23e117de2fb89668dfb1bf49a8451ba27e) (ReplayFast.packedGroup 6 0x1dc12785730ca64dcc30b85bb228501de0d885b30ae61aac0fb86b105b209a4268939e805f1aac35881b10ae600bc326826927cd005612986b1036215cc893907722c608e4122826f04da488c00a935d0b2616fc1d09149151216440da81ad0376420c03b8c7b064216bc35881b100fa052439080bd09ba11fa0a4c2e30cb60c9205ec47f017a132c7cf88831eb500568b18245244609b489381b1002a0a4c0dd827f036216ba00ac5730d5616cc0fb9163244609b489386b103624e8413485f1002a0fac268813f0db211ac15681c302920f6c1c742b99bfa37ec18881268293449c1568b21161e070c0a48127065e110467f42ad836209fa149c1b10ae609ac30b865305e609fe1df814b00f907de3398617082906c635a8131061a09e4586418b930a13144c441478c06422c8bd4139886e0fca03fd0dd1c3101f646a8239036238d483b8deb005201fc20683f71c8238e42b680830b9201f41dd844110fa20ac455880702de1b9462c407d80fe103472081b120ee37ac03e813880ff235403f824f1c8101fe0d88e351c7a120483b8deb0052235411c8c2b0ae6178c2b6888f082e201c40883e30c6e062c435876b0f020eec1ea8431088238dc0fb910b1c2241e40a390671c76125424e8a67077e05ec4518c0511d602e40e8860300fd07de46a82390b661ac4017858d210e3864129855e8363101c1ed83f51c7a38e42be840b08120efc6f58e41090a009c0bd808311aa08e491a818f0ef638ec40993ad270e132c007919e80fb0ae403e418b8ae60fd40c5807d0b221b042df418b8c6e062c1fc8e40831738d443e88070ed615cc2c98e11031630bc2df83eb0b2238dc83c90671c761254270923082730fdc71c86370ae6164c70881e91c6a21f4403881301064eb494985c9101621c440887810ed615b4014837d1856062c61785bf07d623542c185910d8a08e43d88e3710564a5c78f8dcb083a106c025906702b2072c3a3876902721a1418c418f81ea0f6203dc18f00f600b41cb407b80f600b45bf8973026e0444395407b95e600b45bf897300f62d345f8909d031e04dc48087fb10f21fe43f488010f161b2c09381b1055a482c0cf8b0483631d5437c86fb148613c41c2418f826e25cc0168b7f13da2bcc08c872a80f725cc03d8431179202e4016897316fe4e7409b413f8db6432a03dcba5026e00b45bf875512e6075c2da888b087e2f2423981f90c5900b6152818f005a27a4152818f036200b409f812b03ee046403d41f7826e07dc18184b5154e2cb4577926d06aa10fc1368a3e83ef0efc25a82f515dd04fe095813e805b063c09581b1054a00b409fc9ed15e6046417b811905c20c0c5988135120e049c3cb8349211e1f8c52182cb0b4500b634781b1054a063c2088765026e07dc03484c313aa09fc21f813f13c6180c05c9007058644b43c1859f09e220a435c8421083e4abc1cd83e3094a0a4c63a83e1082e09b40164293a1de1c3213fc76504fe02dc30280690a12167c3f8427f860648dc4db41f7831e04ac0d882a5082204dc0fb8293087e09fc2fc836302320d440938303066602dc034873d225a2c442788c4686c70a4c21f89950ba50d4608c82f785ea0efa13fc27f05271a3c3b2826d1e4d07de0c7812b03620a9420881370526168c3a981f7235a47ba0fbc12b05ee2be403482f50e7a07dc1df42938526370c17b8af91ef6049a149ca0f0526292214ac43115c506c60c781b112f204ac6368295024d06c60d8818f123204ac6368937024e0d2449282f509664abc1819071050f09141a841b1831e24644a7812b18da0d8c49b418f836245c40c782a512e604dc0ef81b104da10fc47e894503f6181449b82f503aa1d4c4bc8e850162280c4b88287129e4474081821f22ba096a143c2870fda4a9a0d8c18f026e24dc49288fd255e139c4bc834b0bd2166402f847c831f077c09b81d107ce17ec1e0806914e223f417092af031e06c4278827d1032132457c8a49166a2d445f58431066247945e68d690fdd06c6034912b225a2d5c42a81a3012a1e644838111223a065c0d88af9149218c41988b5083630b1c992862a831f04dc1f385fb07820a943b2827f14e20b8403481df0dca1334895912d16ae21540d180b9012a1e644838111031e043479b81650c6206c42f4876d027e4bc20d8c13703a20a943b2855b0e3617f400b8537056a12a40d844cd8dca13c440c84cd0be63aa2318c069225a02e4318916708622f32318c43114750f06136824f087e02dc47e875303a201a493691ad096a44b459684f10782206459a9209165d17ee15281370bf609b447e843f24da2cc22fdc5fb058e4abc3e045fb854a2bcc521813700d22fc42f9c5e90696166695788b11ca10f9e09b82a5001201a403c85f30c620f9c13688fd087e49b459143e7826e2e9425a8ba10d1e1d9451785e90b3217ec1f34631801243dc2f9806903a24e242d5843f04da130c5798a4305ea1eec95b45f397e2130c5d54101870a00dc080459995ae0d2c72842a5a41e166415285cd88822752152c599026e079415282f70e8e31b40e884331116278a2ccc13703ca0a9417b874718da074408c8599141e110456b93890b4709b421f4599813617a45288a1515c610e456b42f793e6046457c42a5a15a04ac0f2813705c207dc0938135054a27cc57c89791ef6))) (q (q (ReplayFast.packedGroup 6 0x76c90a80eb0eb21ab409581dd07161b54985812707fa32ca0eec08d0ce619d430b869683b7151c3c7870f25d217ac62e40a78892112c14980a7254906d609583bf031300bc3bc40a783c60c3421b8445011a078c90a844901d6029c35680c5036206d40c483c500ba472a0dac1b1058e1ab43ac81b3035606241e285d50a8e4c2a0c4c2c7025628cc56d8ba5143a0622053c1e3255e023417080ab0eaa11240b0852325fe0dd440087a3192a04ac278808d03c6112436b8547024e029c01784e315e61d044f64161a55e1c3c04640ab83c611240da8a27011a4abc90a81db03ba092c07384370a4602ac0b0841721be44a420280dd084e293428a41db83c604ac22481b5159a2dfc08f84cf024d073e12084a0836b130c25e81e30e21023604680eb0f4102360f1844b03b60234222828d036a092414d81e30896073c156424983c611244e6873b171d06d60f1808d131606d42789117088a0924225852e851b06d4278844503c602344c584490896183c165828d222e0922146c4c3144d06d6225812504a6485489491630a89062608f8126811b11142249037086e039c9579215011a105c80680e7032e03b407081c502ca47542a8909a811b0b6407081db09e202340c38127051a11240c4811f17e1062608f8188811b13c421b844505b203b40ed921501d606cc16e828d036a0bac046818983c6112422582fd026e2dfc2f48188811b047c33483bf011a06c460b83d30d310bae2248cf0851b11142248cf10896075425e81370bd20a3216ec0e101f300dc07c41b58892112c7ca81b485b3076c0f18449088a4ddc16c833d0696130c5c742d9889240da165c6831321076e0738131088a112c0ed83f105964854075930b04823ae20edc2cb03c61124508844b088a10dc0ed84c30ae22b320edd37515b62b1456e81db15a90b2e2248445131d06d60f1844908962da45de8bb926ea06d2161c87d111237aa15dc4bd026d0ae6222844925e90a4e2228ab08493112422584370572092430182930b563dbc9304249849228f215cc4370892292c97f82b90eaa0dcc9a887ff0c0622049978b988573112452580eb08962da42d5806f05724dc49a18e4e857311245b4806f149603ac72842ad89862daa14dc9cf088a0a6c15681cf839e130c5b742ad8986288a14dc4c3138d0a4e85b8a32851b112c09b88cd05f901fe7208e3500fe37aa13fc4bd177109de146845684932f542f48bd8848f41146d181450ee1082e34783ee840b0de41bb829b03ef098c04741bd8d5e3c342c941b583a61bf20b3c16f1a750506249824680a7235412786bf0b6e16cc39488a900a6059c0cc40539e56014c9cb90510eca2a92029cf2b0d7e05040298aa48283334445486bf0b66236c39481410d2234c40d78ce3041606ac232840f0a3228846ad41a9823e13aa0b3ccd111523c6c0a28d4d0a52135c2dd40d385ea485a00fc01f04da04c200fc01f00a644f461b90bf149e000c00f805304f245243b285770825014e00f8c370b721d9400190e70b6e42fc39493970322136c90e90ec803f078c029843102624abc0d490cf001e014c2db915f01a6439c00f90bf060609b410280030b7208e499283bb05c2167c0da9373053a171c2eb81bd02ce0f5405e856d072a201c405887103ee049c45582491ca63acc0288fcf1fa6020c0f680f31a1509263c886611f02092479a41f785da409c02840bd9efe0bb405e41bd84ee09fc3d987b5211e21fc0fb81bd156649b453441f794ca2ba40fb913884ff01a410e4277927e24ec4978927126a06f40fd87c9227107de53281fb155d06f63a3901920fa180c52f41a9a17e000c87380530b72103c0d441b58eca0dac0c8401f803e433a0d4ccd100590646454802c80a704c40f1830321ce000c85f8053033222a413c802c80a708e40f1913d255e439c00190bf0d3a0d9c13c8245005a014c89181670a0606440d4828f1cc106a62b586f10c7e19b444987f506a6122c15c4191851e38a20b3d12305da0a3c05ec051056a3b92001d1270005005622280148007000c0d8915104fd000e001838880ef06443e88a56802b3454001c637002a02f400181b1215a01dc17582f51559005600a81a9000609dc25e802c8293181405b8508817b06c43588003210a06ac8568015035209dc2b980bd0b7e357c01684bd06dd02f62d980bc827b304481540bd8362000c8568015035229c413b859f025600b433784b30bea0efc2fe8485258600be08d811f135d000e00a81a9049e00541408445120600541408573035200bc22285bf0b2210dc35883a1089202b407586ab01da04f420b870108fe467400180bd031a011a09ec6b1005e005414081a9015a15cc22283a1086e112404883f727b2449c09e8d3d037904f607581b1017a128a017c6b10ae604f42df802f074104f600a828100ee06a42b985b30db6059c1f5900f064610ec2c64077802a06a435586b1036201dc2d992cd0ca64dcc0a48281087604f48db81b313ee1bda09ec655057604f416e41498d5606c4358814911b106a60d883a682931aac35881b123060aec46a9085035246da05ecb3909864c4203bc1b10ae6164c2df8ce30d620e842c7802f8dae305a00ac6ab036215cc00a8077005e44f42c988d519c60b740dd826b0456163a03bc61704d23cfa017c01522a216cc01781b111aa) (ReplayFast.packedGroup 6 0xdf400a887d100e03ac3b480ef01aa08e474d912903de41540f88127001a09942a880f3046a3e0c18e819b040a1aec1c540d581d2393c85f8fc7255e3f6c43e80551e8a03ac1be81e9100e00a402187690ada0354089882a81d703a40388fd70106058206ac0e9024e03540408d431ec503560938037217e3f1c07492af1fb621f440380551e8a010c0f480290ada0df441581670ed101560318fa300e23f5c06a909b0a9e015481c81870255035606a8e4f01d23b5c7b192af1d3642fc7e38fdb1aca049c9858041810215b4020882a81ab488c95e802b1fb901c685f8fc7255e3f6c07480d51fba336c7b180711a86049a06ac0710127449c093407181263f749578fdb01d242fc7e3848f012a13c40be90dd00e1024e9578fdb01d242fc7e3848f1b0e2034425809509e2044420b817d21ba3d8c2ef8093032e197c01586ef0e1e143428784cb0a7226d48788a55164a23ea04ec4791636063a031c063029a049a043c08301ea471c92a4079877634cc4654063813a0eec8938fdd020e01e472780491d6200849598fdb02223fc476b8f631d3602042e590bf1f8e0df466d887d0a96014c41588ab100e035403186e910d6021c3d58182813b2eb403c92b31fb63fc40248eb11dae3a6c0768f630102449c7ee81071c9e008408880eb1faa1964477809d1f0503ae010847b1b82035403180ea81db00544918e4e81d711ec6c3880b10e2201c0838239048a3d8c040927321ba430494285d90c2901e63e68fc7224e3f7403c8fd701d644a2038c3ff1ec500ae9578fdb024e1f347e3904b101621c44088781100e1f5443584930ade00ac0188139116203a47ea8239143203b404a810f02d21ba437382451ec601c492b92911b56437493d8f83062a02dc0ba8605072208941484169a096202c4388dcb02c30fdc7e8410f9fb6049c7e384930cbe3f5c387817d032e4b9a03cc10f00f2049a087c0150dd90276170865f0d4a121c96f809c80f31f347e3813920960bbc7ea88071f061dac32e810f002a1e5403c8a2d1e8a0eec24b8fcc827303d40a58e4f0f9a3f1c0748031255e3f6c0768a1910fa3f34403883108b5041e2b7856b1f8e10247ed40f98296049a076c7cd141503ae954824d048a449c7ed8eb114363d8a074c0491d61039e0ec8b09200d038611a82b281bb0dbc2618046818b0f8c22f409fa2ca027a056c1cd0aa902a605b810706321f4c15e8896814f0054140408d851e39842458e0280b30a3c6cd405380522f8a00ac01500b246740464015815202340f1826f014e4ac48d28aa500b205bc029801501ce4abc90a80eb1e8e091489386f30e0601fa053c44500a6005490a80eb04420f1402980a7182e10dc1d840a980a6449c21b808d00b2014c13780a7089602a460b8cf70c36070200bca41002d016602c81e3014e02b4472816b02d2014c00a80e7255e485422480eb0afe07d40058445117e0f1421b83b50aae149409c8416815b014c00a808d01ce08e4957921501d603440628245224e02b2062d21500a60054075930b011a4f141f09127015715d4093405980a60054046826f01da038405381e3242a03ac0e280ab278a01641f083c5117e449c25140ab81da03840e28053002a023407380a70472078c957921501d60344122857f224e02ac06288e50159031619083270a4e0b3c86540ad824e37c47b3937b0912370404093a68157023407680e1048a014c00a80a703c603ac182923b154a0c84472935480a7038407c80ad011a09bc07680e103c64854075844b0156037479580c507122a9402982230412195a06ed215015602b407680e101ce029c0f183052246111421b824708ca119c51040c58d7e0e2479540ab81da039c05381e3089604dc17e80d30c0a1cfc0e980c50156237a062c793223a2382055c08d03c6034c06280a9015503160f180d3015611142cf80ad011a09bc07680e103c6112c71586bf060a0a5c06e8464815b029c04681e3242a22a405680a90f2603a42cf80c481d3112c09b82fd0c0a078c0698449014e43dc313888710064afc39f40c5814e078c90a88a9011a02b4054879301da039c10c81e301a6029c90a844901d611149858ba2815b078c90a88a901a6029c47080ab8256078c22481270312336421b80aa814f023405692ef015a029c3ac81e3255e03141fb870d0daa0c14910800d054d031605380ad0d5a19cc33a80c5094e184405382c7025611240f180ad05c213c407486ad094e19cc0d8921501d6111428b933d07de1a6402340e98312227466c40c5a55e48540738416815b0ae4053808d22e2078c90a844901d6039c07080ed04de00548df812b0ce61d64348868f154a30a432b83bf036a158c779889d13d205ec73240a7a55e216c05382e1015a1d6435e40ad8712029a055c12b011a02b422292af242a445c42184f101d2200420b92470a89029e046918f255e04ac38784f12592111405381e3242a03ac07080ed113a158c66c830d0a2a049c88c869308ea3ef40379346814f112405381b503c6112405392af061a446466a81890a55029e8c7808d811a078c2248445086e4a940ed80a7058e031418440a7814e02ac95282e1113a13c40b041db814e02ac95282e1113a13c404692af0e1e4a9421b8445011a078c22480c506124a940d88449255e078c04680ab088a029c170889d09e2)) (q (ReplayFast.packedGroup 6 0x2f6a125c0151cd5092600a9326848f00544a4423d802a331211ac0151229089600a9100844700546364221802a238a10fc0151245086600a9318842b005497c4211802a1142102c015126d078e00a893e83bb005449841db802a24ca0e9c0151271072600a892a835300544a141a7802a25b20cdc0151305065600a8956831f00544b4418d802a25020c4c01512c5060e00a897c82fb005448c416b802a24d20b4c015128d059e00a896682c30054496415b802a252a0a9c0151311053600a89108273005448f4133802a2472089c015122d043e00a8986820f00544ad40f5802a2572079c01512bd03be3488e6c81db4b641dc408f80560854027407984f6442c34a406380c613b2027c0ef009237b49578e5101e6361c405887101ea00a4075802b0ad20e3402790591c363b5c709858926161262027c0eb005616ac30e8079020e394c076812701e603d40248ded255e3944075802b002a0e44713804f1c36091482a87f304c609941bb8379011e19e2083c0f3009237b49578e51005203ac01591630472091470d804f1d1103b68938e53009237b49578e5101e6361c406886910221e0407a802921a6392c31e88f31c9a0fdc0768e4881eb01246f692af1ca200a4075802b0ad2361c40588710d421a9c34f8e530afe426c09391630472091470d90c11d124374942861f02f6069a076c12b072644a203cc07901d600ac0248ded005203cc0ad880b10e238cc1088e1301da15a476b824f1c363944027927a81e711bc24484871c96049c0828e5280f3128c9b28e511c6603ac01580ed009237b41c68ff11dae01e40278e1a81db01246f680ed1c3608fc728823922f903b671980eb1dae3fc2075c63701d6007c83b90e7217e15dc00a80ed163a4d742df8591031a2a24841809281db03ac34e90771bda439c09390bf1c8a433c007813107760f541278e471ca24094403876b0006394c1c88e271a4603b4709820d029a38ca076c3bb20f2392c32e90ec81d741dc6f690bf1c8a433c00781310aee4fb488585c30b7a06fc7238e130776093c2c1804b1ca24094403876b20f20e949358e4a811709148004075802a0a0a027c5650b9607ac2d585a1009e03ac077404f8c42187c2d58565047e02542e58c31009e18fc32186471ca601d444f9127024e1364079808b01da03be85f8e4481db22ac6c186fa811718fc7299127024e0a2485f8e4509124302027ce270b56159411f80810b96022c85f820d1c8a384c014887d115620ac02988070d8e072c4358dab252209540278316811716ac2b2823f0102172c7198211217e3914014808b10fa22ac41587cb100e1fac4358d9f252103ae1be910710f901e676b8e1b00f201246f640798b9600ac7228569005249ec70f886f077601e446588131c924a6402e408b8aca16ac30f887d00a6225c04540e981d209e48b140e984f209d43198fb90eb61b4436985b10a860c2c14b80c1089a2ec206ac40f0c66213c38740ab86e23e2c7c483c71c51011e223804704f2011c97a830300e300549ef4047808e4d045b44047802a0d9c023807105c20354990844712c6276c03480ab0f121ffc1b6833f15b5035603882e1008e0d9c00a844712c601a421a8b9901724024277874f02a62ef2068c0150a06402456a4071808e01c43a88447002a258c48480b714fe09c49ef40aba00e10d45cc4071808e01c42238bba80e301c43b093da80e31a4434d8bb0808f01c429c8dc501aa011a038c2fb002a1d5c055889d09fe187421a807101a22e52055c0ab12d103460689009113a13fc03040d582a618dc3478c61248a18bc17085eb113a1b549838cb309e62762055c3670f3a01a48048b9f087a33c2022c44b088e0112049c12b015501c602a844b12c1018e00184e480ab03545e08071012642b45b5874b03a604dc17d837510021fdc07489dd19a6015428280630a223e82074d1f7241e024a06ac0930a4201c456e82f50be9024e15d8bb880e301c44ee8add01262dac0748bc100920352074c1370a4209fa06ac1d3026e19a41a080e88127024c09b8add00e2277495781e312ca035492e91ed23ee007c88188f90eca0e2c034868b1fbe240c87986b681ab04dc0d484c11782139c5df4093809203ac5b5807113ba077c0498a5d021a3cdc0b2919f01a9024e03889dd01d62dac0498add01da0e7c2e28b45066245c430740ed83c6259409b8add023e01c44ee82e117820be41a5833511fa183c5a28b2704da040c09a8a81043e09644834093826e2b7408f809281d72b7403889dd01da012407540ed86520d045a28bc1073e1712075c1d30cbe04dc03889dd01d309fc09b8d970a422ed45e084f90ced01c656e8071067e2dac1a4860f06ee09b454081e312ca0d345e0875f026e048c0b780e90a9204ac80980691bf207ec593830323ed03a656e80710692183c1a68bc106662d14122860a81ab04dc8fb84af09522eba038c13715ba048c0b7852a80c727745da84d308a61b245cd813705a22ebc031834d15b9018e0e486c902b21c5c3cf87a3114a11545df8449208a12a44b28b27026602e41ad819480ab074c3a586e506ce334c1b9880113ba21648f784331771010e320864500e9001e11e8006805701c47eb80150086488c7ee86ed0055010e85f930b00aa3d14727804303d2018c7d192af1fb603a485f8fc70052) (ReplayFast.packedGroup 6 0x1b02008d223005e1c0438387590022307c203850a802319cc33a80430c2e00bc1dd80110e0e0b1c37285c7015a031411c81b10056013c053812b06d2049c2cb80231be2084c85f88ab1e81031633986750c2e0492056c003232d010e91186750e021d641c592c507d617ac38388d507ee09142f0402f8e0200bc95c83eb080e00441638093227a4c2a017c51d0421004633986750086182430b8039058e004428e84bd03a600bc5818a630e5649b45668aad003e0da204bc7532385004600886730cea010c30482ee802319cc33a80430c12184400f86170e6e4c543ac83770022145c08440118ce619d402186170e6e007c98a860906d2165c092823906ee0b1c00880390a3a02b4308812b094a4cb42e3811f01a9004628e82c70256025c339801f06d200e40918349008619d430b8737262a165c304861106ee031400885c701ab1c1c9119221217e085437282110a2e0eec99d838f01ca23b45028f0e818b19cc39b85950a2e33aa04bc33300720d2400f83690ce64bc414384bd16a5010e3808039058e1d641c585eb0d1e010c856812b012e0efc18381230159025e38085eb00861d6416390ad07161a3c01c8097060e0d24056c4bd13e9025e163804302561d6438085eb215a0e2c347868d07d61b0c3398675012e0abc15192f112aa09b41038ee2812f0c1c01c40438a3a0b1c38087590bd61b0c01c82e9097a06d201cc675058e1d6419880ad01aa00e404b8043139211d41a48185045d025e06284f1012e02b43ac8039066217ac36182c70386158c88b81b4818b0cc4056824b05d5025e19880ad04961d648d34043864e06143c74039a55e02b43ac8f51066219cc33a86170c1204dc21f82c701ae048401c92ff00f6098c3a991ad23b500e609080d7066219cc33a86170c1204dc21f86110072162c5b881cb016e010c06c91330f06055c0ac882916762df48ad8513085d010e3398675066200e42c5861116e204840e58617087e4abc04a851d08821ce45b1841700d6031201cc0d7058e00e40958223024d00e609080d70ce619d430481370662185c8b588010f4610fc07d86110bfa035432f80392102026c51d91a90e822d2201cd16b0ff2423c85481eb112e02dc0e688010f46045c416878b10061d544868c77200e456c21091590072172c04c8097070203dc16d81550d0a1b3414480430c95048606b83310ce619d430481370c220b1c0be89c913c636f49b685cd13d9035e33986750c1204dc30b843f01aa0cc416380d702fa27240eb83270eaa1e3c8e191a913d9035e19886730cea185c3048137087e0354163833f069211d42c582fd2352035c03d40d5815a0cc43398675058e1d644d58ac901aa0d0c1968a0f15720614957870d09e246a409041858d860e2c436822d2589048657982050c2e182421f813701af3c1c8ed40d586622b2410280ad0eb203549578af31ea236f206ac331088e110421982f6815b0cc416387010dae1bfc36a80d51356081455c8af115920cb40908af3088e04ac09b81270eaa02b4400878b0fee06140bd844115ae01ac06b4185865a055c57b9185012a0f8c39c841682430cc406a8ac9058e26ac36b8ab9065a1b54578820509ee36f206ac6d706620b1c06a832708e90356163852b06620b1c11b92ff04061fa43fc87ef10b21b5406a813700f645a42c589cb2255035619882c70dae080c11b87ef105a1fdc3d186752112160c36a86ff0e021b9430e80d525c200ac14288d111a6162c59d8b7f16fa272c4e48713255606147ec928902420f8c2e48083144a15942f682cf04e2417421a886f009e095c188428586620b1c10187e90ff208dc97f82f106d908de10187e90ff21b5c19882c7088e09fc15c8137064e45a2101c67521121b4c36a86d70e021b1419882c70eb208dc194812b05720c9c093832f064a1cd4142844725c614fc0d582031ae90cc6074802c846f1b5c1638237057304ac15c4237858e04ac29c86d50dae1b141938127065e0c9439a8285046e19d484482c713d226dc1d790ef1b450cbe08c89be86532dfc4f6812b046d0c9e194833f137d0c9633191e513d502b64d580ad15710a5e0d6829686474f2c3964319a55e4c92070c0e119ed01f60d8807c862f197c3c84065a55e019201ec03d1cf10c560f686dc81ef07a407b40c9819201d2189c01d085900fe0f5803e828309040a04311887e46645b8430985fe02f401583cd009d0b0631c83ce857f3c1c895407786ba0afc160807685fb00b451242b3a74a199415942f795ae04dc1028ae326da2b22101c203014d0bce57c813713562bcc6e182048497093c125419f89ea459a0c0c181033e233a12cc259146d0ba60e184bd05d10bbe30b80a685d71d6438642dd8c9e1b7c2b042d98a320e12168c069031d0b3e1cc8416859722fc04942bd84d2029a15dc31b0c450ae666c8475024d03861639164802b0054070408b802a022a0c5c01503150ace00a85f6832300540c842ad802a140a153c01506250a9600a82a4805b0054016407b802a01ea14dc01508e5079e00a81e6801300540044109802a042214bc01508e10a4e00a921285230054227428d802a0f0a141c0150e65018600a8060850300541b040cf802a033a13fc015264109ee00a87f284df00545444173802a05ca132c0151121098e00a8f7c819300540644259802a)))) (q (q (q (ReplayFast.packedGroup 6 0x48ca084c011041104160088a0081f700440df40f780222e42078c01126b903a600891d281cb00448fb40d98022186a06bc011042103560088ae8819300444fd40c580222c0a059c011171502ae008810e814f0044585409d8022303a04cc011014d021e008812480eb004403a404b8f1e26445148333069a287c7dc8a5a808308fc020404780224d742a040458022012a019c5cb0ada414c447401da0220b5a008c4430022111c97a401980d2062200ac30d234a057a008c0450022153c0f84011808a00442a881f0802300cc008837706061d84024862f003a00543549083063d005685f80110066005413a8303008a10d406182e101d201248b1905503e207bc8948bfb0aa6002c0078197076a1464688801911524efc22c401d802209d4022843501d2111c023868f058204ac04386e10462026485f801100660ddc3b083030dc2007400a843501860124319801907a602448a94099937a024a043c0490c66149485a81ef082e00345264047802209d4019830306ee011421a80c301d2111c02486330762021c02390b520aa07c40f786710aa608545a38f090646458c6928416808f111c00880e9018600540228047010f087c4c784b104e6013a023c0490c6642d46d7404584f20042019c01104f244f40594015803e004689e8f59227a18dc85f8305008e0f143178011060a1d84043872f001210d402e83b31a9e005496c4019809218cc65d878d1196349c34c80ab15d64d7a008c7610c5e027c00d86370d7e1d8435c868b217e44f421a8da7078a0b8492491030c664da4008869d088e012430e8045117e08e4138824520f600ac4788ebf013a3a2c6448f5f00a602642564011a7e618cc31b84f1002218bc21a87610032369c2688633273e004600880f0803318dc85f83c5088e00ca00ac6e3063a177433f90490032042c1388014815b355c253409f89a2027c00d939e813b271c83989da810f18a418640278de6009a041c2bb04d501fe9fd904480fb01a40f1404b803e029a01dd13d000d009e0248007004e3a9c03e803b0f2a3cf489e844308824abc7d983d71f520f7c7d883bb00620e0c1ce86eb0096032403f849518a24c8c1d69067224a11a440b85a9099620844fe93371f5e0fdc7d5407f81821afc01692711de5012e39b9197009500ee003913d07be00ec22092af07ae00c4060839d0dd631441d6927508d21c9c397871880fb44f403f83f70f2a10c422183d7006201f41ce86eb18a249d467487371582032203fd2af1f663eac20b85c90a3244f41ef8fb1255e3ecc2b283d71f52161c1bf83bb00621e5479e81e900fa1254833881510be18ec675839d0dd61c9c39b853718a101f63ca913d088611041ef80310182465c53886eb0191012e93a80c0804f1f34003c0071c6a009c2048e40804f001c71a808300fe0efc0038e35015a38e40138e3b013a021a013c0071c6a02540628e4300fa38fc0258e11080e009a062c0ad1c7201fc06283be815b001c1fa8e3480ff001c71a80ad00fe2f84712407f800e38d42c080d51c8618fc03f901d1c7d01fe0038e35080e38f406a8e430906178c90885c9009237ac67c807f111903562e48381009237ac0038e3500fa09445f081051c7e38dc06a8e251c7615942c3877703da19243d640d5800e38d4203933107ea38f471d92551c7102b61fa8e38810f101c71e4083881637aa003c007255e3902003c049000d01fe4388229009d001e1c680071a860e3403f8e4300920ffc003407f809e0efc71a8141009237aa003ce350106044437980831c6a37ac70c823f0b96001c721807d1c7e02042b685e31b0e3b84860807f1b82201c405862102f205d40bd886b10e236ac94280b70d96410a041ce35000e390c03e8e3f0ada020c40383c90585020e1df80071c8637ac70c8081047e21ac8ab830f0846389466b804e800f38640418007077d020e6f58e350282013a003cbe11c4a001c02740279c7a37ac08283bf02f604141df80271dae386478a804f20ca3892025cdeb03f207a405683bf004e240c20383d107ea38f471b8e3902f612141bf804b010617240438e3b08ba389418a804e818b21dc02740ad8b1215942038e3d03d2178c4818be107760f441fa8e251c6e38e4236837f0b9238ec0828a2b1c86013c31f824120b901ae0938383009d00ee00886be80730a2c8ab402f80762b240ee802f159e00e44d2806b159a14040e587530a76215c3c488b480d711040178acf158a00e40ee803b134a072c0628ac5159200ec4d28039005e2b3c00d84bb0b4e01ac9688acc80d707740358ac5003612ec01c802f159e1d342d38095255e02e439c851d082e0f8c0a3406b958a077406b80ad0a3a035401d8cd9025601ac89e8e0881af2b140ee803b134a072c0178acf018a00e206ac0ad159200ec4d292af09f61414565914b15a503164c98ad2815b2b2401d89a503ba00bc567803901722b343a98501119d010e1cd8c4a80772b240ee802f159e00e467084bb097a483c5664039958e10c456284c308662b32017c02f08862b12017c44709862b32011c51b0841006e008801b255e0c6442d8c60803700449578c950da21b4c00d91030b62007c03a8b1d0116084200dc011255e147438740118cea07d401d8037001e004401c8759255e1c344e8801a802319cc33a8701002218242f59223080e) (ReplayFast.packedGroup 6 0x5c10284bf03b5005e2208015804e081400a809919fa009c0164015802e00bc013801505f6130c0348ad701ce0a5203ed0cb0006236a00bc26d004e005c50740298162077c0804027897a005200bc017002a008e25e8136802f008c00b8015097a2be2011c01b19f9005e00b80150dca009c26181da802f0054218801702d6180c0ea80290751005e37280270bd2005400b802f068a47744868294802f009c2f4807d002a10c400b8a6b098a12ec00f8095067200aa00bc015002e459c278827d1032008a00bc0150672005c2d484ba802f17a40ec8a7111fa0b8404a912b0752005c42a871f0c0618042ff85670f321f944618aa900d204d416487dd02a1025627884f5103209f455d402780fa005401384f1081e459c1a28339005e077c00a8be9223a130c55b4027804e17a403e801504724abc04a80af0136459c1a2823b005e3dd48dc8caa8137026c00a40af802a4abc763809b89862b6204ac02701ae10642f4801503b24abc04a840b07f6026c50a8ad8813717a43a981d9075229ac7ff88cf16ae3fbc2ff80b507d2115a013c0d700fa005411c92af02ca206c28c83ed2302009c05791c10326026c0ef832b23b9026e2618ad6804f14640b28027032d01f600a807d136a026c27f817c813726d42f481d9075229ac30189a90b5610c44d3407d802a026c6e180c5160213dc03e8b56818b031c00a8dc301361d4c1f680c5158645b42788181023605f2062c0151b860cdc062908c818f00546e1809b0ea62bb405c88cf018b140457c402989fe0812013c4e92662105a011c01500462bb40cf8ae48047180c01388850046327c5804027802a1d4c0ec885915fa14ea011c0b90c0600543a981d90fde221464f92050c4e23144638ac30bce17941ac815d0d9e461c83580c7047e190c2c280230342153434f849b058a1a2200ac02700ea009c509801505c203140e98029160e036c53889af0386411c1a780d881b70e2400a40d98bd21e143e382428053005400d8388804f00548628029004e2b9c00a80c503a60e2400d8b070e8e09b4531938908622b6a014c1d103a5009e06c81ad018a074c55e80b90c0600541708029097629c400d89af160e04f40ab87470d96009c5568691033a1e0c43d91d1200d036600a80c503a609b453180290976036400d8747160d03660e980c5002a298c01484bb0172180c17084d501b204fc56d40d994c6074c0628419002a00a425d801b0eca007c28388990d86305c67b80d88053180c0b888b310f6083c8fe401581b6074c00a8069005205da06dc0c503a605d450981bf04da036a0dfc1d3018a00bc3aa801500d240240bbc43115cd036e53180b724da2c14556878b0606221438284ba8053074c0e880c50c06338480384bb0f16006c4428c9f160d005689e8adb018a16ac0e981bf02ea00a401780990eaa075c804821b15ce07e40af804f2016006c00a830a805305d40df81e515b603142d581d3255e09b402e8a63005639d430280b703c642fc122821d1cba38843dc87b50ada00a43c5887f01b640640bb876e83c7031456d85ab03c5079656d80c50b564abc509807500ba00ac38a8e750482078e0248df4837f2b6c03681d282eb05d4003806903a506b61368a6282eb05d400092f482eb06d45388175005d063e000800682eb074c17d8069028701640034077991e00cc288851f0e161d9c03b8433031e1a3c049801f2315024e3479385006633dc33e8651028501de01985110a3e1c2c89e812b02ea101c0918077012605ce02e83c480ef44f400f81bf00ed048e1c7808d04164de206fc2ad069a0992054c26d014501de1568265069a01ca02fc51f0d0d00ce28e803280bb007c68a4059800244f2026c429261900ce3ae853f035a037c2fc91c525d210cc22081e50036045c02e81ab09562ec2012c025006500c62198b76804f181405b835d00ee02a2000d223000100762188ede800322c40188027054e00043ca801d005a1ca408b401d8dd60e745168795188a00c401382a7000209148af8553003a0a74691919b0e6e045c85680c0803b04dc071801d040a2aac091926d266610fa013c001048a00c48af85530f2a1f3c82b8377005a013418592d90cae00b42209226800331143e6803119a222a4000915f0aa61bac8ba81728003091462287cd1152196401892af00021e541ce8ead003900063e6912300be009c158915123fe016425d82e50d4600020eec0b100e9073611c8074839701cc2f48054838736040e9415580e616b40aa41bf880e0f120c7c3b1093e4f5c60b9102821f094c04c407380e61e746768bbd279a01ce0c7805500e62dbc5a088010f1607441689007021e2e7a0c8cb39009d043e6768433177901ce0c8818f00aa06fc0878303165649b4039410f99da043c5de41bf99da2ef4647819119da2ef40df810f8866043a0dfca3919da2ef40c7830315c22cac09a83550a3e27820c8c2d10075043e0878bc28023004417e418980220af20c2c011056505f600882f280f3004403c405580220152045c011011505ee008819082eb0044152402d802200b209bc011026d01ee008807a82bf004414d415580221efa000c0110001051e008860e82830044148412780220a0a092c011261d048e0088280819f00440674121802209ea08bc01104dd04460088a58821f004411e410b8022)) (q (ReplayFast.packedGroup 6 0x2841ea8d2308ce3c6c0bd80d3000e053c38140a581e20914718826a812b16a41124035806a3962049c30d01de0c12046c04908064ad2041c3bb227a0f940198d15002a01bc04685ad0106013c15a82ab1c162f84716408d80de0eec89e8389000e0c341f2803300da023452d815502a609b455080b70f0e2c12046c3bb227a013c04685ab01c902361dd8033255e44f468a8e750de2020e17c8e7680af02ac09c819b04921f5a021ca47097228fa018c01105e20052008c031012a010c0ec801101062e1490488570f12024c21888b516e1004601880230062010c02b92af039a0294041801116fa02c428c8093011a10c43c1925b1052456c1f190bf082d020e01880950106010c0ec80f709fe029c29d40a580620254041803100860294053c8570f120236018808d0125029689591ef09fe2722049c4c3268102360188043086222d492d4083897a2e12021c031097a162a018c031010600c402b8093006202cc02b808d0862041c5ba80b9044207345138069160a312c3c187850736423c3cf807b0a0a12bc08d8387170e2cf46bd938b27ba010c53d81b3263a226a04ac01b00ad024e00d8b8e811b023401880b3020e074403490c5031e0c140498b7518960e6c6bd8d04812700c4046810700d243140c783050f9e07345138057139a006c0318098811b00c4041c05716d212fc03d4063809e2d740b1889b059a057a02bc0311719010e69c8098806300c4220806f00d20652018c043241e00c2021c03100ae09fc041809500c6010c21983bd0902162c6258b7080af01d4220913d0a3e1444031803100860e343b180330132023405284330a7a0f1404980a700ad02961c680a4814f08ac1db40a583721d8c21983c52206127a046c441227a14440188043071a0424001808d08c60312046c0030a2200c40218441011a0292041c09500c616ac0188043088244f473780031ce6121c052406380621104031920f138d018e019844100e6018c2828b6280c7110404a8031039a288c5b1809902de00cc0398747008644f408d80a70a2212bc5b38b650d920564046865f0f4a2ce411586590106018a046c38d011a06e499f810921f9029e1c68e09224e00dc8148476806311040538b6d012a03d40198b930e8e07444458030814f110489e8301061a001a021c441120602bc0538095088202d472e85ab032a074406382e316c610cc2888b610086048a063c5ab1c06078497240b5814e02bc001808d014902be22080af021202d417180c70a2243f2063c0af014e02d417184070006031635b80a4816b110405790d70169030e03a8d77013102d62208095014e02bc29e81ab038e396c0018e61006610cc05a92af1cbe1bbc0798b79096e312c2468b88816b06540398b610e8e1bbc2ed40af815e078429e90bf014e025422080331cba396c2d58075013201cc4e384fd16ce34e40c840af8ec6029c04a844105c6101c72e85ab015e04ec5b184af16c902be2208095014e0b8c2038e5d0b562c641828006814f110489e4095826e110425f8054810741141824071852e14ca01ec01503be4abc11c916303e244a42a88553011e420c230866b007a03f2036c239010e01b404180710e2a1a7468a8239217208e485a80948107020c0e5803300da1a7497a408380da1a740e68d1500aa4abc01785a9014e3f041bc8377010600ac039803301ae18640668015005e4abc0538fc104720c7c7cb916322520bb2053c0591c2d026e21280d6812b4abc75c930b04820f2a048c0e3002901b611c8075227a01c41bc8377012201b49578239216a44a485c916303e207bc0438daf002a153c0058309076a4d14066831e80e308e4038408fa1722112036c06d0066023a041c0590105024611c805d00e901b6036801b011f08e403a80c300e6072c041d2af005e08e4098808280db4abc01780591a2a01b40e58073010700541a58df080db020c5dd806d02ce015411c852304b208945ab4083977601b40e6816703b201543a9912b21862a0c11c90b50ebe4abc0178c4701ae4ccc1b285dd0e1901b65d48bbb09e614045db89df0daa365406b402f805e08e403a8d2f005e08e403a91291dae01248569163041a03f400a803d862e00f40e78f85047e3d5201ec3171d3e0ad473e402f847244a411c808f00924abc043826704d201d4036802f216a105c00a916303e2328c0f7854f04020034007803d0ab20de41bb8083207207144cb84df21622fec692408f84720982017c3fb07ee00bc11c83f9010e099c03a90b500b208cc036808f22c60de41bb8ca3041a44a4169831b0e1e03f41818197002a0714184809108620614039408f8472016446a406d847204c201ec0590472458c6f1803b8562023a017c3f70472323c03a402785f20f7200bc34d0055005600a8027005e01dc01982f9097600ec00b9013055a042c68a8e77098e199a01dc015088200ec00a8027005e01dc01982f9255e01b433381cb055a00f2036c015004e00bc03b84c7097500ee00a8027005e01dc25d8017098e2832013c01705f6009c01d8095014e0154036809a814f009c3aa85ab01a10256219801480770054219803b004e0d9c00a812700da44f404d920f0129026e01380150066029c80f80d4812b009c03681d7002a00cc3aa8b41196e2bb44d48347009d00ee01d8367061900ee156803a804f) (ReplayFast.packedGroup 6 0x541708055061a0024039801106824afc02787fd0fc20184334811f056d009e00a82e1061a006c0088075004e01bc0278235067e0d04082937f0c5a279c0fc808a804f0c3400d80050595004e58f8116800b0164024802706f2001400a90bf07c2004c070809f0152458a009c377217e003401e83e1002600bc01c400d806e44a4096853104da003201cc3e106f20ddc4229083021a00e43358535053201fc78d855d11f2028c1368042805f42fc1bc83770fb6453c88a90950b3a1e9c2e788fd05a60b5413681c5006e06dc057859b008500b633d801b0cf9009e00281dd000a009c1868075060a01f40168037012500b604c812121063cdc08b91b1080223e2013d0bf08620054002844107c201d40c490910196004418680b900fa434c17082d9032e070427880bd113a0a3c03d400da02a0a4a002c02f06ee00b4002400b813a0d340644005a17e0f841cd8015009200bc006800b00ee0c0c00d802722c648842bf826d048a003c035900f005210c40028c11064240cc05981b30ba20d346018b3702522f62013c039033205ea005d0bf07c200bc1bc8027001a0c2c01f916324420914005804b25b20132025c57f0c6a0fdc056403f802a0034013802f217e0de41bb8039007e021c122802900964b247dc831f202a033a025c04b254223a2025c9c30872033a01fc02f06ee0c2c85f83e1001a09b40f881ef03ee153c005933301d900e6154803905da014415a84911d9900e6027821323d63d22013c02f06ee009c016d12904da01c2013d0bf07c20054024802f06f2009c181801b007209b41228029005a4884007900f007e40cc051809e807f323c0028c108073458c016ccd10059009e00a802f06f242fc18593f9191e009c1228029138619649134027991e458c0138cd1054227b426289f0805f0034017830d060a1a4407f402f80ea0044006801505c20c3400d90bf01160f841cd802906820cfc08282190efa279a006c12b005e005485f820d07c22c7c8a7800d060609b48b18147055216a40258028801b42fc1f09115105e425400a800d09e20b84008889d061a00e4359809e8073006c8c5909f0051003601790bf07c22c7c8a7800d191e0c0c13691d6801b42fc1f08b1f05a642543d3859d1dae0c3409590bf0882079c0e28039244215fc2f5800d001e0b7436c816c8073006c16f8028806b0eec04d83c4805303e4027402581f6029c0844005800a00941229054800b005400284f103aa008c3eb88510fd2423c42a87b500d6181496085a10b4a451404b84c305c2085c12f913904b6019c05d806503d6172c1fb803506fa115c4038813007e1ec49268029005e3a3a014c457100e21ac0148038806b3a3475b914f0a5a3ad2014c5cb08ae23b440383351f25009600a8059000a13c40ea80230fae2144847806b0c0a4b042d29145012e130c0fe8213010e08e40278025097a00a412e8e1d01763702014c01500b2172c02983f71cae0e040148e03224e00dc73091c104521bc401a4029823a045461a40259bde37a41fb8df3004a12f480b40258112201c405886b10e2455c19a8dca800b01ac01184c30ea607540028025235a01a4895860d117a12f43c1908f2152021c2e5823900b2013c6f785ef209a405a012d2af098a0264035841707c600a43038057010e08e40028245013214e425e80c7004a3a4202bc05d008a030a012c059255e031c9bd8e8d1d2a379c74386f50049001629c92af082e01ac01182e1013218143a984c503aa001404080bf10a21ecc3ef887b0fae189483e859f0b4a023402b8217010e08e40638f2f04ee05fc79640c780b2453c88d83e117dd015e9579253188e09f402b828d06062d7a05fc1d500d6008c30292af000a020420b83e30c0e0b843a9806520fa1f6443f406580d6008c302908f04b6097c0d184c305c21d4c0ea859f0b4a1684043823900b2014c00a8065017e019c08e82170f6e054205fc06b0c0a423c12d85cb03d6097c05f91b30e3a0cd436581a507563d9c321914f07463f12046c2e1042e0054033814b23661bd48b94081916e1832002c09900461d4c262806b03aa07fc0638029235a44ac3068149097a1e0c3c585a5211e221404383772152486c11c808100b2013c00a86f50af605fc942876f10de001408e886b1012380c66b863b011a38a2014d2af00d602640fd841707c6130c0668303031a10c40d4801b02b630640a68029010d03360118753255e075403584c50132031c25a81f9082e0f8c261860502ce091c0c184311fbe05146a781a70fce46f4414885110f60ddc1bc804f0fae189406786f5188e054a063d2af082e0f8c261875300d2084c83e8885097a20b48de802d02ce030e21881a680fb058c04c932b11361cbc392873100fa1b6c10686b90186449c8f340c584da01aa05cd17100e902d61a680df13b64e4408940b3819204cc93689b88157052c0c7406b813202d403b801b00d602ac54f406b887e12f404c80b5016601a40588143002a10fc08f8303010e006c03b8a6f00d604d4742890715361e5c3f492a7016e29d2035c01500d6267a058c2f5002901ae058811900d502de12682450206211205ac7bd01562a743de808308822a0a059c0990f7a058403b80ab039101c685f8071202a14ca058ca9f069a267a057d0bf115102ae25e843e814f439c00183df0122))) (q (q (ReplayFast.packedGroup 5 0x2c0028001215a091405389050b220494048896f11720302005c00121ce00040018005014e02442bb8125004a433c074800f022e0a740dd8078800b0014000801f000204942bb85c10882374c185400580020f7c00090e7000206c4050859f000a45c41268577061a420c79b8011060a16cc122810f0016045c01780330bfa444478d8f6f026d002e00a830d0aee06c4050820d037a02f414792790051001600081b1002200541868319048a00e40028035015e238401440058362028405e8f0d051e0c9c014400180b2002c00281df000242fc00640058256000602c800500160004538837b05f2005400580c5002600c2000c001002a001400580c5002e00dc018857f005a00ec3b2801c80770e241df81b5098a3372018c005049a399485f8245049e024401d896f031e0efc7a382e71e7605e415a8fc321ba3d8200bc00b018a004e11390bf07c1001612780048017002c12780090026449c35f40138016093c12690bf002e3cdc84180590036002435f919707c20cec0d78012802f091402c800b049e006c00486bf273e431c47284a2801700c4122824d049e002400a818f001645c41dd84410012004408790bf00460d04034818a8017005400b824f001204ac005403d814a01aa01cc253008900de1298140806b2c5c03540338c2601aa017d1b100d5009e857806a80473a940108ea51eb600ac7d28f9d1b561594933401785e20042005c0ab077d00260028715002e008c005801700120ddc00a8049217e01bc027802722c607c48948553011e043414f82fe804f002400b8083060601dc85f804900160de41bb8005002a09b405b8027224e0f1452e80d7085205940e04027860601dc01a81730d72035c189842b00b6061c184400b802e002c011c01b0105002e00b8009002a0b840418077060601bc027800b0b5639d410e80490fb61ee43da8df51c2a1e2c43f8023225207cc70540238b5609b4122806b1c4207ec59f825506be05a2005c0230015005e0028009002e01241bc802700ee00bc9109127001e297479b8165233e12a406e402f80ee1ae47ef80dc804f0024002801706f2017c97a4017802e006c019800525e9005e004801700ee00140368379004e28c4793402782560024136806b002a005c03b800500e6015401384f1016a00a2013c00904da01ac00a8017060601dc002807300aa00a45a3834d16be044c4ed88fb057d005e002807300aa005400b8245004e00ac04a804e804f01545a3812f01be19942d492fb1ced005e03689910222005a004c027000a0b840048049217e0c34008809900ea0c1405c806f241e00d406b84f1113a018a004c027000a) (ReplayFast.packedGroup 2 0xefa002c059000e01bc02a8d15044a16a40158fc11d563d740028037098a0062002c059000e00846d587c30efe203c43e8fb1080e1c8c7dd400380024abc00480a100ba3454001810f0f9e439c1268047010a091401e801b060a164401381bb21064e2c78d88e100c203aa000c001000600148738000800b)) (q (ReplayFast.packedGroup 1 0x16400180b1000e0914126824f000201bc002801b002a01cc0058a710af1002e85f8059000e0044087835706823a947d28f5b00463e742cf90e70082) (ReplayFast.packedGroup 0 0x92af00060022000c05900022352001c1310003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27597 : (runProg 6 (evenMask 217) (s27597,get4 s27597 0) p27597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h44 h76 h82 h84 h88 h90 h94 h102 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s27597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,Z7839,(R u1 Z4 1)⟩,⟨Z960,Z5191,Z960,Z960⟩,⟨(R u102 Z1958 102),Z5858,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2811 63),(R Z6737 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5470,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2147 44),Z6071,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3018,(R Z6890 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4704,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5580 u90 90),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨Z2361,Z6302,Z2361,Z2361⟩,⟨Z3209,(R Z7120 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z693,Z4897,Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6556,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3380,(R Z7579 u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,Z5362,Z1038,Z1038⟩,⟨(R Z2002 u40 40),Z5959,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,Z6790,Z2870,Z2870⟩⟩,⟨⟨(R Z270 u38 38),Z3874,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1287 u81 81),Z5508,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2229,Z6120,Z2229,Z2229⟩,⟨(R u44 Z3085 44),Z6969,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z476,Z4767,Z476,Z476⟩,⟨(R Z1494 u94 94),Z5607,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2390,Z6402,Z2390,Z2390⟩,⟨(R u63 Z3244 63),Z7168,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z5102 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1787,(R Z5768 u106 106),Z1787,Z1787⟩,⟨(R u20 Z2654 20),Z6595,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3455,(R Z7639 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1096,(R Z5398 u106 106),Z1096,Z1096⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5996,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2926 49),Z6827,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4375 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1351,(R Z5530 u90 90),Z1351,Z1351⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6158,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R Z3122 u108 108),Z7008,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,(R Z5665 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2509 49),(R Z6452 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3262 127),(R Z7343 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5134,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,Z5787,Z1822,Z1822⟩,⟨(R Z2697 u84 84),Z6660,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3522,Z7685,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3767,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 Z1156 88),(R (R Z5424 u90 90) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2125,Z6032,Z2125,Z2125⟩,⟨Z2972,Z6847,Z2972,Z2972⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4568,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1394,(R Z5550 u90 90),Z1394,Z1394⟩,⟨Z2338,(R Z6252 u94 94),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7095,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4861 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5709,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6519 u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3295 127),Z7433,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z788 79),Z5156,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1868 u108 108),(R Z5841 u106 106),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,Z6711,Z2750,Z2750⟩,⟨Z3566,Z7733,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5328 u90 90),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5864,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z2834 127),Z6744,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3841,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1242,Z5486,Z1242,Z1242⟩,⟨(R u44 Z2151 44),Z6088,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3042,Z6920,Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4720,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5584 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2370 u38 38),Z6311,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3224,Z7128,Z3224,Z3224⟩⟩,⟨⟨Z710,Z4903,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5742,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6562,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1048,Z5371,Z1048,Z1048⟩,⟨(R u104 Z2009 104),Z5980,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6808,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z1294,(R Z5513 u90 90),Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R Z6128 u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3091 44),Z6978,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4806 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1501,Z5615,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6411,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7172,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z5107 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1796,(R Z5772 u106 106),Z1796,Z1796⟩,⟨(R u20 Z2665 20),Z6607,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3462,Z7643,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1108 82),(R Z5402 u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6015,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6831 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4444 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,(R (R Z5535 u90 90) u106 106),Z1364,Z1364⟩,⟨(R u44 Z2263 44),Z6162,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨(R u63 Z3127 63),Z7035,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 Z579 12),Z4836,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1517,(R Z5680 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2518 49),Z6482,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R Z7352 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5141 u106 106),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u44 Z1832 44),(R Z5819 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2706 49),Z6691,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R Z7695 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3774,(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u88 Z1162 88),(R Z5430 u90 90),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2134 u106 106),Z6044,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2984,Z6870,Z2984,Z2984⟩⟩,⟨⟨(R u104 Z397 104),Z4644,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u12 Z1400 12),(R Z5563 u90 90),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2343,Z6260,Z2343,Z2343⟩,⟨Z3188,Z7105,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z658 79),Z4867,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1618,Z5713,Z1618,Z1618⟩,⟨(R u49 Z2544 49),(R Z6524 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7450,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5172 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R Z5845 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2768,Z6716,Z2768,Z2768⟩,⟨Z3589,Z7755,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z979 20),(R Z5334 u90 90),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5871,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1259,(R Z5491 u106 106),Z1259,Z1259⟩,⟨Z2155,Z6094,Z2155,Z2155⟩,⟨(R u127 Z3051 127),Z6928,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4755,Z459,Z459⟩,⟨Z1452,(R Z5591 u106 106),Z1452,Z1452⟩,⟨(R u102 Z2376 102),Z6328,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3229 u94 94),Z7135,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z719,Z5078,Z719,Z719⟩,⟨(R Z1734 u38 38),Z5751,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2623 113),Z6568,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3412,Z7602,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3697,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R Z1071 u81 81),Z5376,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5985 u94 94),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 Z2897 104),Z6817,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z293 102),Z3886,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1301,(R Z5519 u90 90),Z1301,Z1301⟩,⟨(R u44 Z2247 44),Z6135,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3108,(R Z6989 u94 94),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4815 u90 90),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1505,(R Z5634 u106 106),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6428,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7304,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z5112 u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,Z5777,Z1812,Z1812⟩,⟨Z2678,Z6618,Z2678,Z2678⟩,⟨Z3467,Z7649,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1121 82),Z5411,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u104 Z2081 104),Z6020,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2946 113),(R Z6837 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4525 u106 106),Z353,Z353⟩,⟨Z1371,(R Z5540 u90 90),Z1371,Z1371⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨(R u127 Z3151 127),(R Z7057 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u12 Z586 12),Z4843,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1521,(R Z5692 u106 106),Z1521,Z1521⟩,⟨(R u113 Z2526 113),(R Z6495 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),Z7395,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5147,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 Z1845 104),Z5828,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),Z6699,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,(R Z7709 u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1212 88),Z5443,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2139 44),(R Z6058 u94 94),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2990,Z6879,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z408 1),(R Z4660 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1405 20),(R (R Z5567 u90 90) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3195,Z7109,Z3195,Z3195⟩⟩,⟨⟨Z676,(R Z4884 u106 106),Z676,Z676⟩,⟨Z1629,(R Z5725 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2568 113),(R Z6532 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3321,Z7467,Z3321,Z3321⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R Z5176 u106 106),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u90 90)⟩,⟨(R u102 Z1906 102),(R Z5849 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2779 u38 38),Z6722,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3596,Z7765,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5342,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1977,Z5942,Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6781,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z3861,Z258,Z258⟩,⟨(R (R Z1282 u81 81) u90 90),Z5497,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u44 Z2192 44),Z6099,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3062 127),Z6934,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4761 u106 106),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1471,Z5598,Z1471,Z1471⟩,⟨(R u102 Z2383 102),Z6340,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),Z7144,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z723 u94 94),(R Z5088 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1762 u106 106),Z5764,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),Z6587,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3434,Z7631,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3727,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,Z5381,Z1076,Z1076⟩,⟨(R u104 Z2061 104),Z5991,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6821,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z309 15),Z4184,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5525 u90 90) u106 106),Z1341,Z1341⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6147,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R Z3118 u108 108),Z6998,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4822 u90 90),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1509,Z5653,Z1509,Z1509⟩,⟨Z2454,Z6444,Z2454,Z2454⟩,⟨(R u127 Z3258 127),Z7331,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z750 79),Z5123,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z5783,Z1817,Z1817⟩,⟨Z2690,Z6624,Z2690,Z2690⟩,⟨Z3514,Z7677,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),Z5415,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2099,Z6026,Z2099,Z2099⟩,⟨(R u113 Z2955 113),Z6842,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4540,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1389,(R Z5546 u90 90),Z1389,Z1389⟩,⟨Z2327,Z6244,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z7070,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4852 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5702,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6503 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),Z7422,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5152,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1854,Z5834,Z1854,Z1854⟩,⟨(R u113 Z2739 113),Z6704,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3559,(R Z7728 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1223 88),(R Z5457 u106 106),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2143,Z6063,Z2143,Z2143⟩,⟨(R (R Z3014 u90 90) u106 106),Z6883,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4680,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u12 Z1410 12),(R (R Z5571 u90 90) u106 106),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2354,Z6288,Z2354,Z2354⟩,⟨Z3199,Z7116,Z3199,Z3199⟩⟩,⟨⟨Z688,(R Z4888 u106 106),Z688,Z688⟩,⟨(R u88 Z1650 88),Z5731,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2572 113),Z6539,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3327,Z7488,Z3327,Z3327⟩⟩,⟨⟨Z917,Z5186,Z917,Z917⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5853,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u102 Z2799 102),Z6732,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3614,Z7794,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,Z7842,(R u1 Z6 1)⟩,⟨Z961,Z5192,Z961,Z961⟩,⟨(R u102 Z1959 102),Z5859,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),Z6738,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5471,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u44 Z2148 44),Z6072,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4705,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z5581 u90 90),Z1427,Z1427⟩,⟨Z2364,(R Z6306 u94 94),Z2364,Z2364⟩,⟨Z3214,(R Z7125 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z694,Z4899,Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6558,Z2594,Z2594⟩,⟨Z3392,(R Z7585 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,Z5363,Z1044,Z1044⟩,⟨Z2003,Z5960,Z2003,Z2003⟩,⟨(R (R Z2882 u24 24) u40 40),Z6791,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3875,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1289,(R Z5509 u90 90),Z1289,Z1289⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨Z3086,Z6970,Z3086,Z3086⟩⟩,⟨⟨Z478,Z4789,Z478,Z478⟩,⟨(R Z1495 u94 94),(R Z5610 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u102 Z2394 102),Z6404,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),Z7169,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z5103 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,(R Z5769 u106 106),Z1788,Z1788⟩,⟨(R u20 Z2656 20),Z6596,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3456,(R Z7640 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z5399 u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5999,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2927 49),Z6828,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4391 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,(R Z5531 u90 90),Z1355,Z1355⟩,⟨(R u44 (R u12 Z2260 12) 44),Z6159,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R Z3123 u108 108),Z7026,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z556 79),Z4830,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1514,Z5668,Z1514,Z1514⟩,⟨(R u49 Z2510 49),Z6454,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),(R Z7344 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5136,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u44 Z1826 44),Z5788,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2698 u84 84),Z6664,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3524,Z7687,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3769,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1158 88),(R Z5427 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2130 u106 106),Z6039,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6853,Z2977,Z2977⟩⟩,⟨⟨(R u88 Z391 88),Z4576,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1396 20),(R (R Z5559 u90 90) u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2340,Z6254,Z2340,Z2340⟩,⟨Z3175,(R Z7096 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z647 79),Z4864,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5710 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,(R Z6520 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3296 127),(R Z7441 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z5165 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z5842 u106 106),Z1871,Z1871⟩,⟨Z2753,Z6712,Z2753,Z2753⟩,⟨Z3572,Z7738,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5329 u90 90),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5865,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z2837 127),Z6745,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,(R Z5488 u106 106),Z1254,Z1254⟩,⟨(R u44 Z2152 44),Z6090,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3045 127),(R Z6921 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4724,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5585 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2372 u38 38),Z6312,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3225 u94 94),Z7131,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z712,(R Z5074 u90 90),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6563,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,Z7594,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,Z5372,Z1051,Z1051⟩,⟨(R u104 Z2010 104),Z5981,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2886,Z6809,Z2886,Z2886⟩⟩,⟨⟨(R u102 Z288 102),Z3881,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1295,(R (R Z5514 u90 90) u106 106),Z1295,Z1295⟩,⟨(R Z2240 u108 108),Z6130,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3099,Z6979,Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4809,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1502,Z5616,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6412,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7295,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5108 u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,(R Z5773 u106 106),Z1799,Z1799⟩,⟨(R u20 Z2666 20),Z6608,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3463,Z7644,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1109 82),Z5404,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6016,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2935,(R Z6833 u94 94),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z343 79),Z4464,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z5537 u90 90),Z1366,Z1366⟩,⟨Z2295,Z6163,Z2295,Z2295⟩,⟨(R u63 Z3128 63),Z7036,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4837,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1518,Z5683,Z1518,Z1518⟩,⟨(R u49 Z2522 49),Z6486,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3268 63),Z7360,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z760 15),Z5143,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z1833 44),(R Z5820 u106 106),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2707 49),Z6692,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3538,(R Z7696 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3794,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1181,Z5431,Z1181,Z1181⟩,⟨Z2135,Z6050,Z2135,Z2135⟩,⟨Z2986,Z6871,Z2986,Z2986⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4649 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5564 u90 90),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3190,Z7106,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z660 79),Z4879,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1619,Z5714,Z1619,Z1619⟩,⟨(R u49 Z2546 49),(R Z6527 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z7451,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5846 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2776 u38 38),Z6719,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3591,Z7757,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z980 20),(R Z5336 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u102 Z1968 102),Z5872,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2847 127),(R Z6768 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1260,(R Z5492 u106 106),Z1260,Z1260⟩,⟨Z2156,Z6095,Z2156,Z2156⟩,⟨(R u127 Z3056 127),Z6929,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4756,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1454,Z5592,Z1454,Z1454⟩,⟨Z2377,Z6335,Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z7136,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z5081 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1735 u38 38),Z5752,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2624 113),Z6571,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3415,Z7604,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u81 81),Z5378,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5986 u94 94),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6818 u94 94),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z294,Z4008,Z294,Z294⟩,⟨Z1304,(R Z5520 u90 90),Z1304,Z1304⟩,⟨(R u44 Z2248 44),Z6136,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3110,(R Z6991 u94 94),Z3110,Z3110⟩⟩,⟨⟨Z512,(R Z4816 u90 90),Z512,Z512⟩,⟨Z1506,(R Z5635 u106 106),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6436,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),Z7306,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z5113 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,Z5779,Z1813,Z1813⟩,⟨Z2681,Z6619,Z2681,Z2681⟩,⟨Z3508,Z7650,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,Z5412,Z1129,Z1129⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6838 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,(R Z4527 u106 106),Z354,Z354⟩,⟨Z1375,(R Z5541 u90 90),Z1375,Z1375⟩,⟨Z2318,Z6234,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7058,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,Z4845,Z618,Z618⟩,⟨Z1522,Z5694,Z1522,Z1522⟩,⟨(R u113 Z2527 113),(R Z6496 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7397,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5149,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,⟨(R u113 Z2732 113),Z6700,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3543,(R Z7711 u94 94),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3814,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 Z1216 88),Z5448,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2140 44),(R Z6059 u94 94),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2992,Z6880,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),(R Z4665 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u12 Z1406 12),(R (R Z5568 u90 90) u106 106),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2349,Z6282,Z2349,Z2349⟩,⟨Z3196,Z7112,Z3196,Z3196⟩⟩,⟨⟨Z679,(R Z4885 u106 106),Z679,Z679⟩,⟨(R Z1630 u24 24),Z5727,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),Z6535,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,Z7478,Z3324,Z3324⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u84 84),(R Z5177 u106 106),(R (R u82 (R Z913 u81 81) 82) u84 84),(R (R u82 (R Z913 u81 81) 82) u84 84)⟩,⟨Z1923,(R Z5850 u106 106),Z1923,Z1923⟩,⟨(R u102 Z2787 102),Z6723,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3598,Z7766,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5352,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨Z2855,(R Z6782 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨(R (R Z1283 u81 81) u90 90),Z5499,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u44 Z2197 44),Z6100,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3063 127),Z6943,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z472 12),Z4763,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1490,(R Z5601 u106 106),Z1490,Z1490⟩,⟨Z2384,Z6344,Z2384,Z2384⟩,⟨(R u63 Z3238 63),Z7159,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z728 15),Z5090,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5765,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z6588,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3436,Z7632,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3729,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1084,(R Z5390 u106 106),Z1084,Z1084⟩,⟨(R u104 Z2063 104),Z5992,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2912,Z6823,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z314 15),Z4323,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1343,(R Z5527 u90 90),Z1343,Z1343⟩,⟨(R u44 Z2253 44),Z6148,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3119,Z6999,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z531 15),(R Z4823 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R Z5656 u106 106),Z1510,Z1510⟩,⟨(R Z2478 u40 40),Z6446,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7332 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),Z5127,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,Z5784,Z1818,Z1818⟩,⟨Z2694,Z6627,Z2694,Z2694⟩,⟨Z3515,Z7682,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),Z5417,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,Z6027,Z2107,Z2107⟩,⟨(R u113 Z2956 113),Z6844,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4544,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1390,(R Z5547 u90 90),Z1390,Z1390⟩,⟨Z2328,Z6246,Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7071 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4855,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5703,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6504 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7423 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5153,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1856 104),(R Z5838 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2743 113),Z6706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3560,(R Z7730 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R Z1229 u84 84) 88),Z5460,(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2144,Z6064,Z2144,Z2144⟩,⟨(R (R Z3015 u90 90) u106 106),Z6886,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4688,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5573 u90 90),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨Z2355,Z6290,Z2355,Z2355⟩,⟨Z3200,Z7117,Z3200,Z3200⟩⟩,⟨⟨Z689,Z4890,Z689,Z689⟩,⟨(R Z1655 u94 94),(R Z5732 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6540,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3372,(R Z7567 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u20 Z922 20),Z5187,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5855,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2801,Z6733,Z2801,Z2801⟩,⟨Z3615,Z7795,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7852,(R u1 Z7 1)⟩,⟨(R (R Z964 u81 81) u84 84),Z5317,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u102 Z1960 102),Z5860,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6739,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3831,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1235,Z5472,Z1235,Z1235⟩,⟨(R u44 Z2149 44),Z6080,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3030 63),Z6900,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4712,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5582 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2367,(R Z6308 u94 94),Z2367,Z2367⟩,⟨Z3215,(R Z7126 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4900,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),Z6559,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,(R Z7586 u94 94),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1045,(R Z5366 u106 106),Z1045,Z1045⟩,⟨(R u104 Z2004 104),Z5968,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6806,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1291,(R Z5510 u90 90),Z1291,Z1291⟩,⟨(R Z2236 u108 108),(R Z6125 u94 94),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3087 44),(R Z6971 u94 94),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z484,(R Z4792 u106 106),Z484,Z484⟩,⟨(R Z1496 u94 94),Z5613,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2397 u106 106),(R Z6408 u94 94),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3248 127),Z7170,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z5104 u90 90),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1789,(R Z5770 u106 106),Z1789,Z1789⟩,⟨(R u20 Z2660 20),Z6599,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3458,(R Z7641 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R Z5400 u106 106),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6000,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6829 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4417 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1357,(R Z5532 u90 90),Z1357,Z1357⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6160,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3124,Z7031,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R Z4831 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1515,Z5669,Z1515,Z1515⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7350 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5137,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u44 Z1827 44),(R Z5817 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2699 u84 84),Z6668,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3525,(R Z7688 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3771,(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R u88 Z1159 88),(R Z5428 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2131 u106 106),Z6040,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,Z6854,Z2978,Z2978⟩⟩,⟨⟨(R u104 Z392 104),Z4584,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u12 Z1397 12),(R Z5561 u90 90),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2341,Z6255,Z2341,Z2341⟩,⟨Z3177,Z7097,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z648 79),Z4865,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5711,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R Z6521 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7443 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z794 79),Z5168,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),(R Z5843 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2757,Z6713,Z2757,Z2757⟩,⟨Z3575,Z7739,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u81 81),(R Z5330 u90 90),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5869,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2840 127),Z6746,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3845,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1256,(R Z5489 u106 106),Z1256,Z1256⟩,⟨Z2153,Z6091,Z2153,Z2153⟩,⟨(R u127 Z3049 127),Z6922,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4732,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5586 u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2373 u38 38),Z6314,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3227 u94 94),Z7133,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z715,Z5076,Z715,Z715⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6564,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,Z7595,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3686,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z5374,Z1058,Z1058⟩,⟨(R u104 Z2013 104),Z5982,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2892 88),Z6815,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u102 Z289 102),Z3884,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1298,(R Z5517 u90 90),Z1298,Z1298⟩,⟨Z2241,Z6131,Z2241,Z2241⟩,⟨Z3101,Z6980,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4811,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1503,(R Z5632 u106 106),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6414,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7296 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z5110 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R u20 Z2667 20),Z6615,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3464,Z7646,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3749,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u82 Z1114 82) 88),Z5407,(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u104 Z2073 104),Z6018,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2940 113),(R Z6835 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4516,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z5538 u90 90),Z1369,Z1369⟩,⟨Z2300,Z6164,Z2300,Z2300⟩,⟨(R u63 Z3137 63),Z7055,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4838,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1519,(R Z5689 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z6492,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7361,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z761 15),Z5144,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R Z5822 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2719 49),Z6695,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3539,(R Z7702 u94 94),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3799,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 Z1210 88),(R Z5436 u106 106),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u44 Z2137 44),Z6052,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2987,Z6873,Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4652 u106 106),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u20 Z1403 20),(R Z5565 u90 90),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨Z3193,(R Z7107 u94 94),Z3193,Z3193⟩⟩,⟨⟨Z669,Z4881,Z669,Z669⟩,⟨(R Z1627 u24 24),Z5715,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6528 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z7452,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5847 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2777 u38 38),(R Z6720 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3593,Z7758,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z990 20),(R Z5338 u90 90),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u102 Z1970 102),Z5890,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2849 127),Z6776,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1273,(R Z5493 u106 106),Z1273,Z1273⟩,⟨Z2189,Z6096,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6930,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z462 12),Z4757,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1464,Z5594,Z1464,Z1464⟩,⟨Z2378,Z6336,Z2378,Z2378⟩,⟨(R u63 Z3233 63),Z7142,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z721 u94 94),Z5084,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1736,(R Z5761 u106 106),Z1736,Z1736⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,Z7611,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3725,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1074 u81 81),Z5379,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5988 u94 94),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2903 88),Z6819,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z302 15),Z4148,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R Z5521 u90 90),Z1307,Z1307⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6139,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3112,Z6992,Z3112,Z3112⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4818 u90 90),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1507,(R Z5637 u106 106),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6438,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7321 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z5114 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,Z5780,Z1814,Z1814⟩,⟨Z2684,Z6620,Z2684,Z2684⟩,⟨Z3510,Z7651,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1141,Z5413,Z1141,Z1141⟩,⟨Z2084,Z6023,Z2084,Z2084⟩,⟨(R u113 Z2952 113),Z6839,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z364,(R Z4528 u106 106),Z364,Z364⟩,⟨Z1376,(R Z5543 u90 90),Z1376,Z1376⟩,⟨Z2319,Z6236,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7066,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4848,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1553,Z5696,Z1553,Z1553⟩,⟨(R u113 Z2528 113),(R Z6498 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z7412 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R Z5150 u106 106),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 Z1850 104),Z5832,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2733 113),Z6702,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3553,(R Z7720 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3816,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 Z1217 88),Z5450,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2141,(R Z6060 u94 94),Z2141,Z2141⟩,⟨Z3002,Z6881,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),(R Z4668 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z5569 u90 90) u106 106),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨Z2351,Z6284,Z2351,Z2351⟩,⟨Z3197,Z7114,Z3197,Z3197⟩⟩,⟨⟨Z682,(R Z4886 u106 106),Z682,Z682⟩,⟨(R Z1631 u24 24),Z5728,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),Z6536,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,Z7484,Z3325,Z3325⟩⟩,⟨⟨(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),Z5179,(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z914 u81 81) 82) u84 84) u90 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5851 u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u102 Z2793 102),Z6728,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3604,Z7767,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3661,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),Z5353,(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1990,Z5955,Z1990,Z1990⟩,⟨Z2859,Z6783,Z2859,Z2859⟩⟩,⟨⟨Z268,Z3868,Z268,Z268⟩,⟨(R (R Z1285 u81 81) u90 90),Z5504,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u44 Z2198 44),Z6106,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3071,Z6945,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z473 12),Z4764,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1491,Z5604,Z1491,Z1491⟩,⟨(R u102 Z2388 102),Z6346,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),Z7161,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5095 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,Z5766,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z6591,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R Z7633 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨Z1085,Z5393,Z1085,Z1085⟩,⟨(R u104 Z2064 104),Z5994,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6825,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4356,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1349,(R Z5528 u90 90),Z1349,Z1349⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6155,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R Z3120 u108 108),Z7000,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4824 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1511,Z5659,Z1511,Z1511⟩,⟨(R u104 Z2495 104),Z6448,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3260 127),Z7333,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),Z5128,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u44 Z1820 44),Z5785,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2695 u84 84),Z6628,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3517,Z7683,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R Z5421 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,Z6028,Z2108,Z2108⟩,⟨(R u113 Z2958 113),Z6845,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4552,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1392,(R Z5548 u90 90),Z1392,Z1392⟩,⟨Z2329,Z6248,Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z7080,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4857,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5704,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R Z6511 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),Z7431,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z786 79),Z5154,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1857 104),(R Z5839 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2744 113),Z6707,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3561,(R Z7731 u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z194,Z3827,Z194,Z194⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5466 u106 106),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2145,Z6067,Z2145,Z2145⟩,⟨(R (R Z3016 u90 90) u106 106),Z6888,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z429,Z4689,Z429,Z429⟩,⟨(R u20 Z1412 20),(R Z5577 u90 90),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2358,Z6292,Z2358,Z2358⟩,⟨Z3201,(R Z7118 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z690,Z4892,Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6548,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z7577,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z923 20),Z5188,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨(R u102 Z1955 102),Z5856,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,Z6735,Z2806,Z2806⟩,⟨Z3616,Z7796,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z5320 u106 106),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5863,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u63 Z2826 63),Z6742,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1236,(R Z5481 u106 106),Z1236,Z1236⟩,⟨(R u44 Z2150 44),Z6087,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3037 63),Z6917,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4716,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5583 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2369 u38 38),Z6310,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3220,(R Z7127 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z704,Z4901,Z704,Z704⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5739,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6560,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z7587 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1046,Z5369,Z1046,Z1046⟩,⟨(R u104 Z2006 104),Z5970,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6807 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u38 38),Z3879,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1292,(R Z5511 u90 90),Z1292,Z1292⟩,⟨(R Z2237 u108 108),(R Z6127 u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u44 Z3088 44),Z6972,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4799 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),Z5614,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2401,Z6410,Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z7171,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z5105 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1791,(R Z5771 u106 106),Z1791,Z1791⟩,⟨Z2664,Z6600,Z2664,Z2664⟩,⟨Z3460,(R Z7642 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3742,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1106 88),(R Z5401 u106 106),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6008,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6830 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4419 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R Z5534 u90 90),Z1362,Z1362⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6161,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R u63 Z3125 63),Z7032,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4834,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1516,Z5671,Z1516,Z1516⟩,⟨(R u49 Z2515 49),Z6460,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7351 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z758,Z5138,Z758,Z758⟩,⟨Z1828,(R Z5818 u106 106),Z1828,Z1828⟩,⟨Z2700,Z6672,Z2700,Z2700⟩,⟨Z3528,(R Z7694 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z3773,(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u88 Z1161 88),(R Z5429 u90 90),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2133 u106 106),Z6042,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2981,Z6855,Z2981,Z2981⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4636,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u20 Z1399 20),(R Z5562 u90 90),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2342,Z6256,Z2342,Z2342⟩,⟨Z3182,Z7104,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z656 79),Z4866,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R Z6522 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3300 127),Z7444,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z810 u76 76),Z5171,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),(R Z5844 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2766,Z6715,Z2766,Z2766⟩,⟨Z3578,Z7740,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z978 20),(R (R Z5333 u90 90) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5870,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1257,(R Z5490 u106 106),Z1257,Z1257⟩,⟨Z2154,Z6092,Z2154,Z2154⟩,⟨(R u127 Z3050 127),Z6924,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4754 u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,Z5587,Z1447,Z1447⟩,⟨(R Z2374 u38 38),Z6320,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3228 u94 94),Z7134,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R Z718 u94 94),Z5077,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1733 u38 38),Z5749,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2622 113),Z6567,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3403,Z7596,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u81 81),(R Z5375 u106 106),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2029,Z5984,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6816,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3885,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1300,(R Z5518 u90 90),Z1300,Z1300⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6132,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3106,Z6981,Z3106,Z3106⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4813 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1504,(R Z5633 u106 106),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6416,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7297,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z5111 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z5776,Z1808,Z1808⟩,⟨Z2668,Z6616,Z2668,Z2668⟩,⟨Z3465,Z7648,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u82 Z1115 82) 88),Z5408,(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u104 Z2074 104),Z6019,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2943 113),(R Z6836 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4524,Z349,Z349⟩,⟨Z1370,(R Z5539 u90 90),Z1370,Z1370⟩,⟨Z2312,Z6166,Z2312,Z2312⟩,⟨(R u63 Z3140 63),Z7056,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),(R Z4842 u106 106),(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1520,(R Z5690 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2525 113),(R Z6494 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7369,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z762 15),Z5145,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u44 Z1838 44),Z5824,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2727 113),Z6696,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,(R Z7704 u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3810,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u88 Z1211 88),Z5439,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨(R u44 Z2138 44),Z6054,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2989,Z6878,Z2989,Z2989⟩⟩,⟨⟨Z406,(R Z4657 u106 106),Z406,Z406⟩,⟨(R u12 Z1404 12),(R (R Z5566 u90 90) u106 106),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2347,Z6279,Z2347,Z2347⟩,⟨Z3194,Z7108,Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4883 u106 106),Z671,Z671⟩,⟨(R Z1628 u24 24),Z5716,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6531 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z7458,Z3320,Z3320⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R Z5175 u106 106),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u90 90)⟩,⟨(R u102 Z1905 102),(R Z5848 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2778 u38 38),Z6721,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3595,Z7764,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z5339 u90 90),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u102 Z1975 102),Z5915,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),Z6777,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3855,Z249,Z249⟩,⟨Z1280,Z5495,Z1280,Z1280⟩,⟨(R u44 Z2191 44),Z6098,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3061 127),Z6931,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z465,Z4758,Z465,Z465⟩,⟨Z1470,Z5597,Z1470,Z1470⟩,⟨(R u102 Z2382 102),Z6338,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),Z7143,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z722 u94 94),Z5087,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1737 u38 38),Z5763,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),Z6580,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3432,Z7630,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3726,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z1075 u81 81),Z5380,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5990,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6820,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z308 15),Z4168,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1314 u18 18),(R Z5522 u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6140,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3115,Z6993,Z3115,Z3115⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4819 u90 90) u106 106),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1508,Z5649,Z1508,Z1508⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6440,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),Z7330,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z5120 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨Z2687,Z6623,Z2687,Z2687⟩,⟨Z3512,Z7659,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1142,Z5414,Z1142,Z1142⟩,⟨Z2096,Z6024,Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z6840,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4536,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1388,(R (R Z5544 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4849,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5701,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6500 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7421,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),Z5151,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z1851 104),Z5833,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),Z6703,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3557,(R Z7727 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3817,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1222 88),Z5453,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2142,Z6062,Z2142,Z2142⟩,⟨(R Z3013 u90 90),Z6882,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4669 u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u20 Z1409 20),(R (R Z5570 u90 90) u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2352,Z6286,Z2352,Z2352⟩,⟨Z3198,Z7115,Z3198,Z3198⟩⟩,⟨⟨Z685,(R Z4887 u106 106),Z685,Z685⟩,⟨(R u88 Z1649 88),Z5730,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6538,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3326,Z7487,Z3326,Z3326⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z5183,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5852 u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u102 Z2796 102),Z6729,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3613,Z7768,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3663,Z35,Z35⟩,⟨Z1023,Z5361,Z1023,Z1023⟩,⟨(R Z2001 u40 40),Z5956,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,Z6784,Z2860,Z2860⟩⟩,⟨⟨(R Z269 u38 38),Z3873,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5505,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2205,Z6112,Z2205,Z2205⟩,⟨(R u44 Z3079 44),(R Z6960 u94 94),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u12 Z475 12),Z4766,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1492,Z5606,Z1492,Z1492⟩,⟨(R u102 Z2389 102),Z6348,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),Z5098,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1786,Z5767,Z1786,Z1786⟩,⟨Z2647,Z6592,Z2647,Z2647⟩,⟨Z3452,(R Z7635 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1086,(R Z5397 u106 106),Z1086,Z1086⟩,⟨(R u104 Z2065 104),Z5995,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2921 49),Z6826,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z4364,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1350,(R Z5529 u90 90),Z1350,Z1350⟩,⟨(R u44 (R u12 Z2257 12) 44),Z6156,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R Z3121 u108 108),Z7006,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4825 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,Z5662,Z1512,Z1512⟩,⟨(R Z2503 u108 108),(R Z6450 u94 94),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3261 127),Z7341,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z5131 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1821,Z5786,Z1821,Z1821⟩,⟨(R Z2696 u84 84),Z6659,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3521,Z7684,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R Z1154 u24 24),(R Z5423 u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,Z6031,Z2121,Z2121⟩,⟨Z2965,Z6846,Z2965,Z2965⟩⟩,⟨⟨(R u104 Z386 104),(R Z4564 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1393,(R Z5549 u90 90),Z1393,Z1393⟩,⟨Z2331,(R Z6250 u94 94),Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z7081,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5707,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2537 113),(R Z6512 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),Z7432,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z787 79),Z5155,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1863 104),(R Z5840 u106 106),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z6708,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3563,(R Z7732 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3828,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z5469,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2146,Z6068,Z2146,Z2146⟩,⟨(R (R Z3017 u90 90) u106 106),Z6889,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4696,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1413 12),(R Z5579 u90 90),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2360,Z6300,Z2360,Z2360⟩,⟨Z3208,(R Z7119 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z691,Z4894,Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5734 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6555,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3378,(R Z7578 u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u20 Z924 20),Z5189,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1957 102),Z5857,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2808 63),Z6736,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3617,Z7813,Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27597 ok27597)
