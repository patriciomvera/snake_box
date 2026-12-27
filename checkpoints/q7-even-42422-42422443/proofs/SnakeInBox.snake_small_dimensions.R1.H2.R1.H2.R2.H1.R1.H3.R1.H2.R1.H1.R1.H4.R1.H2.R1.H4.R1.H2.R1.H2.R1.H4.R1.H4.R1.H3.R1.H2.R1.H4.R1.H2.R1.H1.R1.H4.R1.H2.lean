import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s26049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 1564833) (lf 1116978477548535836) (lf 1564833) (lf 1564833)) (node (lf 97926681079912863791333380) (lf 1004413776705437704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605864921497911300) (lf 3506545) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 7516815400) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495245658989821964) (lf 1099000916034355242) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 8255332435) (lf 9002920925262728740900) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784712) (lf 9297861658262689251352) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412517) (lf 9150512901047276126260) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430036119) (lf 8117233999950018412552) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 945866977925742652) (lf 2056315) (lf 2056315))) (node (node (lf 31337759301653) (lf 8043744270026546003992) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107974297) (lf 1008916274136842312) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 8560027917512914272268) (lf 778327) (lf 778327)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3424585) (lf 1409359877) (lf 1409359877)) (node (lf 2214797329) (lf 900815587817930792) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 1004423672578670604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807456308923179341512744) (lf 8560181044298291658772) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033517067) (lf 3375485) (lf 5033517067) (lf 5033517067)) (node (lf 1053937981793255562) (lf 8264952088618760306734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190289) (lf 1044957721445335096) (lf 15101190289) (lf 15101190289)) (node (lf 13724936101522781798452) (lf 7231952432688632627242) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 8264925054926368129048) (lf 5570207763) (lf 5570207763)) (node (lf 134702322573477) (lf 864791191529979958) (lf 134702322573477) (lf 134702322573477)) (node (lf 1646745) (lf 6789149491433807593480) (lf 1646745) (lf 1646745)) (node (lf 68727732084829) (lf 8560280153176907939914) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416393353) (lf 85767007567900) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109995) (lf 1008919572671742028) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 7748434228663000907788) (lf 843877) (lf 843877)) (lf 3375377))) (node (node (node (lf 11074183301) (lf 3342675) (lf 11074183301) (lf 11074183301)) (node (lf 319523) (lf 98963563118632) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 1044957719029415956) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 7231889378995314442276) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167521805) (lf 136347495235619) (lf 5167521805) (lf 5167521805)) (node (lf 11745452175) (lf 1008901981559586862) (lf 11745452175) (lf 11745452175)) (node (lf 14698602707) (lf 1004418178912763974) (lf 14698602707) (lf 14698602707)) (node (lf 16712130791) (lf 1098976173398392882) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931263069331474) (lf 7600878297068635340824) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 135802102669491) (lf 9150593966940080570422) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 7748461248061741924360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105595)) (node (node (lf 1286173) (lf 8264952078723155656732) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 9150593980134220103758) (lf 8389140541) (lf 8389140541)) (node (lf 1876131) (lf 1098955282677465100) (lf 1876131) (lf 1876131)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 1368103) (lf 927847081589604392) (lf 1368103) (lf 1368103)) (node (lf 50032947060747) (lf 1004400584578973734) (lf 50032947060747) (lf 50032947060747)) (node (lf 7449960527) (lf 909817289648865316) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 9150395787665754980368) (lf 5301723143) (lf 5301723143)) (node (lf 133603213615283) (lf 864790092018352180) (lf 133603213615283) (lf 133603213615283)) (node (lf 1613973) (lf 6124949611188743929864) (lf 1613973) (lf 1613973)) (node (lf 16712130805) (lf 9002902921859335503928) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910035) (lf 8265042148516679974936) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558553) (lf 1116994970223247418) (lf 35737953558553) (lf 35737953558553)) (node (lf 12839492374438441861196) (lf 8560280116893024223240) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 8658067569)) (node (node (lf 720662262378037388) (lf 8043645193033766928412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11806492703664705568800) (lf 14965792828) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908965) (lf 6567779561946705330196) (lf 1908965) (lf 1908965)) (lf 3391789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 8265069172313467502620) (lf 1564827) (lf 1564827)) (node (lf 15369543813) (lf 1099000913752653832) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 882786895388966932) (lf 16040911015) (lf 16040911015))) (node (node (lf 684626317392527492) (lf 3277173) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 1117005965339246632) (lf 57727112224777) (lf 57727112224777)) (node (lf 61028197556239) (lf 1004411580500721714) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846332147) (lf 9003001990056021557284) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 864774695634141208) (lf 9731956873) (lf 9731956873)) (node (lf 64325524332597) (lf 9150566944242804670516) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843415) (lf 6272631650169745866760) (lf 1843415) (lf 1843415)) (node (lf 8255135803) (lf 1044956066809086012) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 981868289167409176) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288703129) (lf 927851481917931592) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827031) (lf 747674507984289804) (lf 1827031) (lf 1827031)) (lf 3293443))) (node (node (node (lf 2483134469) (lf 3293515) (lf 2483134469) (lf 2483134469)) (node (lf 6509830161) (lf 1008901980485435432) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 1004393986301149204) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542600) (lf 8560280123490093989908) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 2885984269) (lf 8264979110216524578862) (lf 2885984269) (lf 2885984269)) (node (lf 13826064528) (lf 122609103093820) (lf 13826064528) (lf 13826064528)) (node (lf 139104933028021) (lf 1044928579018129450) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5570453523) (lf 7084360455804573614104) (lf 5570453523) (lf 5570453523)) (node (lf 134702322458773) (lf 8265042165009354391606) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133398278219) (lf 6567806576947399835656) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025499227422780)) (node (node (lf 6107144219) (lf 85769423487004) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 119854284357708) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 7231952416195958210572) (lf 942183) (lf 942183)) (lf 3522833))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (node (lf 1368227) (lf 963870381587218472) (lf 1368227) (lf 1368227)) (node (lf 15638012101) (lf 1004396186398179364) (lf 15638012101) (lf 15638012101)) (node (lf 15772246187) (lf 6789203550022498926628) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 109962102145096) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452239) (lf 7084369478396991160372) (lf 16040452239) (lf 16040452239)) (node (lf 1728709) (lf 1004418179181199434) (lf 1728709) (lf 1728709)) (node (lf 16577650871) (lf 882806686598266936) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 9150404799263056248856) (lf 10268876947) (lf 10268876947)) (node (lf 135801968418983) (lf 7600923351756606799930) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 882780298319200264) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105535)) (node (node (lf 51129505521685) (lf 8264961085922410414108) (lf 51129505521685) (lf 51129505521685)) (node (lf 532543) (lf 9298140915524447191126) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 9002893890470824935436) (lf 1990891) (lf 1990891)) (lf 3522847))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 1116998268757737512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233316286277107722) (lf 1004411579695415334) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 1098968476816998436) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 6420169582758764707864) (lf 11745239183) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 8043681235024925491252) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 630578718649188360) (lf 16443285653) (lf 16443285653)) (node (lf 16712130745) (lf 8117513249515194957880) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838659603) (lf 963853888912982040) (lf 5838659603) (lf 5838659603)) (node (lf 66524279136281) (lf 900825486107148352) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 666609714691473420) (lf 15101305051) (lf 15101305051)) (lf 8658034753)) (node (node (lf 990878240020267148) (lf 9298023790048298139676) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 565315) (lf 122609640030271) (lf 565315) (lf 565315)) (node (lf 2007269) (lf 7748371182666264117268) (lf 2007269) (lf 2007269)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 1826967) (lf 9150566931048665137180) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 1004396184787566604) (lf 47834057990151) (lf 47834057990151)) (node (lf 1908841) (lf 990873288056471572) (lf 1908841) (lf 1908841))) (node (node (lf 900803498022609030) (lf 3375481) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940896786378424328) (lf 1117010363385823272) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13893198023) (lf 1044957721042681906) (lf 13893198023) (lf 13893198023)) (node (lf 16846315731) (lf 8560118003799113007142) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715085) (lf 963853888912687128) (lf 10805715085) (lf 10805715085)) (node (lf 33538661720085) (lf 9298167918430513791028) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101255881) (lf 7231862342004387381256) (lf 15101255881) (lf 15101255881)) (node (lf 16980598971) (lf 8560199085085080240196) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428896601853558792) (lf 9150593950447406153752) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 864792845495992472) (lf 8265123239698251857992) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585337444088922204) (lf 8560036924712169029644) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178761))) (node (node (node (lf 4630814725) (lf 3440975) (lf 4630814725) (lf 4630814725)) (node (lf 12953329821) (lf 837768490630152232) (lf 12953329821) (lf 12953329821)) (node (lf 1477237857281687620) (lf 81368088805396) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1925227) (lf 6789149506826970382372) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3506559) (lf 13624369291) (lf 13624369291)) (node (lf 164929563033612) (lf 9150485876150976970798) (lf 164929563033612) (lf 164929563033612)) (node (lf 1728595) (lf 134155384815676) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 8560181056392919564330) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 8043591147639215128600) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 100063074943030) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398212635) (lf 8117333079141820743688) (lf 51133398212635) (lf 51133398212635)) (lf 17249050845)) (node (node (lf 12550643867) (lf 8264925057125391384604) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1117015860944044108) (lf 35738222026781) (lf 35738222026781)) (node (lf 876579) (lf 8117396131735627300876) (lf 876579) (lf 876579)) (lf 3293461))) (node (node (node (lf 4764803079) (lf 3391835) (lf 4764803079) (lf 4764803079)) (node (lf 3557105701) (lf 900822184887795752) (lf 3557105701) (lf 3557105701)) (node (lf 1908937) (lf 1004410480049553444) (lf 1908937) (lf 1908937)) (node (lf 2064618) (lf 9002812838871671652388) (lf 2064618) (lf 2064618))) (node (node (lf 85771571798154) (lf 5756068777307456864272) (lf 85771571798154) (lf 85771571798154)) (node (lf 1425552) (lf 7084387492795500675124) (lf 1425552) (lf 1425552)) (node (lf 16443482323) (lf 1004423677276291154) (lf 16443482323) (lf 16443482323)) (node (lf 70926621122665) (lf 1098979471933276216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537345173) (lf 7379562404179991855128) (lf 10537345173) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 9298023806540972556346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 990866690986704904) (lf 53332555816989) (lf 53332555816989)) (lf 2056383)) (node (node (lf 51131384569877) (lf 7600896313666168111132) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 1117012562409291866) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 8560199054298754662412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309861))) (node (node (node (lf 40133852209159) (lf 3178857) (lf 40133852209159) (lf 40133852209159)) (node (lf 819750800901554310) (lf 981894675969933352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576127045770) (lf 1044957720237375526) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317723713640) (lf 8560172045895129923620) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11745222791) (lf 7084252369413516525592) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286643) (lf 963869282075770932) (lf 33538930286643) (lf 33538930286643)) (node (lf 47834326425623) (lf 8117197971152999383048) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114409) (lf 9003056044246666379320) (lf 16712114409) (lf 16712114409))) (node (node (lf 12282159251) (lf 1116976278525280280) (lf 12282159251) (lf 12282159251)) (node (lf 31339638497305) (lf 105560633081920) (lf 31339638497305) (lf 31339638497305)) (node (lf 139103053766813) (lf 9002677717688710758412) (lf 139103053766813) (lf 139103053766813)) (lf 17249050873)) (node (node (lf 516129) (lf 8265042150715703230492) (lf 516129) (lf 516129)) (node (lf 1614019) (lf 1004384089891045384) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 747678906030800916) (lf 15369543845) (lf 15369543845)) (lf 3506479)))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 2214830105) (lf 9298167905236374257692) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 1004410478438940684) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 8560172037099036901396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033271307) (lf 3506553) (lf 5033271307) (lf 5033271307)) (node (lf 7181033515) (lf 1117015860944044072) (lf 7181033515) (lf 7181033515)) (node (lf 16040714383) (lf 1004411580903374904) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 7453367402570055188518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1187977) (lf 1116976278524985368) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 837769593765707830) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843401) (lf 8117306057544056471560) (lf 1843401) (lf 1843401)) (node (lf 16846250171) (lf 9002956972751445442630) (lf 16846250171) (lf 16846250171))) (node (node (lf 88520954912905) (lf 810733698323644444) (lf 88520954912905) (lf 88520954912905)) (node (lf 1116998273120780440) (lf 9150593976835685220424) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585337444088922144) (lf 8117333081340843999244) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3162451) (lf 13221568645) (lf 13221568645)) (node (lf 12953329809) (lf 927840484519739432) (lf 12953329809) (lf 12953329809)) (node (lf 13490512069) (lf 1004411578487455764) (lf 13490512069) (lf 13490512069)) (node (lf 1958123) (lf 8560036937906308562980) (lf 1958123) (lf 1958123))) (node (node (lf 42333143932939) (lf 83570400452632) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852390) (lf 1116988373153185838) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 1004423676336767044) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121147479) (lf 9002839868166017318962) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 9297969744653746339864) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 9150512902146787754038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 9002812823478508863496) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1056879)) (node (node (lf 12550627467) (lf 7084360458003596869660) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 8265105228598277226574) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892581) (lf 909804095509331980) (lf 1892581) (lf 1892581)) (lf 3490073))) (node (node (node (lf 9597689991) (lf 3277149) (lf 9597689991) (lf 9597689991)) (node (lf 125356406513826) (lf 102262098051112) (lf 125356406513826) (lf 125356406513826)) (node (lf 1663051) (lf 1004423674189283364) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8117396144929766834212) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 9150287701274697891856) (lf 1140973575) (lf 1140973575)) (node (lf 92487031301390908245950482) (lf 7379562419573154644020) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810629) (lf 1099000919389798492) (lf 1810629) (lf 1810629)) (node (lf 13872496543863466164280) (lf 8560172056890246201400) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12147990677) (lf 864774698855563288) (lf 12147990677) (lf 12147990677)) (node (lf 31339772813353) (lf 102262098198586) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057741) (lf 9002902895471056437256) (lf 68725987057741) (lf 68725987057741)) (lf 1958079)) (node (node (lf 85837127663781805736280076) (lf 9297996768450533867548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 1135043453861691504) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 9002956940865608237068) (lf 7047258149) (lf 7047258149)) (lf 3326247))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 113254932774952) (lf 31338833174565) (lf 31338833174565)) (node (lf 42336231399437) (lf 1004411579963850794) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 8560181053094384680996) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 8043483061248158040088) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 1116991671688069172) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248573974) (lf 6272559592575707807752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141303956185273) (lf 990899676335603772) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429905047) (lf 8265069170114444247064) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 9150593972437638709312) (lf 66524816023593) (lf 66524816023593)) (node (lf 1135030266232520860) (lf 7231862344203410636812) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17248821441)) (node (node (lf 86441664369572614215221262) (lf 963856087936237596) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 1004403881100640264) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 9002776801278559600660) (lf 7047274567) (lf 7047274567)) (lf 3424567))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 155655) (lf 155655)) (node (lf 1826977) (lf 1134992876326453276) (lf 1826977) (lf 1826977)) (node (lf 11953940559313576148996) (lf 1004418174752014344) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257863) (lf 828743699323617300) (lf 15638257863) (lf 15638257863))) (node (node (lf 79791760605869319544422404) (lf 3539313) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 136347495530536) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1004403883919212594) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 8117513238520078680100) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971768328) (lf 783709901133512728) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 64324987412501) (lf 9298086853637220974644) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577650839) (lf 8559955857719852957704) (lf 16577650839) (lf 16577650839)) (node (lf 8389615707) (lf 990902974870536252) (lf 8389615707) (lf 8389615707))) (node (node (lf 31337759301641) (lf 963853890657894424) (lf 31337759301641) (lf 31337759301641)) (node (lf 136901614297269) (lf 109958679593032) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 9002749775282748817420) (lf 778319) (lf 778319)) (lf 3219847))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 4362346521) (lf 95662612267048) (lf 4362346521) (lf 4362346521)) (node (lf 8486466154191170060422) (lf 1044957718492545036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 9002902902068126203924) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 9150395804158429397038) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101141137) (lf 1099000916973879352) (lf 15101141137) (lf 15101141137)) (node (lf 13724936103172250566708) (lf 9002839863767970807850) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5570224147) (lf 783709905562746904) (lf 5570224147) (lf 5570224147)) (node (lf 101716973625493) (lf 9150449851752004452406) (lf 101716973625493) (lf 101716973625493)) (node (lf 2039961) (lf 747672308961034248) (lf 2039961) (lf 2039961)) (node (lf 68727732084797) (lf 9003056054142271029322) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6789122479188201341064) (lf 927827290380107804) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 981902372551442508) (lf 138001260109979) (lf 138001260109979)) (node (lf 876645) (lf 8560090967907697573900) (lf 876645) (lf 876645)) (lf 3440913))) (node (node (node (lf 13221666949) (lf 3359063) (lf 13221666949) (lf 13221666949)) (node (lf 352291) (lf 1116991671687872552) (lf 352291) (lf 352291)) (node (lf 15638012103) (lf 1098983322371915796) (lf 15638012103) (lf 15638012103)) (node (lf 16040943787) (lf 8117333094534983532580) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167620109) (lf 1116991671687872547) (lf 5167620109) (lf 5167620109)) (node (lf 16040452267) (lf 9150593962542034059310) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 1004423676470984774) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 9002893911361545863218) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182836929063844724740) (lf 8043600154838469885976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 1116992771199991862) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 8117396129536604045320) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105591)) (node (node (lf 15944730714125) (lf 9150395794262824747036) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074909) (lf 1117005965339525198) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 7305793435686459179020) (lf 1925351) (lf 1925351)) (lf 3440927))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 30239724216359) (lf 963875879145439272) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1004403883113906214) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 945846087204700196) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 900799095412162576) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 9150449850652492824628) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007189) (lf 6272523563778688778248) (lf 2007189) (lf 2007189)) (node (lf 136905775554745) (lf 7748542339243313807416) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 900803495874592792) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 900825483691229248) (lf 66524816023607) (lf 66524816023607)) (node (lf 12839366271999406604316) (lf 9003056017858387312648) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 8658067553)) (node (node (lf 8117288054694580748428) (lf 8265006121918684200988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953526433) (lf 122608700391487) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 6789140490831622602772) (lf 16443580645) (lf 16443580645)) (lf 3440941)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 1826971) (lf 8043744272225569259548) (lf 1826971) (lf 1826971)) (node (lf 1026930679425286276) (lf 1004384090159480844) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 891794094777925652) (lf 16577781959) (lf 16577781959))) (node (node (lf 7379382255801213173892) (lf 3309941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 1135020364117164072) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197523471) (lf 1004413779524010034) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662515) (lf 9003056033251550101540) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187983) (lf 900803493189976088) (lf 1187983) (lf 1187983)) (node (lf 31339638464533) (lf 9298140896832749518900) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 6567779555349635563528) (lf 1761481) (lf 1761481)) (node (lf 16980599027) (lf 1098999263142838332) (lf 16980599027) (lf 16980599027))) (node (node (lf 84626873552489231146975240) (lf 9150566928849641881624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184565) (lf 9150512912042392404040) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827023) (lf 7231871351402665394188) (lf 1827023) (lf 1827023)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 3391821) (lf 4630618117) (lf 4630618117)) (node (lf 6510092321) (lf 95665028186152) (lf 6510092321) (lf 6510092321)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 9003056024455457079316) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 4093992973) (lf 900815588086579246) (lf 4093992973) (lf 4093992973)) (node (lf 15034073232) (lf 122609640030268) (lf 15034073232) (lf 15034073232)) (node (lf 16712114405) (lf 1098971775351881770) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 7379508360984463310872) (lf 10134659219) (lf 10134659219)) (node (lf 1098979476296319140) (lf 900819988549009462) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 67626206978131) (lf 765686707470549000) (lf 67626206978131) (lf 67626206978131)) (lf 16980599029)) (node (node (lf 6107389979) (lf 1116978477548240924) (lf 6107389979) (lf 6107389979)) (node (lf 1126004372998078618) (lf 1117012562409111628) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843843) (lf 7305739392490930634764) (lf 843843) (lf 843843)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1006706695) (lf 1006706695)) (node (lf 1400995) (lf 1008906378532012072) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 1004400584444756004) (lf 13490495625) (lf 13490495625)) (node (lf 16913350884) (lf 801730897652367396) (lf 16913350884) (lf 16913350884))) (node (node (lf 702640716170477700) (lf 109958679560227) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 7379517383576880857140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2007251) (lf 1004423676739420234) (lf 2007251) (lf 2007251)) (node (lf 9150697582724241866934) (lf 891813885987225656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 99516339626131) (lf 8043618169236979400728) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 8265006138411358617658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 891787497708158984) (lf 1810525) (lf 1810525)) (lf 2056439)) (node (node (lf 51129505521677) (lf 7084387479601361141788) (lf 51129505521677) (lf 51129505521677)) (node (lf 516155) (lf 1008926170815397978) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 7748524300655548481548) (lf 1925315) (lf 1925315)) (lf 3178789))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 109956263641128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1004413778718703654) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 7305793448880598712356) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892722831) (lf 6641530511643681980440) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 8265042163909842763828) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1098999269451923604) (lf 7231754255613330292744) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 141303956283625) (lf 8560235107285029503032) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838921751) (lf 981868287690899480) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 9150485886046581620800) (lf 35737953542185) (lf 35737953542185)) (node (lf 139103322218715) (lf 7748299120674179547148) (lf 139103322218715) (lf 139103322218715)) (lf 8657969249)) (node (node (lf 990879889489035404) (lf 900805692481929244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581699) (lf 122610311200831) (lf 581699) (lf 581699)) (node (lf 1876165) (lf 8117306064141126238228) (lf 1876165) (lf 1876165)) (lf 3408175)))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 1826959) (lf 9298140883638609985564) (lf 1826959) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 1004400582834143244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1044916484390223892) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 900803498022609028) (lf 3424633) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1400875) (lf 1008926169741606952) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 1099000916571226162) (lf 16040714443) (lf 16040714443)) (node (lf 16846315699) (lf 882796790993616934) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715085) (lf 981868287690604568) (lf 10805715085) (lf 10805715085)) (node (lf 64325524299813) (lf 1116991671688364084) (lf 64325524299813) (lf 64325524299813)) (node (lf 15101255833) (lf 7305649318299359805448) (lf 15101255833) (lf 15101255833)) (node (lf 16846315739) (lf 8560280149878373056580) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598984) (lf 9298167903037351002136) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1116998273120780468) (lf 981894677446475848) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348640) (lf 6789167508031340363788) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211529))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 15100813469) (lf 864790088797028392) (lf 15100813469) (lf 15100813469)) (node (lf 1477237857281687560) (lf 81370236289044) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960523) (lf 747687702123823140) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624500363) (lf 3539327) (lf 13624500363) (lf 13624500363)) (node (lf 164930771042316) (lf 927837185985052718) (lf 164930771042316) (lf 164930771042316)) (node (lf 63228026216531) (lf 1004411581708681284) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 8560235099588448108586) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161207443) (lf 8264952076524132401176) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 8043708257722201391158) (lf 1499191) (lf 1499191)) (node (lf 67626072694859) (lf 8560054936911655288840) (lf 67626072694859) (lf 67626072694859)) (lf 16980549853)) (node (node (lf 14698127515) (lf 783712104586002460) (lf 14698127515) (lf 14698127515)) (node (lf 4094124085) (lf 1135030259721961548) (lf 4094124085) (lf 4094124085)) (node (lf 942147) (lf 8560117989505461846028) (lf 942147) (lf 942147)) (lf 3326229))) (node (node (node (lf 2617368583) (lf 3440987) (lf 2617368583) (lf 2617368583)) (node (lf 6778331173) (lf 102259682132008) (lf 6778331173) (lf 6778331173)) (node (lf 1646729) (lf 1004411579561197604) (lf 1646729) (lf 1646729)) (node (lf 16913350884) (lf 828752495416639524) (lf 16913350884) (lf 16913350884))) (node (node (lf 85771370446980) (lf 702640709391581200) (lf 85771370446980) (lf 85771370446980)) (node (lf 12886327440) (lf 7379535397975390371892) (lf 12886327440) (lf 12886327440)) (node (lf 14832787605) (lf 1044957723190165586) (lf 14832787605) (lf 14832787605)) (node (lf 66528306077753) (lf 7305793459875714990136) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 864774696439644184) (lf 10268876933) (lf 10268876933)) (node (lf 9076653868811560468630) (lf 900822185156345914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605901) (lf 1044909887320457224) (lf 68725718605901) (lf 68725718605901)) (lf 2023663)) (node (node (lf 51131384569869) (lf 8264979100320919928860) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 1117015860944175200) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 9002920912068589207564) (lf 1876069) (lf 1876069)) (lf 3326245))) (node (node (node (lf 40134925950983) (lf 3211625) (lf 40134925950983) (lf 40134925950983)) (node (lf 1035927981531652258) (lf 1008916274136809512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173196812426) (lf 1099000915765919782) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202318730371182) (lf 9002893903664964468772) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 13892706439) (lf 7379400274593406222360) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579237) (lf 981883680853688372) (lf 31339638579237) (lf 31339638579237)) (node (lf 12618104422856248672326) (lf 8559919828922833928200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 136905641238713) (lf 891820483057057852) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429642899) (lf 1134990677303197720) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119913) (lf 1116998268757835840) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980386013) (lf 6125057699778824273932) (lf 16980386013) (lf 16980386013)) (lf 17249050849)) (node (node (lf 221207) (lf 900805694897848348) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1004392885984198664) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 9002758786880050085908) (lf 1892455) (lf 1892455)) (lf 3522863)))) (node (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2214830097) (lf 1116978477548830748) (lf 2214830097) (lf 2214830097)) (node (lf 118211393151111) (lf 1004411577950584844) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 9002893894868871446548) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3539321) (lf 2885804043) (lf 2885804043)) (node (lf 102816082649227) (lf 136347495825448) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 1004413779926663224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 8117450189224807006246) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1319057) (lf 6715398552731947221016) (lf 1319057) (lf 1319057)) (node (lf 101716973740181) (lf 7379562420672666271798) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040033) (lf 8560027915313891016712) (lf 2040033) (lf 2040033)) (node (lf 16846119099) (lf 9003002008747719229510) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094446217) (lf 837755296490520604) (lf 101715094446217) (lf 101715094446217)) (node (lf 1116998273120764056) (lf 1117002666804641864) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1843421) (lf 8560054939110678544396) (lf 1843421) (lf 1843421)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3195219) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 963869282075574312) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147973) (lf 1004413777510744084) (lf 128106595147973) (lf 128106595147973)) (node (lf 2056427) (lf 9002758795676143108132) (lf 2056427) (lf 2056427))) (node (node (lf 5167489035) (lf 85764591607836) (lf 5167489035) (lf 5167489035)) (node (lf 11142328850567594852366) (lf 8265069182209072152622) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 1044957722250641476) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147447) (lf 882803388063383602) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 7084369463003828371480) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 8265123229802647207990) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 828737102253850632) (lf 121510733373595) (lf 121510733373595)) (lf 1007727)) (node (node (lf 14698111115) (lf 7379508363183486566428) (lf 14698111115) (lf 14698111115)) (node (lf 4362575925) (lf 8265123242996786741326) (lf 4362575925) (lf 4362575925)) (node (lf 1925349) (lf 945832893065166860) (lf 1925349) (lf 1925349)) (lf 3522841))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 125355399856260) (lf 1116994970222805032) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 1044957720103157796) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 8560118002699601379364) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 79169937801232) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 864790089602433076) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007261) (lf 1099005867393450088) (lf 2007261) (lf 2007261)) (node (lf 13872528070710259417144) (lf 7748524324844804292664) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12147925125) (lf 9150449835259330035736) (lf 12147925125) (lf 12147925125)) (node (lf 31339772813337) (lf 1116994970222952506) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555702301) (lf 7748542312855034740744) (lf 53332555702301) (lf 53332555702301)) (lf 9445859000902036996286)) (node (node (lf 86322065875085) (lf 7379562406379015110684) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 122605479125012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852564549) (lf 8560280119092047478796) (lf 7852564549) (lf 7852564549)) (lf 3424553))) (node (node (node (lf 40133852274697) (lf 3441009) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 117653516156968) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 1004418177033715754) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 7748542328248197529636) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 8264843990133075312664) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834773) (lf 1135006070465986612) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038389123694614) (lf 666607515668217864) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249018041) (lf 1044942872669356092) (lf 17249018041) (lf 17249018041))) (node (node (lf 7896026202252887867526) (lf 927825093638864920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 1116998268758130752) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 7453223273088327909388) (lf 1826911) (lf 1826911)) (lf 1157563659344150720)) (node (node (lf 1319067) (lf 981870486714155036) (lf 1319067) (lf 1319067)) (node (lf 55530505183301) (lf 122604673794056) (lf 55530505183301) (lf 55530505183301)) (node (lf 7047274535) (lf 6789203541226405904404) (lf 7047274535) (lf 7047274535)) (lf 3473719))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 1269911) (lf 7896134290838605381660) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 1004423672310235144) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638257831) (lf 8117396136133673811988) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869320014209028) (lf 3178869) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 1008919572671741992) (lf 31338833158153) (lf 31338833158153)) (node (lf 61028197556295) (lf 122607492366386) (lf 61028197556295) (lf 61028197556295)) (node (lf 7718199347) (lf 8560235096289913225252) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 810731499300388888) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286629) (lf 9150548929844295155764) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 9002677715489687502856) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615675) (lf 1098989367538040892) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 9150548914451132366872) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 1117002666804346952) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843423) (lf 6272640659568023879692) (lf 1843423) (lf 1843423)) (lf 3260675))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (node (lf 6509830169) (lf 927837185984806952) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 1099000914021089292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129425608) (lf 8560199058696801173524) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 8264961095818015064110) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034073288) (lf 122608700391484) (lf 15034073288) (lf 15034073288)) (node (lf 16712114419) (lf 882798990016872490) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 9150368770466037219352) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025317) (lf 900819986133090358) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253129368) (lf 8117315064743311228936) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889558109) (lf 8560280157574954451026) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1269787) (lf 981870486713860124) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 1008923970718318668) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 9002812825677532119052) (lf 942181) (lf 942181)) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3408215) (lf 13221798021) (lf 13221798021)) (node (lf 417827) (lf 864791188308672552) (lf 417827) (lf 417827)) (node (lf 13490512009) (lf 1099000914557960212) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 8560054952304818077732) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 1116991671687995444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745419407) (lf 9298167915131978907694) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 1044957722384859206) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 9002920932959310135346) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182836931262867980292) (lf 8264961083723387158552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135802102669479) (lf 7379562422871689527354) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 8560117987306438590472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105583)) (node (node (lf 51129237069845) (lf 9297969746852769595420) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107765) (lf 8265123247394833252438) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 7748515293456293724172) (lf 1990887) (lf 1990887)) (lf 3473695))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 56628003282983) (lf 1008911876090232872) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 122606687060006) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 990882084149493796) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 1008885487811264528) (lf 9731956875) (lf 9731956875)) (node (lf 6863008549520194945170) (lf 9298023803242437673012) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832672917) (lf 6567671468958578475016) (lf 14832672917) (lf 14832672917)) (node (lf 16712130793) (lf 8117477220718175928376) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838675991) (lf 9150485864056349065240) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 8043681241621995257920) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492372788972978204) (lf 6051198665889813790732) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 8658034801)) (node (node (lf 990879889489084564) (lf 864776897878818844) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 17248559289) (lf 122608834625599) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 738671706776043540) (lf 15638241477) (lf 15638241477)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 1237135) (lf 8265105201110486532124) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 1004392886252634124) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 909808493555843092) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3342709) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940896786378440740) (lf 981902372551442472) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12322920488879339945998) (lf 1004418177570586674) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 765703200144965670) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 83567984312344) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864357) (lf 1008905280094470196) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040023) (lf 6789140484234552836104) (lf 2040023) (lf 2040023)) (node (lf 16980599019) (lf 1099005860212703292) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330320810210796666888) (lf 9298140881439586730008) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136901614280857) (lf 8043744296414825070664) (lf 136901614280857) (lf 136901614280857)) (node (lf 1843297) (lf 7453232280287582666764) (lf 1843297) (lf 1843297)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3359055) (lf 2483200005) (lf 2483200005)) (node (lf 10805813401) (lf 1116988373152940072) (lf 10805813401) (lf 10805813401)) (node (lf 57729259986953) (lf 1004400583371014164) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093896) (lf 6272640672762163413028) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 4093943821) (lf 8265042160611307880494) (lf 4093943821) (lf 4093943821)) (node (lf 123159128375440) (lf 122610311200828) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114357) (lf 7305793452179133595690) (lf 16712114357) (lf 16712114357))) (node (node (lf 10403094675) (lf 810731500911099928) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319124) (lf 9150485880549023481910) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51133398278171) (lf 7231889363602151653384) (lf 51133398278171) (lf 51133398278171)) (lf 16980599005)) (node (node (lf 10537361555) (lf 783712102170083356) (lf 10537361555) (lf 10537361555)) (node (lf 1126004372998013082) (lf 1135026961187029068) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843811) (lf 7453313345080875483148) (lf 843811) (lf 843811)) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3539287) (lf 1543577607) (lf 1543577607)) (node (lf 1466531) (lf 100063074762792) (lf 1466531) (lf 1466531)) (node (lf 15638012101) (lf 1004403882979688484) (lf 15638012101) (lf 15638012101)) (node (lf 16913350884) (lf 7231925407792333471780) (lf 16913350884) (lf 16913350884))) (node (node (lf 702640716170477700) (lf 109958679560259) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953444497) (lf 8264961099116549947444) (lf 12953444497) (lf 12953444497)) (node (lf 1728661) (lf 1044957722653294666) (lf 1728661) (lf 1728661)) (node (lf 2039929) (lf 990893079265771576) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 837753101091291160) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 864793390553235514) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 909801896486076424) (lf 53332555817037) (lf 53332555817037)) (lf 2056431)) (node (node (lf 33537050976269) (lf 7379535384781250838556) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 9150593986731289870426) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 8560181039900245147660) (lf 1925283) (lf 1925283)) (lf 3195173))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 100617059360903) (lf 927851479636181032) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053962173398212802) (lf 1004418176765280294) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723048) (lf 7453367401470543560740) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222795) (lf 6715317487938654404632) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 900818889037381684) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 8560280143281303289912) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893331) (lf 1008889885857775640) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 981890277923455040) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980353243) (lf 8117234002149041668108) (lf 16980353243) (lf 16980353243)) (lf 8657969217)) (node (node (lf 270359) (lf 7896107269240841109532) (lf 270359) (lf 270359)) (node (lf 614467) (lf 127558314950719) (lf 614467) (lf 614467)) (node (lf 1876133) (lf 8560027921910960783380) (lf 1876133) (lf 1876133)) (lf 3440943)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 8191210140627507527822) (lf 1008892085954936860) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 1004403881369075724) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 1098959680723976212) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1812045835) (lf 3449251) (lf 1812045835) (lf 1812045835)) (node (lf 3959808043) (lf 1117012562409111592) (lf 3959808043) (lf 3959808043)) (node (lf 13893197967) (lf 122607895019576) (lf 13893197967) (lf 13893197967)) (node (lf 16309182643) (lf 990883183661121574) (lf 16309182643) (lf 16309182643))) (node (node (lf 1187981) (lf 1008889885857480728) (lf 1187981) (lf 1187981)) (node (lf 64325524299797) (lf 9298276004821570879540) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430052505) (lf 7453223270889304653832) (lf 14430052505) (lf 14430052505)) (node (lf 16846315707) (lf 9003056050843736145988) (lf 16846315707) (lf 16846315707))) (node (node (lf 84122774184073) (lf 1116976278525575192) (lf 84122774184073) (lf 84122774184073)) (node (lf 9150449853405433594008) (lf 9150566955237920948296) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12987084341976450695200) (lf 7231889365801174908940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227913))) (node (node (node (lf 10000343173) (lf 3490127) (lf 10000343173) (lf 10000343173)) (node (lf 10805780625) (lf 900818886352863272) (lf 10805780625) (lf 10805780625)) (node (lf 1477237857281671176) (lf 122605479100436) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8255266891) (lf 7453232293481722200100) (lf 8255266891) (lf 8255266891))) (node (node (lf 7453250302387237781643) (lf 83567984271384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 164930770993164) (lf 1008901980485681198) (lf 164930770993164) (lf 164930770993164)) (node (lf 50033618214931) (lf 1004413780731969604) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 9003056036550084984874) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013756563) (lf 810731503327019032) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 8265069186607118663734) (lf 31339772796967) (lf 31339772796967)) (node (lf 50033349713947) (lf 9002776794681489833992) (lf 50033349713947) (lf 50033349713947)) (lf 1153060609606975708)) (node (node (lf 12550627475) (lf 9150368772665060474908) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 136347495825484) (lf 4094124061) (lf 4094124061)) (node (lf 942115) (lf 9002839847275296391180) (lf 942115) (lf 942115)) (lf 3375385))) (node (node (node (lf 4764917767) (lf 3490139) (lf 4764917767) (lf 4764917767)) (node (lf 88255274414891845003001860) (lf 927843783054671912) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012041) (lf 1004413778584485924) (lf 15638012041) (lf 15638012041)) (node (lf 2064612) (lf 7231952429390097743908) (lf 2064612) (lf 2064612))) (node (node (lf 85771571798148) (lf 7379400270195359711248) (lf 85771571798148) (lf 85771571798148)) (node (lf 1573008) (lf 8264979113515059462196) (lf 1573008) (lf 1573008)) (node (lf 14161584277) (lf 1099000918718709842) (lf 14161584277) (lf 14161584277)) (node (lf 113643749955258445950943288) (lf 7453367412465659838520) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12147957909) (lf 7600923333064909127704) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 900822187572265018) (lf 1515577) (lf 1515577)) (node (lf 51133398229021) (lf 1098953083654209544) (lf 51133398229021) (lf 51133398229021)) (lf 2023647)) (node (node (lf 85835946946058649289785356) (lf 837755300114546716) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 1135030259722092640) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 8117513225325939146764) (lf 7852597349) (lf 7852597349)) (lf 3162407))) (node (node (node (lf 22541666164741) (lf 3309929) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035923583015338118) (lf 109958679560232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 122606955495466) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 7748524313849688014884) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 702645109854011416) (lf 13892968591) (lf 13892968591)) (node (lf 31339638579221) (lf 1008905279020564532) (lf 31339638579221) (lf 31339638579221)) (node (lf 12617996332616565440534) (lf 9002641686692668473352) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114361) (lf 909834881834975292) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159239) (lf 7896134288639582126104) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119897) (lf 9150512907644345892928) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218653) (lf 6789140486433576091660) (lf 139103322218653) (lf 139103322218653)) (lf 17249050817)) (node (node (lf 221199) (lf 9150485866255372320796) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1004393985495842824) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 6789167512429386874900) (lf 7449944167) (lf 7449944167)) (lf 3162419)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 4362346525) (lf 9298275991627431346204) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 1004413776973873164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 62129453998121) (lf 7748524305053594992660) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033287691) (lf 3187075) (lf 5033287691) (lf 5033287691)) (node (lf 837765199679471754) (lf 1135043453861691432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 15101190345) (lf 1004418177973239864) (lf 15101190345) (lf 15101190345)) (node (lf 13724936103172250681396) (lf 8560280133385698639910) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1204243) (lf 7600842268271616311320) (lf 1204243) (lf 1204243)) (node (lf 134702591025331) (lf 7600923349557583544374) (lf 134702591025331) (lf 134702591025331)) (node (lf 1843353) (lf 9002749773083725561864) (lf 1843353) (lf 1843353)) (node (lf 9298289549712696230074) (lf 9003056051943247773766) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268876937) (lf 864776894657396764) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550600218) (lf 1135017065582559304) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2105569) (lf 6789203536828359393292) (lf 2105569) (lf 2105569)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3227987) (lf 11074117765) (lf 11074117765)) (node (lf 15101075617) (lf 981883680853491752) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 1004418175557320724) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925323) (lf 6789167521225479897124) (lf 1925323) (lf 1925323))) (node (node (lf 1946296333) (lf 981870486713819164) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594819598) (lf 9150512897748741242926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 1099000917779185732) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986667575) (lf 909824986230259762) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004497941) (lf 7379517368183718068248) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957927) (lf 981884781841825846) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 7231952413996934955016) (lf 120410684874907) (lf 120410684874907)) (lf 974959)) (node (node (lf 14698373275) (lf 810733699934355484) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 9150566958536455831630) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990885) (lf 990868890009960460) (lf 1990885) (lf 1990885)) (lf 3391773))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 1026919682161262724) (lf 900825483422728232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435877294091) (lf 1099000915631702052) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584211023) (lf 9002839860469435924516) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 1116971880478474256) (lf 5301739535) (lf 5301739535)) (node (lf 102816619602099) (lf 7600923348458071916596) (lf 102816619602099) (lf 102816619602099)) (node (lf 1810581) (lf 5460866824533992112136) (lf 1810581) (lf 1810581)) (node (lf 13872528070710125199416) (lf 8117459206319666413624) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6641530511650192507012) (lf 900803493458673688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 66524279136309) (lf 1008908578629353530) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 8117513223126915891208) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 88521223348365) (lf 864776895462899740) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 122606552866852) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 9003001976861882023948) (lf 7852564517) (lf 7852564517)) (lf 3522857))) (node (node (node (lf 40134926016521) (lf 3457393) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 119852807847976) (lf 57727112241189) (lf 57727112241189)) (node (lf 51132458639373) (lf 1004423674591936554) (lf 51132458639373) (lf 51132458639373)) (node (lf 7852679219) (lf 8117477209723059650596) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 702645112269930520) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 64325524299827) (lf 8043708256622689763380) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134471) (lf 7231790284410349322248) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 1098986069003108412) (lf 16712016057) (lf 16712016057))) (node (node (lf 1253401) (lf 9150512885654113337368) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 963880277192048712) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 7748371178268217606156) (lf 794719) (lf 794719)) (lf 3162371)) (node (node (lf 1319063) (lf 1008892084881031196) (lf 1319063) (lf 1319063)) (node (lf 11953940561512800755778) (lf 1004410478170505224) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 6912794663) (lf 801722101559345172) (lf 6912794663) (lf 6912794663)) (lf 3506487))))) (node (node (node (node (node (lf 286739) (lf 3440961) (lf 286739) (lf 286739)) (node (lf 1269903) (lf 8043708243428550230044) (lf 1269903) (lf 1269903)) (node (lf 13490495621) (lf 1044957718224109576) (lf 13490495621) (lf 13490495621)) (node (lf 16040911047) (lf 9002839851673342902292) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 3195253) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999397) (lf 113257214492712) (lf 57728185999397) (lf 57728185999397)) (node (lf 43435743043599) (lf 1004410480989077554) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 8560280132286187012132) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 819738698689347608) (lf 9731956877) (lf 9731956877)) (node (lf 33538930286613) (lf 8265123228703135580212) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 6125057697579801018376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 990907372917112892) (lf 8255266907) (lf 8255266907))) (node (node (lf 31338296188949) (lf 8265123213309972791320) (lf 31338296188949) (lf 31338296188949)) (node (lf 136902151184567) (lf 8043708267617806041160) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 6789149493632830849036) (lf 1827035) (lf 1827035)) (lf 3285391))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (node (lf 4362346513) (lf 963865983540641832) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1004392886789505044) (lf 1646665) (lf 1646665)) (node (lf 136355080093924) (lf 9002920916466635718676) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 4093992997) (lf 819750797209681966) (lf 4093992997) (lf 4093992997)) (node (lf 123159128375440) (lf 122608834625596) (lf 123159128375440) (lf 123159128375440)) (node (lf 16980582645) (lf 990885382684377130) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570256915) (lf 6715425574329711493144) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 7896107283534492270646) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 8560036922513145774088) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 9003056064037875679324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3959660571) (lf 1008892084880736284) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 1008926169741606988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 828739301277106188) (lf 876647) (lf 876647)) (lf 3490065))) (node (node (node (lf 7231862348606289805445) (lf 3424599) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351843) (lf 900819985864507432) (lf 1351843) (lf 1351843)) (node (lf 1646789) (lf 1004393987374891044) (lf 1646789) (lf 1646789)) (node (lf 16846250155) (lf 9002776810074652622884) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 109956263641123) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452263) (lf 1116988373153480750) (lf 16040452263) (lf 16040452263)) (node (lf 1810643) (lf 1099000917913403462) (lf 1810643) (lf 1810643)) (node (lf 16577781943) (lf 9003056040948131495986) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836931263069331460) (lf 819738702581776408) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 135802102669463) (lf 864793388137316410) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 9002839845076273135624) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105567)) (node (node (lf 51129237069837) (lf 819740899189112860) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 9150566962934502342742) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 8560172032700990390284) (lf 1892547) (lf 1892547)) (lf 3490079))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 88859811120685952419553314) (lf 105560632983592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99740291179273090748661770) (lf 1004410480183771174) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 1044925280483246116) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 702645107438092312) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273753084066) (lf 900818886621462580) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482261) (lf 6789032397843495747592) (lf 16443482261) (lf 16443482261)) (node (lf 136905775456441) (lf 9002920936257845018680) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3691175955) (lf 927825091357147160) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136297) (lf 8265042170506912530496) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839492374438441746460) (lf 6789068428839538032652) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 8658034785)) (node (node (lf 990879889489084556) (lf 9150449837458353291292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231119008) (lf 122609103093823) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241445) (lf 7453223277486374420500) (lf 15638241445) (lf 15638241445)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 1564823) (lf 8265123215508996046876) (lf 1564823) (lf 1564823)) (node (lf 47834058006599) (lf 1004393985764278284) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 945837291111677972) (lf 15503777959) (lf 15503777959))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 117655261069352) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339913230) (lf 1004423675128807474) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 8560054953404329705510) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731940489) (lf 927825091356852248) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864341) (lf 9150593965840568942644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761433) (lf 738665109706276872) (lf 1761433) (lf 1761433)) (node (lf 16980599003) (lf 9002902928456405270596) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598996) (lf 1008889886931681304) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136902151184537) (lf 8265105225299742343240) (lf 136902151184537) (lf 136902151184537)) (node (lf 70925010313249) (lf 8117315066942334484492) (lf 70925010313249) (lf 70925010313249)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3408207) (lf 4630683653) (lf 4630683653)) (node (lf 10805813393) (lf 819754091852234792) (lf 10805813393) (lf 10805813393)) (node (lf 57729259970569) (lf 1004403881905946644) (lf 57729259970569) (lf 57729259970569)) (node (lf 136355080077512) (lf 6567788577942053109796) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 164930771042340) (lf 900815590502498350) (lf 164930771042340) (lf 164930771042340)) (node (lf 15034024080) (lf 127558314950716) (lf 15034024080) (lf 15034024080)) (node (lf 16980549861) (lf 8560172049193664806954) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 7600869289869380583448) (lf 12013707411) (lf 12013707411)) (node (lf 1098977826827436180) (lf 1008906378532192310) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 67626206978123) (lf 7305676339897124077576) (lf 67626206978123) (lf 67626206978123)) (lf 17249050869)) (node (node (lf 10537361547) (lf 7600842270470639566876) (lf 10537361547) (lf 10537361547)) (node (lf 4362575931) (lf 123152819290188) (lf 4362575931) (lf 4362575931)) (node (lf 942187) (lf 7748461250260765179916) (lf 942187) (lf 942187)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1351717) (lf 1116992771199516712) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 122606552842276) (lf 13490495625) (lf 13490495625)) (node (lf 1917156) (lf 8560090981101837107236) (lf 1917156) (lf 1917156))) (node (node (lf 79174300680324) (lf 123151745384483) (lf 79174300680324) (lf 79174300680324)) (node (lf 1573038) (lf 9150404814656219037748) (lf 1573038) (lf 1573038)) (node (lf 14832787653) (lf 1099000918181838922) (lf 14832787653) (lf 14832787653)) (node (lf 66528440393833) (lf 1044936275599523896) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12147925139) (lf 9150422813661565763608) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925142) (lf 9150449853951027707962) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 945830694041911304) (lf 68725987057755) (lf 68725987057755)) (lf 2056415)) (node (node (lf 51129237020685) (lf 837755297698627612) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 9298167939321234718810) (lf 516143) (lf 516143)) (node (lf 1597603) (lf 7748542315054057996300) (lf 1597603) (lf 1597603)) (lf 3260709))) (node (node (node (lf 13745036271623) (lf 3342691) (lf 13745036271623) (lf 13745036271623)) (node (lf 127005875364007) (lf 963880277192015912) (lf 127005875364007) (lf 127005875364007)) (node (lf 981897982089117834) (lf 1004423674323501094) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 8117450188125295378468) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 6862891440528599253016) (lf 13892706443) (lf 13892706443)) (node (lf 1482805) (lf 9150485879449511854132) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 7748263089678137262088) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283577) (lf 9003002001051137835064) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282175639) (lf 83570400526360) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023605) (lf 1008911876090331200) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832853149) (lf 8559955859918876213260) (lf 14832853149) (lf 14832853149)) (lf 8657838145)) (node (node (lf 270351) (lf 8043681221830785957916) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1004379691844468744) (lf 680003) (lf 680003)) (node (lf 16443547813) (lf 9002749779680795328532) (lf 16443547813) (lf 16443547813)) (lf 3457327)))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 9150593952646429409308) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 122604942229516) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731273269289) (lf 7305793440084505690132) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 3154468875) (lf 123152819290152) (lf 3154468875) (lf 3154468875)) (node (lf 16040714439) (lf 1004410481391730744) (lf 16040714439) (lf 16040714439)) (node (lf 2007157) (lf 1044926379994873894) (lf 2007157) (lf 2007157))) (node (node (lf 10805715081) (lf 83570400231448) (lf 10805715081) (lf 10805715081)) (node (lf 64324987297813) (lf 8264979114614571089974) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868569) (lf 7748371176069194350600) (lf 16711868569) (lf 16711868569)) (node (lf 16846250203) (lf 8117513257211776352326) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393367) (lf 9298275989428408090648) (lf 12416393367) (lf 12416393367)) (node (lf 1116994424628740248) (lf 1008916275210747976) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12987084341976450695200) (lf 7453250294686092181516) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3260681))) (node (node (node (lf 11074084997) (lf 3539279) (lf 11074084997) (lf 11074084997)) (node (lf 12953329817) (lf 98961147199528) (lf 12953329817) (lf 12953329817)) (node (lf 13490512069) (lf 1004410478975811604) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 8117315080136474017828) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 83570400190488) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 95665028431918) (lf 1433647) (lf 1433647)) (node (lf 63228026183699) (lf 1004418178778546244) (lf 63228026183699) (lf 63228026183699)) (node (lf 2023543) (lf 828760191998033970) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 9150395792063801491480) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 927841586313281590) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 801715504489578504) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056887)) (node (node (lf 14698111123) (lf 6862999529118679597084) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 1135043453861691468) (lf 8389107771) (lf 8389107771)) (node (lf 106994141370981130044981282) (lf 882782497342455820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 98967120789636) (lf 1008908577555300392) (lf 98967120789636) (lf 98967120789636)) (node (lf 15638012041) (lf 1004418176631062564) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 7453313358275015016484) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 702640711807500304) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 9150422829054728552500) (lf 1466419) (lf 1466419)) (node (lf 16443400341) (lf 1044957723861254236) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710259515448) (lf 8117450199120411656248) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537312389) (lf 8265006119719660945432) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558581) (lf 9150485882748046737466) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 9002893888271801679880) (lf 68725718605853) (lf 68725718605853)) (lf 1958111)) (node (node (lf 85837127663781805736280084) (lf 9150422815860589019164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 9298276029010826690656) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 8560235083095773691916) (lf 7047258181) (lf 7047258181)) (lf 3309863))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (node (lf 1035927981061849222) (lf 1117002666804314152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458688581) (lf 1004410480452206634) (lf 51132458688581) (lf 51132458688581)) (node (lf 202318730371176) (lf 8117459195324550135844) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 1187857) (lf 7600761203478323494936) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 98963563315252) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672278) (lf 6051198663690790535176) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 945863679390810172) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642887) (lf 8043708241229526974488) (lf 14429642887) (lf 14429642887)) (node (lf 35737953443865) (lf 1008911877164236864) (lf 35737953443865) (lf 35737953443865)) (node (lf 16980353181) (lf 738667308729532428) (lf 16980353181) (lf 16980353181)) (lf 17249018049)) (node (node (lf 188431) (lf 927827290380402716) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 1004400582565707784) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 765693304540315668) (lf 7986815079) (lf 7986815079)) (lf 3359031)))) (node (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 6509830173) (lf 810743593928343592) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 1004418175020449804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 8117459186528457113620) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5033385995) (lf 3219847) (lf 5033385995) (lf 5033385995)) (node (lf 1053944579064422562) (lf 7084360467899201519662) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 1004423675531460664) (lf 13893181585) (lf 13893181585)) (node (lf 13724918087124272316468) (lf 828755793951522858) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 7895990173451506008088) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 8265006136212335362102) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040009) (lf 6272640657369000624136) (lf 2040009) (lf 2040009)) (node (lf 2072701) (lf 8560235117180634153034) (lf 2072701) (lf 2072701))) (node (node (lf 12416393365) (lf 900805692213231644) (lf 12416393365) (lf 12416393365)) (node (lf 102816351084699) (lf 981897974504865868) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843361) (lf 801717703512834060) (lf 1843361) (lf 1843361)) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (node (lf 303139) (lf 1008905279020367912) (lf 303139) (lf 303139)) (node (lf 1646791) (lf 1004423673115541524) (lf 1646791) (lf 1646791)) (node (lf 1925291) (lf 765702100633337892) (lf 1925291) (lf 1925291))) (node (node (lf 42333143965709) (lf 117653516083240) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 8265123225404600696878) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 1004413780866187334) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130803) (lf 1044932977064640562) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182728842672787832836) (lf 819738700165857304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 1008906379606097974) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407790235) (lf 7305739390291907379208) (lf 138003407790235) (lf 138003407790235)) (lf 115457138689183988937637950)) (node (node (lf 8043618171440365453450) (lf 8043591149838238384156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575901) (lf 1008919573745631310) (lf 4362575901) (lf 4362575901)) (node (lf 1876163) (lf 1044912086343712780) (lf 1876163) (lf 1876163)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 1026919682161262724) (lf 105558217064488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 1004396186532397094) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584210991) (lf 882795691481989156) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 810727105280507920) (lf 5301723147) (lf 5301723147)) (node (lf 102816485367955) (lf 8265006135112823734324) (lf 102816485367955) (lf 102816485367955)) (node (lf 2007237) (lf 6051162634893771505672) (lf 2007237) (lf 2007237)) (node (lf 136905775554793) (lf 8560181064089500958776) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237015) (lf 7896107267041817853976) (lf 1237015) (lf 1237015)) (node (lf 35737953558569) (lf 9150593969139103825978) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718491165) (lf 8560235080896750436360) (lf 68725718491165) (lf 68725718491165)) (lf 8658067577)) (node (node (lf 121506572181645) (lf 7600923335263932383260) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 122606687084582) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6778560549) (lf 9003056020057410568204) (lf 6778560549) (lf 6778560549)) (lf 3375405))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 123151745384488) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495245658989871116) (lf 1044957720505810986) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 7986896979) (lf 8560199067492894195748) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224996691971784716) (lf 9150287705672744402968) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 29140480991253) (lf 8265069185507607035956) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650887) (lf 7305577260705321746440) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 1044943972181000252) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13745439023113) (lf 9298086838244058185752) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719541) (lf 981894675969966152) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 8117306059743079727116) (lf 778331) (lf 778331)) (lf 3187075)) (node (node (lf 1319055) (lf 85769423781916) (lf 1319055) (lf 1319055)) (node (lf 11953832472922519257092) (lf 1004411577682149384) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040927463) (lf 8560090972305744085012) (lf 16040927463) (lf 16040927463)) (lf 3522871))))))
set_option maxRecDepth 524288 in
private def p26049 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfd42364f3b849a3cea1a6c3d506990d461ea835086a70f541a943a987a60ea21d3c3d3074d09de124827684e7092413942a384960a8a172c24d05c90ba612682e8898b0fdc2624271849209c2211c3f30845141e2c4850686970f541a5434f87aa0d3a176c24d05d90b9e12682e685d7093417542a584960a92212c3f3084910861f98420883b0fcc20e441f87e6107a238c3f508e111ce1fa847287cf0f441f345498b0e15222a2c5870a89150e2c385428a8f161c2a34f3387ea3cca804c3f320113f5e2f68f908b9f092c7eb40178b9e005a7dbc5ef1f6d3f361238fcc83d709340f5482387aa208a7f4c0351fd20572812c8610f6f22543db5023805e100a810c145203f3f14201501d82422c8a3edc8950fb5406e3fe884b90ce212a3fcc8950ff140660d881e084bb09c4139800b0b72097280bc69f202b100c809c8171115404608f8b22a01f0b0405582a0a01b1ec4445500b8c1a181437f4f6383763d8a804c0690c1e1092078c24d0e221c2c17640ed81e203b400d440387d2100a802c57d0ede16527eed0051fba242c1b08a469fbb0ddc7ee50078e1e15c439a500592a22c6c1b28a5ca00706ec0728214a00308ac2e34fff846a068a7fec711075116662be85989ff72184449c89511253fe67fc8ffb12120d8c4834ffb86f60da45224ff986fa0d9c1bc893a9feb354c67981cd1a0534067fa8d0103a2074c66e4d019a0207346784ff78c0a189a7faccfb19d2073c6a84ff380ba00d40444fed857e0a7a7e1c5f11f852d3e3fa881096470fa401781431f8a100a4f3cb231fd9275e5a789e7075e275a2e3c57d0ede16547ca83de802f171c00b827687570f4c1d54ff183f608140d14b2396460ddc1b08a4e964729a41b28b229fdf080c10881a29fdb252448c835f12b53fae7f28fe69fd300540444fe780ba09da7f2c60d0c121d6a16cc24505b12d3e1da83bf169d3f8e38883aa9fc32dcc50083b116b53f7e3ba83e69fbb24f41af89508f33216c3cc4f5987a208dc1f347e99eb21fa21d6c3d307593f6e1e9871107593f660d881e69faf192405982a284bf091c2f7832104bd3f562eb86229fa7238c05e89ea9fa310bc2eb84029e6f3cdc7e88fd315920dec5674fd386c20da45714fd19e6e24dc493836312513f3e020815c9f93091c7e4481790b6205a7e6c5f1008a09727e5c5ef0d691ec642d87b084af00f412b4fc9807a097a7e3c3e908fa073c7bd8f871f8b20643d9c8050f653f0e0228f489e7b183c79e4fc18bc2181406a4fbf87a21de411e83e69f7b197c33945978afa1dac2cb4fb7848e0ca47db4fbb81aa1dc43ad46f987e6162c2c484248dcf1b9c37c875a8feb22743fa4fb9848e0c8c7dbc04104b93ed609c84c486730f3419c4fb38f26204a7c7c3c91f1d3ec601284009f5f0fcc03180f508493eb6054846e9f5706cc0d7846e9f5316240b9801b035a08527d3c8ab0fd13e9642f87bd914a1ef27c6c6bb1f190356386870b0ba10346068800d01a909d612482749f4702a42384f3d84923cf27d0c1f501fd3e7e0d485389f3b197c13182bc9f3702a42394f998bc23e5e31e864e9f2b202c432c86710c93e4e2f38f91807a3d227c7c22b07c13e361e682630cbe0af40fb833a9f17010c2054f898d4e1cd20f5c69502720ba20f4c1e903f607aa7c3c3031f0b047c0a24f838bb209527c0c081113f1f343c9c89f0f253dfe408840287fb0fa41fe440587d21012065c0cb03b6077410a4f7d8b8216ec15047878f0e222435048238d9205e41a74195814a06520ccc823113a20420cac013001a028c087808b0332065410a4f7b8bb600bc2024f798d261c6c1754f77824205127bac21f03f216543e088ab10b93dce1f7867b024212fa7b8c1451edf1f3c3d7c8770f5d3db601f840a9ed7059435c81931ed31b6c7b3c7b910ce226222bc45701213d961e681630d760cec36d87f7115622427b1c70f0a89024e2f382588123024c00580909ec3114431288758dca1bdc3ad478b87ea192405984708f0717543c987990f061e2c44388750d3e16a43114f5f9c2a0c9470147198e320ea2096c0a7057e0a82095c12d0256085212dc2470bda096a7aec58b0cd2126a3ecc16f0702068a3c7c78f0fb13d6e15f82d09eb322ac43c4f57913a208a40dc5ef1e8d1dfe3bf881a907f1e1c41f4f558bf2104a439c78310e53d362f28f4c903b1e0c40e4f53848e0c8c12b4f51904a223c41e4f4f8bce3d227a6c3f10892102a7a5c24704ad20a63c588289e93091c12d47d5913a1f527a3c24704bd3d16112857d00f2165c7a1c1030f4b218c32ac87f0f4905ce0b981770035194632a85bb0ca13d060ba817100353cfe38781b30a893cf6034827687bf0f241ef4f3b863604bc1744f399e720dbc1ab836b149d3ce679c8b2306b229a279cc35d06e6291279bcf371e720dd41ae893a9e733cdc591835b12b53cde1b7835706da252279ac1fd040a079a76aced51dae11e47724ed588f611f476a4f33835e06cc2394f2f83fe081c0f34f2d9c923cbc7964f319b3e35dc1808dc09e5f3cbc73482f31d813926724830905e20c147284f2f85ee0c347254f2d9e5a392679782fd06263922797ce5d05f23ae2796ce531d6e0c0476843ff87d20ffa795cf2b1e5a007c0118d649e5b3cac67b802919b93cae0108027005a337a794c22b07b9) (q (ReplayFast.packedGroup 6 0x1ce63b5855b0b2a218c43e82cd1f7a2a8a260c1630325035e0d981e680fb035c470807d0442414a03ecaf91626035c47084c101ba2c0424e8aef1486030403e44c181ae3e2458984c10ec22c542ba873915f2238406080ff0f421e9c41688810ce2418c580849d09f72bbc30e8a4289832be458980d711c2030426080dd160212745778a4300fb187403e86710f52040a260c8e116262be406080d720d6290a259c6550f85105e428882e845b06c47ed40d791c22c3c1148f8916261dac1688af9095612bc2c5866901ea41f406b854b0ab2153458a8b0903663cfc38784b10982151c58280a9019e00ec0f2822d126e05942cc886110c6211c43e84f70e7a19ca06bc427090603043b58229118a230c7da8f4310c2217c43188471056195443e847f090203fc339867108b200942eb81f701ae1cf432c865b0936103420b8b0509f6100c4088f570b6e12cc235507d85a203d43348af916263e2483e854b0a9a2c240d981e704620b5283ec8e101823ed442f882b08fe116483dc43f093541e60d6814d03c9135e80384d703c941de56b8b150aea3f6283ac45b20e7198c246468f8d1e1d6a838c663057541be1188fd8a0db01047a34ff98c4621cc3e64fa19f42079a7c4cf8911c2270c589851914862bbc10d861d00fa19c43d48ff8a0d703fc7bf87a70cba22045808671093a187457750698e3e19427c4c8e113862be45878f891625171e1df85c69f13156c05f821b1f6a217c43187bd0caa3e2483483bf15c541a610d80bf0ab63ed4431865501fe07dc42f87bd1f1221f443087f91f0e1dac5218f45078e24dc3398671162a08dc39e828305163f7c19d8385159d419e4108432873b069c382839ca0cb18fc14f5063891a116422d8b090e1e411a830c86b108e13e2818c4a309422bbc8188b00a05740ac33950258b3240940c9505f84aa41763e98818a0b701ec08187a58f4a166282cc70908b614e282bcf4106a14156071848ea0a7147449b4fa5843e02f47da8fa510c607d432a80fea0a305bc1a7504fa05e19ca826c16f06a1412e0d08090a09317b412c50478366151a801c60f08453e9610f8fa4915b08b40a881e290031c14456865f052a21e47d3880120060aea33bc1bd0e36151a338c6770e7219c2822c21f0b29410e10e90418eda0f7a81fc22b0ede0f7c81ec80b207721942cc50398a262c1281bc0371e8d3e967da8fa503b140d60d381d8a0671c3c2a350318cba103c247502f901a220a816c58110210ad606182b4a0573fac2cc50298f72202a801c1f507393fe608180bf15f13fde32e86749fdb16547f5c86511013f4608c80909f8f198c15e48898b2a1ca4444885e9f8322243944fb18082179c7a34fa183662c227a1c22901823d0c2ca4f9f8f0a1f127c6c5e10c4d3e267d081d89f0f3d0c7da4f8383f221b27bfc0ff0ce61ea63d488829eeb176c80b4f658bc23fda7aac0371e953ca609c869505d5279e2ed8f7e819700ec06548b38afa3dd2458c2491fd522be1b38f8c915b1d847de48ab86d23d92454c587200522960128fd0914709247f6489d9ff2279a44ac2491f81223e1f48fb090ff00bc7e3457f8afe3e7a433c3eb1ea9216e11f8f8290ab00bc7c343e18ee23e22096c24b02590f261e483e085770f3c15d446b87da11aa20ac3eb08290cee1e6833a84d7090413542678482099a134c24104d10af61e782bc88cf0fb42334337879a0cda15cc3cf0571095611f825485b7091416d480f87923ca21eec3c907b90f6e1e483da88030fa420044bd87de12f2209c3eb082512e61f784b889770fbc25d45398afe14e2246c58309191f0640787c0901b203c4064803901e200a3ffc80f0ffd1fce40787f28fcf203c3f347dd901e1f723ddc80f0f751ea640787a883f3219c0fc47bf90ce1efa41ac8671069201643388548f4f219c3d347b990ce1ee2004c80500111f4e40287d28f3f20143cf479b900a1e6a3c2c85b0f0921f643f887c906721fc41947ef90fe1fba423c895108d208644a8820911322944514851914a2142415c8a510551f8645287e08f9322ac3e4478991561e22427c8ab109d210e4558842905b22ac4164801915620023fbc8ab0fed21de43b888890b321dc42c4825911e20923cec88f0f3916de44e85b68b0322742c04839913a20e239fc8af0e7d21be459873e90db22c439f486b915a1cfa3e4c8a90e7d16de43585b68f8f21bc2db47c590da16da0fcc7c703f11f0e3e281f88f831f240fc478d8f8607e23c4c7c103f100263c680088f0b1e2400447818f0a00223bec781001116063be8008873b0f2c1ce45378afe14da279c58109e513de2c084f689f7160427d44f58b0213d227cc58109f1123e2c1848e88cb0fb4232446987da11a225fc3ef097d16562be85948b2315f42c845938afa164a807c24b201d3d8e2c38f62a00b08ac8024ffd87a63ff27efc3d11fbd3f9e1248fe69fc70f4c7f1502787123d6212bc24704ad3ed611485969f1f1dbc7c74fab87ea3eaa7d6c3f51f593e8e34a8fb49f370fd47cd4f7b87d23dea7bcc24d1ef1024e12380929f170fd47d143f187e23e2a7b6c3f11ed91c661e987189e7f15c479f4f5380823d4a165c3d70595096612382588937162c24d429d84960a72150c24b05410a7e125829e88170fc420545418b0e150223ac3f508e911be1fa846e88db) (ReplayFast.packedGroup 6 0x3d54606827d181e451c60a81a1182e44d42eb85890b0e4524605831111461b3437a8c25202e19ec33e8c1f1826452e1fb8fa29147305c3a7820b072e0a9c19e8c11075618fc4515149a28e30540d0803504b6303413e8c0f02323fca8a3c287051630345f79145806e096a8a1c31704a9230e409887310321e6c408877f0bf2448c0288621118602028a0c5890b164374849913da27a306a89fc5890b1605f40ce8bef21ba020c60d804f227b4024607513b8bda41b289cc5870b1644de31e846ca26b16242c58427085e10a45f78c1b214f017c20f50038bae16242c590a71836402460785fb0c46109c217841f00be2fba382c71b037a0eb2341c6830e0a0b6a67cc0692005240647c890111f533de02b8268881333dc204864e99ef00e40228043226a048467b82a90c7e33e289ad135007244dc15682a90c7e34aa89bc045007218f4318867b1a2a44e441e8825226e43f604c847b21f944e601c8045097e14a489bc4d91a3144d601c80451a3a0ab46aa51338b920a8a898c4bd00061052897c315039a3dda896c70f0a8144ae31f864ea25318f423851278c9211ca892c59b094902561f78127012a1602891c5f9085a01442095121867a09da88fc5fb162944762fc842d0c45446e42091198f66050a88bc6c920a544562dd85b9092210840098470a22721dc16d885507721a82888c5dd0cfa095416c87f50f95076610e81d8a21f0454068510d82521a1425f510b901a226a029c2410136014c00451098f1e2062883c189085e2c8a882c00f0032033a881c013019d44062de85c90ca543fe369869e819b003c00c8115019943f62948468a1f710b486e50f987ae0f4416950f78bf2188287ac25520ba1002879cfb3080543c6366869ea1df00942018fb3010143b62638546a1d72044201481f8f0e207a874c28b004a2064409879b10e6020c1b48fd4a1cf002c7a450e58f324372871c3d707a20b3a424c5c30c9520ce4198848a1c316e42e1864e8117043c01a819d08a6022a7b3c16520723d9c0c74f8b8c7a3e2a86fc5190955427684e8a2ea1ab00c486a8254a1bb014404150db8da601f286cc02d03120a1444f50d78b921ad21cac17d072943563e68873214d434e01888c5918a0952868c0510312020a867c59b095d433625590cb8a3212a2864c84b10d9431e011830110b54316005840aa18718dc233503b8b8611c27fcd03b0ff920762ec8ff910b51df640e877c9edf00b418581891edd3e6e31e8f9aa183017c21150bf814218dc23450bd821e022a85dc1cd028904e609c869505d942e601c840a96432dec1b48b20a16f17bc7a450b5801a3d22859c3d307ae4192858c143201a1a7a40dc0411035406e80d90869edf050c7b7885a872b1b341ca50af885a17e4856c051082942ae01690a982863dbc12a50a7885217e47ea4939926624c42a7893895972b2c495836115b1429612a869f214721dc3e750a1801e3d1a7a6c0391e99427e80d84f8a13b42741af83651251427648283611465426e2918390a13300dc40d469387aa0f5c02e827087970f2c38287c88d1f1a4c34750978b36129a839c0e320e5425601182850bba0c3444fc083113e0952849c04f004a020c7d983fea12305943b3908f844a063c3db88610b3142360de871b0a89422e07280e700351b1e3638352a11308a42cc50878d7a05ac19d508582ca1ae427b50838fa61f1a840c2d70d2e0cba83fc86110c641f6449887d0db61cf433647ff8ffe21a283bc65d0ce540c61b49030a0d70da40b186bb067522ae30d88aaa0c71ae481c889910ca212c2cc81ed09ed3fde30d8ff6a0a705e428349018a9e240281cc6b90dad40c60b18f9ea04b06b40f04133826e04cc10a4a138ab2156c2a68a129f7b05640f04fa183ce3f640d782a288ab11543164f9f8ece3e2611290249eff0f4c0d88214898301ec2604f7d863e41b27bcc0a70c5f18fc15042338aea08cc7ec462d8c5a16e43174f438846126a3d2c14902a6006a259c4b301fd040611487a502012c1658281b705c92c56027826a962701ec0c94b0583d62c1417347298e061ca2587cb0f142e157c5d84b0f8aba15645004b0985d63de434a8544960b1a4c2a24b01835a05340f14af9825e0b92577c4c509d5230e11088c291131d8c4444ae3802a057256bc7c1106d2b3e02785fb1f3d2a8e3058422948717bc12c49c39e9609640068f7c926f21f433841d987be0764470c7bf1015231682e84029187197406e8f7e89f7210c42e859880fb01f458984fb09422c0432e88c315c61db447088c5105a21e433948e180fa045458988c315c61db427d84a11602197411d86731106203482083bf07820ebc83b89c2918b230c5718223126e07bc589807d09f640c481c48c380fa13ec57c84a11602128c577823b0b0a2c4c1e882cd02162a8c52183cf01c61874338888110f220d47d3903120ea3e748388b0516122b3c14a817915ae06f410a47a181923ea227dcaf916262c3c3b5807d09f6085c10f822b13862b8c08a82cd0f422a8c32f88518ce6220443285908b8f197c7ce87e90ce513ee57c8b13161e1dac03e85c7138608bc08a87a10b2a218c43e86730ce21974580849f09f51ea60d68739835e006a2e3c73915c6156c2e347398ed601f411c8739138604541668aa30cbe19cc44088650b2a1e862a5854d1f41))) (q (ReplayFast.packedGroup 6 0x12fc0908c4109a632be26e8cd689a7134c66d456186fa3daa269c5db080a19ec40a887709a632bc35044d38bb6101440888390cf612fc09084cf097220542698561195f1c9c657456190b221dc2ed856121221a6a498c6cd0a49206e2c4858b2012107c6388049048200223cec05f0df110f62c4858b0879133e3ce84cf09be32ea267c79d099e308c89c8ccd0996138c26d8cd31882335c090802f08ee14a440d84050b4a177c25f8c5b1082095c3d982ef0285206e3ce84cb19a6136c66b84e3188200bc09088190f6604fc0e88cae8f3b1e7466b84dd10351e1e3c3881490371e7466b84c7099e308c66d8c41115a1e7466b84d91976176c40d85890b16334c0908521212e043c6038b23126210ac38f8cc5083a21262dc8848915b0bbc18b91488f3b133c611881b0f3a32ec2f585211ed91e762a59139199a206c2c2858707f211dc3ce815502a222b4806caf5137a154457948ad99b6134c8a6479d9976336c2c48587188213ac0178f7b07ee3e8c40c8c910f66047c1818142899f133c3ce84cb19a51e7626d84df09c6335c89c8ccd0a52206c05b820b115a32ec015809907da1e742c485870b1631040e781210a4222f4503813f13de1eac2078581198a012420f443d80be10f420f44cfa01a133c66b513588f21012269c309195d133e26e8cdb0b12161c6208027226a45741fb8fa3099e134c6488cbb023e264c7bd515d99b6310489a802719a6048426c8cbb1ef620643d9814322a70bbc18b904918b544d689c8ccd08f22402806d135201945360cf8ca0a26b009c01591531881403666d900d09c244d42668cd2a26b336c65d85db22a220643cd881110723d5c89c8ccd08f6026440d879d0b0e19ec2948465097e443408e8c9102aa067c0ce85210a4632846039119198a103c86e8b9506e62ba288cc2110b121d542c59009083a0d442e282e8a01b31048068cbb1f8643c662d82ad195d40360e79139199a11ec43f8f7b192220648ab87b319a6048409f4993a2322062324c5870b1602cc324847492ff1a2c17549738e3e15e249cc4f109de121c2428f8289a716242c38fa309a632441818c409037161c40d858512721c7c2bc81c10b12137426c84c709b6310465d8cd319b600bc2ed81210cf604fc3d787b1102a222c2018427195e149418a90f081c3037c0708580927324e426e881a9273161c2c59139199a24e44c6897f08b625ca49ccc4110361ccc66d8caf062a336c40d893189b2131c65d8cd3005e176c090867b2019240626c8cba903716142c38cd7229a206c4c691351325206e49c8cd70b0a161c8a689011036080c1058caf03ca0f1419389309273335c8a6915f127245746208cdb103632bc1898f5318b5457e8ae8c4119ae16142c3914d02b224028aeccd70b0a161c8a689010406082c09d81e4927316142c38938a2b714a48accfad1999455e2c48587229545562c485870b16107420f85c3002611d28a9c4e11975454623e8404a29b45343a7874709c61cd28a6ccaf19ae1614101820b0b0e31040f281d111f6453447c514f8d661cd2806c143130f4034350481b8e9e1d1c40d8735130d45362a688f4930f335c2c28987229a264c2a9896ca29b153c89ac54d12e5261e66b85850b0e261c4c6855912d5206e66b85850b0e206c49891350d662406480914d130e15744c6514d8aa2155c4c95135903624c4101820b02b20792498ccd70b0a161c49989310a9a24b240dcca11036316c1828cae9037335c8a6914f05de32842f7913505de206a8a7c2ef0b0a161c480914f18b617bc7e48c23039e41b4620514fa2a232828a6cca119ae45348a78c5b22a30c2c2718c40a29f328417785ef1f92308c40d8c41039e1a9c47f837311cd45361778ca10406082c65781e7060a452612b8c5aa26b080c1058c4103c63f2489a51478e9e1d1c39a513fa2723332838c0e320e144d61858c5aa227452c275425f806e097a222c445214d3046018802f18b63d4c62049759f8a04fa3cec9750b0a162c29084a48f2b1e743ca49819fd619d24bac58b0b1225d42c38981227225a422d8ccc918b107c20e800b0b72102a461c8190f36230c86e48a3984644d42eb8c17114623146088c0b005e100c40c87b30fa6400c8898c2509b630840e8814506224522889cc17062a09548a450038b12161c08e8121023e307c6098695098930464628c231146305c89a85d70406082c26e84e3099a30840f38c25183e1c9c33d8c110806206440a879b10ee44fc350831305fa30346098fbd825e3f3a608c8c5006244ec60648c59846305c89a85d70e9e1d1c101820b0eaa2314018802f181a302c8898329063e30541f38c250dfe0eac3698fbd13ad23161778c231146305c89a85d7118a3054201881910261ecc3e9887304aa400c60686d3184a0ca41908c0b1826047c0a281d109b63082462c2ef1146305c89a85d72226231460648a3982e44d42eb9147182a228c1779113181a00c413e8289181e2fbc02e8c1118160c9c18d8c25182619f4201881510ee1a8426e87271841304660b9113181a453419e8271057e0a9c608514d8276305c8898c0d00620bbc1978c13023e136c2018c21103207443d98144a2270bbc19183250632302c6128c13005e19f408f84031022206440a87f50f66444a451c8a317de0a248a4d0491819228e7aa8c0d0062) (q (ReplayFast.packedGroup 6 0x1f1434d84b9097e17d42fb85f90e421c940b490609723175459985a3190d2cce33d83b91072221457ec69b0e4e3292480ccbd099a32dc294806f01321d1c3aa842712021bfc57e8cb3085a2ff44568c670482015c5998c87091200a462883231ea92cce01a819f016e080c105812f140d2bf60cf84cd196e026405b85890406082c2c59009083e319c0058049002a017c1208bfd003e12246438a07863627be0f3815c89130fb41dc81290911240621385850b12161c2c58bbd178e149420781550292067c659807d192e446417b8c868a6314c42978f82915b00d40cd808f80ba023a42bc5890b1631cc8048cc6904b04bc17545b58b6a133466845b58b6a147c3c448058b0a162c08c84ac8f1316142c584a48b6b0ffc665806f19b216d4270867b197211e42ea8405102621cc40a88770b0a162440286d3193e067c29284530b0a16241ff8ccb00de33642da84e1197211e42ea8405102a21dc40988730cf620143698c9f033e14943c48c05104a10fc03783ff19b2175465c8c051986014441ec5850b1643bc07b84aa904b0a247a98c58900b01bc65c878909a6175434f82ef0c462014602828922763162402c5850b120674401c4530a491e262c28589084e10bc292819d180916d601584e11971168e2f68f7c89a716242c585fb0bf2133e637900919850ffe27185e9186a0aac1568c2b184e096431f85e90e9e082c19083ab216a0a8a1dcc529221901c60cd8ff280df01c41ff8c2300de31047db90f080df0ee43c48cbb07fe308c0158071099e335c40184cb19a604842d18405102220647ab88390f661e7c25f806f0b5e31fc87e84d28b4701c41dc83ff099e132c669812119ae308c2d185a5097e20f441290fd227d133e26d807080df200c1ff8c23012e090c3c48cbb00560fa403884cf039e04840a280c50b020bbc154806f18b6426460343b980e2132c26d83b919a50ffe03885870b16132c26d8cd319ae0ffc8ad85b487ff01c42718c41099e16142c4817d07fe109c29286f519420624603867f806642f22dac07109c6310426785850b1205f41ff84270a4a1bd46508189180e1ab440282110eaa161c2c5805f00ba33141a8840f16660d6c57e43ff80e2136c66b84cb19a622f46668529117a33343c48cbb00e2138c620802f09b6335c40183ff102220e47ab84cf100a05942658cd302420fa45f685850af6161c25f85af0b6a19fc42b80e108d2027c4568cc509f210fc4268b91044a1f0245ec5870b163eb2456c0710996334c3c48cbb09c6310401784db19ae200c1ff88111072048425f85b507d220644028857082200240508c7f111b17a4895485780e2136c66b88030b0e162c5cf48058b0e162c40291589037224c435480580e2136c66b88030996334c2c485870a522e8a401c789197611dc89f4795821e02223c4c4df00e114e63ca808089a71924666443d80ae17f4209439d8cf6261c7bb4071873a32ec0389139199a11e4611847719ae336c2ed84cf02fa16142c48587087a301c0128539188222b42638cd30cf6048426986a10d3e1c7c36685790a4a0704213902089a714e4620839d197601c489c8ccd08ee335c21e8c07098e334c0908cdb0cf600942ed83e9110a222c4468839102e12fc2018461084e10ac2694539873a32ec0389139199a11dc657443d873a32ec0389139199a162c2c284791846043c22984a6873b01c41ce83fd18450e7689c8ccd08f6136466b4071873a32ec03883fd8b0a162c2238115094d01c61ce8cbb00e210f46628c230b12080c10585870b16113c26c84c909c2335c6698c4103c6073c1fe8ccd0a52281c505840f13dd0ff622785870b1611b42dd90b880e30e7465d8071199a136466b8c230406082c2708c4103c6073c2c4858b088e27dc4fc915513d6103c66240719846301c00f839d1976336c26782030416161c1f6809907fa335c22384c909c2334c62081e30cf614a409081cf117a27bc25f8071091320fc3c043fd92020e761ce83fd182232821feccdb073a00bc62084cd19a619ec0158c230002176c267817d0e8e16142c487550b0e162c1aa86ff0a4a13742138cd707fa204441c915b097d0e7666d85db080a205443b839d0cf6200c24491530d3d134e40d8cc4813b08942ca886110ba1edc4278789032614e404e80f9018912262678cdb073a19ec2ed8405102220e44018121097a04ec25884d307f2161435c84eb0a9612241878699027a201411287670b2a214e7fd86da900b2ecc2bb89fc8913152c2c28589099e05f4366867b0bb610144088839024212f429286b902ca205443b88190f663d5c5f6857b1eee1a8410c87030ebe122436d818908a6301a244c1a91132224440281f90f9215fc04e84890c66119a401cc41073a134c26e83b999ae14a489f439d89a6336c2ed8405102a21dc40887f51032133c5f685890af6161c66983f71f46324402984cd1881014e33e87b30bb60fa41818855023e1a8434f821903521a0c16d82d90aae14dc1dc816310a6215c3fc88030f8241ac029839c89a7336c2ed8405102a21dc40c87b310221fd41f484cf17da16242c384d319a60fdc7d18c91048a19f42638cd7099a31041818855023e1a7c10c81c505b22f142ae86a0978b16142c4857b0b0e162c5e28bbb02d64214070878d908e1e32269ccdb0bb6101440888390cf6) (ReplayFast.packedGroup 6 0x16242c38429090e06640928415171a01442298bf0824b17540159151102210440928580833312c4275412582d217540159151102a216443b8bdb0b1215ec2c38c3d07ee3e8c6168125087a1ae40cc443d89ee213442387c110d6072c2c7856280ab12d42ea802b22a2205443b88110efe0fb45ed85890af6161c294852f187a0fdc7d18c2d048a19f421e86cf0da216dc319846310da212c25c84f309ee10a402a8412897316142c4858b1772154450244b58b12162c2fd85f91852402461c443d8cfa066634d87271869064650085511761048e4fa8551173100a623d85890b0e162c2648c3d0a52111c0148c3917462e7c2078b7e805316242c588c4800f13842da83ff00de133400383e90bae00ac23e802902463324667867b080a204409385b7047e091462a85a31915049e2c4858b0bf617e46359009197d048e23e802b00de175c1f484cd0b1215ec2c5809903322fa466a843d085e229409388111032204c3bf87d51eae1e6c3cf887308d2119c07d852f02460644660900918da17ec027911f04d2424c31186210d76197c0b186d10a6106462fc8051090a064420a419988fa00ac87e8199080910f62668c03033a06362298fd0805316d41ff800708fa00ac03785d707d213342d380291992335404c86370c6618d463d84051022206440a879f10ee21640c68c03088a3304214843d00ae12e4636443d899a1114660877f1992026466a85b10b5e1604433811d08c61c920c6c47d0056175c202881310e620643cd88110efe13345f485850af6162c217818d01ee12b421f8cc100a210540c8828305a20afc63641918c46020c36786d1219242120c6c47d0056175c20288190f3e03140e98caa824f10bc2eb804b01f243bc091c2890516315c7a98c9c805316bc2da83ff000e11f4015806f0bae15ec202881110321dfc41c879f00522f9c667818d180210bc0c884bf000a000c0918127087a198407d84b501f243bc144828b18aa3d4c64d44b595ae123207dc47d0056072c07d80c4887b161c2c5912309de2e1a0c8c42f17ce11f401585d7080a204c43988110faa1dfc2d385890af6162c383852d0322448c65f900918d6013c141911f04d2424c31190ef0c421aec32f81630da203e407d8f8283231c1c2178be708fa00ac2eb8405102220e43bf85b107d215ec0c88699096a038421e46998b0a16243908b8f09df10fc65f443d8cc22f9c2c2857b1702147c5d886cf0da21eec43641918cc21c1c23e802b0bae101440a88770b5e153c34d86cf0da21f24436885d0f7607bc2cc418d87fe00a46678be70b6a001c23e802b00de175c202881510ee204441c877f0b5e16142c4806d033a06343838445197e10a421e86610e4213bc27881910a9e1a6434d47bb906a12320c8c5850af62e044b6851f17621b4c36881910f6b1eec43747218b5e169c8984539896a10442c0443d888a32fc21e8c6b0973114c0ce87470b0a16243aa8525115a1bfa222c5890b1611120c6c19d00da11f401585d7080a205442c887710321e7c40888390b0a161c2c584b9097e001408e81690e422eec4bb8225031a114c3da87b7170e210c43084290b321cdc27c40298b6a0ffc003847d005601bc2eb8405102220e42d785a7016e1d1c2c285890406082c3aa80990a520ee425c84bf000604740148c930b46317429c8c09006a06742298525140e1bfa29cc81310e620643e9879b08fa00ac2eb842f051220a442d86210a72020c3b283751ecd00a62d783ff0b6a001c23e802b00de175c2028811107214a425f84b9023a000c7ab809908ca204c439881510b221dc40c879f0b4e00a439288270d361c9c5fd88298bae10bc1448622904f175c20288190f361b4c413817d033e2fe421782890105209e36988038b0a161c5d3909112d51c9604c87218b0a16240368035033a1a6434d869f0e4a0bbc0ae81c1018a158c06e8100805316bc1ff85b5000e11f4015806f0bae101440888390a5212fc08e881510ee02dc101820b005200d40ce87210d3e0bbc4f74721833a16142c486998d9a200a014c3ff0b6a001c23e802b00de175c202881110720ee4294858700521a642178b7e8d332fdc2d18bf280530ffc2da80070b5e11f4015806f0bae101440888390a5212e425f81690132204c439881510b221dc40c879f0b4e109c01490170d36188c39285210a3e16142c38bcd131615741b88f890acb01e40624029877201bc3698029033e31342d18c82805301bc36886d30d9e1b342d78529097e04741dc802918962f746268bf30636221c1418397067a311a014c58700523f3c0e085650d322bca014c31f0646320a003c4cd00de16142c48cb5197a32dc2ea867b0e421b343698c97033e1494229883b000e00a47a98c50800f14a41f690fd104e20a441f87c5000e12fa41dc5890b1617ec2fc873f98ce402465940298af62f8c319806f0d9e1b4431a873f10fa169c01484270cf617545fe8289110e20ec43986730c41221e319857b0c6a21b44258865084e14a423d80990b0a161c2c584b9097e000c0b4812709f214e42cc8939177514e60e580fb0a720312390ccbd099a32dc33d806f0baa2f8c2bd89011666321c5c88c51047e1c842d3863718ee2bf444388730c4609f4144828718ce2ff464b805d067a0afc13847218a5219ec2ea83ed21fa209c4148877107e)))) (q (q (ReplayFast.packedGroup 6 0x847f38bfe8f1f17ec2fc807107fe12d426a8c6904221d541a785f31fce0ffc25a85f90bf601c426a8c89023e0fb4299c1890bf217ec2d085a9220e050c41d87b109be222c87f885689ab17ec2d085f30b12162c804841d088a31845fa84270872047c0c48b2310750ffe1088755069e17ec2fc80710b4217cc308813b0a6a001c0cc82b1050e099c0be819d07da008c12a87d10f320ffc63484d5085e0ff441d44d58106012413b43ff8b12162c20e86f9084e012404143ed8b12162c5ff900917e9099e2718611027614d40cc85fb0bf201c42d085a90e8e16142c4875510ae1bfc369852509c2109c41d8031202d04a665385890b16402463240718b12162c64c900918c5017e2c38f9b00be084c274874f041601c431f80a70a6501c603788570baa19842da85890b16099c804807118a632fc6448c79047e0fb433e86370f8e1f4c094810d17fd099e03785b510ae17546238c6b18d2318462f823f07da19f431b87c70fa604a42228bf480e317542c4858b2012314c65f8c8918f208fc1f6867d0c6e1f1c3e9812900e22ffa094c289218d017e10984e90cc216d4003806f0b0e17cc2d685ab0b4217ec2fc819910ae0ac47cd812707fe31a463086f90092004c02f826717ea008c86387cb0fa2205c3c78c5f014216040948c6d09aa100c41d478f8e9e082c31f853387560a8a1ffc06f0b12162c80487250bf231e41538ca6856316242c5913c8427001c03785890b16084c2fd85f9227a01bc10985fb09d20ac433083ff0a65168e00980d28a670c6c3a7820b075a2be419e8c5f054e31921ffc03b00de17ec2fc88570be617642d180a718d21be4024805f18ca099c5fa8313004609543e88799010203dc067421380de0ac4330831b025e13a4003874f0e8e084c612803b0f1e31cc1ff815d03be14ca1ffc27d0b0e3e6c667915719aa0fbc2ec823f02fa066c6048023009e020c3c887d504d2447c15b83331e763de433c83ff19011e3e18d874f04160cf42d183ad15f1084e1098661067a3cec2d9c5bd0b92193a2d1c33d1e76172409642138cc2067c10942b38faa1e42133c27d05122fd2109c6610636084c33082b309d2099c2d142b38cc2001c15945a3825e1d3c3a3820b007605740ef83ad0e6a440417542678cc204bc0038203041618fc7bc82a10b4600344f742138562198418d812f22ae13a400387570e9e084c3a3858705960a4c3248267181e31b4635803b02ba077c637873518ca14a418987271615099e15b82b10cc213a4003806f04ce0ace45184e11831099e13e831b025e455c1aa874f0e8e00ec0ae81df0e6a0acc2d986790cf63cec19984e104ce32dc3ea803113cd0ace13e85d905661e3c1f687b9195a32ac29484e1194a00c44f387d5107209a400184be8f730c4c39384e121a632e23c7cccb0e4e32a2159c2b3195213841898cb508c71a840189014856708fc2c285890b0e118c1898cad195614a45e48bcf131a1ee4159446387da161c2c586a116162c0c44284630b6d0ac6330831b025e455c1aa84e90b6a001c037874f0e8e16142c48587181a317462b803b1f3631540cc878f0526313c0cf815d03be316439a85290e4e2f245e7898d05621ee60b28225031e1ee43f241998b12162c0cc478f8b0e3e6c62a8c490c6e090c2ea915718ae19ec1f787c70f1e0c6c09787570e9e084c10583ad15f20bac199833d0b8a311c16587bb04d60a0c5f9810d05a11eee02480570df2314a3dac0a705411c9631f812c8e43188434d47078b12162c85346cf809e227a34dc8a3183113a633080070c4213a234cc19b021a3fca330c007181618862c2858b0c4118d62f58f6c8c67161c2c580a908e916d67eb85b48c430454255453589ba14d22dac535000e137460545a784523e1a2d1c8a309ca30622c7c36d0ac7063c81483dc8a7300f485b4535800e14d47eb8c0a8a6b14d4194825709d3228c2748c188a6b1d1c3a785338e6a1942003d139000d14c663c900918bd14be271885689e319ec34f44ef8032057225cc12f02b912de217888e88cb07044b9443d8bf6013c1418268805310bc8744007800e137401444158c7e0a8a208c04104b50ffe31b85b6833317ec2fc8167988e4024629409d84561dbc1e48f95200900a60038c3b0052136461b802b00de175c23c84290802205443b88190f3e02642a585850b0e162c26d84c7188a30f433d809d0d361c7c255857901ee0704062409d986e00ac2eb84790852100440c879f10221dfc04c83ed096a2f6c2c2857b0b0e1b3436986d1185e04945f880512246105424384f102ce148440185390a6a14cc46788b5116602720b3cb7f118e14e2092c5850b12114c0d08524805330e40148c370bd610dc07dc5890b16431420f40558b0212dc2db402980de30e401485d70b1616248048c2900aa11145f8804f1079015613e8283184e45145f840298b12162c213842f083e017c5f84007816e01bc2c48203041615ec2c583ff000e30fc61d8bdb03c631141f6809908f617540148c3700564544408881910261f547ab879b0f3e21cc25a805508d216c43198635024a30e4804844518522fc4027842f01f60a0c2c08fd5010609ac0b386cf0da61b443da818e824b311461f8c370baa00ac8a888111eae11ec04c80b70406082c0f1805508d218d431985b10b5e119425a877f07da) (q (ReplayFast.packedGroup 6 0x2294186818100e217ac02f842701f5066600b8186830316242c5873e802f049409383ed00460a242ec85890b16060412a87cb0fa21f3c3fa88390f62205c43b8f6f215205140cc807102fe402400b804d0436067425a82f32222132c42b44b58b1222fc45284c919650bce80d84f484371a1416c84bd210e1af484f40178b161624804812707da455c19e819d002e0fbc4528cb309be215c09186a1097e155c26c8cc2824b048408f8125033a1a54026419998d20fcc09383ed0512008c2ec82550f9a21cc3e788770fa2205c2c285891ede42a4038817d0332109c29286cd0dea215c091869e833301242c285890806188c63386cd087214920c0c311025104b614485d906163dbc00190d8824f114c40241258b12161c08e8121098a0672091c5890b0e19ec33e819d1f460132070c637025a31e204dc0371e91012e1929098809318442f985fb0bf2012c1f6879d18d2012400386610562026c02681230d3201c204dc6110be617ec2fc804b07da1e740248661013601c4070852e81371e7429940498bf617e402583ed00920bbc2f98c69024a066481b90990b7a215c187830300e2026c026412585fe0c2c02684d500e1048e024861105e60bd433f409b98d2021619e82e9002a4482025c0490bf217ec308804b10ae02142da8199011f0c4c09440858bf217ec0258857024a012417785f3062e0c0c0cc804d010a002c7a540858df24484634404d8b12162c0c0404b8bf217ec047883b085e00943c785f70b4216a42d585ad0b1215ec2c584e3096a136c265840309a606744088121107212f425f85290a5a049c324804d030a05fc27c884d0f82012c2c0809b0a61013604285fb0bf2132c0ce84db09a616a409284e3096a0484047883b085e00942d08403102220e425f852d097a20643cd87b30dea1e3c2fb85850af604fc2a8804d0c2a2642042c5fb0bf2132c0ce84db09a616a409284e3096a0484047883b085e00942d08403102220e425f852d097a20643cd87b30dea1e3c2fb85850af605f4290813f0382013430a8122809b0214041821b009a012c3c684f8824b17e42fd861100e2038442b84e90bf217ec03880e110ae0a2c047883b085e009402482ef0b4216a41858189033217bc26d84cb0806134c0ce88111032048441c87b30f3612fc09f8555039e3f248a040e180921844186830f0cfd023e30886130be617d42fc85fb011e137c42b408f809217e418a8ca6809317e42fd85f30c220384024883b0bea31a404783ed024a184e2708660811f06842278039011d049601085f90bf6012441d84c9033a17ec2fc8049107617cc2fa8ca7024a215c2d0844509b2134a2fac5890b1610e420e444583a21c9c1ce41258092137c41d40df85120952024c617005e17e42fd80e106aa1e3c2fb85a10b5216ac2d685f30b1215ec2c585f510ae1bd409284031022206441c87b30c26402437c844500920fb43918c6122ae0c740ce8121097e12f459181450b0206a40b284f9030a1ab406f878c8c27185c01785a101c217e42fd85f510ae1bd4092840310221fd41aa85f70b5217cc63486131fce0fb43918c890d160c74174801504ed1c8e0178403102220e43fa811f16460b640bf833b0ffa132c425819d09f212f2309c333067a322408f82d8824b17e42fd80e1085e04941f645f58c2e00bc2fc85fb01c217cc2c4858b0c2606642fa8427085e10741f68c69034200dc04745f58c2e00bc30981990bf217ec07085f70bea16842d485f30b12162c80b86d10c2a1c8c634843f08391c8e0178403102a21dc350901706aa1e3c2c4857b0b164024391886b0ff21e44644833706320cf45174791805e100c40887f5023e0b648358b228e47162c2c490090e46329a3c7c5890b162f948048bde8c2716842d486128c2f17e42fd85a10b5218442da86610332138c01888570c27184c80b84030c2a417a309c5a10b52184c30b90a48f07428c12a467f8b6a0662299cc6909ab017489043ff8f261eb2133c02d02850606644900918c103862fd85f900e20ffc8ab80e107da0604010819d024214ca0cec5890b1631b48048cc0830306040c3c61109d106062fd85f900e21d1c3aa861110ae1bfc369807d030219840aa8266830317ec2fc807110ae1b4c3a387550c221bfc07083ed051616142c4813b004206247f785250a66109c0018783010503862fd85f900e216842d487470b0a16243aa8611033a12d426a878f01c2215c37f86d30a4a109c2279017107503863c783ff22ae17e42228cc1033a12d426a81210bf601c42d085a909be20ec07087cb0fa220e43d88817097e0514202855509b6134a070d1570bf2111466084d502422f942fb85a10b5216ac2d6857b0cfe109c2018b23102220640c3818110721ecc25f84bd028a13e40d4884d0f820384356832103320a1c12a46ad8b0a162c57f84db0aa2134a33fc4d5024217ec2fc844518d201742c285890a4a1a9c35684db09a61e440a281cf0cfe0ac23c8c5a10b521eac3d78839102a12fc202854d0aa62c423c7c3ff22ae17e42228cc1033a12d426a81210bf601c42d0817d02861ebc3d887cf102a222c3c7885709be20ec201861704aa097c0cc478f8b4216a487f44d589aa00b40cc419d833a099a26ac6110b6a00bc7e1883a87ff17ec2fc80710be608443aa834f07fe12d426a8c690f1e) (ReplayFast.packedGroup 6 0x4fc0a182ef1f9230640e784db197100ce00380330bde137c02f8bfd051603ec64b4033800e01c402e803307fa3142019c00700a60a2401983fd17f900ce26f8033192d017602e84df011332941568c1880e30a1c02ec4df18a1001e00b86110bae10a402e807101c20224143809b189e30340038027039a0484183902081370a2c00b84290bae18442da802f0242100c40888190fea1ecc09281872132097c1778c852176304a044c0e100e2017400b84290bae184404485b50bde00bc0908167080620643d9809b030f2fec0cc8bee81130384038805d030e005c21485d7005e048420188190f661f4c0448c4f181a066618390ba82cf009400b84290bae43cc868412582421a1417a8b2306ca0b62070c61102ce138c330802f002e10a42eb840310321ecc038812100ba0fe402981250332093c070814509b6067460b81cf19590676156869a833304840178129181a313c07090ba82cf01c402e80170852175c3088c15000e009c090840310321ecc0b38c4d0bde32540e6814505de09620b3c05d182a0ab464a407180ba132c60f8071193a132c0948c57055a32aa094c5ef01f70c9412c40718c22001c01380170852175c20188190fa61e6c3d980fb050e0a2c62b8071180503ee01390d11806022462b8071a132097c1778cab191a07347c2405d802e10a42eb84cb00ba061c017840310321f4c038853918ae0a1c044c30b04a901c600b805d030e00bc21485d7080620643e9805309963274044853918ae037c17782ff00e23232044cc9d0066300a02ec6110112138c330802f002e10a42eb840310321f4c3d9881110720484029853900ba136c07d8125863a01c207dc0e1028a037c62c81d1189d03860708c4b06223212070c2ff05f6313a038c74f04161a2c19e82e905ce0054038405d806614e4271866102422fcc02e817d04ce0c445fd405d80661bd426d8c05117a30041dc8bf7067a0c741cb40338066068402e87948113014c07080fb050e0a2c29c808917e503ee0298539189a0a245fc808980660174086808d0a420222070c539002e10a42eb85850b1618442718661005e100c40c879b0fa603846268115094e114c8688bf281c30954188830b1929014e30880530cc2001c60785b5188e133463685d9047e005c1f58049025231cc33d80fb09c2319c21480e10806204426e88390b6e31bc318863318d6084c1dc8c6081f704a4639861100a619842da8c4701f6176409280168253184402984e8824b318c14386d321aa138463340fb89c631cc1898c6480a7005c0918c670852184407085d70806205443b88190f66014c63680fb18de136c6398125062a3192092c67b0b0a161c7bb84650d4103ee00b812318ce10a430880e10bae100c40888391eae014c63680fb17be049489c8c6a824b16142bd85870b1614a423b84bb174e12fc5cf8b7f0b5e1a04290851f08d225ac5d5809f044a1d9c49c4123888e1e22029c0530992319a029c123084e005c1f586110bae0384201881510ee20643d988110fea16242c383f71f46318412284b101f62f7c2bd84c7099631bc63983030cfa014a091c0170c22132463385d701c210a42648c670b12161c1fb8fa318c203ec2c284cb18e60c0c33e8b23202e05f449840fb8b12161c090811f18da452c63040e1805e00c42da8c4680e309c415f83ac80bf17bc04d404d8042434200bc0170baa215c2eb84df0301005e09383ed0c22005c02f85b5004216242c5804d00e2215c26c84c9033a03848048c6f011e04a2070ccc3194e023e18a844480e3137c026c04d033a132c07d404d8302049c1f68611002e017c2da812502460134038819910ad01c626d801700be17bc0c083e9024e0fb4452858b0b1201c4804881310e620643d9842f0c2216d4010858518de023c070817d0389048e00b805f01f60c8400b8a4300bd03ee2c4807107e6060409383ed085e184400b805f0b6a00842c28857024603ec0be8167202e1b340e2c43f0a49059e00b805f0c2207142da40fb8302049c1f6842f0c22005c02f85b5024a0722038c18107d2049c1f688a5102a21dc40c8811085e184400b805f0b6a049401080fb10ae059c66184c7033a19ec0cc804d00e207260e28b2280e331a409383ed085e184400b805f0b6a00840be818900e20c6419e83970d9a405c0e2c315025106661f488a5102220e43fa842f0606441c591817f0435059e42b87b30fea06041f4812502761e3c2c4857b0b0e152c27583f709623e8c091804d048a0c0c029c855202e2c8c35082d9038a0724029855d178903ee634818107d2049c1f688a5102621cc40c87b3102210bc308801700be16d401080490bde132c0ce84db011e330c070818900e20c947a3800d01f605f41cb833d009903ee41c85870b16091434283b90b6e32fc318847481c30494591813f05de073c7e482b0811f049c1f6842f00921b3437a8fd5051601c202fc5890b16059a00bc611002e198402f84cd0339017e3088017000e0ac409383ed0046176411f804907de066442b867b00be31a407085b70f96023a070c6310c66038465f405f8332215c33d83ef002e184433085d9047e049c1f680490e9e1d1c02f85b70c6203ec3e88817114a060427285eb0e6a194a07dc12707da008c2ec808f811e037a02fc611000e0ac409383ed004617643e5881101be))) (q (q (ReplayFast.packedGroup 6 0x304414382791a4d30466088d44982b3054145827f050a38e260acc151c620a0c72d4c15851209ec7484c138cd20b3a608c27d1a412f260128f7485670a0c1594b2984f62f224ebc67d0d411ab64eb8b290ece02745c786ac981f34cc13e8d1e980f19ec3504bff97fe354c687827d1a452ffe5ff8e67050638ca5ffc27b05123a5a5f6cbe91aaa354c6878d4f1a9a348c695885b0bf608fc1f7867b0c6e420a5f4cbe91c6618c472f4be984aa2d2c3e8804f102e100c74945ff8bfe2f9e2f08628965329944d383b114ad2ab652e863314e51ffe4f9896317362cac10f87670ffd22ae4b08aad16522e645cb82630eca22aa480ca7714ea29cc485876712012f965258a990bea2a5a5f1c2c7059e09cc1bf8fde97bf187c30e8bb497bb2f7414182891c592f76722827b1d1d2f6e1b189409793013c5a5c0231f020952581c24d16052d160178f7496672d2c4f149cd939a276c1da8b4491e32ccc4784b4b876a2d2a4e6c3bf075e273258ec36916392f1e3b58901844a40aa478c8f112012d1e1da8b4693ab0efc1d789d4978b0a5483845f78c3219d20b3c1670bee0dec4a24bbd8eda0f2219bc6bb066d22163a68745110916462c88bbb9fd619c25c8d03d1f1d2e362158dcc85730cec3fd82b88d5b2dc44f28b8d0d5a2d325c7c76b20552e365b8855b13c92c2e58588608fff21ac3ff859493a70efc1d789d2970f1aa437f48ad9ffa22b47f14b778eda19ca4e4c8fb10d627225b6c6390c9e12843354b3391e2088c10e88fa8bef059c5a0413f8ece17dc09f426b8c82124c236405780ae09aa593c15903d12c862b987348ff71fbc3fd4b0b8ff221aa581c803003518563b386b90c2928365068950916b0b7445a83aa95fb1aec1b1872295af106c03541d583e60752506c37515b1282e0f384dd03c1281e21490f6940b11dc23e8dd090071d643ab8131100527be2a88b6c8a9343b42a449e78ece1da45bb47238ed21c8a4c6c0e700d525664a3836312b1221e4438b2091e308ac10f822511e12606303841c92ef039c0ba806a8cd716e4335497385f63ae249cced11c060c0c75b493182ca058c593490192ae08644f1456382ca158a470c37b06de24aa335c5bb0cd50f762af8557174d075610e83bd07ba23840ea468b8d163f2a27cc0a501460852247c6b9081e123c27c48cf815e0852463c1db01a522fe16e8fe3116b08141a745a38016168a356c6ad0b291a16303868487bb08741de83dc8aff213c2bf48b38b8a172433548b186da01f20ebc1d703aa11ec83948858d66221229dc3a90a760eaa456c1b90541057601d815c90af18e43264249849209341a646678c72193a109c66704251a560bc8695222d158e11185628d2b1a541a94563827a0ef42b146dd9cf210ac73846d98dba1cdc36c47bd8d721b6a20bc0ab054106ae0d5841709a91ab642f80c30f7a215a0d3c1a70d5922962b89046914705e41a9489f8ece2a6a2fac6190be9221e1bd8361168522162bb873491070594429486f85ba3f8a436c2dd1fc608141a9486b82c60ce242bc21f076a40d241ec7671079214e207884d8d7213e241ec2251079210e3b585988b231dac2c848058c3220122a3c56b0a8d20fe3fc833a891f07dc247483d9ff241aa41dc42f085a39aa414c5f91039209e0188404901f04ac0bd48058ed626042cc4803826a0852400c12109791ff626c84e1099238a40908f248fcf05e41a847bb806209523dcc5fd19ed1eb637e862c8f3b149426385068f2f0df44ac47959306103c4bd4793946a242c09e899e8f231d9c30a478f8fce220a3c6c06904e91a4e032869289831aec7b484c08e7f013c300472387ba442c36d46f99ab2358c2148d568d7b019c28084228d5b1aec0b18f828d331d9c11285988d270d0c13b4685892e01a42104681a0ce20c22fac7650be919fe0108d108c6708ac319466d825e0ba2332c12b02b9129e8028f95094d18ce3b7903d094d18c602790ee8c2f04cc262461590a61662309c6bb0db5180601280811f66223a2fbcffb0b3117d635d866d0db617ce449887a8b6f205c1f945ad814e033a159c025085e013c21e82b3010116ae11781e081f7047c07d45a180260a8229dc0af0541122612284888a73088482d45358baa43fa299c02f226914c62eb90d489830884260452f876e2002296c69311610c762ff831c81bf176406f44fb805644d204dc5d7013513d6013912e89ab038c83a41ab8356416212ec24704b9134e1e78f9c87ef177c1fb421b8d92086a25dc3bf208512de141911e896b0fa445244a78ede203a01bc0371e9d11d609d8534888b1dd481343fd8b0e3cfa029c05318e10fde018840087e7175c25b43ed8bfe18043ad43398d760ce21f5c067083d0c7631c85e10ba10bce30384208563018c10a42678d1e0baa12fc58b01d6085210dc4cb20a5084e33285d083931d8433941c5816214ec239419d814e0a8a0ccc71105ba0eac102834a830f08c41f3416786c60d844c8413f8ece40e2092cccf0c92320207dc67d05b103863b3822509f6421204dc429204500ce2c48587006501c62c285890b0e27e4505854d1419017e090811f191900ce2ad85511745001e26f800700663144310808880bb00b47b882548067137c30885b50bde00cc00384cb002e32dc090805f17fa10b40108129192e062486887970f5e) (ReplayFast.packedGroup 6 0x12ca0d3c8190f66344465c8cf718b200ac2da847519b2069c42a8d06834f33640158cf718b216d42678d1108ea069c1818d06834f3364670881510ee20443fa877f19ee316401585b519a201bc0248d111972175c23a8beb0b0a16242bd8b230d3e1a840be82190d9a1b4429284eb087e455c6618c8f08261214243868305b2069c16d402b99ee3164049802b006f44e4665402b9a2232e401582ef19ee31642c285891a26308404c8479006e30fc1948cd90bb6338427d881510ee1a7c366845102aa149201bc2ef07d2334401b8cd91ef620643d98145039a32b201bccd105de33dc62c8321191e32b412281cd028a1eac2c084cf006e3012689ccf71f263162015ccf718b2179c6888cb900563e446104d1199ee3f0c62c4d0d8b12162c21d81ba8e0f109c21487071985133e2c4858b009e01442674d09884e16242c5842f085601bc0dd8cc29a0f323c8ab84ea980f13ec8098c068f0717743c18c0699ef32b41568ced8c423082668c121023e3342670c67d0cf63346647915719a112fe33d84be8d570e2c1f346a58d561a942e841bb8c0610720dbc1bb036d335e1bf8fbe8e2f06f438d83aa871f0e3c7ac43f587ea17a466b41b7836e006a260c36909811c4e38987170ba1336e2ee87270626301a66bc63d0ba1334e054803b019d333e05480ce962b0c5c06f4081803e0202014c5fb009e204401487d5162931b60718c6c999b098c309828d0fba226a664c3d50d8a1d6a2b0c22100f21582059c0b3224d33160348cc4997f1b0c37f483b9d5a3abc2168d2c8dbb32fc41d86dc998b183c2104cbf9a3634442148d129977170c2dd862a8d231a3c173468d8d221a343ad4caf862e0172471c5eb08151a264ae88e300f229aa343c6890d0e1d6a653c0e31f8d328636086bf0ba1067631f819c993f1ddc1c58186871b0e34316484d82ca2132589c2211625326e3b59088930f176c42a867d130d324620e8981191b182c3ad4c8b81c61fa2644c6191481320e031841e8fd3197c33987e9057917de3b285f698ff0a546374c6d8cc641cc63682bc891f19743b286190cea21ec4408847091d31ee0b781a2891f20d42474c798c321b6a169c2cb05a531de32e87fe98d719746354b918c7619323b7c22b0ede2e42638c76904562e42637d07120e631b641a87f0800f001c0374c6b8eda413c1ed41478bbe050609090aa8003051c000814098d317842e1863b0dce189a345c3210d15279e3b289e698cb0c7c7de45478e1e151a435c36910d51a56364869498c7198c82a40df8046037a452c70f11491f9e36487e68f1b183c3c648c3885a230a02ac3ef00a9171e1e785c685e7125c1794c298e660cc25f2cc2918c62f945b94c6386f20df44a94c618ece165262fc5bd0ccd06460c88baa97cb0ddc4b84be38ede29a25b6ce671b7e0aa47544b658aa22d920afc11902bd2cce2ef803121e92ca66b982ab1c591ce639c82a7055a36522d5c5ab1aed2c2e26e832e818b073c0a2800501892c0e2ed802f202a1a8a4e9c379132121463b5885084fb09f4594828904f63a72304c60904e527263b58fed0ce5267652e8a7706f6242a480cb03177923fe2f3862891f71764216805116951ac64e98b3282bf1d343a2815f0cce1ac459048ab94ca0efc4d3488594ba0efc4cf47ff96064102129cce7085e36a20afc25302be31542c945f58456087c4ce4593982612920afcbe304a604541aa8c5f059a11141c5837f16da057a0c9c66b0ccd057e2ff874d0e8a195c3a986b30e6a221433384dd0a9644942f6832f092e0b5c3ce815f0ffe22ac0c985930bea263c10c8a148beb1874338890110f63fd43fc89c9142d164e10f822511fe23f42fa88ec8327164c0c9898f17a6285403f861f1fe9064e30e867110f61edc48081931fea23ea480c07f18b625b406188fa8b272e3c2c988610f6e1fe4480807f032524064ca8339128d22ae5f288ab11cf087c11288e691572e3c2c98a9b149a2c2c48b47ff920222ac3ff8b8f0b22087c30d89f498bf094c3a687450cce1ac439a82cf0cd244925f4cced085233ca5bbc42f08563c72581d02f16ed1d5e05090c28e7339041558d788d5b0ab41538d8484a7147c12945d3854e338a2d5ce5f08f23982135cf632251094e33385ed0d62094c198874d0e8a09aa129c6670d621d343a2825304d7137439a4253893e109c2518451087e111c12985210cce17b408a80471e560d5433582c317c6046c16680e90d6216fc2e982ef01ee1d643a687570e8a195c3a9839910da25dc39a832f0a962c0c19f88a9042a09ac0d788f1098e1ab46078bfe84fb349468c827d1ac1094e2238427093e128c228843f0236148433385ed022a011c33582c317c60b342e085bf01ee0e644bb8253204a1ce42d542538ea60e6443686670bda3cac1aa86b10ba60bbc3a687450cae1cd42a58be904a62ffa5f4c8f117d1316e6c0827b1b21315611c8fde981f303c66f8c4985563422623c5eb0ccd094e5ee825305562fb2607cc410552303a620cce104fa33ca5f6cd81050635ca594ce87050638da129cbdd04a62ca414482a91b211ab63568bec97d31ab45f44be38c122f8c1638239059d30466088398987704842ed8b229857176c7454c29921a2a0c1bd8a5e984739fc1418e34982b0cc4608c33d065d0a0660a8c111a36341c1408d0c9823)) (q (ReplayFast.packedGroup 6 0x306660c837106d6254260cc90b06da2972221c44319620be46494ba78c0a18a25cfc8cf08e9280e0178bba88870c041898c84837716242c584430375275e2ee830113ad27ee33d867d18ae455c62549878606261a4f7c6190c3a26aa1c9d09b0725264e7bd802f1325254e22885248f771eec2ef905d104d206e01483f28e43088c74e4661888e13aa295c9ef13b90ca61948b7312a60dd456d41f1809e005a019c6510066138c2a5914683c7059484740338e42152c101820b0c42078c65a866113fe1d3c50187470a962e7c32e876b00661cd209fc523140100ce2c3872113f600cc501857b0d2e1acc3538c1914021ae45d38d87027e40e429581f110352e9e1b989a08cc318845d38660996b152c10582030c42078c33087210b0a27f45d3c1d1039e305a501c7210b0a161c2a78bb3174e155c4fe454f975a280c2a789fa8cc3198460ec5850b1611442524bad8aa215745d64c198e4216142c3900c973f1c842c285870b162e7c5d0855113ed1c86390913918391c862c2858b094a11dc23d87210c423062390c4492272307423d81230e4130760918cb508fa188460e4e33809e014400b48b58016440a038c67b0cfa32dc8ab8c86806700cc03846ad87a616143b987110c0d0d461a8835307020baa1f3c6ad1d1a36241548e3287570dfc1d588b5069e1d041f34eaf87163152756c30f03121c1a231c5df08c53aa638282ec9d3b05942c743958c460e5404142b180ce0ac2748c76b20893a3e73483031c95135e118877503660ff42b884d69cf303cc00d4e6b877e4002463c5eb1f2d029605288c6980b087c6024c8d8ea61d1437f46078c0e3232352c159164e3f5c19845bf8b7e1a92389c5bf0e2506de2df81b681b716fc06d47a18b7e1e823d4c5bf0f5132862df8ca09ca316fc82b42138b7e084a18ec5bf063939062df908a8f4b16fc3d248958b7e225271ac5bf1f7538c62df8fa881ab16fc06a4d118b7e3d020b9c5bf02e5006e2df801a8ba316fc2e84797841234423bbc7650f2d00a613f80288ac71da42b142d98bbe0b62355c7770d55210621b884081db16fc2e080ec818b009c062456386f6158a6c3c76720c523ee14488fa9a0f116c6374c418d320da40c7886081af08c406b4237846e3f7a33ac61b0ce92ef632e8900844f089c5de4937926e225a4bacbed1882337a2e6cd871aea09ec67345c18b82173432746ed8e1e1cd236bc4ff0845184e1bf818687571d2c3a18d0707550f86353857702b22c9c1c18fd707c203c419741958ece184a0c7c6bb02c61edc3fc8893031e21ac36b813b2101043e27e8cf881970eac1d386470f69022e15f82ce80b71b84376875a80b3022c087819500b601640654403805e04844ba84029c5b05e4364879c9c0338046a4842d1df5380621584291aa537462ed84029b9b10b47694db9845e282a69fcd3f085235126d2c42b085e3b7a1f3c1fd07cd36563bb8d8584720f9a5c3c771170d35ce3a687349ac710bc7584d599daa36c26abc74b0e6907667898dc708f63c420d4c1a90aaa0efc0ec4b299b6e11dc6dc44c18eca1302433c22317791ab63568b28903f175440f88669a9f0dc41be807c9a9b087c30a44c18c321302693c5d50739349625284af1a4703ac24d4d21881e318a68fc4791e09346e1c48fbe9a273b146d284791d853446105875a8f77177c3dd4d098e66194a2fec529217d015e2fe8056905f197c5c747f58a9a06aa07fc22901fd172e26a845b105e20ac23f45bf8b7e172c32747c18fea1f0262dc34504ed2fb65f6828918b5341e0fd83e699ef08c47ef45d399d2174c66f4ced8eca186c2b04ce18cba2e3a66cc0f51eb9334e2ed8c06829706b40a581e499a317a43274ccb99960c4c3e04ccb999637bc17e8de099970bec18a8e5099871cc4396875a997312448944cad89fa13aa340c68118c522262ae821f1111182e30586c3218129161b6835b1489323e31c863b0eb531f61ba8a32894f15442534c798b76435a62cc6c30d920e5a61fc2a1053a191c1d54c2b9bda0bec7274c218bbe434a602c55b13912fae1b38ac881bb1ae40b2865d01ba123441984f69777407c00048a38d92228a467c5e71f71047608e84ed098922f62488cc490834454248840b0016003481d8420901f210425e4807a1ca1f423fac30106260c5c6fe47c18f820bfc1888ec08f83385417c8e008f2f1ae463c438f8eee0e3a3c7c68f05d9076606181d88e0f19ec09090b08207221c4ca40fd81fa07bc08146838eca201c83e88088cdf0f340b187c08c4f09fc14186da855f0abc3c7866e8b4309cc13885c30b4117c65dd8fb4899f06cc452857103ca334c0f344b3853a02ac467448586fe1f9a209c31b07350ca619488b112e10ca61b7837b12590c8631e847285b7203c10a42d98bae30aa134c5e1030a192a122c3790f2d069e4ca837716f506162e185bb0c4d036e3d481e0813f01142f8840a806f01047a7402b9a2232e4015806f006e34243838c04806f344465c809f006e11e4676409f813e301467b914518b1027e6888cb9005601bc2eb8cf718b216d40178401102233441f484cf013e332c32488bd18fa308412180970b01027e2678d11197200ac03785d719ee31642da802f080220443ea8cd100920fa45f5857b034e001c1208283212609a42c0860102fe061406d8099013e) (ReplayFast.packedGroup 6 0x2ec36686fd0dea01bc62e842f13f62f2205dc01701122fcc3108c0d017601bc0dd8c5308563b4c6138007006600ac2c2858909b6131c62e8c570bb63a3480e40bb9da6309c1fc801f04ad02260bf800704ba022418184031da602ec04d81c281770fe41f48023047e001c019802b0b0a1624213842f0856149403784db098e05f40dd8cc7198230e409081470286264c03987af01761e02201c08904ba1884201842f085601bc0dd8c1a880718840bf825d01123b4c60590030606177c00385850b123084591828902fa254c03743038046001c36686fd00de0124144842f10390226310812301110bee26c8bfc84bb18845f782ad17f50496217812484af001c019802b0b0a161c62885d709b6131c25a8c5d18ae206440a89fb02421ecc43b86a108ca0512105c007006600ac62885d7085e407462b84d122ae31740268c4a8137178437e809a80a7005c5f98bfd0062014a0f8c0f705a905fe108820317f213a409d81a303e2109c0bf41f184060844274813b03462fe40f8817f806600ac26d817e83e32fe400b8c4d0246325c2288007038701bc092c2891841017e011827b0d9d005e00b8033098e00aa026c5db03e1005e00b804d193a00cc01585870b0a001c7628017009a328c33d84d9192e176c0928bf902fe109c26e8bf11ba2205443b86a10e3e30bc09088190f66017a0bfcca3000e00cc01587470b0a16243aa84c709ba149464e8c2f09b21b3437f867b192e06ec5a2842b193101367628017006600ac3a3875502fe136426384dd17e2070c02686ff0a3e179c0dd820b04fe095c12e8c7284af1b340038257186e30f461c867b08563dd212bc27f0eaa1d1c37f85e70d9a095c633825da01618a212bc0070bb63ab46608f910856307c5dd81cd1955082e7628755002e1d1c02686ff0376147c36681c3006600ac26e84d917e2131c09280070b12162c488890f1216331c2078c39198232cc2ed8706809b070c019802b09b205fc0928ec50b0a16242928427041601bc2da828b009a24643cd86d3103212d465e420b8b0a04942c48952838700cc01584dd09b22fc4263817f024a3b1400b80070b0a16240c48d870b6a30dc61e81bb0cf630e42158e9d1ee905fe76280170e8e1d546048c1d00de1bfc23a86d31d8a30240928033005616142c484d9098e14945f88c03084e19ec0294125802e00cc01584dd1fdd017e2218144802f04942da806f173e001c019802b0af6161c2c591371fae13645f8869b04160fa42eb84db098e095c719842f096a204440c8f5710721ecc02f8be1195232c46558479013219ec0908c071eee12fc4008993168a16043af87030432070c394817f0d7216c412088a711421f242338017091607e202fc007039a051402f83192091095e5fd8c091806300427a8fc50805082e101820b03c201bc5f8869b194a07340038033005616142c3857909b6131c38f8cbd1a4e32da092c6fd0bce026e0c2864e80a7001c5fe8f751811012e26c8c50800f3b14025800718ba32c41888ed31889012e00380330056012c627831709ba30d2025c00706260c54014ced3184d001e17d80330056014c00384d122ae324a003c05300520bec17781251926012c5fb809b00de001c12b8fcd190d095e3aa821104c20d4c1418e33009200a45cf82fb185a008417785d7085e12d440c88130f3621cc041862302fa1b341cb412585de024c3a7820b024a0eb402982ef04ae3f342da8027060601bc12e8cd51902302465e83ef0242090c04b8e33205a12d2181c2ef1ea9095e3a7820b024a0eb402982ef04ba095c612425d85de17bc18141258c92014c0148b9f05de080c105825d03c2026c03785b514860492201c5d70a65049612e829305de049461284031eaa3022201c1cd05de38cc013809919aa04841f78fcd197a175c23c84b5085e204440c84030b021e7c2b288ba8c933adc029c09b0b6a0c540298c1704bb0bbc12b40538b0e16240148b9f119e452c04d85b5062a32ac090867b07de01bc2ea804905de009c0298c750486025c32487c50f0a38cc12e46498b0e162c31b91371951014e04d85b5062a0bbc0298fcd1949014e04d85b5062a19246548099004e01bc2ea82ef0a66014c12ecf5517f5014e04d806f1c6620442c3858900522e7c467914b013616d418a8cab02420fbc17785810482014c19e82bf04b9233e17d8c85062a30b2014c02905de3b146518c9506260c546268c2f1f6216d2274ced3185d139e00c82a2888707042bc4303a14225fa17dc02905de0c0c17e82fb05f2110c6228c5d119e11d2221c4e9012600cc273802a8607110c1818eb79d8a32c2221c2d708852b8e0058ae2919f328c4678c5c888700a464a8c351d6e110c62788cf0b693ade75b8c34998f302465e842b198d00a675c802901370bbc04940299d720bbc03784750b6a0c3c0148007002e3f3465e8429013620643cd8f5506aa361c0268c0880533ae42da830f00de0bbc7628fcd197a3d54604802909693ae6019802b1d8a137475c4ed3806613740154ec58066136c01544e789ce309a75cceb918ba0c3c6134eb986160c346224eb78066139c01541f186064042026c28b0042020c02681f09b0f328c6c38c449d63008c14287829d3b1b344a94e8d82fa254a6c3c18918112fc66c3802f004a2fc26c3cc3700422ff265ac4510c59))))) (q (q (q (ReplayFast.packedGroup 6 0x303e1398127a1c6049a363c3eb0d8d3036451878d222d302e18188a68d8f1e34363841c93d327a44a8837912c9302677d8e131e1a013475f4c079cca35441448f0898070aa46954c019afe0aac7214bfd855a0a9c6cc40b5840a02d46884bfb878a26e41e089c497f315342ad89a497ef0ed44dc49cf875e0efc4e74bed97fe2f766078bdd05562fb25facecb1a76394c47d8ece936f0ebc1df89b697e7369c72982a91d3d1c6e7538dbd055239922a4c71b0a912fc66db8dc11b7600a46bb4bef836e14ca5f5c57703d12fa66a18eed051239624a2c92104c625125f0c263194d225616e8894970315542a88b8097ab2a4c2aa89a6979324345418a7f1777424453d47f5946e28c451c8a3f143e1fd451e49d994d62764555495b9a9e2eec1b5837312b52eee03e837d06f224a25cfc3d300a50ac679c82b0971b38b42924b6598463452509c0211d591cfe2ef827b0e7d27a61be837716d527661318b24876f284c4ec89cb076e27a24e9c9d312ad2d4652e903f14e52d3e52e876f14e52d3614e825d042917f66eb8e8505523aca003c0070bfa014a5a2c41d083e16e48734b3987aa05e43648053074a017a591c90512120dbc48c42b1856201f41bc8bea963f2e048008b629547243453f8a830056297a521c1790d920b741a949d9875e0f044ec4a13877e0f1c1da8b50878b0eec1e183c513d127ee5e68bc116be06ac561420f96c61dbc5c041db91ba01ec53b41c38386076a0d1c201041e068a4f2c0af0545264e2f0895292ff178432746db8eca1b6a3afc7670ebe2f52054c0a90935029601d80a491fb156c47e4959829e006a4a9c2790c991e8606387a09223263c09e8a14827304e4275471d84f21c7246ac6d31c8d233e2f48c790c99080e10180d284bb004c12e48bb89fe1492453c00708452286032827090eb21d45f4842f171905fe3628383170d05763b8817e819b03340ae489587024142443c12704ed21d66e18dc7085a33aa41dc34500bd209e2ae89bc8f132c7c3c48b788257167c2cd85090255076e0ed84ea903b0c0c210442988523864681842b1c4110a640e842f085233fa40eccfd085a385a322c64500bd200637186ef00bd1f16365805e84bb00640bd412b80a609740bd812b09d51f0628185248f1f1ba437d805e8c4736fc3118db68f130da44ab478599ce36a42158daa8a8b057c42b406780ce15123c0c9e5076a2d323adc6d31df91d562488faa8e9f20ec3a78d631a5d1d3e214842b1a65194e329870b0ba11d1e65086fe8e53030c06088d48ccb38043328ef284a7094c6d940cb8d96099a053c0a701960a72389c6cb04f103ee6b48db71b82367c07d8b4f1ba11c1e3068c5a8bcf179c6df46178c2e19321a4d0e302860d24373c2790ba11b3e13b87a91a22014a352c74b0e821bfa34dc50b15dd1a46608839a8d1f2d944ed42df85be006a346c5e91a111a1e0908cae8ccb3bfc2178d4a8c933b4418b8e028c4710bc67446218bd642e230bcca10111181e2f5864e819f00fc06743b99c7e39947308e4b1cc611d47a883b88bfb140420f45ef861e39a22f3c6d31b8116d610180ce8b6336043698d828223044408280528b17005426245898e261502081c88712b2040a1b0cb7506c22ce22c3c5dd005a450a2c2c14305d115ee1d282a2854b0e9415245798e1e06fa2b2cf290cee452a2a7c10900a515162828aa28a6702c4239452d875e40fa27cc3d502de014a274c23501d2014a268c7c11d1e37921d5c2dd075512fe2ef882681db03b416544b3887e043a032c06500c2014a245c027039e3dda23ac4770bf91196388873488c702bc029444384624062207c47108de19142a2440380a61ea416d43ed8bc222545c842b19e7228bc03e83631465001e00382b08607001c3034059800e016202dc00700b50bee003869085b7001c3324279800e323a133c0071985097600382da84af001c43a4215800e12ca108c0070f1d082e00382668407001c27c41db800e1a320e1c0070d0d06ee0038c908303001c634417f800e33220a3c00707d9050e003868e8267001c7bf412b800e04ca093c0071fc9048e003852c8177001c3734089800e38d2038c0071ec101be003812a80bf001c3ad4053800e0852025c0070d1a185a024c5770d661a92019c00703b61992018ca130a9d00ae1bd876e802f098c6364007824e01c402f8017000e048c5fe8c2100be00ac037801700a6012c13c8f6517e900ae015805f1d8a302403880170096001c02486d3050e2072015c05f002e00cc015803105f5014e366807100be00cc01584db09b2131c0298c090cf6300a038c4270f11017e00b804b06aa001c019802b04221d1c2c2858904061d5401182851d8a017c21384dd09b2131c0d185250d9a1bfc0dd8cc70bba4294038867b0856330202fcec50096005c1428007006600ac26e84d9184230dc65e81890096005c1428007184200cc01585dd212a017c0018e3300a242ac03781811a1a139461c40298cf6118a00bc01717e6012c019802b011200a40c484d90d9a001c628820b00de06ec3788c5318ba10ac4fd8b448053005c0144089802e00cc015808909ba309a044c01717e6012c1aa8007006600ac10885850b12080c09d818903463b142928c5d09b2131c2138c511876315a025c017006600ac044804b002e02245f9817f000e) (q (ReplayFast.packedGroup 6 0x2ffc24c8b1a838b071440f4ca39a3e370263ac5e118e91256136849499431a4c0764c9d828e3e3264cc0d50e69325e72f8ebb06023bf21d1c05307460dca64ac1cd1bb5324e3418866987b36dc6e48cdb1b89309e16c85dd0bb23c5224cc2f9062634e41448ec685f70b9417d82e7026212644594bef88f611f477a49018cbe24025cfc61b0ce12de67898ddb08f23c825bbc22519c12dd630d8c3c96d73cd41a98b4783d23f644124b1b9a3a3a2c1418e3a95bb347417e8d0a817f02fc07e4ad784c63642565cd6908f23832509c1cd18b914ce31e8532941b2e7c17449cf94663cf466c449587ae12ac66c863d092a2fba4abce651bca073c6bb492f99be23461458d8086f301f4497837b15b90d7e1bc8b7506fa0d7a450c1dd0b6915e613981270e22438c13982711142049c00980150af11be6142828b1d0d16de46885b68af71be45bb8f0f085a3c52273c0af0af50e8632383a109ce0842347c9cf168e27722a4c7050f1606f60de854885ef40fc34742f585ea0c3c17b8dfc85eb385417a8ec092a300bc0128cfa88c702ac23148e1825e082a394c7291fa5236e36985d51425236621188d9114d1bae27f86ea91b3004c0df437586ea369469f435b9596309c4a8835b1635207e24a80528f1319ec40f46ef8b6e268405e88da81e705dc07941c38a1a070c57740a98dde23843c4807c8147028c05440f381e62b5a377ca0d16d50dd676c8dcd1a7902d610680b4815b02b4029435d8dde0dd41ae895686eb0dd41b68b7891a3030406188d906fa2342648c76f0a55307e7ed8705183d323e17e83151bf51bbe03e8adf06f624ca1aec36f13210d661ae83590ddd136e26e84db0661322676c8d3d0512395253eca7f14be268453e855101390d7e1bc895486bb0d74377435786be0d5c84e4065802a0192643c2eb09a132163998650990304c41744c7d9fbe1942033c06709352d464428b5098f328a453f8a851a0e2a4a61bc26d059d2d5e30188a68a5b2d5c5b5852d17310fc62f583f09593339c6d982891ae9234e31f86068faf44ac33382ca8b6f030c06088d2856710f415987d7018216da519c6690b4303d4165429f857e168416783ab053e30dc14e49658bda44aa4accfdf03f63f6a2d0c2bf0b411bae02f83030d95019600981bf00c91b7e2dd86508bc7178c36f86eb0d52254a49dc9630c362592493c2ab1c79241e09882ec8d470e7c0df469d85aa0b3c08582ca8b4b1a8c2d2869c87ff0ffc000437182b62562015c07d147e24140158a3286bb0dc448c835d120d0dc61ba893a86d70a5452b435786e20d5a1afc36b159224a41af892695930ddc1b28ac898eb180c3144c73826a0eb2324c6491ca50dce09882ea86b3353c1b9835898d32dac30d8b6881e303c439a4c678a3e0e6a62dcc5b06260be47614c5b9ce60bf472644d199961342627c2ff1ccd2dce1028c4e945f18f40e245618eca1582377c07d0dde01f451783691209275617588b3041504c60988b728f0327543c04c2f98a21942522c5710ca10d5e4838357121127a676a8d5918ce11dc6d646ef86fa1bba3a3c9e90e8d0dc61b88a448c8317a413c872b0c9911b6320846c9833427460bca330ede28fa5efcaeb0ede2b625cfc13502622e7c1734b2380fa2c8c51a861b15d92c8e30f8c88949f316c5ef8a810c322a0a4adc64108e50d661ac89489277353c1ad8a4e86d70dc41b5835912751bfe3b886fe8c8b1dd460b46418c821912495cc2f183224ac56c48b192b62c8c634837b116131a663e8a6882bb05741c84ae5878e0efc57246ef86ce249a2dfc6ef0b7d319e76a8da898af3a6474d847b1b1527a630f8c5716f51d1e62b8a668b871dc43a34489891225fa2ddc7710e6915c60af8266848b15c40f44181830225fa0d3c1a7122e27a453341a7848a069a244c5c30b7618a204bc09709111c7611781e903c20824133871c840308040f04bc78cbe2f1a62ec9ef1436187c4d44c5b94d62e1430d8b8293d30dec54d499d93d2267262bc61d0c3229a2629c9ff0c362802628c5e90e5e09e432742ff85fe0c4417c8dfe85ff3afc17f8e128dc71b8c6288e6f08f635e2628c47708f235fa371cd7b1cda11f473e45bf8dc609e42df4c4f83fa0782626c30d1d610d460b7835080b3114c02c40db8b82036a4dbc3bb136d2eb62ad8bac98970f1c15a42e18e2a0b823afc7650ebd13a61eb84e888cb1dd4232444b88961882622c367199930f63b2907e8b1f088c2c746398eca3fda0c0c639030130ee18883131c0d158e4868a5f150629ec4d08563146d24ae1bb892a986b0d3c1248d1093a7274c61a4c398b0243aa61bc5c3002609d21bcc37906ee25f24e9c9d306ee0df45bc4c3594ca2a641bd8914985f306451a4c2d849239423c4c36d12c9059e0b38788984f2b2c1ab836d12792fbe5f7805296e704d402942e185c20ea257ecbb11fc218cc5b94723843a2bf439186b9149130964d880e3141104e609c832e8adf08bc2b781e6965b2ac41318b2c8a9f045c2a74c23931a1e9260fc0b108dd307603282748193031c064801a9837149426691168e3b06cc38e4c178e1e017a3fdc2630ff641aa38ec2090f2e06c438e4c15982a305c73382851aa5305e143828b1a1d30567678e53051234ea13dccfb1be209ec6f243db8ed20f6a608c4e109be30523fdc7fb194d) (ReplayFast.packedGroup 6 0xce104803287bb2eb41ee475f8f16307a2b7c1b30add1bb62c6875e8c8b0f44322418f86d2063a1a4c24d069100ce0fd80328bcf44045c8877b0f8916462c88305061a1bb42f3475b9dd23b947778ed719a636c238dcdc10ddb3aac1548e688cd719ac613466d8bde19b479642df865e011c16f46cf86f62c7234dcb7b18021c6a304c21703a607446b345f39b6a3b441558ea28b6f312468745b187a21d142328775041516863d481e68aff0f0c4db83b313950ace6de8d511df23a541598f088ac32b945fd44ef801a13ba272c1af14150de60ab814d00350b9e1748c7305cd085e7018ecd039e369a0ffc3c30776278a067ccab19c20de2059c0cf0ca202cc22282d4816b02d41a741c58b622fca059c519095610fc0ff82d10956124c21f8453196a07142088483042e03442e0865121c20b543ba84e50276033c177871f084e133428584dd103e119405983a106fe15fc2db81910b423054472856112d615441da837d1295168621385a1179116de5ea89390b6e174c14288d08b630ab449345a18b22308439c875b1df516462d88591055632bc734459191aa39122bfcb7b1a3239dc7418e871d1201443c443e3855a1ce415384771b2d0e8605985a086b318fc4569064842f07140ac80ce838b14640e285ed0c9e18f421f84ab03ff336416841c5819e0cbc0ff90e10b66194421f84ab06b242cc31f82d506fe1dd416883e3058633641d082170e6a1b2c28181c486b312ac067832f03fe0b541bf83d121c216cc16883e3139e03d40988ea90b41085e1d0805e84231cc439686eb04cd07fe0678331065a17b412d800f05aa44ac33390e10ca217041e8877512b23f7c10881ff0afe0b420fec7731641033e06782d50ca208dc0cf8216819f085c16a80cf03fa194428c84dd0e8a12ac40f851907a20b441f180f505b6003419085f283fb033c10b8fe915c6194416a8cb52276034487085b31fbe07f40ff82d109ba1d146528465104a3cb41a7835904ee2dd41408a3689cb17ac2728c98892b02b412e8320858326641da8a30842f148428c865105aa085c1cb8fdf03fe0b448708ad10956273c334881f0b41085e32882d50eea43842e082170bd6035426c8734842f0b5410b80cf07c60b44328904901a2125416182c10dd912562e084ab08a610fc51980470686125210bc2d10c1201f432882d50eea32d482480cf21c217047ef81ff042e1b3c2f586670aff0d243eb42179fbe07fc0fe81fb042e3f8c1a78753194a207c2a584530be6116434d857f138228fc56a83b5182915fe3b285910b2a214430d885d0e7626642bf8a3c8d37237c5868a4115ee24d4060869a8d9f194416a8fdf03fe0b443678ad185861bb640f80b30be51b3e0ff81fb0b6619447ed8f2905d613ac00c856d064212ac33485f28c13194416a8775209216cc26885ef072e0d0419f84ab07a20b441f1866901ea18222dac63f20ca105c64088ac8b5b0ba417381351fb50b4e4db8bf715a1077e3b9856b0dd906a63b681a883bb105416940ad8a6602b419040cf8d9e033c01d85ad0ca2077c3a281dd21c20b5488283d119ee16d465082d0819f1b3c88285b30ca2033c16a469b8ece3d12067c2310eea401c34d80cf035e15dc0f2469b8aee1a6a367c90102a2194416a8cf7072e08c487182d1120216cc2e08a9f1e5e3cd46528b4703ce0d4c0d7826f04da055c3674ba58dc609543e7887716f62e941568bee974b2e945f84b7b97fa1c6a17cc30105f21b8a5bac2cb0fae173c2f589e8953f15dc328490197d619422d0d137064219a42d0801304ed1b1e5e9876f16f519264808a9f0d8e2b7a2f7c649061326e418485ef1bc90c2618483071bdd19263248c3b1cba0c546f14b718ede16645ba8b70927324e423e8c889963285c2aa8bcc85db3f6c1764caf8da6399a508c55b0a9a28424dcc30b060a0c3470a49399aea36d46d480291b5d0bd617a893881db1d4c076456198a61582475c9b906f623aa655cae106f624d21ffc13105c90f761ee83fe893312645ff4ca39f5e40241654c419c22399418b8f0a987b0f541a08278937f40342a6855b137d018679e8cd900c11d8e3b980d5164110de2e084370ec612aa613c74510ad2fe62ce877a85b3309c16c8e730baa39c25e7c3d305c90be618982f91a252ece032827495df142457747618ec2171a1ffcbb30aaa2f3a041c3ff0105036e11880da97b304e433b8ca8977708946204add9df211e478142fd9c9e399c17e8e8a926f1d94339481f87a219142b68ca48d8f20bc57045f3a0f612aa20fc20703fe07821f5c6190ce217cc36d43a387aa107436381bb07d6107c2e2806307451b5619f83410c130e8c3cb80528b571d9430d89370da9126640f849905fa2b7471782831c9d025e00f8e931d4a3aec77a8ef7009e025a030c78d04e21824030849a860316ac7988c9708f2328c1808ebc8ec703bc24d45078a4a133420d85068d2b0f544518695092e050a3afc75f0ec61dac5ec40ef81de39e25d5cbbb12191d163a28d728ac3268446b89f913fe23d42b08a00974b30f423b8dcf19b6374a5d1c9751b021eec6e3496d826208424b5c55112d62e8c8488baa91cb23945d7896d174a33b45d84bd597f22f52480c76f161a24045504ca9a2260cba652c7431aad09ae13591369637197c32e8a248af715ec18986dc903f))) (q (q (ReplayFast.packedGroup 6 0xd141394381841a12a432890e10e8a0e021d0c767177502ae46884af11a202ac32881df05aa0dfc16884a9139e43841d045b78ba616dc1568c028c47025c21787bb174604ae5b682ab1c89025e39c80970c4502ae2ce859b09c2067c31f86510e6a1c444f282a3002602ac095837f05a91ac6284841c8d4706cc3aa895b068a25da045ca7f1342288c0458a808a03140429241ab94ae2a1451481ab152519263b6872084570134324822b1266088c56f43798b820de22facca516d5179e32382a08ac33cd47ec8214894f1e042b08ce10d610ffe39e8790875b030c09e8d6883532bd45868adf138206a458341b195d626ec56c84a715d1029e1ff8a0d03621c5405383ac8b93108428884248457089411589288b1f1db42c745918a1223122c5cb73042a2dcc0994585867e0544029457b8b3232c22b0c56113a20ebc4ef4561876a0efc5a4455f809a10fc25280f30a4914fe1b983528a5b1e3c45d44f98b1610920b5c93112be05ac49e40cb8b66438406544e98c5e2f72084c10914690c0e1818422806300c413e43eb87d629aa239cb950c362e4a238cddf1d6a0aa474541d996f228140ec41a3893602c40d1879687d72a0c5408a7b091e29e20cac6fb0dd2126c3c780b103290a9605787970c8e0a921edcc5d133e27d430d89f28727267c5368a7514ba221410e40a78f6a029c2e48a0c85ef446c7b942ed878a134417642c191aa0b02176cffd05a506de1958f2d036d0b865b4903f172d0ac60588470846b1be45f441b78562305a0d1c53f08e5065629f895a82df05bc4f8415582aa19920b7d03f13b505b6005888682ab1d3c155887482a70b1c41d4151815e0e7c8998372826304c41c9404d822a01340a8890082931c6417041098786267a076c3bb0786276a073c0e70abe26da073cafb104e2bd2045c21f105d013608a804d0b82022c10680e501ce1e940848ffe81170464045804d02aa3ffc0b68ff1034608d43ec85230a3a143c63e80ed06620cb42f682ec81db17a435985e6811708d4290850f009a065463d84f92276137427183db18fa148c290862d009a08d463d84e309ba05240a9816f0a3a17042fa82cf011603b413687a5036e06e417b40ed81da41321edccf9209a329432842f785ee0b4c2bd89cc85ef199434d8bf30a5a0bdc2c88aea832b148c28e85210a1e0134316904907b60b3415881950e8e1b1c56482ad1cb50f6e11a8c7d059d0656158862d032a1b1c7674393990222cc2c242ff85fe29aa1c6c30f21b50e0635e849a85ff28844cf8a75127229ca0dec6dd0e9e0aa443a419785fe30ac627404d823201320becb1f13d62e045bf408b859e1704274808b015e308a026c19f009904de67c82cb14662602026c17d0bea04dc0cb8325063214841c6839306aa143c28e8523071206f402683db0702438c2f685e722560faa026c8751b8e35bc6ef804d1b4514f62ed878687d73ff44e682ab0e9d0f6e3328c088727065c09b83890a42143c67c8b4501d60b3c2f687d6837b18b436383db169e21d45098428832f412409bc5c1046a04dc1c485210702065c291851d0a1e17d416784e9037a0d463598650837b0b3c07484a51826438c19781bd06a228bc4e7435182620e7c35189e712d906f62758ca90a7a2f6209bc5230a1e04dc1a8838521c606f21a8c1370a460e4c16780e90bd2233c2b087d6837b233c2d986ca826f148411a851d032e438c4f182350a42147487187ad0a46143c2fa804706aa081c25286510b6604dc1c282cd07ca15e42da8c8109a22c8c03e8bed141d04de87185230a3a14841aa8393059e304c09b854b04ce1adc1a084d100fa2f7c1f5896a826f143c2758ca5026e131429e81bd036e09b41a84a0f947e26646a68a3a93cf15b45fc49e384be1292320c74b0e8219022bfc57f05a5278636e887513970ab43324195856206524dfd0e300a526de4e2855b162125ae570809d161925665d88639174125565428c6b152d252e5b78baf18d62e82493cbd514f91c8e4df892720191a8e05786a2817702ec31646c78d8e1dbc39145f58216148428e850f126a12921edcaad0bea2a645328a9707b61a0e30c8682926b17ac327866721c2238c31e800b1e8518ce2f586158ca2438464c45f58bea18cc30a42e185c217423a3c19516a222ac2fa876f0c2b298c53487470c291c8e3a38c688d8f1c8c49a86c68e47187c30d8b96832b2d440ca872313ce2f8a0cacb510e4617d43198747032a29a2391ca99134e299454b86190e450bb632885b322560bb249cc65f1809179e42b88490bcd24d630e8b98924f0f742aa8b06843b087463b478984a20f0c15a45998b1a28440c8452b8b1a14ac2ad8788832b166430a88611492224c0ca48e591ca36fa450cc5b192d1b2e87086cb18a115861ea834518a10f161e285608b0b2f3c2c2447798ae11dc23e8d8c8a87034401d88a0881f103c2a148eba1c6254a468c51f11a1239667482831b111c4e1e8837f0e25237e131883c8dd718ec375827891a30b4446880b291ab0f0c1d9899a91a310fc2e090e10b660fd466c90de915b2f6c4aa4553961e22b45db43dd937e2702018c3dd006227f450c8553141d22b65878a1d0ab62f5a2afc5590abe27023e2c8eb00f91ea667d8e130512379237cc6f91ac20a1c68c478993c615344f046cf959638221b0c6cf06c1) (ReplayFast.packedGroup 6 0xc0403e8619195504ce4f4816b17062b9c5b18b7d0c922572031c2330a3632d467b815909c204ec2ba85091e6e4384099816b0846107467c801300c6128424b81dc82d706341ba413386b627a409941658ea61d646288744829f056489d413395ce2e0c0b5895d0b1e2d8a033c20d00cd044632e865f157904262da858506b1041e5f68a34803b0f44026801d05b5040639181ff077614aa075c57b0321035e0268390818f1d243a8873481771b5450640858b7a16e404240b183d642345824097826614fa045cf9f03ee0402043c165162501be4198d2080770dec64940338c7a3342014c01d04720f44026810b05b60f4400e823909c2138c2e085a1002a0b342b080d720de079c79784e5099a00cc7a983e5006204ec03783870052128c250811901360c841d189d50b6e278404386e300762b9a043c25105120764573406f9ea601341cb86fd21c209cc08c84e8805308e416683d10ac241bc1f28355009a0e1c2928427010e1a8c2db809b0b6619441b9871f00de09441448b6d0bfa1ce415680291bbd01be02686e300762bd403e8af1212224b201dc8a105fa0ee41d98b590c362d6a019c2390066031c2724033803a17040a68e4107ca0b3411c83d11c6205cc099850d02b201341cb85090d921334285850713aa3032018c08b007600c400e813b04720f441aa804d0b8201bc4858a750ed6078c53780970066041c0bb87a105b5025e166806f012e022c2c684a4812f01bc045803b09ba00c400e823907a2013407582db14d6035c0f3906f14e206bc2a6829d1ea61a6a037c4cd009a00ec037851f072d01be026801d07a200ec11c810b05b601bc7a984dd022a035c24f808b0b1a0b3483787f507ca27540f38fab02760d541c38c0d09c2138c17c8bab1505022e085803b003a00c426e83e51ea6022c539849f009a00741e8803b04720b6c01884dd07ca3d4c04582cd1452045406b906f06d631e2045c2cd04720f4402684a309c2042c08a84a114d628d403782db01ae139483784e308de275417c403b82b20c8c166838b06fe00c4026803b121629d4510899f148e29dc32f82190eca063c43d867314e900ee2518115071600d41bf803102760d54285803b09ba0dfc19181590a160b3419380970cd619440458ca50c8a2f5204bc23907a2013434d86cb1699010e5ea869a8077013424f890b14e605ac8474035806a1dac44f4035952e1d9454c403189ba00c401a84a109c200ec0218323022a109c31689e121c21ac2021c115007601341cb84270c5a00d43bc84e1094200c400e823907a20b3428483a30086081c16d85611ea606f2021c01d04720f44026810b14160b6a01dc51b006b04540858031059a00d437a86fd070e0e2c213801d04720f4402682db09c241bc7a984cd0a1a2be45a689e109ca33e42db869b1972025c21781d916da11c4311831305f900d60188427003a08e41e8804d0a4a00d41cb8c1b02f20b343c688a3049a04bc25c8e410266100c1f280f313a900ce02681070066044201ac42709c218b40188323006a04544f04035803a0134213814f0b82390419182cd02b20c6c17784cd09c21494316803104720f4428084ff0f1a014c08a83e5006a16dc34d803b115202c45ea8622807717042af8370806b08541d282a50c8614ea018c04d0319007600e87ad032a00c401a803b059a0104021800b01ee055c27182d904be09c4250850901760fac4f08a75144229dc4cf810914da1d940618ce901c61fa43188db684e30654026800b001e00ec021803500820f94018801d0f5a055c271825f072e1374166823907a214942e286c902f21e341a985b104e203ac34a84970da909c6424842084bf143428d82cd05fe278487084228177128487085c8803b114424f84a30216109c01883e500760b340208043003a00340ad81570a3e138c26684dd05b201341cb823907a218bc2d981930ca244a404586d50e3e0be45d24031806a00ec1668041001a002c018878d0176110427440bb859a1e3405d85e718ea2fb205dc2cd0f1a0f941e8881d092e02ec2744195802200340058370806300c40ca84a3093e026c026850b040a010401a803b001e0034005817b06fe0d0c19f815709c6133426e897517fe09f424c840f03a60f720cac03b006a00c404d8205059a0104007800d001601340ca817b06860cfc5ff8c3f17b90656018804d032a14242e24195801e002c02683870a1a05ea018c035059a0104005823907a2013416484a101d6097c24f87ad0b8a0e1c37a819504e21d342498157099a13742dd8541006113a62748bfe8b8b056c60d83968593042c11c83d100a60b34007800d0ca2064c0ab84e309ba207c23281be853f0afc14f89c2815743e405541a183420632046c00f002a0232078c0f1065d0b1e45a85e9095219448708c510cce1b5c24d40ab86a202aa041c021010502ae05586c6858b181c471827900161c1a055c59d0b360b2405582d505a20dfc16382c50bda3f0c12d800b001e1c1c13b89530b8a191457742c58b3602ac16a82c906fe0b4416382c50b3a167c197896d0d97119432842c985921b1e46884ae8593166c2cf80ab05aa0b441bf86c7188e0b0c61382c90b7a17b419788031d522bba363c59b01560b541c580b305a20dfc2ce859f0ca212a42328a3301ea25b44b2832e8d6f35742048cf08ba7)) (q (ReplayFast.packedGroup 6 0x3f5c32890e107a21dd42f6864f04f20434244914504b211143448d5319d2293c64f8728821b3154166904911fe036c1c5837f149e276474b40a587a2438432881f703fe08e462a82cd021a06045358bff183a174c13980a518a20dfc19e84d115cd07de1e881f7095e3efc0c0820116d9081e7fe8b528403293c1c780910d1216da0fbc3d121c2194462a82cd03022db452781f7070e07ee13983e683ef27641c38a4e825704ac6c041e588561ee4884888e832b07940ca8fd71ae104060808268832b07948a28d050bda065482481fb03ee38aa0fdc451174e026c6f9827f1c0d07de8a28d0505160a0c7af8df3053e0aac6fc4195840207948a28d050bda091c0fd8e1b1886259487086670c9e37e40ca863d00e2389c71585d7085e0fcc40888191eae1e6c3ab848303ee03dc86641f783f6386c3008081009e07dc711420183ca17b40fd8e1b08f2193c31e8e2683cb07940f18d7083ff443c3288059095d07960f28dee83f73f0c6f785eb02d635c4154912b1bf105ae08a816a83ef05cc6f941e788aa0464291845683cb0ab470a41e38ca2045488780590d8d070e028877d215d06e635b8f25085a3c5a0dac6a7038506a641183490fcd04de67c8a33190604da0a8c51f0165050e02c865082733efc25741358a3e12ba097c1750695047e08f81d1005e05147e2840482031bdc3728992818f04040da80c6820302142e0810106360c6409783e508ca0dfc30a85eb027104be08083190636021428f8745009a0e6434882dd0d3a18fc89585cf13ca17ac28590331951040662a8085022a2c9c28f8ca5009a040444e8519117e127c097410198aa021408a80cb0a3e1c7c593804d0232146447882ef01ee127c21f8447020215242538bf51b4e3b3c76481991d9a17b47be847d0c12314a080c447087e127c593804d0a3223c428582ef023203dc8a591370cc227a43ad831f020104be02688f1034e274c67084a706be0662080cbf51922050c5b740c7810a147c06385b3022a04bc0fd8207026a0dcc5a381510b6219dc080850b2295040633081a909460134632804d11622fcc080869a825f128c04280cb0a3e045408c804d0a1640cc6dc8565088e13ac632812f0b6206a445889e90ac608d40808c14836b021431e849f056244dc135875f09862c220d4c04d08250666026817b207e274c4aa417b809a05ec48441858d3a046c093c63f08c60a8a067c7070d39021604280cb92fe147c0c240858aee15cc0268731010a361428f801b21c61cb4093856d023203dc21f849f0a1613740cc912b0cce032c1a4832d04b20cb447885ef05da01f40d480cf17e9066602687311b0a23c42a585ed185217bc03e81a918c2218c43e8199173e338451c4199809a32ac4b54085803615dc2b6851f0109050e1df8a09177a2852042d0e30e5a1cc4093804d005609e42b8864f0736021411c82cd0a762eca015c04d068a036c1668398803704642d9801b0c7e42cc4b2897f0a3e046c28584dd0056050c0af8571065e0d0406541438c7e403c859804d07360b34084402b8e6215cc0268d8503c6050a00dc43f0b821cc42b98119009a00ac1e98fdb1ffa08140da81b9131a006c20381e50a3e045428584dd008e17b43278667019630f40cc8d850285079601583d30b66170418e81e512fd00ae2d985c1005625fc18e90e303cb061434e81811b2900ae28f81e50e6215cc0f38d8503c600aa0f3c04d03ce1a740af839a83cf438c08c81150216046c24f81e50e6215dc2b68573059a064c28580cb06fe02ec00e84d117da1fd20f2d0e10b661cc42f6864f03ca361412c838b0a161c4a0f2c5ed0cce1a720f1c4dd066100ae08c804d050200ac26e85ee8287412414085ef005502ee0a180ba83bb2d041d58b5e82f7299c5328b7714c1056612e846281b71d2c3a181270ba501ae20f80db16e601aa0a5c05309360d1c282817a81e315dc3ba823102b21acc3098b2702963f5c07841ad8aaa172a0cac63b0ca506462288ba6831f1774011830d050a09520bbc021062e0a243c140dda23a43dc89190af01ba43720b9c43f198905ae8878651007e18d44639105188e016421b408180a210ac0404095909607e404a84f682af1b1437f414f839e00020a6c2f5191e25cc703413384120802092c51d031903be09b8cd880d3249448f8923091e247202cc57500b207a408a90cb00b2167c2ba81e5035a0824103849d03d218d42508069114a16cc1638aee80d301642cf85750c7a3ccc0f2405980b213341fe8f9b0b3e15d429981e680c7079c0d7837880b3056402c80630a3604540cf857500520e6a031c0630aea2344271838080c7146c271814d02ae167c28c815900b2067c031857521f217042d984a901de100c3a2849b00d217d41cb40638a86138c3a881fc80b3016467b804d05a9016628c851b196a33dc0ac814f09c21dcc2ba84e30266018c0b28735194a1d4438888e100b23cb40bb8e531d9234ec0928ece8267056428d84e321c232d467b814f09c2167c3b9857502ca1cd465287510e22238472481330a12055c0b980a5114e05dc0b58ad9075e2b4a0bbcf37069e04541c0417389ca27a461a8f36826701f456d892d15ee2b9c30c803a80c705642d98233104a438428d8cb519ee053c2ba8063104604cc35e8cf9069504ce27184e1027604cc054832903b2) (ReplayFast.packedGroup 6 0x3cc021804d00de25bc48b88b9116e25ec30f85090f2a260c63186b9106220dc3408821108e224c3f9807700e610c442984f3194e41c41fd816904ca09fc14c829700121b6433d87c680df0b3408c81150c5a029c079804302b22a1c0378509151d01be037888282b3045408c861f029701fc083ccf31aa6001c1558d3281e701345158aaf156e248c563861f00fe33cc061865100b226ca053c4a50087194411c8fdf01361dd402185c10942042c08a8119059a01341e8800721c216cc0538525020e0564078815f06fe1acc2bc881f01e62fb412d85ed0632003400785d100320c840df814b04f105662929049072e31640bc827900a62fb43c6879d02ca068a083c2cd02b20bfa053c2cd0942010c870800704723f7c04d8775022a04641e8838b070e1bd4824827317da041c17f8031014d056667b803117d503960c380310885010e32887750b8216cc8708be7000e042c08a8119059a08e41e88fdf01ca0554021878d092e2fb482485ed02b20dfc37585d081cb311c30388c7126a09e427f8d22808717048708be7000e039425081150232055424b82390ca23f7c0188007009a0f440bd818503d2010a0c2c04d0c8214b4617417b8e5a14b413340438ca21dd430a8ca50bda1914021416d8bd6231c264858881cb19443ba80e50b6643845f380070b82045408c823907a205b47ef8fc3209217b40ac812902aa0dfc2a282110c2905667e1811502320b346ca838b02b2270c049815482db0b342508115023208e41e8800721c22f9c32880e50eea3f7c0b68bed0f1a0b144f0416d809a29fc511890d178e2a020acc23907ca042c1e8849701760b343c6804d1e96096400585b90846228c28683968273146c25241058472406481283e5059a0f444ea820b092e08e4812901905ca0e1c0f4804d0942127c5c640a785de1344053901905f5029e08280a6825f1d9433a40858e660212093c5d7140d03be07a80ee816b10e42c840678ea6019a052c24f07c5006e12480b48033001c38c8ffd0c99001e0528019059a001c09c801b06aa049c097849f02f606643b788aa825f049c00c8139059a013400d839b07320afc16183d70a4a05e45218184824f006409c804d059a006c1cc818d0c7e25fc87088d3000e194416180e907ae029411d877309421e2c251839303c6166c01d81791672049a01dc41d02b1006e00d84a30032006c250878b0c7e25fc87088d30272001c16680a5007610740b6403b8a12006e00d85b312ca234c09c8019057e03a41eb888d009a092c01d85250fce078c08c811b094a241c50680f305360dc416f403b8036194444680c6803704e43288019057e2234026803b0fce0d34097852500363292097c019057e00ec09787e70c7e25fc87088d30272001c16680a509421e2c212816d83c60464251859b072605661f5887503b2030c1ed403b91a604e40038019059a013444e815909421e2c0f184a30b3627a44868a8314be2a04527803a82b3259409c800700320b3444681b6827304e43288771000e006416683d7014a223431f88d312ca25fc65f86a502ae05640b6804d03c6128408c811b093e2d440cb8c0b13c1065e1cf832b1e5a30620b6c51f0d4a44942dd4159911a194409c863f12fe055c3b88cbf00320f5c02684150236056209cc0070ca2006415f82cd05860f5c15b80a5009a0d540c6878f0dfa1c3c388872d033a173c46990e10272348c24f86bd030904e6026851b11e2129c49382b2800f194400c82bf059a0b0c1eb80a5111a04640b6819d0b9e1054006825b000e04e439681970dfa25d45ff827d055a2d9423d868e832f006415f811902da1054006825b0c7e25fc1404007800e006416680a502da013447883d705860afc2e78197094e1054006825b023232d45ff4197809a348c24f85010309001e00c816d082a003412d819d0c7e279408c82bf059a03a41eb80a504761284469897f0946001c5ff89e1139905b6446801907ae0b0c15f865102321c4409c82cd009a05b41cc839b05ba21b44b28b0b194905b600c888d07ae0b0c15f865102321c4409c8cb512ca0a0209cc63f0496095c3c782810bda170a086c4fd09f1006600c8650815f287c4cc8905148228fc32f8219171d024630482171b6207347024019911a00648328465059d006631f801907aa0a848328359015e21bc171810d0c7e105c048410d98aa0b3a084c5730a490066026863f21660a841ac80190212056411d90b3111a013404285b309ba44ac29282e90bda29143748330821342cc31f82a100320d64446804d0b661374286912b05d217b452283310a06118c11c8398814b2a7c117863f022a3e82048c11b021102362d9865101ca12240528091011a451411b838f07120e140cd8a4f15ce0ba40cb40a5891229ac32880e503fe04e4052810d00b227ac39488e512ea0ed4824831912ca081a086c0e5095d0296328877521c20f4446480a50bda412412d80d506fe05b2052c65101ca07fc16882bf0b6e12bc05286891a362b9a072c23907a219442d990e118aa0b340c0810d03ee2b9c052862f01ca0422052c0a507860ecc4f5822d16a507de5c182cd1556197c62a8355009a2574757837f170a293c59289d904e61aec0b18e391d2e0a9c15c410d8ca20b345558a6b18aa2e0c12790491d5e0dfc5c28a4f164a1d9462240a5814a)))) (q (q (ReplayFast.packedGroup 6 0x19743e4870100e62aa400383a880e70f2c3848ac5157e057c40f4031965e2cd4552865d0c72038c4408879106a3e9c26a82bb16760a4c14a8705162d005e0378009093e0b343288c5506fe005c018869910c621f45cf806f006208941668009093e194462a837f00ee005a018c2cd0012127c037865118aa0dfc00b8767022a0134053884303de087c083865d00e6220443c8835091a116408880f1121a240c01888e709aa09144894111927e246c47684d5114a250a078c06901e223a2083c91d1282171c48740a790ba218c43e8073123a2504034890e80e7197449b401786aa1d9c0268107014e245c491896f128e01cc33186bb04c6005c4a68ca708b2116c14a87f113120ae443288a503da23f42ca40a7820e089434c885d10d23e9c0534107809a25ec5438107166d029e02680a7122e248c5f08946814f04440718ca720e20a4c14a8129149a029c58c41298afa0e84131866f063229640d283a6822328ac0838aa6814f041c55380a71661041e34c886111261d9c41e86bb0c4e40c2053c69910ba20b47d388610ff2029c46f8b3709aa2cf2053c7050e2e0a4c16b907110d62cda03bcb1b171d01ce026892312de25ec4a3836704c6005c653845b0fda26243fc871705ae0cda037c009093e128c1668239009a01bc021892512fa26444ca891901c61dac2e3894907560dfc7ef894f0a5e265a037c0090a3e01bc00484a3059a2a6c54c8bc7145901be004849f09460454166807306660eac1bf8c55014e041c376822500ee165442e8fa700de2b1c5e18bc516c1041e5e98ac317ae14bc0ee40a786fe3652039c009093e128c1668073014e147c5e98ac316822f045eb80e30ec1029e0398009093e128c16682390d5631545e98ac316822f041aa816304c6038c65385c70fda1cdc41f40738012128c08a8073008601dc0af80f10d66207c2cc40778a962c9c2a940738012127c166851f044a01bc5638b431786058c1b28263194e1fb43f887f910ca0cec39b859480df04444e440699f4e1fdc45740438a3e0022014c4dd005100260048043027100ee09486f3022a04640038bec805300a46c240098086045408c82cd009a18b4053800900de01cc01d806900ee04f4338888110f220d47d3810700fe25f407184d51a42134c4c589850ca2064c4a486c90c8904f608a8119009a052c4b840778012010c31680a700de01cc01d80690cbe045408c804d025e21ec41087db00ee04f44b3848f0a1225a209ec6510012046408a862d00de01cc01d8043014e01a432f812f10f620843ed807710f23e9c44088350b820b3411c804d07a2016409e80c321c214242b9841d10ea3f0c26f816d12ea11945d9413d80b223dc83984d520e2116447c82950ad619dc4774069822a0464166804d027a01a4559891d00fe33cc061865100b226ba09ec04d124a2ae403f8cf30186194402c89b480d3045408c82cd009a18e443d88210fb601dc284806880ef01fc1be8435086633cc14883f9081a272a01dc2cd0086002458d807300de029c3bc811500ee17dc4408879106a3e9c01d813d02c241c40ac82951342039452941618ef2268c02c80e5151614bc52a4159a0e641c426a8459052a05640a1899a82b31de408a80e502b2269209ec2cd027900ee0378009059a010c053807300ee00ec09eca25091e1424513403b8086029c01d850907d500ee0e0806f00120b340218b1b014e01cc03b85f7110220d408a81190c5a030c328800721c217046cd8295027a295438885090ae607f43af84df007504f6870848f18c61354206887509b214240b68a8c80ef0b345448a2d0ce201dc440407380de0024053811500860b3430e8619151228b409e807313dd04f63bc805901ca2a742978a5a80e7293c06181ad152a01cc83887f100ef20d469080758a122a42039c293052a1c1452d406f8012029c02182cd00ea01dc52780730186197409e8a2114ee06b449b806f110221e441a8fa720e641c422c829514a205662b48676827b0564021800900ee01cc5278075059a013430d893b156208640b0807d04a20f0c09e82b50fc61f943ef87b70f7e20d47d381d7194e07cc141818a82c301dc0048115014e293c03a804300e6030c166861b156206b403787790ca231542b5870f06fe077c6078b2d0066137c23b8d8e82b30d54079cc550ca101de053877900ee0d546c2407780ea0454053862d011a17040618db3000e43843288dbf1b360a9c6c085ed02521d8a03ac009014e0134328805913ea0f6c479899f0eca2e7c1be887b11261ef428489ec80e72e2c30d8a6c80df11cc5384009822a0464053862d059a03cc0048b8300de01cc53a8779059a08e40e080c31b7e0f0c1e38aed173a335c595857915ad01be1668119022a18b405380f3008600245c480e30cc6160c5cd804d12c6233453a88cb17060f3c037807505120a0c15e8c6d0fda1fc43f587ef08b2117422d8847106a1f845c98c63028627cc10c8c4b173a15ac2a3912d034a12c43e1908502c2070a037cb8300de01ce0a189f280df030c67483c3076a0f1c5918b55173a1acc2b9846480130b3408c81150c5a029c0798043009a00245e18995176a2a6c2e0807f00de01cc1ed80c321c219440d685090ae62f4420e816d10e901ce0a180a680df2ed467986510186016450d4009859a046408a862d014e) (q (ReplayFast.packedGroup 6 0x13e0f38cfb0bc23e5c0278e0903c6029c36782b7018a380c0c88df108a232d413f8c750de2382c0ca85db03c9013e22484df1f8637940ca85dd1e9a33ec2f58ba71be2013c13d86351ad2015c3088c31186613643d68e1103d2380c19885ef137642545768b4b038e072c0c180f903f2220433840579e9a3f0c2f5842709be18d45d38d691be213643d68e110bde015c23d8f971c19015e21386351c0633ec7e18de5050a0654198818f0f961f5426c8c751c2207a4705805706660cd46fe81eb016226f47078af30aae3132019cde507f233ec14480331be2206c70180bb011900ce6f280f7006635a41548f5b1bed00ce67d8de507ee20643e980df10223d5c3928df701ee00cc7068757090619440688059095500ce1778ccf1f36003c2d980330e0a321a046ccfb07e620643e9895110b60bbc40988730f3620443ea842f0bae013c2fd84b7066602341ca409584421d94408877f215e448c4619077012a2202062c4890177438c704842711a203dc08c8cfb087e382c02880bb013a37942ef860103021ea205dc8d1000e37dc24f80bb0c7a3e2c3278d690bda0aa46f240bb91a2045436740af81da2b641df89ba814f0b3c00e82d0814b0c1417883071bc1017e371869b014a017c5944001839e0c5c3d9879f0fa6031400080790b0d027600c904881130c7464640778312053a039c361115a25f2037c6d305164472035c3150e4e2712034c3e900a210ac61c4045805e0112029c09d13b5011e02381d1039e36fa023cc951e11009e09082f68043009c010802f19d500ee0e881cd1bb9006602385ed00760c6419283230156001c2a280191f86096c7eb914521c60074005869d0e0e29140f48d0100d2014c6aa8d4919d234dc43f8d5080d334b46718d351a5221fc6984053876e0aac38f8ceb19ca261c67a404781563f5c2f68545000e011c19181e90266096c522801d0016033a023cfc3008e23447eb89650ca217b4123849f003a096c005864f0c7a438418c80530a8a0134213803b00420c9419182ef06aa438c34e870704ee291413c808906661dcc47884a7009a19443b988f10eba03ec0cc805f15fa2dc44a5405f97de2b72023c25b0016091c2f689651f860c9419180ab009a193c31e863b21c2194433390e3003a1a743838a4500be02243b984a50a4a32b469140458a7a374201dc03b12ca17b412d800b07160b3c1c180ab0216151416590e104ed010e2f68f96807717b412d8045007623442a283190032013487189651fae068404d832506460654177849f0946005c328869d07321c7c1a28a4503d223c425380428077438c4b28fd70bda0c8c01d81e9015601342a2801d07321a741a28a4480770c8c18c809b034217b47eb825b00160034007804512ca00ec192804680a73ff442481488053175c33e87270051011e0ca82ef0156005c00c8651139a1c7c021cdfd19f63824709867d0bae00a201dd0e3084e10a4055811b0216005c1798cb9009a00641cc869d0c1e1a4c1a280530ca229140f481bf096644b2018c119209500a63509013096900763288c55001219443ba82cd093e064c87085b3000e005c085811504720f4405d80291ffa007406d82750e3a1914032401d80120f441668119022a128c00b86510eea00c411c810b093e064c05d843f209200a402380071ffa060400e804d17da01ac05788e7058201dc48b8a81075a26a2018c4470011007607980170012128c08a804d07ca00a400e8a3f122a29fc01889a707860eb2018c0090946007453f8115002e0f94014849f059a08e407281e903c2152c0d981aa803b045400b83e50052002424f84a3059a08e402683d1003a248455a8aa100620eb44d881e90076036c328819304cd00ee08a810b002e0f940148119059a08e41e8858b209206045f6403187860ecc4d890191551007608a801707ca00a41aa8009093e128c08c82cd003a2efc57f865f04a200c41c38bc1025e1d9430d887b10f21f6c4498fa7051a1ef4130806f17720abc15d88a30786041461240318012128c24f801d002e04541668b3504c601ca00ec1150216005c1f280290012127c2518119059a08e41e8804304c2098c00e8069070e00ec0988acd2092134200ec239175e00c400e8c7f20322d72034c66300de41c463787f10fd63e9c22c88350fc221e431c8959039201a426a8bd7114a2f32037c261196a0a4c8248bec8087329c63687eb1f4e1f8443c8115021600242518017006218e424f806f0086147c0344073800e01ca021c115002e0f940148009093e128c1668239203207a42a5804313f62562039d04921c207ea037c115002e0f94014823900de06cc0f0406f87ca005c004849f09460454166823900d20e1c00390490ca215e41f3406980fa25643c48a1680632ebc22d8bcb0ade00765868239009a285400e89110786030c6b440178012127c25182cd009a01bc00b8031152e2efc560898f01e60dfc3fd8b3e806300c41bf80f2806301bc3b280170012127c25182cd009a01a401880f280d324544bc8921128a322a018c355002e01bc004849f09460b340188b1b150a28a453f8a4b01c6058c49b887b110221e43fc88351f4e0ce426a82bb05ae2a4c14a871714ad00c603782cd0012128c24f801700621aec0b183cd06aa1d945cf85ab10f621e434b87f900d20ce455d82d70b06) (ReplayFast.packedGroup 6 0x74c019847b1082379a02ec08f03a217540198d8108f6210473f400583d20fbc2f5840b001a027c79586b7000a35fc7328deb1d123a1c27a81cd024219ec2ea87ab006620e47b984bd0a4e13b41908cf91cfa38dc04c845f02b900160028c4106220c4c0ca40059e561034002801f180e3c2c78481210b0e1e0c33d85dd0f961f3c855883910ee3dcc25e84f10e0621343688fc11089001600282ad1bb90016795805d000a0ab43d78ddb0f9e037a02ec2ad1ad900167bb8047078e05da001c4390992027c0018e831e0e0ab46ea400389c207a405a8483031613244208dcf09be10e404f844b006213842f5840b0022003c6ec8d7d19de375c6b58b150f9e21dc3e887b10f963d5c14483170baa36ec39381d102b2275c2d2805d0b5e19e46d086cd0da60014001846b1b5e149c03580ab01ee31745a5406b83a20f7403582eb0d5a1d8a0c5c439013e13240c5847b108239ec1568f00831713840c58033039e074c00f418b89c207a20b1c1e90065000633d81210002203a0aec241159d02d621c80b5094905466b7808b1bbd04fe0ae839a825f3214059406580ca09da064c0c90896351a064c0c91f863972064c44700f21364777824f0bde0cc476881d101923b9c4208ee10c6a07a44dd842d1f323bc2064c6351dde01e476881d11b6a07a423d803280f3078c6b380791bc62594064407983c601e46b340c99bea0aac7014079855205446fa40138026147c03c407f82ae0d5a03cc01306aa1224031c6a70dfe15dc652401380260d5467b82d48093062c652401386aa01240c5857719ee3294027800b002630dc616404f845e41e42e080c900c607a2024c35519ee012479b4033827e1b344d08c5313fe013c01989f90d721b6c44c889710ca21f403c88d719da326c47a89fd032e127431c89f680f327fc027813f006627e435c86cd1342314c36d889b101a01e400e89dc80f3013c11388670342235a027c13f033a013c29088f4809f066c09f4033827e00cc4ee804f06f6064c47a404f827e013c4fe803318e22772027c03313ba04fc28988f506f61da411183c900f227ac34189fe806704bc4e3807913d604fc01988d7009a27fc0ce88f50c32013c44d87dd134201fc148828f04c2121412889bc806701e409f819d00f227ac09f850913fa08a401989fe825f01e409788f5032e04fa097c13f0d7627ac1b489ff0c32130436d88d71136203443389dd033227ac09f836913fe1aec30c86db11221fdc7d388af134101e603c851511e901e628889fd025e235c09f8079134104be09f89ff009a23d436681a3094627f434c8861112626840b1812e8347013447a813f1102219434c84a313f9068602688f483330b344d6413f827e06840d1858d033104fe09f88f5034627743b783771341068e500851b13f9058e500837d18a6058a0d0c01d11ad06664ff89fd1936218c43e86711342314c30e851f13d5013e0cc89fd009e00ca0cec19b032e23d20cdc37d1341065e4f581970a3a27f20ccc7770a1227e20cbc9ff0ece013446b908910c621f430c867083270f6428b8a010a260d8c1b789fd138e26f436488950d1e40fa0a8c00705aa3efc257912b0bd2054209ac007026a07f405984ae827304e40048c12827304e4316413d8e961b0c09e408b805a161c3e887b10f9620e418b87831ee6155c7bb40798ece01e41be808a8323128c004418b83c61ccc27181e883071a740c182ce830f106c20c84a4830b0e44137869c830704cc1cc4141861606240a04181811a18aa0bdc1df064105e6362865101da1bfa0b6ca9f02d905ce24481bc82db04545934169822a07fa0b1c73d0db505866c181cf1d11056635085d50bba3a1c6c08ded09163a120a9ce83039e37a20a7c0df0046201a0a5ca690ede2a620a4d0e30dcd051e87181b48203438c0804097a1c6025a09ed0e3060504ce87181528263438c37540ada1c602b2094d0e30929049e8718c9c8223438c46c4107a1c6178a082d0e316ad0196871806481f3438c32040f3a1c615c2078d0e308d903b68718c2e81cb438c2df40e3a1c6153a06dd0e30405033e8718800818b438c3c740bba1c6185a025d0e30095016e871805a816f438c13c40b1a1c6099a04ad0e30375023687181468103438c4544071a1c601c2036c5ad1ff9015e8718256809f089410c89fc8067201430c83fe80330cbc00c832c80631794301843b0c51007e01981e30062007c67d86211c1235a423e80571c2100ce00f845319f500c60278e13003e33ec8a28de50062380c14381e3006607a46b481190ddd00c600f803119f500ce00f8cfb0066380c018c031089e02ea018c01f006233ea019c01f19f600cc02bc119219d00ce00f8cfb084e00cc2278e088067013c709801f19f645146f2828703c635a459982a9061237dc31f868c803f007c0f18d68803f013c70980571c1210bc2eb83e9006637942f6801f016e30c46198f971c1a1b3c04c840110222064409877f0faa3d5c3cd8873014e027415b8e03087a0a2c6f882bf1bee090c3ab848302e6382c0288127010242bc87d911d090e160435c81690129015e0198fc31bc900ce01988d3055237da019c04f1c263824217824f00da015c708847d00660aa439f8df71be2001c7ad4057809e384c7048289049e32141548df7000e433c05d843f016617bc70586cd0a61))) (q (q (ReplayFast.packedGroup 6 0x1dcc53483bd076201f452d8711229e00ac017ca69153a0f040174035950629a454d8025153201644d5904310161e9c28e8919006a23740ed80be806b29a454d8025153201644d584a1043a2a22017ca7714d22a6c3b680251532147448c822307be202443e87ff0ce219740178a8909422372015c0250ae62a62012ca9b006a2a74012802b135500d601289ab006a156c5414035953600944d5803511ba3e9405e8e6b0786169c534807d088a24640ed86b3016500d654d8025135600d44348e90806b203425d801d14d1009601282d5004a29a401a8a9d078240042ac8a82806b0134012858d006d009600e9069153a2a0c54d8231118223742678229018200d454a89c90b2e169c2f8873b0cb6196442e885f10c6213c4158655090211fc07f842f1faa175c012846103ea036443880550a6d00de009814a806b03dc2ad854d13562a5426b82d4805f00bc02281f0805f186401a8a99005e00dc29c4045805e01ec30c8fbf06aa01143d187b7010e01d2022c0fd006f0304527402f922e246430c890a80570f1c10f855d13921cec4444029800e003a008c42d025900062f58447000212bc2ce840b0022137c26c8632800317ac223840b0022137c26c80010b3a18ca000c01d009a111c26484df1f861364270800302d601742258029149e2f942928aa309da445c00b8e5b019201e456482351a8a00047754029888e1294085850d1269005601580ec801f003c0e28015082201e200ac00f1f8600540218ed5027602440b1400f801e005600a8650801f364c036805b001e010c035400f9b6236d46d48d931b5a27a40078079005e35d48a285ed006e41b46738f7d1b660bbc6d380291b3900be25f88111eae11d42668dae801f364c6d68637014227a46da8da91ef620447ab84670906003c08c8453024a12b2007cda91b6a27a47bd88190fa6003c6ba83170b0e2b2402285cc801f339c6d48db11b5a364c6da89e91ef620447ab84751b5e028431b8467090611a4293877f005e176c12185ed001e440442488571722043403887851b5636cc2fc8069023a42b2007cce71b5236c46d68d931b6a27a47bd88111eae11d4050863708d2149c09d871f001e094c6d78f7b102a216443b88190f6620443bf813b1b62176c0488da710aa159c18a8d9d0d421694501914b0b52038427e90ad1b55003e7a784510c5a003c2ff8771028d016e0368da9190a03e42f48db11f2e36b44f480671aea45146d3805b0e5e01cc0498107024d01ce6738da91b660fcc4088f5708ea132c6d7405b9f6e01e46428db10bd203e4880884910ae01c402d8db30d161ad42eb8d9d05de047a036cfc300d735d4033c2a71b4d018e5b6812b054e0ab46cd4053861a1b4c4144017872e0e6400b80aa808b18147b285e10c521b342138b030e3e040201ec15f0ca1008627f84fd09d61acc2f4877b11d5002e01e872d0e620214010801518aa1ccc026800b01e6057c26c8013000e22747ee8cbf0d820b3c07481370596048c13b85a302a900f601e80b10e5a1cc40428021009a05e43648108807b1cb439880850042013400a8c550e66152c32b8c8d0cce057c2f684dd0bde01f465588510ae60d72010c5e10cce01aa002c103000a197403940158aee1ccc00a851f010a02ca00ac021002a1ccc38f84d9224a166c2578c550ada1374263808d00f217b4022866702263e6c01e80b100ce036a022cdb51b4e36a46d783150cf60112010c0630e660054398802100a632fc2bb806d18aa43842d991250b3615b404685ed0cce193c0d4863d0262348a031c733002a1cc40108053197e15dc042806c80a7014c01080630111014e04480210e66055c36685b3002a1cb42a5871f0ae615b428f84d909ba1ca403c800718aa023c1778099039a014c4f840999da22c0c764408f815e0b9c0a681b0811b137426d85ef015e06c2044c0150e6615dc036804d010a0422036c0b30e5100860108085004204bc28f80218e621cb404685e10c4a15cc0108056802b1cc43968427002a01b42f0818080db15cc21384a5002a170439984af0b66013462a806d0426125c334815f0bda2e34336822a80db02c421384af009a005429287c10ada136427f83751a4a14cc0714015884e01b42b9801480db1cb42e0873300ae16cc0444021827212ba00ac7310e5a1ccc64686ff02ae32fc35f86c10a4615b426e857709b2131c03c808f06ea129409a84af092204f400a85a304a6046c01086cd0e661c7c088806d05de17cc2d2888b102e026476482ab1d4102662ed8f7b09f6030c1ce8ee2811f182c2578d25022e04a203fc01f00f20294169402d805e00b433f406b80ae060202ec449091100ee66f8cef19ea022c66e40319b6236bc6da808b1ae9002e03f88b0800b059c5c78102800710e431a84d9000610e404f84e108963cac01884c909be001402e800b007617741898727011e1e0c1568cdd051235ba01dc1950076048418881450f5e1f3c03582ad19ea0a246ef406b8622216c1568dde8017137c21c809f09c200c422580030992001402e81e90bd6102c005801f00d637040e7803308f62104782406b806210e404f8317011630545ff87071e7a1a1467c8c110a12143c28680e707361914391405d83d201ac02e8d7712ae00cc23d88411cc101ae0ca81611b0600cc23d88411d010176795805d1aca) (ReplayFast.packedGroup 6 0x10246ad40039f860174008844b09c20004001816b0bd6005426484d9088e238c006801f0032396200fcf2b004e008c7448e8b003e360a013cd651bda37ac00fc47b1f2e007a011c189061e008c6be8e851cea054c145842d0089008e187818911b6009c74385270a520c8473f401180ba0054008824f089605ac00b82ad18290046264801109c200040b5802300ba231c014402389b2004400a802b005a008c02e8f26805b0174792402b80ba3bb2011c67b0bba136400884e1137231340c7871f0f9e21dc34f86cd004638a401a81892155008e2f5844d1976192a008c02308961384000800302d6005430882890bb200bc26484d90022111c471802d005619ec01889b9031e428c29a4031849e01e401880b90d0d00be2708001000605ac00a84c90bb200cc01789b9031e1b4c3e887cf0f9a1ec443b887309e200fc70e80771b9500be2a585d90512008c12780790b0e0c5c045802f0f961f443e68edb08b21dfc3cc8873085a037447d4033819206542ec8289137205040c48f19085a053a017c0790062022c23d8ee280233bbc78d8011032900ae016802b00f2387c2168052805708fc2c3802b0f9500b601c8ee900a63c5a015c3ef0242236c2c080511db900a6014847b02a2375a014cf231c4a022c78f401f9d0239ec46d8de6803305ac6ba847b118e395a00bc06f1591005600d80150952005c87085b30b82142400c85e907ea44ac07782d08033007c00b801b002a00643288059015614240148573073612a4870802b00d613aa015c39b047a1dcc16881df02ca03d4025401f8a36005a00cc51d002f1b1c00ac01d009a005c00a801f00321944396806d027d007e00a8007003a005c34e82cf009a061430680f310910066003801d002e1a743498015000e001400e80170d3a0b3c074811b137e19442528a2f01620d144e74015800e001400e80170d3a0274026802b0c5a0e641a28015022a22f4076869107e200bc0314015800e001400e80170d3a01340158399013a00b41a280ed0d22001c00e80170d3a0134015839906860b3c11d826d003e00642e0837101020052016cc1b0a4a086c348402b802e00b436f8017005a001c002801d0d3a007c00c804d07da146c28690e10ca21c44015402d81f2033a00fc007003a005c16785c1009a0e6c0c280e50066001400e809d000e005c34e804d07220cf400c82ed003e1344167818517ce0ccc1cd85c1031a031431d80bb0bd613ac016810f0cca1e4c4dd8c07039e045407d4033800a001c00e82cf002e01340c28be70d3a0e4419e839b003202740c68355019a0314270850d0a3604dc020866500661c3c32840418afe1c441e24033815e1a6c0d88f31114211f40be4019845e001c002801d002e1a7416780e90ca2438402c8693137e06bc0d98321094a349403080ef030e0d14058804e802f005c002801d0b25005e3a687530ca203b40fe401583c60104055865102be013400a80c5002d0056055811b21c219440af8007000a027400e869d0d2602b4053804101360d540bf8133067a00543b9873100321a6c1f88032808302ac002809d003a001c328815f0136438438687110e5a181c0f1806302361a74032834302fe02b4017c05f149d00ae0af852502fe01a42dd4029833e006c26e84e309de00ac270801b082212bc00e800721c2067c5718423019a0d540178173015e2d441078bdf02de094406180291afd00ae328851b0736064423284a9082a1944168817b01dd00a6014813b095e0bbc00e80af02de0b842ad8b6712c2163c1b6876d03a900a602680548037001446840138c8e139a002c0050ca200ac62a80ed0dc21acc08a8071005100160158007009a194408a801d000a004c00740058ca201340158085094623c428f849f022a00a400284470a1616cc0038073018e0d3c1028171008640cc00d84c509d601040ad8f2d0e461a6a021c651022a00ac02680850196147c24f8029018e001c7fe826b00861334796832b00fe0bb43e28047071a1c6a014c0290057007424f8007019601f432880490056020c04380c70032138426681150112128c0bf809d06aa09ac2a0805a8113194401580cb000e020c043817f02be01343988182810f01346334083809a319c32885c121c203542f5872d09461c3c3a0874b0056012404e83550196001c0bf8115093e03c402dc69b006703ac493806300be186c0198ba90aa22eba015d0e10092194400380d70056057c02d871100d31c3c032c11b00ca1a7202dc65100fa02142dd40498ca2007416780e9045e001c0268115010a013c5808b27009201a402d407d8ca21cac3998165019e00740268351073501ee003807b02d2003a03dc7430e9601cc357818109be1acc0268c551e6e02a436485250942025403ac00702d204640aa407380163292038c04d116101be4978287050a33ca036c6b303f901ae2e087750e6a1c2c65285eb029101a6167817504da1a7462f809680cf001c34e405b87220f841cc40558a4212ba022c051010500fe2ea806e807300fc0dc403780721ada01ac05d0ff900be0c685210a3a0134257402b809a0e62012c035123200bc3168a9b150600dc4d580c314ee009454c802b031a002446e80d103b601146794037804a050c54c4035804a147454c402b805600be0128519153100ae0178035004a2a6401780591356)) (q (ReplayFast.packedGroup 3 0x3f5c2088021001e05544ce400d86620014328801118aa057c0b68003009a056c00384a5001a044c06d80d30a02028a006ccb5009a003c0d3899d001a018a008c0150d5200440398b868023057c02b87110236143428f8eaf0006004434e85cf00260414692401182be0fb402b400d8c321874012400189be0002001c191059e005408a85090b3a128c28d862d00060644250804d000e19448708ca3001e01ec4ce80b70c0e01d2001c2c30322013428d8015000600f44584003822a003a000c4d90006112c270816b002a01742238fc311c6132401b8001002e10246af8d17050e3502000c8e3000217ac7cb803b08f6) (ReplayFast.packedGroup 2 0x180151f7e0002001c01b0005000600082d4800712bc000c005000200242f08ba70272019a000c007000a005400180010232013400e81152092029c00788b11256143409b81bc800719443598015001a194462a8001000604640268011196a001429280070016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26049 : (runProg 6 (evenMask 217) (s26049,get4 s26049 0) p26049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h84 h86 h88 h94 h102 h104 h106 h108 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z5163 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1735,Z6000,Z1735,Z1735⟩,⟨(R u113 Z2622 113),Z7106,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z164,Z3831,Z164,Z164⟩,⟨Z979,(R (R (R Z5282 u84 84) u102 102) u120 120),Z979,Z979⟩,⟨(R (R Z1950 u40 40) u54 54),Z6348,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u49 Z2929 49),Z7271,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4920,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1297,Z5564,Z1297,Z1297⟩,⟨(R u108 Z2224 108),Z6744,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,(R Z7706 u94 94),Z3124,Z3124⟩⟩,⟨⟨Z568,Z5042,Z568,Z568⟩,⟨Z1423,(R Z5757 u102 102),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6914,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3654,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z763 15),(R Z5212 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z6088,Z1814,Z1814⟩,⟨Z2670,Z7142,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z213 1),Z3873,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),Z5427,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2065 104),Z6484,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2990 u42 42),Z7424,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4962,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1323,(R Z5605 u120 120),Z1323,Z1323⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6767,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3183,Z7812,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z5064 u84 84) u102 102),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1491,(R Z5792 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6965,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3706,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5232 u84 84) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),Z6160,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),Z7192,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4245 u84 84),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1158 88),(R Z5503 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),Z6580,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3049 127),(R Z7587 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4983,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1371,Z5648,Z1371,Z1371⟩,⟨Z2342,Z6823,Z2342,Z2342⟩,(R u127 Z3248 127)⟩,⟨⟨Z671,Z5111,Z671,Z671⟩,⟨(R u22 Z1515 22),Z5833,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2529 113),(R Z6991 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z917,(R Z5260 u84 84),Z917,Z917⟩,⟨Z1880,Z6244,Z1880,Z1880⟩,⟨(R u63 Z2820 63),(R Z7240 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4824,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1268,(R Z5539 u120 120),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6715,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3100 108),Z7659,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z513 15),Z5017,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1400,(R Z5705 u120 120),Z1400,Z1400⟩,⟨(R Z2369 u42 42),Z6878,(R Z2369 u42 42),(R Z2369 u42 42)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z718 u94 94),Z5143,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5910 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7040,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z5168,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1758 106),Z6028,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2633 113),(R Z7118 u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3847,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z986,(R Z5290 u84 84),Z986,Z986⟩,⟨Z1993,Z6416,Z1993,Z1993⟩,⟨(R u113 Z2943 113),Z7289,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4926 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1301,Z5579,Z1301,Z1301⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6749,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3140 63),(R Z7727 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z5048 u120 120),Z579,Z579⟩,⟨Z1432,(R Z5765 u120 120),Z1432,Z1432⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6921 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R Z5218 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,Z6108,Z1821,Z1821⟩,⟨(R (R Z2696 u84 84) u120 120),Z7167,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1082 22),Z5450,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R Z6504 u94 94),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨Z3004,(R Z7441 u94 94),Z3004,Z3004⟩⟩,⟨⟨(R u1 Z426 1),Z4968,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1334,Z5613,Z1334,Z1334⟩,⟨Z2300,Z6780,Z2300,Z2300⟩,(R Z3201 u54 54)⟩,⟨⟨(R u15 Z622 15),(R (R Z5070 u84 84) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),(R (R Z5808 u102 102) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),Z6972,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3399⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5241 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1856 104),Z6176,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2745 113),Z7215,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,(R Z4554 u102 102),Z284,Z284⟩,⟨(R u88 Z1165 88),Z5510,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6608,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3063 127),(R Z7633 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u106 Z489 106),Z4989,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1382,Z5655,Z1382,Z1382⟩,⟨Z2347,(R Z6829 u94 94),Z2347,Z2347⟩,(R u127 Z3252 127)⟩,⟨⟨Z684,Z5123,Z684,Z684⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5856,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),Z7000,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z940,(R Z5266 u84 84),Z940,Z940⟩,⟨Z1896,Z6260,Z1896,Z1896⟩,⟨(R u127 Z2852 127),(R Z7247 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4906,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1285,Z5546,Z1285,Z1285⟩,⟨(R u106 Z2182 106),(R Z6720 u94 94),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3107 108),Z7674,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z525 15),(R Z5023 u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1404,(R Z5714 u120 120),Z1404,Z1404⟩,⟨(R u106 Z2375 106),(R Z6890 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u63 Z3271 63)⟩,⟨⟨(R Z722 u94 94),Z5147,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5930,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7047,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z753 79),Z5185,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,Z6044,Z1783,Z1783⟩,⟨Z2647,(R Z7124 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R Z192 u84 84),Z3858,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z996 u24 24),(R Z5301 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 Z2004 104),Z6440,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2955 113),Z7340,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4931 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1305,Z5583,Z1305,Z1305⟩,⟨(R u108 Z2273 108),Z6754,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3154 127),Z7745,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z589 u44 44),Z5052,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1441 u84 84),Z5779,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6929,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3683,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z787 79),(R Z5223 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6125 u94 94),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2700,Z7176,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3885,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),Z5471,(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨Z2083,(R Z6532 u94 94),Z2083,Z2083⟩,⟨Z3009,Z7458,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z446 65),Z4974,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1340 u94 94),(R (R Z5622 u102 102) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2304,Z6789,Z2304,Z2304⟩,(R u118 Z3217 118)⟩,⟨⟨(R u79 Z647 79),Z5098,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5812 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2520 49),Z6978,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z875 22),(R Z5248 u84 84),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6196,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z7226,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4733,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z5521,(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2168 106),Z6660,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3082,(R Z7642 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u106 Z498 106),Z5002,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1392,Z5662,Z1392,Z1392⟩,⟨Z2352,(R Z6835 u94 94),Z2352,Z2352⟩,(R u127 Z3256 127)⟩,⟨⟨Z690,Z5130,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5866 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z7013,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3495⟩⟩,⟨⟨⟨Z150,Z3793,Z150,Z150⟩,⟨(R Z964 u84 84),(R Z5272 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u102 102),Z6284,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z7254,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4910,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1289,(R Z5553 u102 102),Z1289,Z1289⟩,⟨Z2204,Z6727,Z2204,Z2204⟩,⟨(R u108 Z3111 108),Z7686,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5027 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1408,(R (R Z5722 u102 102) u120 120),Z1408,Z1408⟩,⟨Z2384,Z6900,Z2384,Z2384⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z729 15),Z5153,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5960,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2577 113),(R Z7057 u94 94),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z5189,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,Z6064,Z1800,Z1800⟩,⟨Z2664,Z7134,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z3863,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1027 22),(R Z5308 u84 84),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2013 104),Z6460,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,Z7354,Z2978,Z2978⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4935 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1316,(R Z5595 u120 120),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6760,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3165 127),Z7786,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z602,(R Z5059 u84 84),Z602,Z602⟩,⟨(R Z1445 u84 84),Z5784,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6942,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z792 79),(R Z5227 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1846 108),Z6136,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z7185,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z256,(R Z4111 u120 120),Z256,Z256⟩,⟨(R Z1151 u24 24),(R Z5479 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),Z6556,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3024 63),Z7577,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4978,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,Z5630,Z1364,Z1364⟩,⟨Z2319,Z6817,Z2319,Z2319⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z658 79),Z5104,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨(R u113 Z2525 113),(R Z6984 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3746,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5255 u84 84) u120 120),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1871,Z6220,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z7234,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4766,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1259,Z5532,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2173 106) 108),Z6700,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R Z3095 u44 44),Z7649,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u106 Z504 106),(R Z5009 u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1396,(R (R Z5677 u102 102) u120 120),Z1396,Z1396⟩,⟨Z2362,Z6855,Z2362,Z2362⟩,(R u127 Z3261 127)⟩,⟨⟨Z695,Z5137,Z695,Z695⟩,⟨Z1606,(R Z5872 u120 120),Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z7026,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3506⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,⟨Z972,(R (R Z5277 u84 84) u102 102),Z972,Z972⟩,⟨Z1931,Z6316,Z1931,Z1931⟩,⟨Z2912,Z7262,Z2912,Z2912⟩⟩,⟨⟨Z354,Z4916,Z354,Z354⟩,⟨Z1293,(R Z5557 u102 102),Z1293,Z1293⟩,⟨(R Z2214 u44 44),Z6733,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3115,(R Z7693 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z557 79),Z5032,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,Z5748,Z1412,Z1412⟩,⟨(R Z2398 u102 102),Z6907,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z741 15),(R Z5159 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z5984,Z1712,Z1712⟩,⟨(R u49 Z2597 49),Z7081,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z5164 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u42 42),Z6008,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2623 113),(R Z7107 u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z165,Z3832,Z165,Z165⟩,⟨Z980,(R (R Z5283 u84 84) u102 102),Z980,Z980⟩,⟨Z1977,Z6404,Z1977,Z1977⟩,⟨(R u49 Z2930 49),Z7279,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4922 u84 84),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1298,Z5565,Z1298,Z1298⟩,⟨(R u108 Z2225 108),Z6745,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3127 63),(R Z7708 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z573,(R Z5044 u120 120),Z573,Z573⟩,⟨Z1424,(R (R Z5758 u102 102) u120 120),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6916,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z764 15),(R (R Z5213 u84 84) u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1815,Z6092,Z1815,Z1815⟩,⟨Z2671,Z7144,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),Z5429,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2074 104),Z6492,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2991 u42 42),Z7433,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4963 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1328,Z5606,Z1328,Z1328⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6768 u94 94),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3184,Z7816,Z3184,Z3184⟩⟩,⟨⟨Z612,(R Z5065 u84 84),Z612,Z612⟩,⟨Z1492,(R Z5802 u102 102),Z1492,Z1492⟩,⟨(R u49 Z2510 49),Z6968,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5233 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1852 108),Z6166,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2739 113),Z7198,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4413,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 Z1159 88),Z5504,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2116 106),Z6588,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),Z7596,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4986,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1375,(R Z5650 u120 120),Z1375,Z1375⟩,⟨Z2343,Z6825,Z2343,Z2343⟩,(R u127 Z3249 127)⟩,⟨⟨Z676,Z5113,Z676,Z676⟩,⟨(R u22 Z1517 22),(R Z5835 u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2530 113),Z6992,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z922,(R Z5262 u84 84),Z922,Z922⟩,⟨Z1885,Z6248,Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z7242 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4859 u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5540,Z1274,Z1274⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6716,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3101,Z7661,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),(R Z5018 u120 120),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,(R Z5708 u102 102),Z1401,Z1401⟩,⟨(R Z2370 u42 42),Z6882,(R Z2370 u42 42),(R Z2370 u42 42)⟩,(R u63 Z3267 63)⟩,⟨⟨Z719,Z5144,Z719,Z719⟩,⟨(R u88 Z1649 88),Z5914,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),Z7041,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z5178,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u102 102),Z6032,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2634 113),(R Z7119 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z189,Z3848,Z189,Z189⟩,⟨Z990,(R Z5291 u84 84),Z990,Z990⟩,⟨Z1996,Z6420,Z1996,Z1996⟩,⟨(R u113 Z2947 113),Z7291,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4927 u84 84),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1302,Z5580,Z1302,Z1302⟩,⟨(R u108 (R u106 Z2270 106) 108),Z6751,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3151 127),(R Z7729 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z586,Z5049,Z586,Z586⟩,⟨Z1433,Z5766,Z1433,Z1433⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6922,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3672,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z768 15),(R (R Z5219 u84 84) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1822,Z6112,Z1822,Z1822⟩,⟨(R Z2697 u84 84),Z7171,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1084 22),(R Z5464 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R Z6512 u94 94),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u106 Z3005 106),(R Z7443 u94 94),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4969,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1336 u94 94),(R Z5614 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2301,(R Z6782 u94 94),Z2301,Z2301⟩,(R u118 Z3208 118)⟩,⟨⟨(R u15 Z634 15),(R Z5071 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),(R Z5809 u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2516 49),Z6973,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5243 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1857 104),Z6184,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),(R Z7216 u94 94),(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4577 u120 120),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1181,Z5511,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6616,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3068,(R Z7634 u94 94),Z3068,Z3068⟩⟩,⟨⟨Z491,Z4997,Z491,Z491⟩,⟨Z1388,Z5659,Z1388,Z1388⟩,⟨Z2348,(R Z6830 u94 94),Z2348,Z2348⟩,(R u127 Z3253 127)⟩,⟨⟨Z686,Z5127,Z686,Z686⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5863 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z7003,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3488⟩⟩,⟨⟨⟨Z139,Z3765,Z139,Z139⟩,⟨Z941,(R (R Z5268 u84 84) u102 102),Z941,Z941⟩,⟨Z1897,Z6264,Z1897,Z1897⟩,⟨(R Z2855 u120 120),Z7248,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z335 79),Z4907,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1286,Z5547,Z1286,Z1286⟩,⟨(R u106 Z2187 106),Z6721,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3108,Z7675,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z531 15),(R Z5024 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,Z5715,Z1405,Z1405⟩,⟨Z2377,Z6895,Z2377,Z2377⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z723 u94 94),(R Z5148 u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5938,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7049,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z5186,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1788,Z6052,Z1788,Z1788⟩,⟨Z2655,(R Z7125 u94 94),Z2655,Z2655⟩⟩,⟨⟨(R Z193 u84 84),Z3860,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1023,(R Z5303 u84 84),Z1023,Z1023⟩,⟨(R u104 Z2006 104),Z6448,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2956 113),(R Z7343 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4932 u84 84),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1306,(R Z5584 u120 120),Z1306,Z1306⟩,⟨(R u108 Z2275 108),Z6755,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3162 127),Z7763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z590 u44 44),Z5053,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1442 u84 84),(R Z5780 u120 120),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6934,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z788 79),(R Z5224 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6127 u94 94),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2712 49),(R Z7177 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),(R Z5473 u102 102),(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2095,Z6536,Z2095,Z2095⟩,⟨(R u106 Z3010 106),Z7476,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4975,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5627,Z1341,Z1341⟩,⟨Z2312,Z6790,Z2312,Z2312⟩,(R u118 Z3220 118)⟩,⟨⟨(R u79 Z648 79),(R Z5099 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u22 Z1505 22),(R Z5813 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2521 49),Z6979,(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z877 22),(R (R Z5249 u84 84) u102 102),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6200,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z7227 u94 94),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4751 u84 84),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z5522,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u106 Z2169 106),Z6664,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3086,Z7643,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z500 106),(R Z5003 u102 102),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1393,(R Z5663 u102 102),Z1393,Z1393⟩,⟨Z2356,(R Z6836 u94 94),Z2356,Z2356⟩,(R u127 Z3257 127)⟩,⟨⟨Z691,Z5134,Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5869 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z7015,Z2541,Z2541⟩,Z3496⟩⟩,⟨⟨⟨Z151,Z3794,Z151,Z151⟩,⟨(R Z965 u84 84),(R Z5273 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1922 u102 102),Z6292,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),Z7256,(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z4911,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1290,(R Z5554 u102 102),Z1290,Z1290⟩,⟨(R Z2210 u44 44),Z6728,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3112,(R Z7688 u94 94),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z551 79),(R Z5028 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1409,(R Z5723 u102 102),Z1409,Z1409⟩,⟨(R u106 Z2386 106),Z6901,(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z731 15),(R Z5154 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5964,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z7067,Z2594,Z2594⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3642,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z760 15),(R Z5190 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1809,Z6068,Z1809,Z1809⟩,⟨Z2665,Z7136,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3864,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1063,(R (R Z5310 u84 84) u120 120),Z1063,Z1063⟩,⟨Z2029,Z6464,Z2029,Z2029⟩,⟨(R Z2986 u42 42),Z7358,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4953,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,Z5598,Z1317,Z1317⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6761,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3166 127),Z7793,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z605,(R Z5061 u84 84),Z605,Z605⟩,⟨(R Z1446 u84 84),(R Z5786 u120 120),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6943,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z793 79),(R Z5229 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1847,Z6140,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7187,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u22 Z257 22),(R Z4121 u84 84),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R Z1153 u24 24),Z5484,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),Z6560,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3025 63),(R Z7578 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,Z4980,Z459,Z459⟩,⟨Z1366,Z5643,Z1366,Z1366⟩,⟨Z2330,(R Z6818 u94 94),Z2330,Z2330⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z659 79),Z5105,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u22 Z1511 22),Z5828,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2526 113),(R Z6986 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5256 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1873,Z6224,Z1873,Z1873⟩,⟨(R u63 Z2811 63),Z7235,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4775 u84 84) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R Z5533 u102 102),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6708,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R Z3096 u44 44),Z7654,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u106 Z505 106),Z5010,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1397,(R Z5678 u102 102),Z1397,Z1397⟩,⟨Z2363,Z6857,Z2363,Z2363⟩,(R u127 Z3263 127)⟩,⟨⟨Z702,Z5138,Z702,Z702⟩,⟨(R Z1628 u24 24),Z5882,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2549 49),Z7031,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3510⟩⟩,⟨⟨⟨Z159,Z3828,Z159,Z159⟩,⟨Z973,(R (R Z5279 u84 84) u102 102),Z973,Z973⟩,⟨Z1933,Z6328,Z1933,Z1933⟩,⟨(R u49 Z2920 49),Z7266,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,Z4917,Z364,Z364⟩,⟨Z1294,(R Z5558 u102 102),Z1294,Z1294⟩,⟨Z2215,(R Z6737 u94 94),Z2215,Z2215⟩,⟨(R u108 Z3116 108),(R Z7694 u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z562,(R Z5033 u120 120),Z562,Z562⟩,⟨Z1413,(R Z5750 u120 120),Z1413,Z1413⟩,⟨Z2401,Z6909,Z2401,Z2401⟩,(R Z3316 u120 120)⟩,⟨⟨(R u79 Z742 79),(R Z5160 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1724,(R Z5988 u94 94),Z1724,Z1724⟩,⟨(R u49 Z2598 49),Z7095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z5166,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u42 42),Z6016,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2624 113),Z7114,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z167,Z3842,Z167,Z167⟩,⟨Z984,(R Z5288 u84 84),Z984,Z984⟩,⟨Z1989,(R Z6408 u94 94),Z1989,Z1989⟩,⟨(R u49 Z2932 49),Z7280,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4923 u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1299,Z5575,Z1299,Z1299⟩,⟨Z2235,Z6747,Z2235,Z2235⟩,⟨(R u63 Z3128 63),(R Z7711 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,Z5045,Z576,Z576⟩,⟨Z1426,(R Z5759 u102 102),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6917,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z765 15),(R Z5214 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z6100,Z1817,Z1817⟩,⟨(R Z2694 u120 120),Z7149,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1075,Z5439,Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R Z6496 u94 94),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u106 Z2994 106),(R Z7434 u94 94),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z423 1),Z4964,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1329,(R Z5608 u102 102),Z1329,Z1329⟩,⟨(R u108 Z2293 108),Z6775,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3189,Z7837,Z3189,Z3189⟩⟩,⟨⟨Z618,(R Z5068 u84 84),Z618,Z618⟩,⟨Z1493,(R Z5803 u102 102),Z1493,Z1493⟩,⟨(R u49 Z2511 49),Z6970,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5236 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1853 108),Z6168,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2743 113),Z7199,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z4415,Z269,Z269⟩,⟨(R u88 Z1161 88),Z5505,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,Z6592,Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z7611,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4987,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1376,Z5653,Z1376,Z1376⟩,⟨Z2344,Z6826,Z2344,Z2344⟩,(R u127 Z3250 127)⟩,⟨⟨Z678,Z5114,Z678,Z678⟩,⟨(R u22 Z1518 22),Z5853,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2531 113),Z6995,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z924,(R Z5264 u84 84),Z924,Z924⟩,⟨Z1893,(R Z6252 u94 94),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z7244 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4872 u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1282,Z5541,Z1282,Z1282⟩,⟨(R u106 Z2180 106),Z6718,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u108 Z3105 108),Z7663,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z519 15),Z5019,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,Z5712,Z1402,Z1402⟩,⟨(R Z2373 u42 42),Z6884,(R Z2373 u42 42),(R Z2373 u42 42)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z720 u94 94),(R Z5145 u120 120),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u88 Z1650 88),Z5918,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),(R Z7042 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z5179,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R Z7120 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3849,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z992 u24 24),(R Z5298 u84 84),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2001 u40 40),Z6428,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R Z7296 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4928 u84 84) u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1303,(R Z5581 u120 120),Z1303,Z1303⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6752,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7731 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z587 u44 44),Z5050,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1436,Z5774,Z1436,Z1436⟩,⟨Z2454,Z6924,Z2454,Z2454⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3680,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z785 79),(R Z5220 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R (R Z2698 u84 84) u120 120),Z7173,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1093 22),Z5469,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z6520 u94 94),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u106 Z3007 106),Z7444,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4970 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),Z5615,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2302,Z6783,Z2302,Z2302⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z645 79),(R Z5093 u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),(R Z5810 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2517 49),Z6974,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3724,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5244 u84 84) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z1858 108),Z6188,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u120 120),Z7217,(R (R u118 (R Z2801 u86 86) 118) u120 120),(R (R u118 (R Z2801 u86 86) 118) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4579 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1216 88),Z5517,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6620,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3071,(R Z7639 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u106 Z492 106),(R Z4999 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1389,(R Z5660 u120 120),Z1389,Z1389⟩,⟨Z2350,(R Z6831 u94 94),Z2350,Z2350⟩,(R u127 Z3254 127)⟩,⟨⟨Z688,Z5128,Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5864,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z7006,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3489⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨Z960,(R Z5269 u84 84),Z960,Z960⟩,⟨(R Z1918 u102 102),Z6272,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2880 u40 40) u54 54),Z7249,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z340 79),Z4908,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R Z5548 u120 120),Z1287,Z1287⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨(R u108 Z3109 108),Z7682,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z539 79),(R Z5025 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1406,(R Z5720 u102 102),Z1406,Z1406⟩,⟨(R u106 Z2380 106),Z6897,(R u106 Z2380 106),(R u106 Z2380 106)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z727 15),Z5151,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5942,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7050,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z5187 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1789,Z6056,Z1789,Z1789⟩,⟨Z2656,(R Z7127 u94 94),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z199 1),Z3861,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u22 Z1025 22),(R Z5305 u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2007 104),(R Z6452 u94 94),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2958 113),(R Z7349 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4933 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1307,Z5586,Z1307,Z1307⟩,⟨(R u108 Z2277 108),Z6756,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3163 127),Z7767,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z593,(R Z5054 u120 120),Z593,Z593⟩,⟨Z1443,Z5781,Z1443,Z1443⟩,⟨(R Z2477 u44 44),Z6936,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3686,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z5225 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6128 u94 94),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2717 49),Z7180,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z244,(R Z4085 u102 102),Z244,Z244⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z5477 u102 102),(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z2096,Z6540,Z2096,Z2096⟩,⟨Z3013,Z7487,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z449 65),(R Z4976 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,Z5628,Z1343,Z1343⟩,⟨Z2313,Z6792,Z2313,Z2313⟩,(R Z3226 u94 94)⟩,⟨⟨(R u79 Z656 79),Z5100,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1508 22),(R (R Z5814 u102 102) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2522 49),Z6981,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3739,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z888,(R Z5250 u84 84),Z888,Z888⟩,⟨(R u104 Z1863 104),Z6204,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),Z7228,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4758,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z5528,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2171 106),Z6672,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3093,Z7644,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z501 106),Z5004,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1394,(R Z5669 u120 120),Z1394,Z1394⟩,⟨Z2357,(R Z6838 u94 94),Z2357,Z2357⟩,(R u127 Z3258 127)⟩,⟨⟨Z692,(R Z5135 u120 120),Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5870 u120 120),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z7023,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3498⟩⟩,⟨⟨⟨Z155,Z3799,Z155,Z155⟩,⟨(R Z966 u84 84),(R (R Z5274 u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z6308 u94 94),Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),Z7259,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4912 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1291,(R Z5555 u102 102),Z1291,Z1291⟩,⟨(R Z2211 u44 44),Z6730,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3113 108),(R Z7689 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z555 79),Z5030,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1410,Z5730,Z1410,Z1410⟩,⟨Z2390,Z6905,Z2390,Z2390⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z732 15),Z5155,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5968,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2595 49),Z7070,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R u15 Z761 15),Z5192,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,Z6072,Z1812,Z1812⟩,⟨Z2666,Z7139,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z207 1),Z3866,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1070 u86 86),(R Z5312 u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2061 104),Z6472,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z2988 u42 42),Z7392,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z406,Z4958,Z406,Z406⟩,⟨Z1318,Z5600,Z1318,Z1318⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6763,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3175,Z7795,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z606 108),(R Z5062 u84 84),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1471,(R Z5787 u120 120),Z1471,Z1471⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6959,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u79 Z794 79),(R Z5230 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1848,Z6148,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7190,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u22 Z261 22),Z4169,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1154 u24 24),Z5486,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z6568,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3037 63),(R Z7580 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z471,Z4981,Z471,Z471⟩,⟨Z1369,(R Z5644 u120 120),Z1369,Z1369⟩,⟨Z2339,Z6819,Z2339,Z2339⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z660 79),(R Z5106 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,Z5830,Z1512,Z1512⟩,⟨(R u113 Z2527 113),(R Z6988 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z914 u84 84),(R Z5258 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1875,Z6232,Z1875,Z1875⟩,⟨(R u63 Z2814 63),Z7237,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4782 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1262,Z5534,Z1262,Z1262⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6713,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3097 u44 44),Z7656,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z506,(R Z5012 u102 102),Z506,Z506⟩,⟨Z1398,(R Z5702 u120 120),Z1398,Z1398⟩,⟨Z2364,Z6870,Z2364,Z2364⟩,Z3264⟩,⟨⟨Z708,(R Z5139 u102 102),Z708,Z708⟩,⟨Z1629,Z5886,Z1629,Z1629⟩,⟨(R u49 Z2550 49),Z7033,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3515⟩⟩,⟨⟨⟨Z160,Z3829,Z160,Z160⟩,⟨Z974,(R (R Z5280 u84 84) u102 102),Z974,Z974⟩,⟨Z1942,Z6336,Z1942,Z1942⟩,⟨(R u49 Z2921 49),Z7268,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4918 u120 120),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1295,Z5561,Z1295,Z1295⟩,⟨(R u108 Z2217 108),Z6738,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),(R Z7696 u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z565,Z5034,Z565,Z565⟩,⟨Z1414,(R Z5755 u102 102),Z1414,Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6911,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z743 79),(R Z5161 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1733 u42 42),Z5992,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2610 49),(R Z7096 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3616,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),Z5167,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z1753 106),Z6020,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2632 113),Z7117,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z174,Z3843,Z174,Z174⟩,⟨Z985,(R (R Z5289 u84 84) u120 120),Z985,Z985⟩,⟨Z1990,Z6412,Z1990,Z1990⟩,⟨(R u113 Z2940 113),Z7287,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4924 u84 84),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1300,Z5577,Z1300,Z1300⟩,⟨Z2241,Z6748,Z2241,Z2241⟩,⟨(R u63 Z3138 63),(R Z7719 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z577,Z5047,Z577,Z577⟩,⟨Z1427,Z5763,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6920,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z766 15),(R Z5216 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1818,Z6104,Z1818,Z1818⟩,⟨(R (R Z2695 u84 84) u120 120),Z7151,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1081 22),(R Z5440 u120 120),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6500 u94 94),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u106 Z3003 106),(R Z7440 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u1 Z424 1),Z4966,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1330,Z5611,Z1330,Z1330⟩,⟨Z2295,Z6776,Z2295,Z2295⟩,⟨Z3196,Z7850,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z621 15),(R Z5069 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),(R Z5807 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6971 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3397⟩⟩,⟨⟨⟨Z87,Z3719,Z87,Z87⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5237 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6172,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u113 Z2744 113),Z7201,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,(R Z4553 u102 102),Z275,Z275⟩,⟨(R u88 Z1162 88),(R Z5506 u120 120),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6600,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3062 127),Z7631,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4988 u120 120),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1377,(R Z5654 u102 102),Z1377,Z1377⟩,⟨Z2345,Z6828,Z2345,Z2345⟩,(R u127 Z3251 127)⟩,⟨⟨Z680,(R Z5118 u102 102),Z680,Z680⟩,⟨(R u22 Z1520 22),Z5855,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2532 113),Z6998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z939,(R (R Z5265 u84 84) u120 120),Z939,Z939⟩,⟨Z1894,Z6256,Z1894,Z1894⟩,⟨(R u127 Z2849 127),(R Z7245 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4904 u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1283,(R Z5542 u102 102),Z1283,Z1283⟩,⟨(R u106 Z2181 106),Z6719,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3106,Z7666,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z524 15),(R Z5021 u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1403,Z5713,Z1403,Z1403⟩,⟨(R Z2374 u42 42),Z6889,(R Z2374 u42 42),(R Z2374 u42 42)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z721 u94 94),Z5146,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1655 u94 94),Z5922,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2571 113),Z7045,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z5183,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1770,Z6040,Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R Z7122 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3854,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z995 u24 24),(R (R Z5300 u84 84) u120 120),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2002 u40 40),Z6436,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),Z7304,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4929 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1304,Z5582,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z6753 u94 94),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3153 127),Z7740,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z5051 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1439,Z5775,Z1439,Z1439⟩,⟨Z2470,Z6928,Z2470,Z2470⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3682,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z786 79),(R Z5222 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1834,Z6124,Z1834,Z1834⟩,⟨(R (R Z2699 u84 84) u120 120),Z7175,(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3884,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),(R Z5470 u120 120),(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z6524 u94 94),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u106 Z3008 106),Z7450,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4971,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1339 u94 94),(R Z5621 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2303,Z6784,Z2303,Z2303⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z646 79),Z5094,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1502 22),(R (R Z5811 u102 102) u120 120),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2518 49),Z6976,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z864,(R Z5245 u84 84),Z864,Z864⟩,⟨(R u108 Z1859 108),(R Z6192 u94 94),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z7224,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4605 u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z5519,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2167 106),Z6628,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3073,(R Z7640 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z495 106),Z5000,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1390,Z5661,Z1390,Z1390⟩,⟨Z2351,(R Z6833 u94 94),Z2351,Z2351⟩,(R u127 Z3255 127)⟩,⟨⟨Z689,(R Z5129 u102 102),Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5865,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2539 113),Z7010,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3493⟩⟩,⟨⟨⟨Z146,Z3774,Z146,Z146⟩,⟨Z961,(R Z5271 u84 84),Z961,Z961⟩,⟨(R Z1919 u102 102),Z6280,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7253,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z341 79),Z4909,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1288,Z5549,Z1288,Z1288⟩,⟨Z2203,Z6725,Z2203,Z2203⟩,⟨Z3110,Z7684,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z5026 u102 102) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1407,(R Z5721 u102 102),Z1407,Z1407⟩,⟨(R u106 Z2381 106),Z6898,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z728 15),Z5152,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5956,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2576 113),Z7052,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,Z5188,Z758,Z758⟩,⟨Z1796,(R Z6060 u94 94),Z1796,Z1796⟩,⟨Z2657,Z7128,Z2657,Z2657⟩⟩,⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1026 22),(R (R Z5307 u84 84) u120 120),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u104 Z2009 104),Z6456,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2965,(R Z7350 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4934 u84 84) u120 120),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1308,Z5594,Z1308,Z1308⟩,⟨(R u108 Z2278 108),Z6758,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3164 127),Z7783,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z601 108),Z5056,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1444 u84 84),(R Z5783 u120 120),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2478 u40 40),Z6938,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z790 79),(R (R Z5226 u84 84) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1845 104),Z6132,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2719 49),Z7184,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,(R Z4109 u120 120),Z247,Z247⟩,⟨Z1129,(R (R Z5478 u102 102) u120 120),Z1129,Z1129⟩,⟨Z2102,Z6548,Z2102,Z2102⟩,⟨Z3018,(R Z7567 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4977,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,(R Z5629 u120 120),Z1363,Z1363⟩,⟨Z2318,(R Z6807 u94 94),Z2318,Z2318⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z657 79),Z5103,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1509 22),(R Z5816 u102 102),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2524 49),(R Z6982 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z5254 u84 84),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R u108 Z1864 108),Z6212,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2806,Z7230,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),(R Z4759 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z5530,Z1235,Z1235⟩,⟨(R u106 Z2172 106),Z6692,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3094 u44 44),Z7648,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u106 Z503 106),Z5008,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1395,Z5670,Z1395,Z1395⟩,⟨Z2358,Z6847,Z2358,Z2358⟩,(R u127 Z3260 127)⟩,⟨⟨Z694,Z5136,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5871,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z7024,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,⟨(R Z967 u84 84),(R Z5275 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1929,Z6312,Z1929,Z1929⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7261,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z353,Z4913,Z353,Z353⟩,⟨Z1292,(R (R Z5556 u102 102) u120 120),Z1292,Z1292⟩,⟨(R Z2212 u44 44),Z6731,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),(R Z7691 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z556 79),Z5031,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1411,(R Z5747 u120 120),Z1411,Z1411⟩,⟨(R u106 Z2393 106),(R Z6906 u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z735 15),(R Z5157 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5980,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2596 49),(R Z7071 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z762 15),(R Z5208 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,Z6080,Z1813,Z1813⟩,⟨Z2667,Z7141,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z212 1),Z3868,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),Z5420,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z6480,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2989 u42 42),(R Z7423 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4960,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1322,Z5604,Z1322,Z1322⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6764,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3177,Z7805,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z607 108),(R Z5063 u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1490,(R Z5791 u102 102),Z1490,Z1490⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6960 u94 94),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5231 u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6156,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7191 u94 94),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z262,(R Z4231 u84 84),Z262,Z262⟩,⟨(R u88 Z1156 88),Z5499,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),Z6572,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3045 127),(R Z7585 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4982 u102 102),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1370,(R Z5647 u120 120),Z1370,Z1370⟩,⟨Z2341,Z6820,Z2341,Z2341⟩,(R u63 Z3247 63)⟩,⟨⟨Z669,Z5110,Z669,Z669⟩,⟨(R u22 Z1514 22),(R Z5832 u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2528 113),(R Z6989 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z915 u86 86),(R (R Z5259 u84 84) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1879,Z6236,Z1879,Z1879⟩,⟨(R u63 Z2815 63),(R Z7238 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4823 u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1267,Z5538,Z1267,Z1267⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6714,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3099,Z7657,Z3099,Z3099⟩⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨Z1399,Z5703,Z1399,Z1399⟩,⟨Z2368,Z6871,Z2368,Z2368⟩,(R u63 Z3265 63)⟩,⟨⟨Z715,Z5140,Z715,Z715⟩,⟨(R Z1630 u24 24),Z5890,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2551 49),Z7035,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3527⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,⟨Z978,(R (R Z5281 u84 84) u102 102),Z978,Z978⟩,⟨(R (R Z1948 u40 40) u54 54),Z6340,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u49 Z2926 49),Z7269,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4919,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1296,Z5562,Z1296,Z1296⟩,⟨(R u108 Z2223 108),Z6739,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3119,(R Z7702 u94 94),Z3119,Z3119⟩⟩,⟨⟨Z567,Z5035,Z567,Z567⟩,⟨Z1421,(R Z5756 u102 102),Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6913,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3318⟩,⟨⟨(R u79 Z744 79),(R (R Z5162 u102 102) u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1734 u42 42),Z5996,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2621 113),Z7104,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3579⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26049 ok26049)
