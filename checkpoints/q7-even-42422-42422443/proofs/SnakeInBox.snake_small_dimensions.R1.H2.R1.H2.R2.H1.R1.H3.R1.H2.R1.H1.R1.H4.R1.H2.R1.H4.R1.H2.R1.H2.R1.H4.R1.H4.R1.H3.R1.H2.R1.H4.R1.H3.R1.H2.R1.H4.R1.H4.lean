import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s38308 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 9002839847275296391180) (lf 57349)) (node (lf 11142328850567594852366) (lf 79167521783824) (lf 9002920943954426413126) (lf 11142328850567594852366)) (node (lf 63228026183699) (lf 963875879145439284) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028069) (lf 882796792805621798) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624369291) (lf 878301992559493136) (lf 6936804524210208047140) (lf 13624369291)) (node (lf 101717107859607) (lf 9150548910053085855760) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 9298167921729048674362) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419772) (lf 105015977639996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 131952334995496) (lf 8707745999584586399782) (lf 3959660571)) (node (lf 1581247) (lf 963883575726948380) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 9298167939321234718810) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 129749620555839) (lf 17249018049) (lf 17249018049))) (node (node (lf 15302172834) (lf 1008908582051905594) (lf 7453376419664914595896) (lf 15302172834)) (node (lf 13490495625) (lf 1117002666804314152) (lf 13490495625) (lf 13490495625)) (node (lf 8389533805) (lf 882782499154460684) (lf 8389533805) (lf 8389533805)) (node (lf 3309875) (lf 7305757404690416893960) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597579) (lf 3178857) (lf 7453376395475658784780) (lf 1597579)) (node (lf 16174817425) (lf 927820693310341136) (lf 8707854110164899299410) (lf 16174817425)) (node (lf 1810629) (lf 1117005965339246644) (lf 1810629) (lf 1810629)) (node (lf 16577781975) (lf 882798991828877354) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 1116999919636250640) (lf 9002857874867945439268) (lf 5301985295)) (node (lf 66524279136297) (lf 123151745089564) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353243) (lf 8265105220901695832128) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 990899682979577924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 963865988708352046) (lf 7231952437086679138354) (lf 270363)) (node (lf 17248559289) (lf 1135043453861691420) (lf 17248559289) (lf 17248559289)) (node (lf 16443547813) (lf 1004392885984198664) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 6936606350433440595976) (lf 3547567) (lf 3547567))) (node (node (lf 8486322024707295297670) (lf 1116998271643877440) (lf 8707854095871248138296) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 1080987063388209192) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 1062954524816015372) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 909801897425715208) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 1098955282677694476) (lf 13355786375)) (node (lf 1089973376620322978) (lf 963849490866274320) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 7084387493895012302902) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140754200477940) (lf 891817741525762098) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1224996691971768328) (lf 109964249595932) (lf 8707773020082839044132) (lf 1224996691971768328)) (node (lf 103916399648923) (lf 113254932578332) (lf 103916399648923) (lf 103916399648923)) (node (lf 12986944728738600517664) (lf 8043744296414825070664) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 1004423676470984774) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 113262784528436) (lf 882803389405626418) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 117653515960360) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 909801897895477256) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 738665111585325064) (lf 3490077) (lf 3490077))) (node (node (lf 10994736874783047434250) (lf 981897979403911246) (lf 909830484728037436) (lf 10994736874783047434250)) (node (lf 1695823) (lf 7084387489496965791790) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 860290893927120932) (lf 17248952557) (lf 17248952557)) (node (lf 3260743) (lf 7453223273088327909388) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205152083120300036) (lf 3359103) (lf 6936741473815424745508) (lf 9740205152083120300036)) (node (lf 11363716799950966136882) (lf 8265006115321614434320) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133398212635) (lf 9298239977124063477814) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 1004413779926663224) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237127) (lf 100059182333987) (lf 8707664934791293583398) (lf 1237127)) (node (lf 68723570860085) (lf 1116994970222805020) (lf 68723570860085) (lf 68723570860085)) (node (lf 942115) (lf 9150548944137946316878) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 1062960575552520266) (lf 8658067577) (lf 8658067577))) (node (node (lf 15100813457) (lf 963870386754863158) (lf 9003074055346641010738) (lf 15100813457)) (node (lf 8486466154191170060422) (lf 1080966172666970152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742795) (lf 860277698176778252) (lf 7315742795) (lf 7315742795)) (node (lf 3309863) (lf 6789203534629336137736) (lf 3309863) (lf 3309863))) (node (node (lf 15906349227) (lf 1135024764781297750) (lf 9002902928456405270596) (lf 15906349227)) (node (lf 16175079631) (lf 9298239972726016966702) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 990882084351082532) (lf 16577880275) (lf 16577880275)) (node (lf 3195219) (lf 6789203536828359393292) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 548869) (lf 3408225) (lf 7748479264659274694668) (lf 548869)) (node (lf 11745452175) (lf 900799095143366672) (lf 1098987168514900038) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 1116998268757737524) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1135043461982863588) (lf 1004418176765280294) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 900827137522073616) (lf 7748461263454904713252) (lf 15944059559947)) (node (lf 135801968418983) (lf 9150566924451595370512) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 7896107289032050409536) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 891820491177246788) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 136352529055784) (lf 9003074048749571244070) (lf 14698111115)) (node (lf 1581121) (lf 1008923970718318620) (lf 1581121) (lf 1581121)) (node (lf 827461) (lf 9150666047623862812768) (lf 827461) (lf 827461)) (node (lf 9482761497348356702400) (lf 134153237332056) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 56628003282983) (lf 1135014320964337722) (lf 9002902921859335503928) (lf 56628003282983)) (node (lf 7181295691) (lf 1008919572671741992) (lf 7181295691) (lf 7181295691)) (node (lf 16980484331) (lf 891789698409218060) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 8707709954294892953608) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3342697) (lf 8707754992490189996044) (lf 4630585349)) (node (lf 30240126951443) (lf 1116971880478474256) (lf 30240126951443) (lf 30240126951443)) (node (lf 1761367) (lf 1080981565829988404) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 105014769680426) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 4496621596) (lf 882795692824231972) (lf 11745222795)) (node (lf 66524816023593) (lf 95661001654300) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 8855419045659984740416) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1062957271447494724) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 1008913530592428078) (lf 828760193877082162) (lf 188431)) (node (lf 614467) (lf 900815587817930792) (lf 614467) (lf 614467)) (node (lf 909415) (lf 860285394489851912) (lf 909415) (lf 909415)) (node (lf 3293449) (lf 630578720528236552) (lf 3293449) (lf 3293449))) (node (node (lf 31338833174537) (lf 927851487487967304) (lf 7453367414664683094076) (lf 31338833174537)) (node (lf 7315628107) (lf 1135039055815114792) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 1098955282677751820) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 990866690986934280) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 6272640672762163413028) (lf 13355901063)) (node (lf 33538930286643) (lf 1116971880478572560) (lf 33538930286643) (lf 33538930286643)) (node (lf 53332287348809) (lf 8265006136212335362102) (lf 53332287348809) (lf 53332287348809)) (node (lf 140754200477880) (lf 105015306551346) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 9731940489) (lf 119857706909724) (lf 1062939679261392932) (lf 9731940489)) (node (lf 102816351084699) (lf 131948911951900) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 8265123239698251857992) (lf 17248821469) (lf 17248821469)) (node (lf 2056439) (lf 1098987173548294214) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 123158389325876) (lf 7453376416366379712562) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 136347495333928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129065) (lf 1004418174752014344) (lf 7584129065) (lf 7584129065)) (node (lf 3473695) (lf 6272640657369000624136) (lf 3473695) (lf 3473695))) (node (node (lf 15772016811) (lf 1117005968225271886) (lf 8117513251714218213436) (lf 15772016811)) (node (lf 12322920488879339945998) (lf 9298023799943902789678) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 1004410480049553444) (lf 1990771) (lf 1990771)) (node (lf 3244363) (lf 8707601870102859120652) (lf 3244363) (lf 3244363)))) (node (node (node (lf 109960827576454) (lf 3473791) (lf 765702102512386084) (lf 109960827576454)) (node (lf 31339772796967) (lf 7600959357463881646096) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 8265006138411358617658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250171) (lf 1004423675531460664) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 105564055535656) (lf 7453313359374526644262) (lf 14429642887)) (node (lf 68723839311901) (lf 963875879145439260) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 9150666037728258162766) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1099000918181838922) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 1008906383028650038) (lf 7748479288848530505784) (lf 352291)) (node (lf 4899528773) (lf 927847081589604392) (lf 4899528773) (lf 4899528773)) (node (lf 16040960235) (lf 1004393985764278284) (lf 16040960235) (lf 16040960235)) (node (lf 3195179) (lf 8117369107938839773192) (lf 3195179) (lf 3195179))) (node (node (lf 1941669) (lf 1117012567442522202) (lf 8707773037675025088580) (lf 1941669)) (node (lf 15101141137) (lf 1008906378532012084) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 1062972118612672548) (lf 16309182643) (lf 16309182643)) (node (lf 3342675) (lf 801717705391882252) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 9002857861673805905932) (lf 155659)) (node (lf 8781505959233624260750) (lf 1116971880478375952) (lf 9002956974950468698186) (lf 8781505959233624260750)) (node (lf 1089990970954113218) (lf 981894675969933364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986896951) (lf 1004423674323501094) (lf 7986896951) (lf 7986896951))) (node (node (lf 9887580933094851559428) (lf 963877532305375248) (lf 9002839860469435924516) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 3489988636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 9150485886046581620800) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 909834883244310596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537319477261) (lf 138551552344104) (lf 828755795830571050) (lf 33537319477261)) (node (lf 11806492703664705601592) (lf 1008926169741606940) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693605) (lf 122606552866852) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1098999263142862940) (lf 3219847) (lf 3219847))) (node (node (lf 100617059360903) (lf 963875884313002048) (lf 8707773031077955321912) (lf 100617059360903)) (node (lf 129207314800843) (lf 1008923970718318632) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980484325) (lf 1004413776973873164) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 882780299661443080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3342701) (lf 8117477196528920117260) (lf 1105927)) (node (lf 63225878437907) (lf 8043564121643404345360) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426915254343) (lf 1080983764853276724) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 1099000916034355242) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 13892968591) (lf 10939170844) (lf 7453376408669798318116) (lf 13892968591)) (node (lf 16711688377) (lf 1008901980485435420) (lf 16711688377) (lf 16711688377)) (node (lf 1843423) (lf 9150593972437638709312) (lf 1843423) (lf 1843423)) (node (lf 9445872510601273245884) (lf 1099000917779185732) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319067) (lf 1135002774548742190) (lf 7231970451485188653106) (lf 1319067)) (node (lf 1663171) (lf 1080959575597105192) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 860290892048072712) (lf 7449927751) (lf 7449927751)) (node (lf 3408145) (lf 6125057697579801018376) (lf 3408145) (lf 3408145))) (node (node (lf 3825541157) (lf 1008916278633300040) (lf 8707746011679214305340) (lf 3825541157)) (node (lf 6241689613) (lf 864786790262145070) (lf 6241689613) (lf 6241689613)) (node (lf 16040714415) (lf 1004393987374891044) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 9003001974662858768392) (lf 3195205) (lf 3195205)))) (node (node (node (lf 22541129293831) (lf 3539321) (lf 7231871364596804927524) (lf 22541129293831)) (node (lf 64325524299827) (lf 8043600150440423374864) (lf 64325524299827) (lf 64325524299827)) (node (lf 12691900407449987498056) (lf 9150485880549023481910) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8389615723) (lf 1099000916571226162) (lf 8389615723) (lf 8389615723))) (node (node (lf 3422740499) (lf 131952334995484) (lf 9003074047650059616292) (lf 3422740499)) (node (lf 9224227824150620029082) (lf 900819985864507420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 8855446071655795523656) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1004418179181199434) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 136347495456820) (lf 8117477217419641045042) (lf 4362346525)) (node (lf 127008023060679) (lf 981884780365135912) (lf 127008023060679) (lf 127008023060679)) (node (lf 8120770601) (lf 990866691188293640) (lf 8120770601) (lf 8120770601)) (node (lf 3195173) (lf 7231871349203642138632) (lf 3195173) (lf 3195173))) (node (node (lf 102816082649227) (lf 981902377450422358) (lf 8707854098070271393852) (lf 102816082649227)) (node (lf 13893197967) (lf 9298059828740921819182) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 1004413778584485924) (lf 7852679219) (lf 7852679219)) (node (lf 3457357) (lf 6936723446222775697420) (lf 3457357) (lf 3457357)))) (node (node (node (lf 5033517067) (lf 89619861569552) (lf 6789203550022498926628) (lf 5033517067)) (node (lf 65424633258007) (lf 8855337954478412857360) (lf 65424633258007) (lf 65424633258007)) (node (lf 138003542139035) (lf 8265042167208377647162) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 1098979471933562936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416376969) (lf 109962102112296) (lf 9002839861568947552294) (lf 12416376969)) (node (lf 16980091067) (lf 1116998268757737500) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 8855419057754612645974) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 1004423677276291154) (lf 8657969217) (lf 8657969217))) (node (node (lf 1400995) (lf 1116999922186387510) (lf 9002857885863061717048) (lf 1400995)) (node (lf 4899528713) (lf 1080969471201902632) (lf 4899528713) (lf 4899528713)) (node (lf 16040943819) (lf 860285394758287372) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 7231952413996934955016) (lf 3326251) (lf 3326251))) (node (node (lf 12684927117) (lf 1117015863829921888) (lf 9002956971651933814852) (lf 12684927117)) (node (lf 123159128375440) (lf 900822184887795764) (lf 123159128375440) (lf 123159128375440)) (node (lf 68727597867061) (lf 1004396186532397094) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277145) (lf 6936804511016068513804) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 882782498684698636) (lf 1138823)) (node (lf 12953444497) (lf 819734300642836496) (lf 8707854105766852788298) (lf 12953444497)) (node (lf 16443400389) (lf 1135017065582231604) (lf 16443400389) (lf 16443400389)) (node (lf 16712130775) (lf 1098969576328912934) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973579) (lf 1008913528579162128) (lf 7748479277853414228004) (lf 1140973579)) (node (lf 31339772813353) (lf 109955994943516) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369885) (lf 8855365002464456196160) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 945863680263340100) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10478164998020239958042) (lf 837765199141748782) (lf 9002893906963499352106) (lf 10478164998020239958042)) (node (lf 12953559225) (lf 1117015860944044060) (lf 12953559225) (lf 12953559225)) (node (lf 16443613413) (lf 860264503768612872) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 6051162634893771505672) (lf 3318163) (lf 3318163))) (node (node (lf 819750800901554310) (lf 1008911880586788928) (lf 8707809059874974351416) (lf 819750800901554310)) (node (lf 1053962173398212802) (lf 1008926169741606952) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211047) (lf 76972190007308) (lf 7584211047) (lf 7584211047)) (node (lf 3440955) (lf 7453376393276635529224) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 8707809035685718540300) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 9297942718657935556624) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804116164807) (lf 1135030259721961524) (lf 135804116164807) (lf 135804116164807)) (node (lf 8120901689) (lf 882803388063408178) (lf 8120901689) (lf 8120901689))) (node (node (lf 10035172900632860393480) (lf 102265520603164) (lf 8707755005684329529380) (lf 10035172900632860393480)) (node (lf 32439015923739) (lf 100059182432284) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 9298276011418640646208) (lf 1843297) (lf 1843297)) (node (lf 1007727) (lf 1004418178912763974) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 102265520603188) (lf 9002857882564526833714) (lf 1826977)) (node (lf 15369576645) (lf 102258474123304) (lf 15369576645) (lf 15369576645)) (node (lf 16040911047) (lf 1004410478170505224) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 6936714436824497684488) (lf 3375389) (lf 3375389))) (node (node (lf 1400875) (lf 1117002669690388552) (lf 8117459208518689669180) (lf 1400875)) (node (lf 1495245658788495372) (lf 1080959575597154350) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 8657969261) (lf 1004400584444756004) (lf 8657969261) (lf 8657969261)) (node (lf 3342661) (lf 6789140486433576091660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 8117315080136474017828) (lf 9740061023700435124228)) (node (lf 64325255864357) (lf 9150422809263519252496) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549304248956297288) (lf 8855401025763917086774) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 8255135803) (lf 882810542673657912) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570453523) (lf 138551552344092) (lf 7231889380094826070054) (lf 5570453523)) (node (lf 35738222026805) (lf 900822184887795740) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 9298239987019668127816) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 990902981514461258) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 878304194132918326) (lf 9002956961756329164850) (lf 6510092321)) (node (lf 127008023044231) (lf 1135007169977434152) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196221107966115880) (lf 1062972116733624328) (lf 13282196221107966115880) (lf 13282196221107966115880)) (node (lf 3326245) (lf 8707610875103090622472) (lf 3326245) (lf 3326245))) (node (node (lf 1548459) (lf 1080981571400237142) (lf 7748524331441874059332) (lf 1548459)) (node (lf 8781650092016033906830) (lf 8855446057362144362542) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 105014367027236) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 7231889365801174908940) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624254603) (lf 878297594512916496) (lf 7748434241857140441124) (lf 13624254603)) (node (lf 93696104730989123407757334) (lf 8043708236831480463376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407790235) (lf 8265105217603160948794) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1004410481660166204) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12416458889) (lf 117660831105064) (lf 8707709970787567370278) (lf 12416458889)) (node (lf 532543) (lf 1008916274136809500) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 9150593984532266614870) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 1099000918718709842) (lf 17249050849) (lf 17249050849))) (node (node (lf 10773348927599102173218) (lf 878307492936286266) (lf 882806687940509752) (lf 10773348927599102173218)) (node (lf 5973286921) (lf 963880277192015912) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 860290892316508172) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 8117396129536604045320) (lf 3522863) (lf 3522863))) (node (node (lf 1433647) (lf 1117024662070427760) (lf 8707854102468317904964) (lf 1433647)) (node (lf 131956429357200) (lf 1116994970222805044) (lf 131956429357200) (lf 131956429357200)) (node (lf 13724936103172250566708) (lf 1004403883113906214) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3391835) (lf 7748461250260765179916) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 7231970430594467725324) (lf 90117)) (node (lf 11142328850567594819598) (lf 783705503086903312) (lf 9002956972751445442630) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 981890277923356724) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582645) (lf 1004410480183771174) (lf 16980582645) (lf 16980582645))) (node (node (lf 13624500363) (lf 837759150552727568) (lf 7231952429390097743908) (lf 13624500363)) (node (lf 135802102669479) (lf 9298122862643030704144) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 9298239979323086733370) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 103360469073980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 136347495235619) (lf 9002893904764476096550) (lf 6107144219)) (node (lf 1564859) (lf 1117005965339246620) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 9150666044325327929434) (lf 1876069) (lf 1876069)) (node (lf 17248952545) (lf 129755190755416) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368103) (lf 1008913531397734458) (lf 891813887195267128) (lf 1368103)) (node (lf 110514207752328) (lf 1135017065582231592) (lf 110514207752328) (lf 110514207752328)) (node (lf 13429788193594314408036) (lf 1004410478438940684) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375413) (lf 7453331357280361742344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106663500660870) (lf 3211625) (lf 7748524300655548481548) (lf 106663500660870)) (node (lf 131954281660560) (lf 981863889644093456) (lf 1062970465587003480) (lf 131954281660560)) (node (lf 2007261) (lf 1135020364117164084) (lf 2007261) (lf 2007261)) (node (lf 16577781943) (lf 1004410480452206634) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 7305793448880598712356) (lf 9731956875)) (node (lf 35737953542185) (lf 131948911853596) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980386013) (lf 8855401031261475225664) (lf 16980386013) (lf 16980386013)) (node (lf 139104664395965) (lf 990899676537126980) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 963877534318641198) (lf 7305739413381651562546) (lf 270351)) (node (lf 9445602264933595545760) (lf 95661001654312) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15369543845) (lf 860278797419986952) (lf 15369543845) (lf 15369543845)) (node (lf 3383707) (lf 7231754255613330292744) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174565) (lf 1116999922857476160) (lf 9003002001051137835064) (lf 31338833174565)) (node (lf 6241738821) (lf 1117015860944044072) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 1062926485121916940) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 8117477194329896861704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208351879) (lf 3195253) (lf 8707854071681992327180) (lf 11208351879)) (node (lf 133053122240674) (lf 981863889644191760) (lf 133053122240674) (lf 133053122240674)) (node (lf 1108007568553951382) (lf 8855274924974350483510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315284664) (lf 1004411580500721714) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956873) (lf 113260637044764) (lf 9002920925262728740900) (lf 9731956873)) (node (lf 138001394393267) (lf 117653515960348) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471084095537184) (lf 8265105225299742343240) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 1062958376529264710) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 117660831105076) (lf 8117450195821876772914) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 119852807651368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 1004413776705437704) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522845) (lf 8117306057544056471560) (lf 3522845) (lf 3522845))) (node (node (lf 10994736881380117200906) (lf 1008919577168183374) (lf 8117477222917199183932) (lf 10994736881380117200906)) (node (lf 61028197556295) (lf 9297996778346138517550) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 1004406082002976804) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 7748371178268217606156) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9731907719) (lf 3383707) (lf 7231889378995314442276) (lf 9731907719)) (node (lf 11363716799950764785700) (lf 8855301925681393827856) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 67626072694859) (lf 9298276005921082507318) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315739) (lf 1004418177973239864) (lf 16846315739) (lf 16846315739))) (node (node (lf 1499287) (lf 100066497314856) (lf 9002812839971183280166) (lf 1499287)) (node (lf 68723570860061) (lf 1135009369000722460) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 9298122896727891165262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 1062960569982378058) (lf 8658067569) (lf 8658067569))) (node (node (lf 15101075617) (lf 963877534855512118) (lf 7231970454783723536440) (lf 15101075617)) (node (lf 8486466157489704943750) (lf 1116994970222805032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 738667311078342668) (lf 7315742763) (lf 7315742763)) (node (lf 3326247) (lf 7231925392399170682888) (lf 3326247) (lf 3326247))) (node (node (lf 15906201741) (lf 1135024766928781398) (lf 7748542345840383574084) (lf 15906201741)) (node (lf 15101190289) (lf 9298276001523035996206) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 1004423674189283364) (lf 16577880243) (lf 16577880243)) (node (lf 3227987) (lf 6936777489418304241676) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 90119) (lf 3440993) (lf 846753701665669132) (lf 90119)) (node (lf 11745419407) (lf 981863889643995152) (lf 8707854103567829532742) (lf 11745419407)) (node (lf 14698602707) (lf 1135012667535654964) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 105014501244966) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 927831143100301328) (lf 828752497295687716) (lf 15944059559941)) (node (lf 7010591510958326464662) (lf 9150593946049359642640) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 8043681241621995257920) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245805) (lf 891820484734795844) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 138546786926627) (lf 7231925411090868355114) (lf 14698373275)) (node (lf 35738222010401) (lf 1080981565829988380) (lf 35738222010401) (lf 35738222010401)) (node (lf 827429) (lf 9298240000213807661152) (lf 827429) (lf 827429)) (node (lf 3162371) (lf 134148203995224) (lf 3162371) (lf 3162371))) (node (node (lf 30239724199943) (lf 900827140743299136) (lf 7748542339243313807416) (lf 30239724199943)) (node (lf 6107521035) (lf 1080977167783411752) (lf 6107521035) (lf 6107521035)) (node (lf 139104396091621) (lf 1004411577950584844) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408183) (lf 9002857859474782650376) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 9002902897670079692812) (lf 2483134469)) (node (lf 32439150206995) (lf 1134986279256391696) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 1117010363385823284) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147509) (lf 1004423674591936554) (lf 8121147509) (lf 8121147509))) (node (node (lf 13892706443) (lf 13086556188) (lf 8117450188125295378468) (lf 13892706443)) (node (lf 12953526455) (lf 837765192095219740) (lf 12953526455) (lf 12953526455)) (node (lf 778331) (lf 9150566950839874437184) (lf 778331) (lf 778331)) (node (lf 9445872513900345000124) (lf 1062972120760156228) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 516111) (lf 1080959579020197934) (lf 8117396152626348228658) (lf 516111)) (node (lf 680003) (lf 927837185984806952) (lf 680003) (lf 680003)) (node (lf 974951) (lf 801715506838388744) (lf 974951) (lf 974951)) (node (lf 3326217) (lf 8117197971152999383048) (lf 3326217) (lf 3326217))) (node (node (lf 3825541159) (lf 963880282359513160) (lf 7748515319844572790844) (lf 3825541159)) (node (lf 6241738765) (lf 1135043453861691432) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 1099000914021089292) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 1062924286098604040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 6567788577942053109796) (lf 13356032135)) (node (lf 31339638579237) (lf 1134986279256490000) (lf 31339638579237) (lf 31339638579237)) (node (lf 66526963769431) (lf 8855301946572114755638) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754200461496) (lf 1004423675128807474) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1187981) (lf 119859854393372) (lf 1098968476817227812) (lf 1187981)) (node (lf 138001260109979) (lf 136347495333916) (lf 138001260109979) (lf 138001260109979)) (node (lf 15101304993) (lf 8855419050058031251528) (lf 15101304993) (lf 15101304993)) (node (lf 2056431) (lf 1098987168514957382) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 131952334995508) (lf 891810588660383794) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 138546787024936) (lf 118211393167559) (lf 118211393167559)) (node (lf 8121098313) (lf 74773166751752) (lf 8121098313) (lf 8121098313)) (node (lf 3490079) (lf 6567788562548890320904) (lf 3490079) (lf 3490079))) (node (node (lf 12550758539) (lf 1117005970372755534) (lf 990895278289256508) (lf 12550758539)) (node (lf 12322920488879339913230) (lf 8265042160611307880494) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913395) (lf 891817740586237988) (lf 7986913395) (lf 7986913395)) (node (lf 3293515) (lf 9002749775282748817420) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1138699) (lf 3506559) (lf 8117333094534983532580) (lf 1138699)) (node (lf 31339772698647) (lf 7896107262643771342864) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439179) (lf 8855301948771138011194) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 1062954527768805432) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 105557613084712) (lf 828753596807315494) (lf 14429905047)) (node (lf 68723570810909) (lf 981890277923356700) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 9298239990318203011150) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 115461539430482) (lf 8658034785) (lf 8658034785))) (node (node (lf 417827) (lf 1008913531129298998) (lf 846777890921480248) (lf 417827)) (node (lf 40136939708425) (lf 963875879145439272) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846266603) (lf 860280996711710732) (lf 16846266603) (lf 16846266603)) (node (lf 3244331) (lf 8707664918298619166728) (lf 3244331) (lf 3244331))) (node (node (lf 1548429) (lf 1135026965952036954) (lf 9002920942854914785348) (lf 1548429)) (node (lf 16174882961) (lf 1116992771199516724) (lf 16174882961) (lf 16174882961)) (node (lf 9224480056519836713138) (lf 1098983323445657636) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424599) (lf 8117369110137863028748) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 7305793435686459179020) (lf 286739)) (node (lf 1581231) (lf 1134986279256293392) (lf 990902974870650954) (lf 1581231)) (node (lf 14832787653) (lf 1008916274136809524) (lf 14832787653) (lf 14832787653)) (node (lf 7986667575) (lf 1062954526560845862) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940491) (lf 981874338628845584) (lf 7231970443788607258660) (lf 9731940491)) (node (lf 9076653868811560468630) (lf 100059182333980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 9298059838636526469184) (lf 8389402717) (lf 8389402717)) (node (lf 139105067049149) (lf 1004413780731969604) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 95668450787374) (lf 8117396148228301717546) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1080983764853276700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 122607492390962) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 1099000919389798492) (lf 3252619) (lf 3252619))) (node (node (lf 127005875364007) (lf 963877535526600768) (lf 9002920936257845018680) (lf 127005875364007)) (node (lf 120410416439435) (lf 1080981565829988392) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 945832893937762316) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522871) (lf 8117450172732132589576) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 8707773006888699510796) (lf 1006706695)) (node (lf 92484965266054652776169490) (lf 8264925050528321617936) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 1117012562409111604) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121131097) (lf 860288695843356722) (lf 8121131097) (lf 8121131097))) (node (node (lf 7600842263877932630150) (lf 13086654492) (lf 7748524313849688014884) (lf 7600842263877932630150)) (node (lf 136352328261814) (lf 1080959575597105180) (lf 136352328261814) (lf 136352328261814)) (node (lf 1827035) (lf 9298167925027583557696) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 909835989198389318) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 1135014320159031342) (lf 7453331380370105925682) (lf 1319063)) (node (lf 1728707) (lf 1116988373152940072) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1004406080123928584) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 6272631650169745866760) (lf 3457297) (lf 3457297))) (node (node (lf 2751766537) (lf 1008916280780783688) (lf 9002893916859104002108) (lf 2751766537)) (node (lf 7315431437) (lf 900815587817979950) (lf 7315431437) (lf 7315431437)) (node (lf 8855513644349823500462) (lf 860280998322323492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 9003074032256896827400) (lf 3227973) (lf 3227973)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 7453232293481722200100) (lf 22541129293829)) (node (lf 64324987412517) (lf 9150404794865009737744) (lf 64324987412517) (lf 64324987412517)) (node (lf 1549291054346977352) (lf 9298059833138968330294) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 8389615707) (lf 860290895269298232) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570224147) (lf 131954482479132) (lf 6567806593440074252326) (lf 5570224147)) (node (lf 9224227824150619963546) (lf 1080963973643681820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 9150593976835685220424) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 111063492919370) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 136352529055796) (lf 8707773027779420438578) (lf 6509830173)) (node (lf 118210990497927) (lf 1008906378532012072) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605658701896) (lf 1004423672310235144) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3227941) (lf 7453232278088559411208) (lf 3227941) (lf 3227941))) (node (node (lf 129204361715851) (lf 981902379597906006) (lf 9003002003250161090620) (lf 129204361715851)) (node (lf 16040714439) (lf 9150512897748741242926) (lf 16040714439) (lf 16040714439)) (node (lf 7986896947) (lf 945860936114782244) (lf 7986896947) (lf 7986896947)) (node (lf 3490125) (lf 7231871351402665394188) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9597722763) (lf 107212047613968) (lf 6936777502612443775012) (lf 9597722763)) (node (lf 65424633159703) (lf 9150485859658302554128) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 8855337977568157040698) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732084797) (lf 1099000916973879352) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319049) (lf 109955995164712) (lf 7231970444888118886438) (lf 1319049)) (node (lf 16980123837) (lf 1135012667535654940) (lf 16980123837) (lf 16980123837)) (node (lf 1892547) (lf 9150566962934502342742) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 1062964968028889170) (lf 8657838145) (lf 8657838145))) (node (node (lf 1466531) (lf 1135007172595253302) (lf 7305793459875714990136) (lf 1466531)) (node (lf 5973286981) (lf 1116998268757737512) (lf 5973286981) (lf 5973286981)) (node (lf 16040943787) (lf 1004400582834143244) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 7305739390291907379208) (lf 3359023) (lf 3359023))) (node (node (lf 15906349221) (lf 1117015865977405536) (lf 990899676335767620) (lf 15906349221)) (node (lf 131955221397648) (lf 963872580610506804) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936103172250681444) (lf 860285396503117862) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3293529) (lf 7231952416195958210572) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3260771) (lf 8117450174931155845132) (lf 1335431)) (node (lf 1581201) (lf 837748699420753936) (lf 9003002010946742485066) (lf 1581201)) (node (lf 1728709) (lf 963883575726948404) (lf 1728709) (lf 1728709)) (node (lf 16712130743) (lf 1099000915765919782) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140973575) (lf 1080953530431176720) (lf 846766895805202468) (lf 1140973575)) (node (lf 66524279136309) (lf 113254932480028) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441861148) (lf 9150512907644345892928) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653533) (lf 1004418178778546244) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280076) (lf 864786796906020910) (lf 9002920928561263624234) (lf 85837127663781805736280076)) (node (lf 12953559201) (lf 1135030259721961500) (lf 12953559201) (lf 12953559201)) (node (lf 15906676933) (lf 1004379691844468744) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 6124949611188743929864) (lf 3326211) (lf 3326211))) (node (node (lf 1035927981531652258) (lf 1008913531800387648) (lf 990893079266000952) (lf 1035927981531652258)) (node (lf 981897982089117834) (lf 1080983764853276712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 122604942458892) (lf 7584211023) (lf 7584211023)) (node (lf 3473723) (lf 891787498916200456) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9002956940865608237068) (lf 9597689991)) (node (lf 92487031319406406267060242) (lf 864770297587728400) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 118211661586583) (lf 1117024657037197364) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 882810542271004722) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224988445433233416) (lf 107214866432028) (lf 7748542328248197529636) (lf 1224988445433233416)) (node (lf 67623924949035) (lf 102258474123292) (lf 67623924949035) (lf 67623924949035)) (node (lf 70925010313305) (lf 7896134315027861192776) (lf 70925010313305) (lf 70925010313305)) (node (lf 1007679) (lf 108858027212870) (lf 1007679) (lf 1007679))) (node (node (lf 1269911) (lf 105564055535668) (lf 7305793456577180106802) (lf 1269911)) (node (lf 125357748953282) (lf 105557411659816) (lf 125357748953282) (lf 125357748953282)) (node (lf 16040911015) (lf 891817738707189768) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 7231862342004387381256) (lf 3391773) (lf 3391773))) (node (node (lf 58827831894059) (lf 1117002671837872200) (lf 8707755018878469062716) (lf 58827831894059)) (node (lf 1495254454881517580) (lf 1116988373152989230) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 1657395039200723052) (lf 860288694903832612) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162439) (lf 6936714439023520940044) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 8707610890496253411364) (lf 9740205138888510980100)) (node (lf 64325524299813) (lf 7379562399781945344016) (lf 64325524299813) (lf 64325524299813)) (node (lf 1794139) (lf 9150548930943806783542) (lf 1794139) (lf 1794139)) (node (lf 16980599027) (lf 882806688410271800) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237015) (lf 95668450738216) (lf 6789203551122010554406) (lf 1237015)) (node (lf 35738222026781) (lf 981886979388424220) (lf 35738222026781) (lf 35738222026781)) (node (lf 843843) (lf 9298276015816687157320) (lf 843843) (lf 843843)) (node (lf 1827007) (lf 990902975072010314) (lf 1827007) (lf 1827007))) (node (node (lf 1319057) (lf 864791194952532022) (lf 990889780731117618) (lf 1319057)) (node (lf 8486466157489772093634) (lf 864793387331960872) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605658472488) (lf 1098983321566609416) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3162407) (lf 9002758780282980319240) (lf 3162407) (lf 3162407))) (node (node (lf 1400973) (lf 1117010363385823267) (lf 891820484265033796) (lf 1400973)) (node (lf 15101190345) (lf 9150593962542034059310) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 90166329540644) (lf 16846332147) (lf 16846332147)) (node (lf 3490127) (lf 765688908372852748) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11476787339) (lf 89619861766160) (lf 801730899531415588) (lf 11476787339)) (node (lf 101717107957927) (lf 8043744265628499492880) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 8855401027962940342330) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329235005) (lf 891817742196850748) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101165808402568) (lf 119857706909736) (lf 9002857875967457067046) (lf 101165808402568)) (node (lf 516155) (lf 1080973869248479260) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 9298167937122211463254) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 120959097602136) (lf 17249050817) (lf 17249050817))) (node (node (lf 10773348921001831055364) (lf 900827140340645946) (lf 8117450199120411656248) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 981894675969933352) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023324234301610) (lf 846753702135431180) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162419) (lf 8707691939896383438856) (lf 3162419) (lf 3162419))) (node (node (lf 25841409253391) (lf 1135039058432458864) (lf 9003074065242245660740) (lf 25841409253391)) (node (lf 1728595) (lf 1135009369000722484) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 860290894061338662) (lf 139104933028083) (lf 139104933028083)) (node (lf 3473755) (lf 828739303156154380) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 7305757406889440149516) (lf 155653)) (node (lf 91277957943849737030778894) (lf 79168327090192) (lf 990900775847395398) (lf 91277957943849737030778894)) (node (lf 12470404365078690807826) (lf 1008911876090232884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712114405) (lf 1004411579695415334) (lf 16712114405) (lf 16712114405))) (node (node (lf 7453250302387237781643) (lf 864780748316999696) (lf 7305739405685070168100) (lf 7453250302387237781643)) (node (lf 135802102669463) (lf 8265123208911926280208) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 9298276008120105762874) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 122608163684412) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 136350381572136) (lf 8707773021182350671910) (lf 6107389979)) (node (lf 1564855) (lf 1135020364117164060) (lf 1564855) (lf 1564855)) (node (lf 893029) (lf 9298239996915272777818) (lf 893029) (lf 893029)) (node (lf 17248952513) (lf 129749620613208) (lf 17248952513) (lf 17248952513))) (node (node (lf 30239724216359) (lf 1080966176089964602) (lf 8117459206319666413624) (lf 30239724216359)) (node (lf 1663051) (lf 963883575726948392) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 891789696731439116) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391797) (lf 846751502642413576) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3260777) (lf 891789697939456012) (lf 872488965)) (node (lf 1466419) (lf 1008885487810969616) (lf 1098999263142838360) (lf 1466419)) (node (lf 2007237) (lf 981902372551442484) (lf 2007237) (lf 2007237)) (node (lf 16577650871) (lf 891817740988891178) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 1135014318145765392) (lf 7453367401470543560740) (lf 9731956871)) (node (lf 66524816023605) (lf 136347495235612) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553499295962) (lf 9150548936441364922432) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104127525053) (lf 1004423676336767044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 221207) (lf 981880387217866798) (lf 7453313365971596410930) (lf 221207)) (node (lf 565315) (lf 837765192095219752) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 1004393985495842824) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178761) (lf 7305541231908302716936) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 1135012670153392192) (lf 9003074058645175894072) (lf 22542605918217)) (node (lf 7315480645) (lf 1135030259721961512) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 1062972117002059788) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8707773004689676255240) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 9003001976861882023948) (lf 13355835527)) (node (lf 133053390676130) (lf 1008885487811067920) (lf 133053390676130) (lf 133053390676130)) (node (lf 1108007568553853078) (lf 9297996782744185028662) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315284664) (lf 1004413779524010034) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187983) (lf 113262784528412) (lf 8117513238520078680100) (lf 1187983)) (node (lf 103916399583387) (lf 119852807651356) (lf 103916399583387) (lf 103916399583387)) (node (lf 12987084341976450695200) (lf 8855401035659521736776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 1062958370959122502) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 119859854393396) (lf 8707746006181656166450) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 123151745187880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121098343) (lf 945860934235734024) (lf 8121098343) (lf 8121098343)) (node (lf 3359007) (lf 8707601867903835865096) (lf 3359007) (lf 3359007))) (node (node (lf 12550791339) (lf 1008919579315667022) (lf 8707773033276978577468) (lf 12550791339)) (node (lf 43435743043599) (lf 7379562416274619760686) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974509) (lf 882810541331480612) (lf 1974509) (lf 1974509)) (node (lf 3342663) (lf 738667310608580620) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13490004103) (lf 3408255) (lf 7305676355290286866468) (lf 13490004103)) (node (lf 11363716799950966136868) (lf 9150449830861283524624) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104575551798932480008470554) (lf 7379562422871689527354) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846315707) (lf 105015709204536) (lf 16846315707) (lf 16846315707))) (node (node (lf 1761431) (lf 102265520603176) (lf 6936804525309719674918) (lf 1761431)) (node (lf 35738221977629) (lf 900825483422728220) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 9150566958536455831630) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 1062972121162809418) (lf 8658067553) (lf 8658067553))) (node (node (lf 303139) (lf 981884785264377910) (lf 7305757431078695960632) (lf 303139)) (node (lf 1646665) (lf 1135009369000722472) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 1004392886252634124) (lf 7449960491) (lf 7449960491)) (node (lf 3424553) (lf 7305712368694143107080) (lf 3424553) (lf 3424553))) (node (node (lf 1548453) (lf 1008926176385433690) (lf 909834882774548548) (lf 1548453)) (node (lf 16174932113) (lf 837769590141796404) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 1062954526426628132) (lf 16846315731) (lf 16846315731)) (node (lf 3277139) (lf 7231925394598193938444) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3473761) (lf 8117414146134136815628) (lf 155655)) (node (lf 16040452263) (lf 1008885487810871312) (lf 9003002008747719229510) (lf 16040452263)) (node (lf 16309215443) (lf 927851479636181044) (lf 16309215443) (lf 16309215443)) (node (lf 8121147479) (lf 122606687289382) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140957189) (lf 927848735286345744) (lf 8117396144929766834212) (lf 1140957189)) (node (lf 9076653869361651925158) (lf 9150666003643397701648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369947) (lf 8265042170506912530496) (lf 8389369947) (lf 8389369947)) (node (lf 139105067245789) (lf 1004411581708681284) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 119859250946186) (lf 138549404860456) (lf 9002812842170206535722) (lf 119859250946186)) (node (lf 70922862567481) (lf 1117010363385823260) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852630117) (lf 9298276029010826690656) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 134155384815704) (lf 3187075) (lf 3187075))) (node (node (lf 88859811084653856798556166) (lf 927847087293972544) (lf 909828285704781880) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 1117005965339246632) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177957) (lf 909832137485139980) (lf 16175177957) (lf 16175177957)) (node (lf 3424567) (lf 7305793433487435923464) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3244397) (lf 7748542315054057996300) (lf 4630618117)) (node (lf 63225878454323) (lf 783705503489703952) (lf 63225878454323) (lf 63225878454323)) (node (lf 65426915254355) (lf 1135024762163740724) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147481) (lf 1062972119015325738) (lf 8121147481) (lf 8121147481))) (node (node (lf 11745222791) (lf 95668450738204) (lf 8707745998485074772004) (lf 11745222791)) (node (lf 136902151184567) (lf 864786790262095900) (lf 136902151184567) (lf 136902151184567)) (node (lf 778327) (lf 9298140903429819285568) (lf 778327) (lf 778327)) (node (lf 9445872513899808129212) (lf 1098986074036666436) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778255) (lf 1116988376039227438) (lf 8707691962986127622194) (lf 778255)) (node (lf 1614019) (lf 981880382318559272) (lf 1614019) (lf 1614019)) (node (lf 843847) (lf 1004400582565707784) (lf 843847) (lf 843847)) (node (lf 3244301) (lf 8707493781512778776584) (lf 3244301) (lf 3244301))) (node (node (lf 2751782921) (lf 963880284506996808) (lf 882808886963765308) (lf 2751782921)) (node (lf 7315480589) (lf 819750793317351470) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 860278799299035172) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 1098953083654438920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7305658333200028598407) (lf 3424633) (lf 6789149506826970382372) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 7084369458605781860368) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526426882121) (lf 9150449851752004452406) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056315) (lf 1062972119552196658) (lf 2056315) (lf 2056315))) (node (node (lf 1187977) (lf 123156241842204) (lf 8707854084876131860516) (lf 1187977)) (node (lf 7010609527555859234970) (lf 138546787024924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821409) (lf 9150566955237920948296) (lf 17248821409) (lf 17248821409)) (node (lf 2056415) (lf 1099000917913403462) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 136347495333923) (lf 8117459203021131530290) (lf 1318945)) (node (lf 127007486189767) (lf 864791188308672552) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098281) (lf 122604674023432) (lf 8121098281) (lf 8121098281)) (node (lf 3522847) (lf 6789149491433807593480) (lf 3522847) (lf 3522847))) (node (node (lf 15772115115) (lf 1135020366734786638) (lf 1062952873400926268) (lf 15772115115)) (node (lf 13893198023) (lf 8855337970971087274030) (lf 13893198023) (lf 13893198023)) (node (lf 8255348851) (lf 1004411579561197604) (lf 8255348851) (lf 8255348851)) (node (lf 3342667) (lf 6567788564747913576460) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2885787659) (lf 3539327) (lf 8707628904894762926116) (lf 2885787659)) (node (lf 65424767508519) (lf 8043681215233716191248) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139083) (lf 9150449853951027707962) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 1062972119954849848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237129) (lf 107215269134376) (lf 8117396146029278461990) (lf 1237129)) (node (lf 12953559227) (lf 1008911876090232860) (lf 12953559227) (lf 12953559227)) (node (lf 1876131) (lf 9298276019115222040654) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 115455096979538) (lf 8658034753) (lf 8658034753))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 8117414170323392626744) (lf 1351843)) (node (lf 5973286983) (lf 981890277923356712) (lf 5973286983) (lf 5973286983)) (node (lf 15906726091) (lf 765688908842614796) (lf 15906726091) (lf 15906726091)) (node (lf 3260715) (lf 9002812823478508863496) (lf 3260715) (lf 3260715))) (node (node (lf 1941693) (lf 1080987066810892384) (lf 945863679793578052) (lf 1941693)) (node (lf 16175079569) (lf 1135007169977434164) (lf 16175079569) (lf 16175079569)) (node (lf 2007157) (lf 1098968476817285156) (lf 2007157) (lf 2007157)) (node (lf 3178841) (lf 8707664920497642422284) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3162467) (lf 7453367388276404027404) (lf 548883)) (node (lf 1433745) (lf 783705503087001616) (lf 1062960569982320714) (lf 1433745)) (node (lf 16443482323) (lf 1080973869248479284) (lf 16443482323) (lf 16443482323)) (node (lf 16712130803) (lf 1062972118746890278) (lf 16712130803) (lf 16712130803))) (node (node (lf 9664831626) (lf 981891930814890000) (lf 7305757420083579682852) (lf 9664831626)) (node (lf 1515577) (lf 102258474024988) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 8043708263219759530048) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719085) (lf 945863679390810175) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10478020867438799962124) (lf 107214061076526) (lf 7305793452179133595690) (lf 10478020867438799962124)) (node (lf 11806492703664705601568) (lf 1117012562409111580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 122608700391487) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 1099008059235991647) (lf 3285391) (lf 3285391))) (node (node (lf 127005338427527) (lf 981890282822516800) (lf 945857082723811384) (lf 127005338427527)) (node (lf 129206509461643) (lf 1117010363385823272) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 1004418175020449804) (lf 1957999) (lf 1957999)) (node (lf 3359035) (lf 8707745983091911983112) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 9002920912068589207564) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 8855220860888101011472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 47834326425623) (lf 1080987063388209204) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121131065) (lf 1004403883919212594) (lf 8121131065) (lf 8121131065))) (node (node (lf 1187857) (lf 100066497314844) (lf 891802892078989348) (lf 1187857)) (node (lf 1531963) (lf 1116988373152940060) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 9150666030031676768320) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 1004413780866187334) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 100066497314868) (lf 846774592386596914) (lf 1319055)) (node (lf 1613893) (lf 1135002771930857512) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 882810539452432392) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 6567779555349635563528) (lf 3490065) (lf 3490065))) (node (node (lf 3825541129) (lf 1080973872671359048) (lf 7453376421863937851452) (lf 3825541129)) (node (lf 7315628045) (lf 927837185984856110) (lf 7315628045) (lf 7315628045)) (node (lf 1974385) (lf 1004396186398179364) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 6125057699778824273932) (lf 3260741) (lf 3260741)))) (node (node (node (lf 40133315338245) (lf 3219847) (lf 7748380198661611896868) (lf 40133315338245)) (node (lf 33538930286629) (lf 7379535378184181071888) (lf 33538930286629) (lf 33538930286629)) (node (lf 1549304248956297302) (lf 8855364996966898057270) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 846777891391242296) (lf 8389615675) (lf 8389615675))) (node (node (lf 3422773267) (lf 136352529055772) (lf 6789167522324991524902) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 1116992771199516700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 9298167929425630068808) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 111057050468426) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 138551552344116) (lf 9002920932959310135346) (lf 4362346513)) (node (lf 118211393151111) (lf 1080963973643681832) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605658701864) (lf 1062954524547579912) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3260709) (lf 747672310840082440) (lf 3260709) (lf 3260709))) (node (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 9003074060844199149628) (lf 8633913991695749628042)) (node (lf 13893165199) (lf 9150548926545760272430) (lf 13893165199) (lf 13893165199)) (node (lf 8255332403) (lf 945846088077295652) (lf 8255332403) (lf 8255332403)) (node (lf 3359055) (lf 7453232280287582666764) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10403029131) (lf 89619861667856) (lf 7231925407792333471780) (lf 10403029131)) (node (lf 93696104730989123407855654) (lf 9298059812248247402512) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 9150485882748046737466) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 882810542942093372) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1515681) (lf 109964249595944) (lf 846767995316830246) (lf 1515681)) (node (lf 138551351550138) (lf 963880277192015900) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 9298140915524447191126) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 1062972121699680338) (lf 17249050873) (lf 17249050873))) (node (node (lf 1351717) (lf 1135014320695902262) (lf 7453367412465659838520) (lf 1351717)) (node (lf 48933166948361) (lf 1135012667535654952) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846250187) (lf 860288693293219852) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 7453313342881852227592) (lf 3457327) (lf 3457327))) (node (node (lf 15906349197) (lf 1135030264486920288) (lf 1062957271447437380) (lf 15906349197)) (node (lf 131956429406352) (lf 1008908577555300404) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724918087124272316468) (lf 1004400584578973734) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3342681) (lf 7305739392490930634764) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 8707745985290935238668) (lf 1597575)) (node (lf 1974465) (lf 864770297587630096) (lf 9003074068540780544074) (lf 1974465)) (node (lf 2007251) (lf 1008919572671742004) (lf 2007251) (lf 2007251)) (node (lf 16577880279) (lf 1004400584847409194) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 1080971122617221136) (lf 8117414159328276348964) (lf 3154255887)) (node (lf 35737953558569) (lf 117653515862044) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305051) (lf 9298086860234290741312) (lf 15101305051) (lf 15101305051)) (node (lf 141304224522429) (lf 107758515585092) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10478164998020038606860) (lf 878307492130979886) (lf 9003001993354556440618) (lf 10478164998020038606860)) (node (lf 17248559293) (lf 1117024657037197340) (lf 17248559293) (lf 17248559293)) (node (lf 15906676901) (lf 860277697908342792) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 6567671468958578475016) (lf 3350935) (lf 3350935))) (node (node (lf 1035923583015338118) (lf 1080969474624847936) (lf 1062950674377670712) (lf 1035923583015338118)) (node (lf 1053955576127045770) (lf 1117012562409111592) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 990868890211549196) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 8707754990291166740488) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 990868890010189836) (lf 10134560903)) (node (lf 133603213631667) (lf 900799095143563280) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804116066455) (lf 1135039055815114804) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554745) (lf 882803389875388466) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1224996691971784716) (lf 105564055535644) (lf 909817290588504100) (lf 1224996691971784716)) (node (lf 94905178124558541550665754) (lf 105557411659804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555800609) (lf 8265069196502723313736) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138689183988937637950) (lf 122608834773062) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 107215269134388) (lf 7453367409167124955186) (lf 1269903)) (node (lf 1630279) (lf 109955995041832) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 7305649318299359805448) (lf 3440925) (lf 3440925))) (node (node (lf 10994520702000933650442) (lf 1135017070347386952) (lf 9002902924058358759484) (lf 10994520702000933650442)) (node (lf 1495254456089526284) (lf 1135002771930906670) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16175194349) (lf 828752497765449764) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 7231862344203410636812) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 3506557) (lf 9002758795676143108132) (lf 79791760605864921497911300)) (node (lf 11363464596172608782372) (lf 7600923328666862616592) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 51133398278219) (lf 9150566945342316298294) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599019) (lf 1004410481391730744) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 10939170856) (lf 6936777503711955402790) (lf 3691175955)) (node (lf 68723839311931) (lf 1008908577555300380) (lf 68723839311931) (lf 68723839311931)) (node (lf 843811) (lf 8043744299713359953998) (lf 843811) (lf 843811)) (node (lf 9445859000902036996286) (lf 1004423676739420234) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1581217) (lf 878307492667850806) (lf 1098976173398622258) (lf 1581217)) (node (lf 7896134315035445444742) (lf 900822184887795752) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605524254760) (lf 1098953083654496264) (lf 13282196226605524254760) (lf 13282196226605524254760)) (node (lf 3211559) (lf 7231889363602151653384) (lf 3211559) (lf 3211559))) (node (node (lf 1941675) (lf 1117010366271782998) (lf 8117459212916736180292) (lf 1941675)) (node (lf 16174932169) (lf 9298167915131978907694) (lf 16174932169) (lf 16174932169)) (node (lf 16443662547) (lf 122606553071652) (lf 16443662547) (lf 16443662547)) (node (lf 3539279) (lf 8707628891700623392780) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13624270987) (lf 107212047810576) (lf 8117369123332002562084) (lf 13624270987)) (node (lf 101717107957911) (lf 8265105194513416765456) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 9298140900131284402234) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68726792364093) (lf 1004411581171810364) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 123156241842216) (lf 7305793449980110340134) (lf 1269787)) (node (lf 516151) (lf 1117002666804314140) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 9150666042126304673878) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 120952655151192) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274414891845003001860) (lf 927843788759089210) (lf 8707746009480191049784) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 1008916274136809512) (lf 110514274869385) (lf 110514274869385)) (node (lf 1941613) (lf 1004406080392364044) (lf 1941613) (lf 1941613)) (node (lf 3227955) (lf 9002839845076273135624) (lf 3227955) (lf 3227955))) (node (node (lf 61026049810471) (lf 1135039060579942512) (lf 8117477228414757322822) (lf 61026049810471)) (node (lf 50033618214931) (lf 900825483422728244) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712114419) (lf 1004406082137194534) (lf 16712114419) (lf 16712114419)) (node (lf 3490139) (lf 8117396131735627300876) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3375457) (lf 7453331359479384997900) (lf 286725)) (node (lf 11745452199) (lf 864770297587531792) (lf 1062958370959065158) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 1080969471201902644) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980549861) (lf 1004413778718703654) (lf 16980549861) (lf 16980549861))) (node (node (lf 1155085) (lf 878307490117713936) (lf 7453313358275015016484) (lf 1155085)) (node (lf 100617327796375) (lf 8855419019271705673744) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 7600959383852160712768) (lf 6510321755) (lf 6510321755)) (node (lf 114852565098911132447113276) (lf 1099000917242314812) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 136347495456808) (lf 990883183661350950) (lf 12550627467)) (node (lf 1564847) (lf 981902372551442460) (lf 1564847) (lf 1564847)) (node (lf 958565) (lf 9298276025712291807322) (lf 958565) (lf 958565)) (node (lf 17248821441) (lf 129757338239064) (lf 17248821441) (lf 17248821441))) (node (node (lf 25841275035655) (lf 1116999922454822970) (lf 8707755016679445807160) (lf 25841275035655)) (node (lf 6107553867) (lf 981897974504865832) (lf 6107553867) (lf 6107553867)) (node (lf 16175177963) (lf 891817738975625228) (lf 16175177963) (lf 16175177963)) (node (lf 3424565) (lf 8117414143935113560072) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 8117459182130410602508) (lf 2483101701)) (node (lf 32439284441139) (lf 1080943082922639376) (lf 1099008059235991640) (lf 32439284441139)) (node (lf 134155184259268) (lf 1008923970718318644) (lf 134155184259268) (lf 134155184259268)) (node (lf 9150697582724241866934) (lf 1004411579963850794) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 10939072540) (lf 7748515306650433257508) (lf 13892722831)) (node (lf 66524279119913) (lf 138546786926620) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 9298122889031309770816) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 1062957277017636932) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 1008901984982138926) (lf 7748461271151486107698) (lf 221199)) (node (lf 581699) (lf 864786790262095912) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 860280996443275272) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7453115184498247565320) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 1135014321366990912) (lf 7305793462074738245692) (lf 2751782949)) (node (lf 5033730061) (lf 1117024657037197352) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 1098983321835044876) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 9002920909869565952008) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 9003074034455920082956) (lf 11208417415)) (node (lf 1089973376620322978) (lf 1080943082922737680) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 7379562420672666271798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 1004418177570586674) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 9731940489) (lf 117660831105052) (lf 990882084149723172) (lf 9731940489)) (node (lf 138001394393243) (lf 123151745187868) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450662432) (lf 9150548940839411433544) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 1062972120894373958) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 123156241842228) (lf 9002893911361545863218) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 131948911951912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584145449) (lf 945830694914506760) (lf 7584145449) (lf 7584145449)) (node (lf 3408159) (lf 9002749773083725561864) (lf 3408159) (lf 3408159))) (node (node (lf 11745452171) (lf 1080977171206242382) (lf 9002920938456868274236) (lf 11745452171)) (node (lf 12322920488879339946054) (lf 9150449847353957941294) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105585) (lf 882795693293994020) (lf 2105585) (lf 2105585)) (node (lf 3162443) (lf 8117306059743079727116) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13490069641) (lf 3441023) (lf 7453250307880231714852) (lf 13490069641)) (node (lf 1499191) (lf 9298023783451228373008) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 8043645209526441345082) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 122607895248952) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 105557411561507) (lf 7231952430489609371686) (lf 12282159239)) (node (lf 68723839311925) (lf 927847081589604380) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 9150593980134220103758) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1098989367538212938) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 981891933365026870) (lf 7453331383668640809016) (lf 319523)) (node (lf 48933166964805) (lf 900825483422728232) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181262891) (lf 860278797688422412) (lf 7181262891) (lf 7181262891)) (node (lf 3162411) (lf 801715506368626696) (lf 3162411) (lf 3162411))) (node (node (lf 1351821) (lf 1080983768276009050) (lf 8117477227315245695044) (lf 1351821)) (node (lf 16175079625) (lf 864791188308672564) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 1062939679261450276) (lf 16846315699) (lf 16846315699)) (node (lf 3293523) (lf 7305712370893166362636) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 548871) (lf 3490145) (lf 8707709956493916209164) (lf 548871)) (node (lf 16040452239) (lf 1080943082922541072) (lf 8707809069770579001418) (lf 16040452239)) (node (lf 16309248211) (lf 963880277192015924) (lf 16309248211) (lf 16309248211)) (node (lf 8121147447) (lf 990896932522786854) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946296333) (lf 963859940119330832) (lf 8707691955289546227748) (lf 1946296333)) (node (lf 9076653869361651925142) (lf 95660598951964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 8855337980866691924032) (lf 6241869853) (lf 6241869853)) (node (lf 139105067245757) (lf 909834889686761540) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537051025421) (lf 138546787147816) (lf 7453313361573549899818) (lf 33537051025421)) (node (lf 11806208975238779568160) (lf 1135024762163740700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1062970465587028060) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 927848738507571264) (lf 8117477220718175928376) (lf 88859811120682653817520134)) (node (lf 99740291233317385788735498) (lf 1135020364117164072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 909804096918732812) (lf 16980517101) (lf 16980517101)) (node (lf 3473719) (lf 7453367386077380771848) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 909804096448970764) (lf 4630814725)) (node (lf 32439284424723) (lf 7084333429808762830864) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587159) (lf 1008926169741606964) (lf 48934106587159) (lf 48934106587159)) (node (lf 8658034805) (lf 1098971775352168490) (lf 8658034805) (lf 8658034805))) (node (node (lf 13892706439) (lf 107214061027356) (lf 9002893903664964468772) (lf 13892706439)) (node (lf 16711622839) (lf 900815587817930780) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 8855446067257749012544) (lf 778319) (lf 778319)) (node (lf 9335178535360133824700) (lf 1098986069003329604) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572614215221262) (lf 1116999921649516590) (lf 9002839868166017318962) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 1008901980485435432) (lf 1630403) (lf 1630403)) (node (lf 843815) (lf 860288693024784392) (lf 843815) (lf 843815)) (node (lf 3375377) (lf 9002641686692668473352) (lf 3375377) (lf 3375377))) (node (node (lf 31338833158153) (lf 981894683016511560) (lf 8117450201319434911804) (lf 31338833158153)) (node (lf 7315628101) (lf 837765192095268910) (lf 7315628101) (lf 7315628101)) (node (lf 16040911023) (lf 747687704472633380) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 8707854069482969071624) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1122313) (lf 3449251) (lf 6936723459416915230756) (lf 1122313)) (node (lf 33538661834789) (lf 7379517363785671557136) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526963769417) (lf 9298023804341949300790) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389615731) (lf 1098983324385181746) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319057) (lf 123158389325852) (lf 9003001990056021557284) (lf 1319057)) (node (lf 9224227824150620029098) (lf 864791188308672540) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 9298140907827865796680) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056383) (lf 945866978798223434) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 136350381572148) (lf 9002902918560800620594) (lf 2214830097)) (node (lf 113812943986823) (lf 900819985864507432) (lf 113812943986823) (lf 113812943986823)) (node (lf 7583899689) (lf 990896930509520904) (lf 7583899689) (lf 7583899689)) (node (lf 3178789) (lf 6936723444023752441864) (lf 3178789) (lf 3178789))) (node (node (lf 15771984011) (lf 1135020368882270286) (lf 1098981670956761148) (lf 15771984011)) (node (lf 16040714443) (lf 9150485876150976970798) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 909832139095752740) (lf 7852679251) (lf 7852679251)) (node (lf 3391821) (lf 6789149493632830849036) (lf 3391821) (lf 3391821)))) (node (node (node (lf 5033271307) (lf 131952334995523) (lf 9002776810074652622884) (lf 5033271307)) (node (lf 65424767508503) (lf 8265042144118633463824) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733373595) (lf 9298023806540972556346) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 1098983324787834936) (lf 2072701) (lf 2072701))) (node (node (lf 1515671) (lf 109955994943523) (lf 8707691956389057855526) (lf 1515671)) (node (lf 139101174472891) (lf 1080969471201902620) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 8265123247394833252438) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 990907373118521426) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368227) (lf 1116992774085738550) (lf 8707709980683172020280) (lf 1368227)) (node (lf 48933166964745) (lf 1008911876090232872) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726059) (lf 1004396184787566604) (lf 15906726059) (lf 15906726059)) (node (lf 3309867) (lf 6936804508817045258248) (lf 3309867) (lf 3309867))) (node (node (lf 1941645) (lf 1080987068958376032) (lf 8707809066472044118084) (lf 1941645)) (node (lf 131956429406408) (lf 864793387331960884) (lf 131956429406408) (lf 131956429406408)) (node (lf 68727597867123) (lf 1099000915631702052) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211609) (lf 9002812825677532119052) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 7748515293456293724172) (lf 77978150488493595035746308)) (node (lf 1974447) (lf 79168327188496) (lf 1098989367538155594) (lf 1974447)) (node (lf 1810643) (lf 1117002666804314164) (lf 1810643) (lf 1810643)) (node (lf 16712130791) (lf 1098983323579875366) (lf 16712130791) (lf 16712130791))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 7453331372673524531236) (lf 1171471)) (node (lf 35737953558581) (lf 105557411561500) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 8265069192104676802624) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224719069) (lf 945863686705791044) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10478164982626875817996) (lf 819750800632234030) (lf 882798991359115306) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 1135026961187029020) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 107764958093380) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 1099008066416705644) (lf 3293443) (lf 3293443))) (node (node (lf 127005875298439) (lf 981891934036115520) (lf 8117513249515194957880) (lf 127005875298439)) (node (lf 129207314768011) (lf 1135024762163740712) (lf 129207314768011) (lf 129207314768011)) (node (lf 7584211051) (lf 105012756414476) (lf 7584211051) (lf 7584211051)) (node (lf 3391803) (lf 9002893888271801679880) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 8117513225325939146764) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 9150368766067990708240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 1117015860944044084) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 1004406082942500914) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 18143082815497) (lf 107214597963804) (lf 8117459195324550135844) (lf 18143082815497)) (node (lf 33539064487979) (lf 1135002771930857500) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 9298239982621621616704) (lf 1827023) (lf 1827023)) (node (lf 1007735) (lf 945864779774967878) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 100060054863924) (lf 8117414167024857743410) (lf 1564833)) (node (lf 11953940559313576148996) (lf 100059182432296) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 882780300131205128) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 6789140484234552836104) (lf 3522833) (lf 3522833))) (node (node (lf 10920724715757726105608) (lf 1080973874818842696) (lf 891816086218522684) (lf 10920724715757726105608)) (node (lf 1495254456089526340) (lf 1008901980485484590) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584211053) (lf 860285396368900132) (lf 7584211053) (lf 7584211053)) (node (lf 3293509) (lf 6567779557548658819084) (lf 3293509) (lf 3293509)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 747687704002871332) (lf 40134926016521)) (node (lf 64325524332597) (lf 8043618164838932889616) (lf 64325524332597) (lf 64325524332597)) (node (lf 1549304248486510664) (lf 8265105215404137693238) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 8255332411) (lf 1004406083345154104) (lf 8255332411) (lf 8255332411))) (node (node (lf 5570256915) (lf 138549404860444) (lf 6936741474914936373286) (lf 5570256915)) (node (lf 1548349) (lf 864793387331960860) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 9150666034429723279432) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 122609103208522) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 837769597188259894) (lf 8117513246216660074546) (lf 6509830161)) (node (lf 127007486173319) (lf 1116992771199516712) (lf 127007486173319) (lf 127007486173319)) (node (lf 13282160192310947151912) (lf 1062924286098661384) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3309861) (lf 8117315064743311228936) (lf 3309861) (lf 3309861))) (node (node (lf 1400997) (lf 1008923977362178134) (lf 7453376426261984362564) (lf 1400997)) (node (lf 16040714383) (lf 8855419035764380090414) (lf 16040714383) (lf 16040714383)) (node (lf 7718199347) (lf 1004418176631062564) (lf 7718199347) (lf 7718199347)) (node (lf 3408207) (lf 8707610877302113878028) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11476770955) (lf 783715955024183312) (lf 7305712384087305895972) (lf 11476770955)) (node (lf 93696104730989123407855638) (lf 7896134284241535614992) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855771) (lf 9298059835337991585850) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 882808887433527356) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1515657) (lf 117658683621416) (lf 8117414160427787976742) (lf 1515657)) (node (lf 1564735) (lf 981894675969933340) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 8855446079352376918102) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 1098993765584724050) (lf 17249050865) (lf 17249050865))) (node (node (lf 10773132748219717271556) (lf 864793393975787578) (lf 7748515317645549535288) (lf 10773132748219717271556)) (node (lf 4899512329) (lf 927851479636181032) (lf 4899512329) (lf 4899512329)) (node (lf 16846250155) (lf 1004403881369075724) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 828737104132898824) (lf 3506479) (lf 3506479))) (node (node (lf 1062952877562298508) (lf 1117024659922944112) (lf 1098986069003272260) (lf 1062952877562298508)) (node (lf 1080987069697294480) (lf 1080966172666970164) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936101522781798452) (lf 860288695038050342) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3359067) (lf 7453313345080875483148) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 9002893890470824935436) (lf 1335435)) (node (lf 1974417) (lf 900799095143464976) (lf 990907372917162066) (lf 1974417)) (node (lf 16443482309) (lf 1080977167783411764) (lf 16443482309) (lf 16443482309)) (node (lf 16577880247) (lf 882810541734133802) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 1116982327450206224) (lf 8707709969688055742500) (lf 5301739535)) (node (lf 66524816023607) (lf 119852807553052) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 8043744292016778559552) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 122608700555332) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020239958028) (lf 900827139535339566) (lf 6936804531906789441586) (lf 10478164998020239958028)) (node (lf 12953526433) (lf 1135039055815114780) (lf 12953526433) (lf 12953526433)) (node (lf 16443547845) (lf 738665112055087112) (lf 16443547845) (lf 16443547845)) (node (lf 3416479) (lf 6789032397843495747592) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981061849222) (lf 1080971125838446656) (lf 1098979471933505592) (lf 1035927981061849222)) (node (lf 1053962173196812426) (lf 1135026961187029032) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 1004423672578670604) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 9002902895471056437256) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 1062926485121859596) (lf 11208302727)) (node (lf 102266796662946) (lf 927820693310439440) (lf 102266796662946) (lf 102266796662946)) (node (lf 1108007568553951430) (lf 1135043453861691444) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283577) (lf 1004410480989077554) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1224996691971784712) (lf 107215269134364) (lf 8117477209723059650596) (lf 1224996691971784712)) (node (lf 103916399648939) (lf 109955995041820) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695256) (lf 9150512912042392404040) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 990900776048754758) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 109964249595956) (lf 7748515314347014651954) (lf 1564827)) (node (lf 47834058006599) (lf 113254932578344) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 909832137216704520) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 7453223270889304653832) (lf 3473693) (lf 3473693))) (node (node (lf 10994736881380318601250) (lf 963883583041880142) (lf 7748542341442337062972) (lf 10994736881380318601250)) (node (lf 1495254456089477132) (lf 6863008546213539004462) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 1974511) (lf 1004403882979688484) (lf 1974511) (lf 1974511)) (node (lf 3227975) (lf 7305649320498383061004) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205152082650513412) (lf 3539325) (lf 6789167521225479897124) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 8043645186436697161744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626206978123) (lf 9150666024534118629430) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 1004411580903374904) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 4496719912) (lf 7231925408891845099558) (lf 5838921751)) (node (lf 33539064504349) (lf 1080966172666970140) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 8855401038958056620110) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 1062960569982206015) (lf 2105473) (lf 2105473))) (node (node (lf 1843361) (lf 900819991971561526) (lf 9003001997752602951730) (lf 1843361)) (node (lf 8486430125394151096454) (lf 1008908577555300392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 1099000913752653832) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 7305676339897124077576) (lf 3227943) (lf 3227943))) (node (node (lf 11476967565) (lf 1117010368419266646) (lf 8707755023276515573828) (lf 11476967565)) (node (lf 13893181585) (lf 9150666020136072118318) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 990896932388569124) (lf 16443662515) (lf 16443662515)) (node (lf 3162451) (lf 9002776796880513089548) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11476885643) (lf 819744752043212816) (lf 9002812838871671652388) (lf 11476885643)) (node (lf 135802102669491) (lf 8855401004873196158992) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 9150593969139103825978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419804) (lf 1004418178241675324) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 123158389325864) (lf 7453367402570055188518) (lf 1946378259)) (node (lf 516143) (lf 1135017065582231580) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 9298239994716249522262) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 122610311200856) (lf 17249018081) (lf 17249018081))) (node (node (lf 10773348927598900822020) (lf 963877535123947578) (lf 9002893914660080746552) (lf 10773348927598900822020)) (node (lf 13490512009) (lf 1080973869248479272) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930667) (lf 882810539720867852) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277107) (lf 7231970428395444469768) (lf 3277107) (lf 3277107))) (node (node (lf 11142328850567594852390) (lf 1135043458626453624) (lf 8707773038774536716358) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 927847081589604404) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980549875) (lf 882810541465698342) (lf 16980549875) (lf 16980549875)) (node (lf 3539291) (lf 8707691942095406694412) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p38308 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0e07980ed02951ef62f3866b04891d1e31280eb08851c4609787f910b61d1a358c65f08fd015619880548acb03d4294c0ef029501562bc80830739002633482ce800f027c02980550012001c29481e70e220cb42b2833b03de009c1bd8425084207ac29590b921a24334358909e8acb009c281851b0a3e434429586330f86159485c47118a52079c014802724e91ac693992688a5300a401380250a523ef47e4832d0a360cec212837b1f963f147df85070c661596296926d24d114a69328029004a4972003c009013a0154029809f016a001c0f38565004e025403b80790a5214143e186b10a5a49a43dd87bd0e1a1c4441087690ab249c47ef46b1a16a41940f59271212a1d9c42986b08f870dec54c4763896e16c41ec45658052009c2b246b18a0a19e4319926a8d5f1abc35f86b08e4701e404a472182e6490238ec8210ab119d638e87628a8b20143e14007813a0154029809f0052009c01285451f7a001c7da8fd90e4213942828027004a19d438688211f8a18cc93585810ab9001e29780070eb61d84386871910421f0c9348fdc8a8b027493285448e3f218c41a471390a61f1a2a2c54502da00a4012901f0a4206022e6c70d0f7515162868029004a1c7c92b92710cf21512003c007000214bc0c645458ece1c34420882124bd0eee003800504a2418a095c7bb10a62082004c09d013e02d409381230052009c0128009000e000c93083bb0256025403b80790a8a17342b381c10ede1c643e5838f091e045c1df873f10761f422e6c1ef218115160f7906c8a5707bc864412ba4b20eec93080b5004e025403c812b0a53109486183a90842433a095c02724c20eec05a809500ee01e409585630ac2419a095c3bb016a025403c807724b2498404e8027000e000c095870d0ece070483383a9084241aa095c52b0cf2141402a80531042210483783bb016a025403b9261013a009c00380030c6614a428280b5077614ac33c882b0b06151404a807924b2498402a8053024e048c01380250012001c3b58713103204ac27188610b9e1c8c39c81170752106c85d452b877602d404a807724c2027402a8053024e048c0138025022a1ce439188610b9a158c938852b0c5f214c3b345cd83d64182295c007000614ac319812b10321c4c3b58529838241a2095c82b10421414315812b0b06155c2949250825718ac3178505025a04ac00480070b6e151435e85cd09c549661dd92610052009c92c927583de42b292cc0b5013a49841dd8027005201540298565812a49642b2807924e242943b3870d104221041d490ab24ea108c85752758a0a19e4837863321510eee930805500a6027c0148027004a00240008fbd065a0eec7e4851b06760dec2128fbf1f8a3f2c29683450c66141c936c7c30ab21c6441343bb804e009493080291f7a0154029809f07761c847ecc4251f951c862828027004a00a47de832d0012000419d837b08423efc7e28fc70a5a0d14319867724d90eee9308025004e00a47de851f1f96139428283bb1f6a0154029809f0cea1c3439086791fb249aa390c127024604547ec87430a561c844364675804e00940148fbd065a1eec9348fbf00960dec1af83cd08423f041d48fc68a571414096812b104249ac2ac86750ce214a429586bca4c3079c93052738c6619ec283926da4da1eea938c0070006158c0e0526f81ca052a936c70d24d72084420906e8fcb1c543f2526980120004933c52d0689498604e926124cb148c92d52638ab2208e3888822a4c305b40148025000e000c38f925724ba158c0e087670e1a208442081810a0a00940148521203e19e492fc02500520154029906f0c664062837c55909b217ca831c2b70ba208e23bfc7150efd1d7638887bc8777027402a8053013e02d401480270012001c00083bb0a5e06343ad87610e1a1c6441087c3068a1d747ee8565012a01dc0f7906d0a0a10942ac809500ee41bc7efc63320d13f760148027004a3ef47df832d06f60cec281851f0ab23f6e7e58fd98c663f123aec1e70a5e0004003818d0eb61c344108029004a1c7c0eb81e91fba14142ac84251fb618cc7ef471f83ae3f622b2c1db20c5134e3e4884b0fc50eee04e805500a600a4012800700060004297818d0eb61d74386871110421da40e084d30ac615942b385570ab21ba42dd88370e3e1f3c1dd525d83d2407292dc16d030149660f59092a4af0794801525590a61d6a3bec77d10961daa929c52f0ab14946096812b0cea19c435e524f81824936406924b90761cca924c0e90045491e0738022a48b03840115243813a02fa626c04b033d0c5617c831496af3134152829705462d5a626d243189a0a645b9524385360a9c5a652418bbe090a91fd23f22f60e9c8c7523f87560ec48ba523d81c603ea91dc6c50d860cbc19883d8a47348e48c883b322e948e61d683a722f948de1d991a8a46b468c12d908ca45f48bc80783b123a148be1d983af20193e6e1b4837706e63e6a839c16502f541c68389073245d3f8e7f18fbb04a64042839d0732142092c89c52338d8e1afc0e582d2a0e341c412b824904aa41fa839c24d04b241ca917d071245d48c601184fd048941c6918825104b641c2918d091049e44ba917d081223e094c8b8522d8d8e1b140218047029548ae915903f0762488a915c3b3075e40f2914c1590625) (ReplayFast.packedGroup 6 0x55c37784a90b3a0bfc04e82b5100e2034431883b0e8a1dcc430873310724aa410180bd017e16ec0dc852f006a01b401285630a0a070c3b7876b100a212c38b88190ebe005c271818f01ba184409786bd01fa193416952a98b3a0bfc04e8200a54f1b8c3298581091a1a14952c5bb10b2216c41b52a38dce0c4a950c4a90dde13120dfc1690ba20adc11a877d037d495e0f39256a53f14442b1816900da49440e0862f0e9d4a7619784b7096a0d8a94dc21100fa02c41ce529980e207023bdc8530ef54a5e94b81af0352414294bd0e7034a420a94ad2950a2a14448fd5295a15a1434857427785fa09da949c7190f6141a617c9068a5230cbc02280b106c54a3e0b7804b041a0672946c27b18994a2e03c839aa513218c3b952878952131408b928590124a0e42d873aa503039407d527f8e3e1f5293ec65d0cb6140293dc16f033949e603c839c989b05bc62652778aea0e741cc801f0cc6140293ac30103da0c8a939c127017949c60818468a4db16740c28202a4c301e41cf525d8cc6103c23f52598952056483484c524831ea4407c811101d444617e829d20d3056418b506781c6057415580faa0cb196408282bca0c7168436e4fdf89660c0c33586dc9057180c35547d18bd2090a3ddc53700720d1a3b3d0730eb70174393c7510e33215439343bb81920252123c3a724d905ee0bd8f770776091c8c687d102f63ddc8bc83770776091c8c683290a061d6c3ab87190f6e0cda3adc17b1eee1d6c84581b30776140c839475b82f63ddc1dd8247231a14748ce8523074a45e2325c6610db9191e32586c10c8d0eee014802724ba45e2123c24709d6139c1dd832723060f341ce470d8dee1a9a1ddc24702f63ddc28184eb09ce0eec8bc8523211606cc1ce90730e9e1c343dd9067079a0dc48c143bb848e05ec7bb837707761ebc38687bb09d6139c833839c8777140c19b424782f63ddc28180791ff600941239179064a0ddc19b817b1eee01e47fd80250a061edc38c87570776467428e908b09c306cc83943bb8f5e1c3440a87bb0ece05ec7bb824722f20ddc1928083222205a40359065233e158c920912920ce3f7a123c17b1eee01e47fd8025010644440b4801920ca467c28184eb09ca148c28d908b233a06cc2b190730e9e1c3440a83b52336104c8ca832b0b9e138c296918306f620aa0bdd065233e13b427584e909ca39940bd801900d60eec26c84df09c2173c2e89195225241a48bc85230a36422c8ce9259231a020c03c91111ff600ac831874f0e1a1d6c3b381c324c20ad48758247034e099c0c7803923060df41b0843b08720a4292cd0690fa245e2834c17b24b241a48cd5259a0ca467c1dd85cf082e4652920c4ed09d2070c15a8244a0d30ec41d19068877749048ce851d21160eec832919f0a0607b48b587150eae1c643db925924db07bc7fd5259a482467428d9179064a0eec28183a7231a1714066833706ca0da41f983cd230549060bd92592116148c9209178a4b315f483281750a4a1f44832817b233e140c8c680791ff600ac92c90eb24c21d9c386874f20c649441299128a4c305ec8c680832222158c0b2806b003213b427281c103f2067292cc17b00f23fec01580832222158c2be906502ea14940b280190a0613ac272852f034e41cc3a7870d102a138c193918306fa20aa0bcc16502f149460b2802b02fd05ee0bd92588e2b05940efc25b02fd05ee0bd83bb233a077c8b587150a4645e401681f11ff51c560bd908b00563fec1dd919d03be07ac8b543bb8a3a146c845802f22f1077e0ef911102f601048c1852d007e43ac01883bb2116148c8bc802d03ce3fea1ddc5630006059c832919f0a0613b427481a704b605e43a7870d0eb61d9c3bd818f03860eec13382b5048e44a20efc17b007e43ac0b39065233e140c0ef908b034e00bc12d91790a36467438a817883bf05ec2919179005a077c7fd417ba4a200fc875926122f205ec845851d233a079c934c3b31ff51ece3d9882d909620b20bdc03f21d6059c281817aa4c3059c2818523211605ee0d3817aa4a301048c1926122f2494492ec523211549460188041230649848bc851b233a1d3c38688150eb600fc87581670a5a0c9c832919f0a0613b427481a7031e099c92e91110ac6494427152618eae1c643db83270a060da419b525d8082460c296874f0e1a00c43dd83270e2a467428d81e322f23fec1b4834507820e9c02a918c8e2b01048c1852d007e43ac3a7870d0eb600c40b381a7031e099c3aa8715108a41948cf850324ba497c0ec916aa4bf096c33c85f6a4bb467c27684e924a317441219128a0cb14648ce906524a21484845851f22f200bc2819073034e06cc8758f77007e496627684eb0045494628f91790a324674920c3a5076641a68c680791ff5419e1e083cd230614b401b8344a0cb1d5c38c87b70a3e45e483283a523194196290908b0a3e45e401783250a0613ac272833706ca0da41bb91831eee0f34020835ea0c7059428184ed09d613a42728e651cce41cc0bf81b3034e096c7bb90eb048a090c8b5803f050e06741608023015203cc0a54fdf844a05ac28184ed09d6139473285d109c614b4297918321d6012c1b1819f1fbb1894075828e9fb30334034482b879a0d7a3e8c51b233a10841d4919a8f8f1f1c429874e8f9700b40b4851702f5)) (q (ReplayFast.packedGroup 6 0x17d42a3883309c54aee18c8c1718120b5c61f8acb258e4aea96ac34b08894b1e2429314a5770a5461f86e7258e057c95d52cf8ca6213a963c295187e1b9c81992bba22230da958c09f017d4a8e372849709854a6e41c85baa067133c24e83db07ce308461d859b20654a662f48244a50f1a0c286868481bb0c0c06e527786624b8a938c16925b941be283906e833b05bc0ce526b86e24b3a933c16f25b5497e0a99286837f09440df525986624a6a921c50724d548c60b7930ca453145492f511185f24962831c173246121b625892fa90d712cc97a4869875a4ac2433c0292575218e32e906290b70bfc9634859860e4b5242ac2f92545214e2b39298909f12ac938484b864e499a38ac5150e2920ee379911090570cc493b48118c2e1902402c6f5105508ce0b5823282ef05940bb431785f20c5a100c2ff0401070e0b481c2838305a40e0438f86520e3a3fec1552485131625484c486830c9c1a04347864e0d1a13cc2fd04f1063e0b3818e831b059c0c6420385fe080a13ac2fd04e9081617f820483ff0bfc0ff417d82ca05f20dec169037905fe0b2817e847705ac11d423982d608e211ac16b04691eb617c922886270be4189431185f20c42187c2f9061d101e195840686870c9c1a14345864e0d121a4c3270691100e1958402880b0cac202446589561192234c4ab08d10f2625783c88e8b1eb43a247ab8f5a1eaa3c9c7ad0f251de63d687788e6f1eb439b412f902204ba3a0c8110e811f4e40887d28fb720443ed479f90221ff239ac8110e69005e3cf80168eb31e7c3ac472b8f3e1caa38bc8050e2d1fce40287f28fcf20143f34839907620e23ecc83b0fb11dd641d87748f0f213c3c347eb909e1faa422c85b10b11fe642d87f88f9f216c3e7479790b61e5a3c2c85b0f09206e431881a8e37218c38d47f790c61fda3eac8630fa91e5643187948f13218c3c4483390662112400c83310011fc641987f08f93212c3e4472d90961cb23f7c8550fdd205642988148e17214c38547df90a61f7a35ec8690d79219643686bc90c3219435e481f90d61af240ec8670d79206e43086bc89c7206c2714817902e138a40ac81509c51d3640f84e28e972074271412f8e9604ba3a4c749025d1d163a6812e8e371d1409740178e36005a38bc717002d1c3e38780168e171c2c00b473b82a612a4262880910b61cec97b5321879a0e820efc1650a1a077a15ec2fb0579119e2558466886f12b421b43c7895e0f1a1e5c4af079510261958408898712a426144bf895212fa260c4a909814c1e2599306a5df0c0c97746b189661ac2968c30125a14b7e25892dea5b305bc96c52b3896a4aca969c30325a54a362a0928ca63f055c95050698de641a2957c567255d4a2e198928a882317a420852618662498298ec51124a11ef60b987bca0cb0bec8325279866249e23ddc3270f754976259925c80130c0c0044211860e08421ecc4b707b10cee196833a88f712cc23d43a186620e821cdc33107350e661988398851b0c141464291860a0a42149c30505250b5618182d4859f0c0c16742cd86060b320cfc16f033d066e0b7819a834305bc0d0423f82e608fa121c17304854c6e1998410833305bc0cc4361865e0d82223c4b5088d111625a8444888712d4221428b860a0a2a147c305051d09060b98240848b05cc12241d582e207521b1c32f06c50d7e197835e86b70cbc1ad435d865e0d721cec33107390e7e198839e887f12d421f4441896a1102191c3010645133e25884ce890712cc241447f896611fa23ec4b308f912062598480a6070cbc98152fd855e4bf298cc52124b51d1e25a87468fa305cc3e84fdd860a3f7298bc75f07054c4621184212622417298ac491092e30cc61b84b325bd4a3e2a0928ea6234c44828419d89ca4c140ce531389e218223b2c84f0ec91e36427878c8303066c2728180a62300a4987c5f5066e1edc423530d80864c0493d530b82be03ea984c5850b161402983c1090d614c1601f804b07054c0e025854106c54c0605680a900450cde1928336a5ff13cc00e927aa5fb0c1430d80e3051d4bee25184cea467041c91952f982a20b6c97bc10102314bd608480a302954bce0a992f1902604643a1c7ad0e854bbe33082ce898f12a426345a18b46168428052ed860a038c14552eb90162136427884ca5d30e941d99034a5cf1b0436486a6a5cb1bdc2c786a8a5c70e0c1e68362a5c312c40af86f9099d0b4618182d0a5bf057c26752dd8ac601b427181c1103e1dc63cf8770a5b74b5c96cc03f033d4b5e29f853b0db94b560e282ce846f05ac11b52d38cc20b42831c6f720c54b4637d8322a59f14b401b92cd8ab24b2e02f92c9904e1ca640287288ee7056c07d471f8e3e1dca963c09d04050b4e18182d2a58b0c0c33082d2a5871b842f88682a58314242ac52bf8b5e16ac28052bd8856115a95cc16900da070a8edc38307a60d8a821c37706e2476a819cc3b18664a9c61f501ba0664ae480d83a520854ae681992b90746407295dc3770a120cda95cc3a9206740cc81883af20294ade36486bf0c914ad63718682a567039422152b187560e9c8fc52af82d201c40e147b7900a1eda956c131027603ea955c5210c11313628c86a10c1120661d783b11e591dae27784f10cd91d7e2a08c4c8e670c0438381630645184637d86ac81bb) (q (ReplayFast.packedGroup 6 0x1ea2604c09f01792eee2da822296934e3c19b4acb8b024eba2a3c547043e30ec2a38acb07d24ee2565cc370a8e2b2c0ac821b18111c7e2ce926d0e3e16ea565cc3b186e2b2c9dd8c090dde151c24a84c52222201c944821517762d242ce933b0356305c10183df014230829ddc21b0a8d4ee660b854f16914ede0a5828704211d269258748a76b1fe43eb53a98e0e133a9b4c33d009e0e0a9a9c6c10d921ab29a4c6f90cc21ab299fc3870faa0f2299bc61d0db94c961c393238b3e0f222f1c5e30db930fe2cf8200986715645fcc8230ea129263d4880f098d254e33482d2929f102c23f86c90885151e5248acb2752253c2e385c507c2308499b814f011e027c05e924b0f4e1cbc3ea85470b3e0f241c38c33043a30249af8c3f0cbe127c356494fa7522924565808f029e151c61d8bf9090a12642478c3f18661be432f86ad0d5615f428c85ff26462eec9d98c090de20c1c2be86f90962254c4a781dd0b122d24280935325ae16bc04b8210a6474ebc378933f18112fe69d48a491596023c9928c3f276a084c604814f0a8e2d24991873125064eb45fc8661038a0b4c07e8116a647053c9a4932326d14d4e96e859b18420f6c9a953b5a7524c9461f86f918762924565808f029e151c5dd809d017a1cc494193b518121bc49d693af17f215f433084a30d594ed69928c3f27524ece0b193b18df221b2992cc3b14922b2c047814f0dc616049d78bbb04263024174932526bd4ebe04e859d25b94eb608082db02354d7e174935ea7532924565808f029e30dc24a93ab1876087460486f3098a203410b93a8a7571254047814f0dde4c7c406924b017a049c92f53a99776492c9d3537b85c64dea9d3c09d01794e963688210a747125c37284c4a74320349258807251202742ce885b035a02fa9cfc2e926cd49be25a926ea73b1b9c9cdc3150d0a4e6642287a2a72f1f6c40f539582b24c529c9c40b25654cb6377932d263d4dbe378936ea723049c9b9538f8eb21ee29c6d2890e5d4e2e32c838708d14e269238290a70f02841e5536782a24d9a9c2c66b09054e0e07f8118a7032034093924b01794dfe2c685008127024c011537d8816120a9bdc101092e4bca9bcc0e3051d4d3e2cd934ea6ef027c1b883caa6eb02749b9c315269602f29b8c59d26dd4c969b787a30d724c929b7d35b26db20fc2dd464f8b021b8c24c81030ca60e1c342864f08d14d063428beb8e86217a2a3c54717d64d0461b533382364ccc05e536b8bfe1a9a9b4c057182d151e5f58c370a8e30240ac8c3f05ae2b2c9b3c49726294d960828468a6c7038c1485361807e49ea939c7410f2140ce99684c48a8f08742a34c2ba4e6046a5f5c2d70a8e1c0c819936126c630245a4870309620fb41f383e11492305c610805702aa027c05f872f24964a243ea87a7061e0c5414e81a30d6a2fac42d83c907960c145dd8387067e169c6198c2b0cbe189436e536385e64d8661f8b490a8e0fb452483e7182e0f84610809f1596015c16b8499029e023c05c873124964a0c3d3811b02022fe41768c0926bf1b9c18a52e38b360f224a8c54106c1253608184910ca3194c2344547a5c6151c61b9341063a1c222a3cb4918764b8c36f86f90e0e151a327c79f10b9151e6048c3f0b020b5c4a8894d159612649ad87a3108a1a2434286510c9e151a9a8c15326a14d76085866b09014b8e5a48c3b25c64d4a9adc15126b14b8e61d92e3186e4d6c61f934195960b5c0a9849526814d6e37782d70b02124c9ad84c502a62b2a9adc809101a211441c9356a5c730ec9718acb05ae4ce4524814f011e4c8c92587a726b230240b1886ca6b31bc418a53578d0a1ae42dd534b8e6a1ea2819cacb269630dc24a9032a6ab1bcc18a53538a9e305a819cacb269630dc0a9903305ae4d029a8d31f250a046a9a0d341262b1bcc98a534f813e0f229a6c11b250a1312991c3db264602f29a5c15f099e128c819483f8f5620fa9a3c161099d4d061798c08a673058443652c7807a01a2819cc3f15964b1c5659033187e2d2416b934118121b9c0a883150f52203c39a84c5186e4d1c99c8a492693023c060534780ae4cec524533987da4ce29a2c4c52687203c41e5341969240cc10e9338a67f058c267533d8faa1cba99dc21f2673153c61d5337842e2eea99ac59f04054cce925873ea65f1f943da52fb85da091294bc65308cd40ce60b92fb252e30fc3278acb206630dc3728497265d4cc60a180faa65f12a416b82ed0436084c10e8bf914922eec61d82fb02024c7c2ce880710361e542e982bca65b1a14995c84510114ca698f9327a49a02fa992c8450d0940ce60b903325f74bec60452e3987e4b8c5655033982e0b5c0b19032a647027c6105311a6220c4a94bd29718124bec60b5315862a4c463d4880f09894c363b8874ca5f730fc56592c70dce054416b83150f52203c97184c5186d4a5e0f29296a5e3206c403403d807600f40a552bb8e2e1d2a94bd2bb187e305c56592c725c630dc94b806725e22922927d24f263d4bd6097881ea5e3054c16b82ed043a2fe461d810125e24c7a94bcc3f15960574963906701f6038494b52e387b60f9c1f48c211876292404f859b011e1604371814f25bb02f42dd8737107d4a5e1098beb16922eec0cc818520b23cc42118421262241742899296a5b7144c98745478a0e) (ReplayFast.packedGroup 6 0x75469354a1a94a5282a55c02f294d52961818305060e5292a54c02f06d2529e5a4817c9a8b0c0c18283071a8a5284a52c24109e2066aa51c03700bd52867378305060e38ec7208db7293f0664017803f1a5251460d994829d930c0c1828e4128a23b22a4ac07703a952161e083449a8b52146a28d55a87a34d26a2cd451a9f50f46aa4d45874a34fca448d450ac652526a2c3a51a7e06842eb8d449a7f50f469f4d45860a0c1c0cc819b287a00642778d45073e11ac1d78d4ea9330da4a4c41a1874a0c940d0816b102e1d747378305060e06640cd943d006200642778d3b1a7e0e741b483c1109506867378305060e149c29681a1007e34eaa4bd43d1a755256a1e8d26a90b05ac7378303060a0c1ca4281b30332066c6e28dcb1bd63794018801909de149c192837703aa36cc2b183a51b9e0e741e0884b0eba525c40b54859cde5214a4a8e891b9652761bb949b805e52665a49072a92b524c6e28de5074a373c296832702d652246d98563292a1d2ca4bc5d71ba60ebc20a8ddea92b00a41b887b7066d5236014948ca9270dc401b9491804e51b2a47c027271d52361b8948b806e5202a44c303060e521e2bc808303a952167568ec91bd600bca41c377006e51b2a40c75728ff1ca402f547d804e094c0bb547b902a1d3c0bc547997f2155aa3bc5631029510e691943d288551d61a3840728e71f943e04c338a1630cc0bb54438daa05143638137060a0c0407d8425288551c6283863324d551be25780a1025d51b602f946b8e321d4483954698eae41caa33c3c1016a16d41f954658bae2052737c305060e150402581a09ccb399431c86351e11399673286331cdd49862b69260a8c7006404a5461982e0462a2fc3cd00a951762968340a8b701041b054598ada164aa2bc82d0b05000e001800503861df411c54558ef22192a28c5df0481513e16d8bfaa8930adca1fc56325711cb63968752a5830dd419b4abb957a2aec16e8acc9c2f18cc2a34e138d4a0bd2707c3710a5a382e01b83469bff1b1c36a86489bef0da429692c09b5b00bca044d678bae03642034d2386060c14a1f94491b5a382c36383050daa0c046b38e1704a62f9c59b8d231bee0aa46fdc6450a8d348e1828301289236b46b38e1704a61744a2782b301ee18a46918027288937ce41987549acf51246d6944f060a0c046b3824b1be637dc15980f70c52348c01381b320e60c1c18094509acf382ca2a8dfb03d607b46b38e1307660ed46ff841f1c1d5156182830117ce0c0c5f282db1571514ea2382b2a89f514c70b85150a26513aa29d4531b5a145c2128dfea8a749946ff850f03d2384aa27cdad24ca37fa705d44f01ee382c691544b8a2a1744a22c5f510921d640bf4e0ba89236b40138e0b0602512c3149445060e142c1bc81b302ee51463ab87510e52208c030855d177702d45dd544fa8961b1c36a86451bee51246d681b1288a1b1c09b944f168a108c267544fa8965114301842315222d2c24b8e0ea89b4934a085449a6325114a24544ba88a0c141808547056637dc14f82a11675512670b83050602511c2a382b30c6a37daa23c6c70daa19026f9d4411be6092c6fb80f71c160de46915445a88237cc1818305060251146d6824b04a6093c6fb8e171bf60acc30182f4a88b51046f986c7060a1b5418093191c2e09346fb94438c820acaa20c303060a08faa1fc23f1be550f61828307287700fc0cc54398b3a16eaa1bc2e710a950d617d8655103550cea198bfd05ba2fc2a19c2e105ce3192a18c2dd01be184c113829704ee21543c487a0a85f1bc49b9c15526e54e3e9c790728bc7179c2f1542d8c1e089c14d8274a85719543425429811e053c08d54278a3e0cea9ebc56f0b254c8e050932289c71f9427153a38912194c372815327460bac9eb542586e64b02393c05f0e4e05f2a11c10b0cd611faa10c6f50c0619129ecc6e527b1507e37f86448147028c0528022a83b4d2c18b541b8202195415e541985e24b12a0bc6230525505637284890989504e0ab8c08a823055c263540f8c26037c13c534189324d02a06c79710c1502e3ac874ca813145c19b532ba6561a229a0c2e32681501e2cd85baa80b105424154038c6618e48d254018a962eaa223c0eb088d4866306863aa3cf406c43491e7076648629ffd215207e0e9c8fa4b17892612542438b16a7fb102c21f522ba45647ca9e9c0df27a54fee11f9070a6ab05649aa53658cb24d9294dc4990b021b8c0a993a3253640ca565c14f0dc6023c5654c2b829e1cd43a08c2aa7f3023c0a793a327ef493405e53f5838a0b4a9f9c0df0c2604bc3c882768e931d2405e53f18816110a9f7c5190c114fb601a818ea7d7054c9d153e98ca61a129e5d3cb02314f9e249849916314f9636487bd051d4f8e3ec880ca7c3187c1225065844e41929efc22705794f760758444a7b7039422253d989864f5e99586828f271e4c4324bd3813e02745e950338dca40ca9eac333066211f29e9c61304ed4f4640384c4a79f1d143ee53cd97d6046a9e5c7410f394d0608086552682046a94dc80d0d724a6a9e4c4970e754f1e112828ea78b102c3a353c390461ec29e0c6cf0d594efe01e802283ff4a240ff53398df24ce29dec6e70b024dc29ddc7eb10154ee6262924d274d4cee3fc880898770aac3994c37862a308608d8c178e82)))) (q (q (ReplayFast.packedGroup 6 0x51d4a8983fb084d544e78985070d8a1b4c20d8ef10c823bfc319951306f20db46a994fb1d81544ea8784b5096e54442158ec1260653ec7088d53006a06b49665511896a12cc25b8cf3070e3382a3ad50f0002001401680251d4a354c20d94fb1de23bfc76085cf08560db4a3a550f896a12dc297852d268738449818ec08e8b4d0c2dd40b7816e1d12928c50b24a12f9622e8be4aa1b0ed41d98ea4aa171094a858edd074e3a92a85c42507560ec47495509874e3aaaa83cd5301ee39a2a82c4b3096e4a2aa81c5cd0fbe101c20284d9070e0d02a80c0390a6e0d12a7fc0cb07e153f6020929ca9f712d425b804106fa0d72a7cc381067553de25a84b3096e0e6427b931aa9eb079435654f388461aa2a78c4b3096e020c2bc83a0a9df177c12254ed878a0f0c97a54eb906617caa74c4b50966536aa73c4b5096612dc1ad835d09de00641d054e5828e04e403380fa987f028461f54e388a61fbc3d854e1953a0bac5cb540d8cb2503483254df8de20c42a6ec1590de6194c24482e7286e535e9cc868280c351ac03054d3889a113c5c841f38a12532c0f994d729ba0cdc3dc875929a6146492d54dd805e4c646b254d7a9ae4c64a6e8d7683e7366c36286d31b56190431981f2a9ab12d425985c90b9e4c6c6ca41f3a99614242a381f31bee209c3db8337005e53520f9c1f31afa096ca6a41f3a9ae35dc0f994dd9aca06cc07b8d1aa9b70ccc20854d98a3a496aa6bc1b129ab07a46b254d3a0e63592a68cd8b260635a2a67c4b3096e53362b68398a99712d425b836506ee0da468d8d8b272301041ae4df78a1212d425b8df71b164c0c6b4852f0ab20d941bb835d0082346a61bc499011e053c37182e9272230daa64c66b02160b4a9cdc6e70ca64e6a4a8c04b12a1531e37e86488c971bdc32554c586e61424a61c63903561562a60c03903191e063f38780a97f09ec11f54bd880e52ee0068346a8e751cc20154b98c661142a5bc65f08f552d62b6839ca96717cc2c08552a96315e41cf54af97f241caa56c52d06e200dc1a254a986e2481aa50c27b033d527e33086a8a7db14bc9f6474d8cea1d32a4ec52d06e21562a4cc27b0485111e3128446a92f139c27283cd06be525600c839ca8a300ac0138f229bd7072c08382cc8ef7036412782390ef605fa6efc1a70301374e6cb8dcf8a2e00bc6e78517005e06040d390729b9f1d5c3db8373066d346607b8d189b6f1bcc2624db38a2e00bc0bf477b8ef61d3a633c151186d2f9606c85d7081121463d5885095b72ebca4a8be48adf51046b094511b8236dc36786c7060a0c04a4b82511bd62b6c17082b7044e0b646d98c4f0ade108c3564adb9b8209446f586cf06061b1c09b813f060210742118dd308fe377c267949918fa1ab46e78c6705ca2b6aa4cc30306020b9c1758ad698fb31f4640848b15c5525e18194511b8251046db8d6103b636cc15b830517ca06041838baf292b061459c548f90a21eac18b54858dda0c5a6e7c45b0d3e49846ef845d1b9d51460f58d60a88711ac1cd41dfa45237cc0ef530d866e4b7699784069d9312b42034ec38b024b72759c6350be93a2606480689cf7032c04a456f86060c1c2b794949cdf1d640bc4d8d9ad652246c64e418a5a155a712c4e524b5372e15b8e1e9b0f13dc0ea4d2380da01bc70f94891d1d06860148337252601720c0cd23030206826adc5450e9535562e68d4f8f5e0cda6a2c567261a4aba0c0c16f060a0c1c0c041a1a886068469dc50b0a123712697c4ef0b25349e01394a28343348ca2181a09a3b0c0c1828240977716d42ab47278ada49e20d0c1a117761c9c6938d1d1b89349e6f594470a8e18cc6ec472783422eec7378d270e4e3a24192802f287a351469d47278e4e1b1c36a8d2f0c820c1418082b29a5f00bc19386c70daa190c2a3943d1a8a356c31a8d2e9a8b06cc0be87570f6e219a693c1a1177635546939451009e17b46a28bbb1cde0ddc6a78e251cde361c0f68e7a9b0f0c0c15b838317e1353e0f194891b0e0e9c7594d279cde525c2f68d551a8a39bc1818305060e0da4a548d4f0332066ca1e801909de07541c18d27056e2fc26aace6f1d121c9e6aa81b3004e0dc401b87269a7f13dc3044bbb86060c04a208d3f1b8a38ec5dd824f1d5a390473a4d3fa88234fc6db8ec31b7634d469f8d1d9bb239bc6e5943d1a3a00dc01483690a5a3b243d7841d0b9a374c21583469d870c0c180824d049237ac7208dc09a7f34fc6a2824f1a9e07b47614ec99cde0cdc1ba90429d8700bc7378e7b06d20cdca47943d1a61353ea1e8d4e9c831a8417a4d4f836607b46984d45a88239bc7648d45036650f46944d45805e526269fd4410bda094c12c8e331a6b0c141809452834335140d09441177651042f68305060234d46db824d28a636ea69ad4411cde0c141838253293e39025ddcdc504a638ea0d0ce6f060e0c040d08e891b8a14b4a1e8d35006e0dc40d9802702fa1d5c3a88729104601745dd85568aab2fe42aa41a19a8a39bca5085d11a9e372c0d081b3293906867378ec3074a068469f8563291238926a7d4851bca353ca28c02f28a152161b4852d0ba205ac1928303060a0c1ca56943d1a3a00dc0cc819b003213bc0ea8db30ac60e943a58dcf0a8a52141ce54ad8ba20c0c1828307295206cc0cc819b287a068400c84ef0ac6) (ReplayFast.packedGroup 6 0x12d4259863929ab10ac67941f383e6360a716c22903de38b2a65c4b1096e17146fb54b38a360cea789c4b3096e01e41d04df781960fd24edc1e713b535be25884b729fd31f61b683691d3d276e63e848504521b1425884b50da6105c6ca8f131b4a14146fb82952966362c98c8dab29aa10846b78d830c82366c6b494cb0c6610ac92d89db19f2331c0ce85b92222084c65254b39e26369425b84b5260635a46b7c52f0a0a105c6ca832b0842108c6c18d9b1b56532c31994d51ade2084a3bc841296535be29781670a0a35ba6fbcf131b4a141420b8d95065635dca3b8d6902ce14bc0d584231b5618d4a6a84211b0637dc4108d6f902a35f42b08d6f29e23642a7ac561102951de6bb84171b2a121436284b1096a1b4c25b93031b164c643218dab0c6a51dc2108d831b36532c2158cc719f22e541c181b5019a2a04927c157249d51de98c8dab29aa18d425b84b52606362c7898da50a0a276e29684171b2a0cac25a84211b06366ca65842b0aa6276c41085cd0fbe117c40a4f1383e610846c14d7d82d21414a3b4c7d8d9a1b140f494f503d208a463e81e71b3e369433e81e51af931f61148c7c9c9b090c16a4c7d8d9a12c40a084b303ce075c0f28d9f05a635bc6be8c7d056e35cc725ce4b048934166828b1e9c5b07cc2128d82845308a4a678e2d1c56393478983b51bc53c4e21083b31b9139367168505045253c425984b724ca3c4c20b8e4d2a1a544c71183c31d3605a42b1832b102e49c43ae81f907360e6400c84ef253a3a341b6842b0f7649ec701457f8afe154aa89c3b31c5954361d984171d36173c2118eb0a57314bc2968edc9e2f19dc2f94f13a4ca5432726c3b31d3d38b671685090a0e3c5c7554e2d845238ac6f492b91dea53c47168f1329ce12cc25b83990abe4994755802d1a9e05a47264f17884a3c5a95ccdb51c9713a492d4e2b845254647158e4b29ce4ae4a7b8ef4a9cf12d425b852f0a5a544a95cd2b90a16059425984b71c9a157c1cc52b98056142c3a7907309c206c46ac80f71cd93936195862f102a4ae42eb85cf056a3934a778f169e270d94a738ec706da3c1a725ce2b045212cc25b94f707360e6400c84ef09ce4a742b1802b0a1605941da83b31c96109421094f91e26543c7788d530b9e0caca8dd40b09c1392e015850b02ca3a341e18e9b064e546c3a7907309c206c4725551b8ac618bc40a943f0bae173c15a8e3f29de3ac2682cd050916342a715c2292a3253c471683b5076638ac2108e22aa33533c1145509a7860cda725cd3901ee3972114c2291c96542421083b3075a3a4a0c6c52f006a06b40c655099dca1084a8444e18a161382a8bc50b20e5544e76393031c29494612c85469c9708a4725842124a20e9ca85c1e91ba149460f48dc89c97105c211802b0a1610849288eb11c961ee43ac9073036206cc73980f71abd4946015850b2a161084a898e4b0f721d64928825b04a607b471b55138a160594a8584211d263a6c1e18e3f0652175c12992510e9e20542b381dd1c45542e21086cd028253a421181e903ba07b4169950b02ca142c01595130e9e1d5c3db8e4b1d263ac474d83c31c460ca42e795158ace2052a89c02b0a1641cca8981b1034e39cca5f8e1a9c9712c425b83a7066e392c1b280cd07e1544e015850b20e649440d881a704b608fc72b827b1bf9542e6e483a71ba152f6297852d279f36c49818dcca61f0dcc9874e4b9da23a4c6a1832b10cd17d63858401102908a6725950b04520eac2fa4d159a2a18d43198e669a2b3c3431c8e728beb3ba468a85f50c663b5a68ac6c50da619022faced708363b442fa8c5d06f20db46a194fb1d69317625884b3199a334c2458afc8beb12c425a84b306f63ad42158cf3090e33e225ec4b5096e14bc2968e0726063ad225dd3cf079111863ed83c888bf137c26b94bc878b14241bb81b30ab10f0e25a84b70a5e14b41c6ce0326063a32114ce4b2a161b1425a86d3096e1904a898e931d623a7c31982290786380c1e2845d071a3a6c1b2836d1b6a3a34278835a878b380c0a384b50da612cc4f48427082238fc14980f718ba09a472e438d8a5e059c31985070652117474d8db5071a17242748817104615640d383c487873ac474f86330a0e0ca425a84b3096e4c0c746852d0786117474d8333082236d471f838d0b9213a40b58815108217d412983c5a4b637221e1c147096a1b4c25989e9084e10446da84f101ee0a3c96c42299d623a7c319806f0652345436986c50c8212c425a84a7096612dc69c802506f208a470193031d1a0e0c65f8cd3199a331c1e283c3097a12ec230845f086610c497a42299d3e0de475886330a0e12d425981670a5e06b401a85591042209492a870b10664fb42138333082236d471f85c9045217d2a89c3b11c9551d601b83690a1212c425b83f1016a068276ec4b5096e38349818ebc9c8b06cca514e1d81ee0e0a673c4b5096e386c9818ecc871b12c425b838d19ce122c5814db5896a12cc98d41e18a120c9425a84b30666104498d85c909d217cc2fa86770cf6496c6da816504a620547268e451c6e159c0f08e1c9b6b14241928dd11bd236e46e1816b102a159c0f08db49c97542c25a84b31dba3c4c28394752a263a94a8a8ef1066610447258eff263617441b9863309d24c3c129925b1bc5545676e950b1e26)) (q (ReplayFast.packedGroup 6 0x31f4716841d03c21c8413d95051ade1b4c36286491b6a375c6e894f108ba108c6f14db58c721424001802f036236c6a8494249adf366c7839505074a3b5a663c6d30d8a192463e8cc71b36377473381b1096212dca3a83f101923532663ccc70c7235bc6bb4cc7896a331c2158d6f1b291aee23386bb0e3535a674f81e318fa0cf411489db1b06372420e8e9b0856108c7528db11ad20e0a6d8c4b50966330422e95051d2535a674f86c5096a1b4c07b86491cba18e40d88b9498bb177c304445f863213ca0f0ce0d03c60db40f0845f1c0612d425984b7045235a420d95051c12381c2158cbb070e330222fc1e103c60db400186c50da6142470a89db1b62059422f8e09082e107470886411b6a317222fc32708560cdc3d785cd0fbe117c1a38815006e173c2eb8d251c36544c6fa4df98e364f426f8c4150c8107860f1836d1bf237f470185091be2385419b87af0f6a20cc0018417083a384470d8db503c1385601789db1b61381600083369be338246f881e3085637f47018509067a0e0c6fc8e0706da000c25884b701920e941fa8e150b6a52ec41085531c5a36d26fecdf91c0e078c36286d30836109470486411b6a10aca884df9aa0a37c61148d6889c7138c2034db59c3618cc7064c4d86320aca26ec1c5283110462a2875683c7078c4ed81f5896a12dc9e741e383ea34f40d9850b096a12cc0f18e5f0666104420e841b1d72339c76e838d04a64b320f1c2291bfa07d469e80270a160594001832b09ba339c2e78c4d2a36157c78981e31d6931361148dfd096a12dc98181ef09ba339c2e7832b045237f40fa8d3d004e142c0b280031c2a546c2af85611e26381a26ec32b09ba10941c644dd83ea34f4013886709ba1ee21c6c4b5096e0e32270c02709c113ce13d82b289bb1d6427043c3807e01a20fac4db078613bc0fa8dcd1c5637f47898eb50192381401f806907023a340f783a51d8d07d698c81f489b70dfca8c41f5878613d427984ef000612d425b8ce70a0e136c0fa930329f60104a8c8e0306ca0c9411489db1bfa36c47898165005e008c703833700ee1ebca8a8df089b712d425985cf0ba2397c2088eb883eb276c6e6816519ce141c1e184f109de000c0fa82291bfa36d47898e5f1d6a0cac40a81e38ace158471381e31d8d07d64208e050a0e0f0c27884db01ee3acc0fa44db84a6096475c949903e90f0ea7e83c3097b276c6e643c387863ae426e81f529fa12f412c825519ce39f42ef8425084631347468ec1075e3b1a25ec3c31d7213740fa81b10a160594a748e5f065653f400184bd1c4e136c7468e2b1bfa541475a8567084a339c2e7947a89b70f0c75c84dd03ea06c428594fd005e05f43a8882309b637f41d383b31d6a533c76344db87863ae426e81f50362142c00184b1096e03241fa83f10b6a0d942ab44bd845237f403b83ba878753f4702803f028e1b4c11280f7051e067a001c52f0a5a000c69e83c31d72136c07b81f48787149c297852d000634f4a7e89db297a12f426e81f528da09546738425084639f42ef83c32a1e31341d794e689bb53f46fc4003800606cc26e44db897a092c26e4003809e051c09c80fb25720de4296852f09a2276c00194bd004e4c3c673946909b61edc433842507854c3e4ed94bd004e539c95c84d109b2136c319938f10ce0f0c839875510663c5c987538f89a24e3a75cc4b5096e3ae2a36c4bd04b2137225ec52d0a5e12f476e5261836605f226ec9db297912f6296852f097a13746734df99c0a00fca5044bd884a0f0c25e852d0a5e13444ed94bd259a06cc07b8d3c897b14bc29692611cbe07d44ed94bd036208a46fe8edd09a2136496683c32a0a12f42128ce71bf2210442487df0eb205f4002840908ba4c3e210950ea59b00bc1b994a6a4c3276ca5e852f0a5a07d476e863909a2136420e841b19ce0f0c017930e9d73390c9818df49cbf12d425b8e0926063ae26fcc4d109b23aca69ec4b5096e34f49818d2489bb17b4296852f0d8a1b4c3208e171db907d625a84b71cbe4c0c6fc4003857e38b44ed82290966149c26e84db09a214bc29694bd19ce37f493084bd000638146fa929d00620104a8f8d25004e51f43a787570f6e078c6f880710e160364704841b066e0f0a001c4b5096e4c0c0f1852d1c86094c2599261097a136426b8e2700e207d473e82b70386000c317874f0e2937f625a84b729a10afe11484b5096e0afc297852d29a20afc2978e2d0a5a339c293950303c607d428586cd02820b4c11f827b1c0a37f494e825b00620104a8f8d2502f2349e0139480857f540c7168229057e36ac6938e1b034e142c07b8d5f004e38c601a946c9a4f12cc9308ee929d23be4195850b02ca060c13d81e319ce090c71884f10b92159c96c88151abe1c940d98d26857f540c71686c50da64b3413d824309e24b64320827b047e12dc25a93030d9a050415f82d303ea08a468d95251b150afe13d823f096e12d49818229057e078c6c595212a4b06cc01394711b354b36a81822901ee07bc9665523a4aa1c92a90cd4d2a3a34caa8fc1a703663492966c50b1ad2366c68d81a70c664b32a8ec25b1c2d540e4ed822903de3592a5ec4b5096e52f2626c6c50da6192462654bbaa061734a5d52cd804e00d49665519896a12dc9c85513828e1b4c39080f70521543639587c4a9e3) (q (ReplayFast.packedGroup 6 0x5e65fc8178840b0284102553f805654faad1d18306d245e2ad0c2df18d9319616f8c64ab3f072c042558980fe5622acec6ed0625566e5768c6905c632caaccd00b23820e9c8d6559785ba2b62acad25527b955aeab58c0718d60b7c57755938dd61bb46575591891632aa052c0a500991d9e0138766ab1f0dcc1bc8f7eab1b0bac65c558ba35a0ddc7c255898ae60752ac3c53906b555d62729574ab0b32dc57782e318d5560e579848b19591e1612e87850f45560690283711f512b8e16c82e505ce2b8aabdd57b136726ccac0844b135955eeabd89f2ab03113c4d9557f8dda1bc466b51dba3b614e41c1557d88922c32abdc9df089226ea4d9c9d7089a26ca644c44f08963222abcccb12aef1124652557589ce16caab9c6071b6955c60a882e52a9a305c08a556f85ca0b9c590556d85ca0b64570556baad62b2416d8bf6aad70b9416c8adeaad30b941738b1eaacf1604a0d55658ae20e72ab1c98b11820b9449f556180ea01cc0a5555f858208faaaec22727a533f65d18449172933166628cfd0892335a662c44f08963312aadc333065a109aaacc3771e51555e31a92249cbf05c40b98995297625da32cc4a90cb2397aaa4c6530922040caa45555892a497aaa9c185281d55463ed87a8aa9f006c1af554d82a20b94189554b89e213dc2d9554982322fae5f592c281cf0a3c14680e724f5551ea5a847a881b1034221463b8dc2054c31d554582de05cc146463b85d6125c2f8863b09854f2e9e782e302024f2a8e2c0270eb61382708c5ad1c21403e8e2900f236149a68ce926922f1550e199832f087d55060b983330bd21402a9fc51120e554f62068746aa77105c9595539854650da988c153140d1ade0ac82e5262118ee4058809109a211431d86b72585331e66384c0aa6f0ed480c5535820a54ce9da9324aa63194c08186832a5f2fac08c42778f1a09da8fdc5230a4247eaa06c4ab281954b637584c6aa5703ac149532b892e4fac175932aaa531b0c3688640a81b0bf4a0652f3a5e61312942c6eb174d331e9428cc6aa1b00dc707950d00b9549e17782448ec31d84a60479385fa184c3c9940eaa4b04c423f47198e321c3a988c495262154863799310aa371bbc26344bf8dde12fa821c49f09013e6e8218f9a80c3009c0305515a4723ffc7f983a51fed19f633e8679234519c6338881aaa2714dc1a45511804e13841b880370eb5543e017802b2039515e07582908ea7515c3a940b9a49a02e2a60c5372981540e0a882e910a953c63fc87a28243040c9e693e8823f51ac7d58f9d06ce3e5208ec11d0242047a7f6c2531fd953a624b93eb250a047a9e4c6e52791539e023819ea9a30eac86054c5a5320a4aa5ed0ad1f920e9c86054bb82160b52a32d465218242b41d190cca94f012c93d547b808e51eaa50c3af1f793e6e7cd8f90a9033e7c1b48f96a8fb0b0412247618ec215143dd547b8502067aa37d46f28f63cec1b38f3ca8f70dbc1ba90a2a8eb0eb41e4546982b251a2a37cf4121520dac85a546d867e10daa35c37106ee477aa34c6f314921eb2978c635244d196632c92f0a8cb519485583a9214951961d283af217d514697584c6a87b401c1d29002a84b509485283ad1f7950961d983a51f81403e1d3900ea83747ec90e83a7208d3ae60138eb88ef7175c3bd4d45865235129f9c4ad27e53ace2838eb29e2f143478b53718de24dc29bac15526e90676291819ca7930b849e45267a87a499a92cc30724b1397e0a98e5e9c1b055c70652618a164982a0ac02b20e5192e181864aa7db14bca62538b85fe51ba992c0a126490416082938aa74f05549d3531582ae4c52936c2ff24d94f760d693eca7a300bca2853cf85c6506a9afc15126bd219e0af9280864b0c94433485382d2214a3d6c6f30f594eb6036856303814b0628992c0a75311ac1cf538f8c4a4f729bbc60f04ed4c3e0e294c8879713149f183caa61b1bbc2c0932b27d54b762a8854b12014b36024835ca57314e41af5111808a052a789d3191a693ae60d2946b00b1374e6e98d7e9cfb050409f8e698bc60912733c16f065e150493e4e5f8916130a271c44b09c538ae16c82db158d389e16c82db1585386e11382609c2b166c04f87a90e6a1f6c9bb80be9c2316a42804e0d813a4fdc98f4e098de64442703c09f0b360f2a6fec16327510fde2da83f69beb0204237839e9b6b1b0c36586a69b631bd43204d6f82a604626b4c1572829331e0a9811a97cb05449d644e38dd648621c4c5cd102a0e24a5642378ba208da0f0c425096612dc6b482291c5a07846cd8f07074a4a2c76b41e183c210744ed82291ad214240f18c7d09c635cc6ca8d650bae0364215802f2619138e0f0841d03c631f471689db1ad21424193833d0006331c1c1950509c6059401783370f5e1ec43ef882301ee2f940d88e631cc238d4736856128c92f9620e8003284a18e42118e631cc238d45f28e6889c70c9c6dc8dd71bd237440b5842b0bae03642b084e2998f08a44ed81e318fa0c9c66380f71b6236e46eb8d6f0856175c06c92dc9b63142401783370f5e1ee43ef872b1c8a35246968d678856359a6b7c8671a4107860f18c7d1c5a276c1148d6903c21c8413d8d6f1b6a14240018d651aee00bc0d886391b6136d66b48e2d03c21c8413d95051b6a39b41d28e609b6b078c6b4822913b6) (ReplayFast.packedGroup 6 0x1142a5cc7570fe63a7425684a9297159be20b8eecacdb0cdc997966b8b9e12ac2568402acd31d3c83956678fbe1fb2b32c7f10f81517625784ad28b9598e0f48f14acc31fc4229565f83de36a2b2ec6192565596e0f78f1480c7018c3b95659804a0172a8dc74f09c14eee3e2875909c110dea8d93bb086d595e37f92deacab19e42868582ab130284ac4552182b25482b29c3050c361b729bfc58726fd52c604194b0aca3012cb284f5da22a0dc47ae5025a0320da48124feb9f8e094c7f556518a820d7ab27c621088959362f18240a88b1454a22564b9ece3d941b38f62ac9312642468ac48f0317942f086dc8bb7176c2ec86dc846f174406c82370f02101a99ac0a12669591e2cf818510b5575637995d4ac8b4a0c3d1830eac871bc4aeac1592ba9590630b86150a0156ce2c495b2a83b0554a0e4a318c4a28c2b1fc2af26c558f630c8640ac771214704541da83a02faa08c6ef2821523e37582a5291e138ab1cc6f50d4d58de2fd8db0ac6b1864222563386b6561cb18c53d0db956a6a1995a8ac5f1bfc267562d8a962d1ab15c16f042158a600d8068ac4f0554afe53a5a74a0a4ab12c04506b9588e0aa8314ab53324c16c8c76a85b037ca1655898b3e4c8cb118202a8ab12bc17f859f28aa080aaa7d41d0179531627a954ea8db166cafe542d8c1a1134a364fdd8b364db2544c17301c65622543c04100d1282e2ba8398825b197c0968a891416180c52bc6bf0d921912505c65f1416297c09682b1151104b632f8a0b14be087432f8a0b14be04b45434a51ab523f72518c0eb271e1d1ca5394c4825b1ba432f8a310b3a198452b82fb0c9a290c54282ab144629440c2860f285a1e3c3c68775103a04b49364a8582ba0bcc9684a0b94160c241114a0b8cbe28c45058a8914f31b24524c6031b61282e32f866114ae0bec32686ed2c4a29242428e09150a0f8453c8a0b2c4e0b6c18856258cbe0aa45114a498dda197c3308a5705f619345248a6d07ce0f745428a79095241a42cf962494931bb432f866114ae0bec35f864d14922a141f08a792c4e0c5c0a684ceac4f167c25796258f521e843ed881b270e1834307833d14f64e3c5284a498dda0564834844f149130fe61f93232c471f6c3bb536d8de24db41885621824e0f22904c3712411587e28d8592ac3b2d7454c82db16cd586e54b8b7505c62d6aacdc2dd163d3206640959aac2f1bbc3728cb6ac0b2e942488aa0abbf335464682e915f1564e2be95de881b187420651fb8dd2564a821c65f2085147628e91fa90db057c43653878b3e4e1a960c029258149860139260a8af1894a2b54a78a82529a2fac32b0be912ee25784ba8e3f0bfc38f53b7860e4eda8edd5d323b5311eb02961705420aa46234b7999fa2de2b0cd08b034e43aab0bcc51053a324295cc3d3257158560d881ab20ad584e0168fb889871bac26151f3a3e640f41d39212ac2306ac0d89058ac1f43c40d39090ac1b43b40d3908c887710ec98d560ba51249b26f9c34b271d17e66f985f8abd700fcaf55609810211d408655f9abf23eeaaf8c1a722051d160a8883e897f1bbc3a284be9eaf3d5c0d995f0ac0f14ec0cd53458dde4d142dd560596ce2e0414f8b4e907f20fcaec55e3abc62dc2887c5610ac6443ab01cb671c122df2b00c50b06e200dc0be55ff83563c6a7acc1b503563d627aacf55034e3d02af6d5ed1e8a069c7ac55ed836657b22d9c53907a616caac5d58f2b1557f641f9358abf70da4792483f907e575aafcd093074e425aafbd30729693d5e7ab81a71e854aee01c92baabeb069c78d55f3835a3ed2af8c1ad20b12d266d98517005e2d22af7c1ad20a557b60d6905a9e6357b47a68f3103563cda7a6c1b11e9957b60da81b3035a4132af5c53b24f53d360d38f4c986714bc0d38c328e9b173c3a655e9a0a206b479d4f49834e3d22af3c5cf0bed3d3eaf38f39034e3d3aaf3c1b3035a413aaf2cc891921578e5b082db15453ae601a8eb8abbb0b6caee54d396de2a8416d8b5e96f32e045be844b16f133f6a698cfc8eb706b40d9904882fb009c3ad817cabc3491407d55df8a1e4a529f1d3e3264557760808c66abb7040c2458d6eabb31bc418b42758c1e09d2aebc6f10b7557565249068a483056437984c724824d52ae9c32f065a0e0a640cc8105ba0ba456e4c8199020b6c58d552f8caa0404a978684aba31f3c40455cfa7e21292ae6d5cd05ba0ba457055cd96420b6c64255ab8da256aa62ec51918b9572e12182ceab930404ae3c48528515146375844b28a2138aac4c24309fa49129bbc13b02860214922534d8ae20f3c1cc45738db21b5c2b981d52b1201ec0a55217a6ee049415e51e989421a9a8f3c1572699406e82083ad242d21a680d91e710d20ed41d891e8820b53c4082446188c21ea29a6c08f092a4d32430ca6705d628ea3cbc22710c21e5c9e755c5893a37f2ae1c5812855570609984ceab7f0b7c1708af2ab7b458c8b783a522cd56ee3ba878eab730bac64048518be21b840aa82a5286e214490c55b78ad2164aadac159098d56ce2c88500ab63211433f46b78de61ada05cc0b9098956be24f86a6aa2700e4a8955ad85e61842509ca1305ce0ba45024a1394260b94525435586aa01325f5cbeb023556ae1e993daab534a643a355a7803e0252ad2c37120494dae36586c326d5))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec27792d71bea0e7426485c707820f441fc80b5019e03340a5922d1ec60dc401b94ad07fe1f143b7872b1d4a59640cc81b50502448265dce2907660eb489e8e812276060c65d876f07fe3d8c753c03f1fb10ffe2a2852d064e14141da83b31c52450c1d6913d004a00dca568e0f0782562402a839b221611ac0b4806d24e244fc1ff87169977060c1d683b31c5244f41da91431d1e3a9493d819b26c200c47b18ea11976442c2bc8df505a132ee71483b3075a44f4740913b295a1f143ac875d004a0dc4296832702de14141da914302d201b42b184e10e1e205c83a85c919763a9c223938f2635111e89f844707fe10046604ea78b920cc42358391227e14042e78521228d32ee1cd846b227e111c1ff8cba9d430eb41d98e29227a0f04ac480551d413a9671483b303f2081c750d3ad22153a5e1d683b31c5244f400c808324f6442c0fc93ac9d1f15d4236839e9d030f34b2842d1a90e07641684e7dacc21f0273ac07d07a20e6a72cc46d141538a672c83b51c5210841b6915a9c531094210915f22b614342bf841b22ad15fe215852d064e18cc2e78e29002600341a387c10b9a1d744198821102e15fc2f94e59875a0ed472c837b1ce9396672c8e491ceb10848a64e5988424542724d497067538ee2e794449c53173c296850d085618cc20387e10fbe208ca3b4e1f80323f62709c61b2c7d37669a580ba9ba7053c04793ae9b970bac2f886889b8b0b6c9ad411b82020b8c08d4121892204826cbc7012d1535860a9848b25424cec2334d17836654425fdcbfb1d02345c0f68f029a2f2fec7408d1703d6365a68bcd17076a3bea68bcdc51b2e0c041818bfb1d020bd43518f090d4a3c0c286866f1ac200540f28dd90056345c0bf87551066104caf38eea9a2f0c0c1828d169b8b2fec0f58e8095772aec57195bf15ad2fee6b0801508420c0c182823f1c923714784825105ae1b3c36383011df61aac33d8bfb18160b6c5664dc59ac2109400a4d7f9cde21226b0cd611e0607a46ec8d611e0635fc0f78d969aff5104724802f0a2e35fc74083a707623b4c77d94891c520adc3bd84171dd535fe6b08f0306060c041d88e131df535861d983a51b2e3b4c691c0791cf5345e129823f1c913106113911e978312d499b4bbf8dc63b0a091c4e90b2503069e48546817702ec09180c0975b1b9c081849118cd2c9604f942e95b7198430849378dc6570a46fc50906ee06823c1c2e10f05205693f93248e5b0aa4834470b830a02742ce885b271a02fa2eac2ad0ba7186c324430daaea56da185c6d12bd60a4217bcdd31ac109a6aa180a302950246015817f0e5a024211ac4ef073108ce273925a846313e42758592845f13941b041bb82e258aa0c5c7470ebd0626277839e830f4e3ca53945681ab0a9417385f104c10346291833a802b03446e2818106060c141838dcb002a035473a824f15b5035600a80d11b8a07640f581ed1c3e35fc753943f0c5e1d3c6ef953e802b372c0688dc506060c0406a8d7f00560054129824f1d5a39d40f68ea705ea1a8c1da8ea081ab076c0f58bbe802b372c1818307002a0adc70f948703ba076c7478ea7075a35fa00ac015030203446e281671cea07640f581ed1c3e35fc7538d23263a4a7c3a780d50316061446f870a81ab03446e281eb1afe07b4753931d0e9e076470f929f1a4606040b38305126e1c2c0c38b36802b0c1c182818101a237146e58167002a08bc1188bad01aa39d40ec81eb03da387c6bf8ea70376144498e874f102a062459b40d59b96036474b8301060a08bc5f386cf0d8e0b5c15b82dd1c3e2fb40ee841d0d510346a208e3b164a345c0c0830305ee0c141808f131cb209a40f38d7f03ca07a40eb8bc11cea3a9c70f8c4104925124185830d03fa07ec3b6877f046608d406a80d10baa174c97a4dcba88238ea592cf13164a510471d8bc183ca075c5dfcdcb1ce92c9672c8303060a0c1c1808bbf17820a745924d9f81c60c146cf4de381c60c143128d9f8dba0a4c1658e7c800300044ed8de29aa7059c95d4001896212dc00083ef06ca527400094791d4a12c425b838107ea354c05a93432389000628585b5293a367ca3c8ea50006155c41088290b9a1d6483984e10002354ca7d841b1d823bc41a3842b1dfd367e6cf84b1096e0d94a7f5479ad3216d4a8c8d5306ee145ca4e800328f21382b4ccd9f096212dc6fb55198a2e00bc6cf949d000641cc3a888232a32155c2da84b1096e03241fa551986ca0da4a8c8ec09b3f08a46cf5343896a12dc01a80372685541e2158e0ea93b06c40d99506a42f146ca2c4bf98a1606cc2708bf929391e0e14d82270caa17c490b87831c35485e3c48795242d4f6624b815327b15a5e04e87488c0b18142fe8500ad2b3c7479782531e315a4e24f86b082130424011569180fa0e729e6d3cd0d055a3e28c8592ad1b042c33582d0ad170ac40ae8322ad13217c3d58314a5ab186496a567b86621464b3d45dd8bb617742ec814508855a1e1588222982f305c1894483827a120a9c2c10b2709198e33186670a015a1628a867b04b6579a53eccf7043e29f2b36c5132cd95a0e10394a6ad0315ac2b6847aacff599cb35567d8eb21fd2b3dc56d0a0159e60f481ef1ac559de015871480e312bc25580710ace0e3ab3ac6fd2c7959ce37f963cace31fc441247f38fe6) (ReplayFast.packedGroup 6 0xff61d98e2900263d8c00b837f227614b48a0850506ca530c078912083f738a41d9801706ca004c7b191410a0a0dfc89d818b227e10ac29683b522860eb489e857d010e11bc0408df529620e6c27784e722160f041ee83df06821f142e6877110424eb40fc936121be530c89082230632496c0fb418b876638a400b80131ec60dfc89d852d22820d941da9143075a44f42358415228e18cc0c580811bea0e6c27b83c1263610a41a087c10fe2115a0c5ce2907660eb489e83b5228638fc00a846b1cea004c3e18f62802701ac00b83b31c52005471f83b522860eb489e804f002644fc2358e7507060f341cd8399010213dc21d814a802738a41d98013228e0ed42119142816f1c9402f401386560fec1d98e290a0a005c1b283ad227a173c009913b28be0f348a0910b0c66017486f852f035a35f438e405d83164c0a009c5cf002600dc296832b004a14141d683b31c5244f422d94b1221605a40368563102e1d2c3ae871707fa383a009ce29076600dc29685cf06560094282801706ca38e471e83ad227a0b4421a8013295a0f0402a910b02d201b42b18d7d24e21d2c392958903f64c8c38b81ad0fba035c05b805c8027173c19585050f8a1f042a287590fca1024009874b0ac6138465d910a85a351cc707406b876638a403582d121be012c01f8383002d0b461d98e29019e0ed48a184cb002e0d941d6913d080244ec1bf83cd1ec60fd401285050b6a0b42200c18300d600641d98e29019e0ed48a184cb026a005c1b283ad227a14dc8a0850508021f142e686751042530c890831f087a0f3c1ee822303f2084475694c0887b0fd41cd839d2aca16d42e3846b0abe111c89f44018f76540421583c1288644fa035ce290766005c0358f6306fe44ec20090df007214b4282914106ca10f41e083450b9a2084a6185b8887b38a41d9840121be005c0358f6306fe44ec8a080cf076a450c2658365075a44f402a83f5221616d42df85c70ac610f4223c52d0a0a005471f857f0856451c3dd85db0f7e173441688210b0639042a9866f034e18a49559074880338a41d980cf002e005471f83b522860eb489e8447080249ec1ee85c709de4b5c2368398888f38a41d9806b1ec6005c1bf913b0a5a14148a080cf076a450c26583651d4a1dbc3b485451046111c1e083f50b6a154c31c85b981f24482223c52d068210ac21ec417227d100621e81988353075c108406b9c520ecc1d6913d019e0ed48a184cb00d60fd41e6913b006e0f3c1e08025026a005c1b284012a021f1433a872b088e033c1b281a922420c7c11141a98352017a223c18303f20844a6081a51975100671483b3075a44f406783b52286132c03583f5079a44ec01b83c1002e0d9486f84010332067c75285270ede15141a244019c520ecc06783b52286132c03583f521be100421ec13324f6088c29f831f051d100671483b3075a44f41e6913b07823a943b78545295901ae012804f002e0d941d98e29002a38fc1da9143075a44f42da85bf07ba171c282806b22760b4486f9303262e18943a386dd08d6282a168c52f006a06b4046d2cb0aad01ae7149369002f0ecc71483b522860eb489e8505011a020c88581690ac60b448a08017099601ac89d832706da033c1f883f9078216d42008f63295a1f143df85cd0eba1d644168821102e13842c1855320ea17bc98c91468803005c067808d01d70064034406b89960f3406783f0802f38a41d983ad227a023403e80810032005471f83b52286052c00b913b079a4ae41ff835f087a13bc1cc846d0dba13242e383ee802f38a41d9801721be16e47b19141076a450c19e806b0c66451c20a913f08561002035c1ad004a141493540179c520ecc2dc8f63075a44f4046808100fa005471f814b03063a0489d862d20ea005c0da91211c4a51ea00bce29076616e47b183ad227a3a0489d803722820de4012801728fe1dba00bc3b31c520eb489e808d0106442c8a085b91ec63a0489d8037064e060c1bc8025010201f400a8e3f02960b442b18169003201ac2828ea11d4a3a5ca568b77033213c43e2875d072603ac98d8017088e205a316d3bb2a3652b43178ea08b7338a41d983ad227a023404080151c7e033496343ff879a4b32168c52f0a5a437c740913a811b38a41d983ff21be02347b181ad006a00941d6913d076a450c168910b0a5e141471c8e3d22820de4387884b0aae15642dc85b70c7218b402f87250c5e4954a1f93dd27a61e3440e88f30cae35f2425ce29076602347b1914106f20ffc86f81ad006a0094965470f9c520ecc0468f6322820ffc86f83ad227a1c3c20083cd0ec30fc410f83ee8e1f0ed41d98e29228645040468f63075a44f41ff90df08020f3424e839a88030ecc7148379035a009489d8e0f0f8a1caca51408d9c520ecc1da9143075a44f4066808d073612741f8408d876638a406683ad227a0ed48a183ff21be0f041e6913b0072105c4258761075a0ecc714913d076a450c237813b227e0ffc86f913b00720c9c168910b0ac601b429781670a0a1d7440b914108820db42158cc114d61004046870e909738a41d983ad227a0f4400a8e3f0f851d86425836d22810b46747857928be37d49d4913b05a244fc0fc914106da10ac3b08ead834e32ee0eb907487ff38a41d983ad227a3a0489d8183076a450c74780151c7e)) (q (ReplayFast.packedGroup 6 0x27499d84852686266c0ab913d131e0f744c589930982203492588bf011e02f289ec8872686266c0ab933b090a046c4d386f711da24742c7913d132e4c94a9a87d512f2201c33082f1098a1aa43758603134544f608d913ca6874cec08d84a3134d4cee9a185c526754d0e01080948237046c45f527f82ae02f2216c42d08cd47e60ab9151a7ee131280ac59d2689046e337811b126f1714118411b926e454408d901507ca267a08dc99b02a61b9424c88ed123a0cc4199898f098a201c40487d5250621149929323132e4e144bc811b075a442a8a8c9371336054c37284990cde008419683310666221c04a8869098a12944049385250645444bc5015926e266c0a986e5093219bc476891d065a0cbc198833315961604950888710120f7c422898b221625e49c284a524160da48fc493791da24741988333126e0b8c4bc9385202a263c1f0899f15960f8c4435015932e1264476891d070e54cc9674937926e267c1f0898f00420cb419883ed110e02540478869202a0e1c24e8996926f23b448e8acb110e24dc1f1898e926f23b448e8acb110e160424c832d06620ccc3278997270a25e449b885d0fb64e1c1f4898b06d20db48fa522da45a49fc46c48ed842a23b299dc32d066221a26a9c5611aa54cde141819ea63b0aac4b552cb82ae4d124bdc331066625ec9c289aea57706ccaf952b98afa16ea476c21311d949fe93f89f4a5570bcc357527f891627aa938d0cf20fa09348464feb9fd64112818c331066652da663c08f029e0cbc1988333092a479c8189037204e331c37586e5070e10ac4ff89eb13c618649fe526ba6f64faa916d22d0922125c4f2522d919e12244655157a5c64ed44275015865a0cbc1989021202a0f9c4c58367205d4546047811a9e070cbc781513d8942269a476c21711d9264e199844f0892268cb2e8992a0f7152c4d14efb865e0ccc6b4c0e5088123b64768ef1131e221c6b48efb20f6267c4d386e3065a0cc411885811f2a3e94a0383a7107a1cd405d507b9ad2221c196832f20f5442e171942a9df73bc419883331df6265c32f847b093e0fd277dcd69110e0cb41978efb20f7015c1c1898a9e131be44364efb933e3bc44c7809f1e1135a64cf88871de2263c04f804f1ad2269c77d89971e1322fc0a78387017e4cf49714eff8c06556a77dc3310666197c45f847b090a127c4cd808f249d35a6027899f1de2263c2cd809f095e0cbc19883330dc63bec4cb938512f20bec32a8eff1ad21af44d18f038c1618349ed89929dff492c05f814f117d3bee4cf8ef1131e1b8c2cd86531df635a441c85810b753bee4cf854d134535a6371804f1de2263c2cd84af066635a4b2e8efb13260abc4ae82fd0c261af2778c5b11de13bee37183332cba264c256804f0662166c77d899b09621efc95b86490b02594c305940712ba20d441c82fd286a1af44bc8653270a265a77dc09f02ae02fc925880d27d622fa6b4c33106661afc36186ff0dea3bc44cd89a7131e055c04f80bf2496203498f8d69090a11ec4cb4ef1865e0cc405883d88ec702c43b14eeb84b641ea770c58126893b66a1294bc9da70ba455d4ec195762b8ca274ead8d361a4436e4ea5879a52d2750c44f054a51a274bc2ab25d938e6083959e9c532a649e48b5c9c4b2d743c18b829ac3054c24592f29a7f0ecc1d38ee0874302041d04cbb8a7a1864a2d4c8387620e9c76c4c6f8a3219022b4c5690ad61b725f3c0a10b3e0f2a425d4c9094920b628b949a903b096412a91ce902f186ca1047e9ab0a1fa456f82e919051fa616d959a8fcf139c69f47bf8da21b0c32446018a16142428290ac8bf717ec30085008ed318d486545d58e02175238ec307015202040a5471785d631ba387c6fb293d19d629e861906c5195e30d82928c5b0cbc1a8953d0a0117be31990908b73287414f8a188a6f2dbc14f8b5288db145ca55446b8d3e516222bc69f2d1d111e30c8442887b0714108443b8ca6040c6b0443582a6122c2624401892a4d121fec2a117cd07ee302963c8317055ca96412b81c6539a035c6252a55005e0e6866905a9004e00b8365076638a41d6913d00263d8c1bf9141227614b40c5913f085610040358347068200341e0839908b604ac3f484048257005c1b28e290766004c7b1837f227614b48a0818b227e10ac035834102561dc4750406b9c520ecc09590df03f601ac00a8e3f075a44f41fe807d0296004c7b1803d0f8a1dc421a412b83f601ac1d98e29002a38fc1d6913d07fa01f40a5801700263d8c1bf913b2282062c89f842b06ca04aa1fec40103f638a41d9801700263d8c1bf913b2282062c89f842b0a5a01ac1b280151c7e0eb489e839d07820f441a0814b0b9a208421d83fd21bd10ee00b83651c520ecc0098f6306fe44ec2969141031644fc21583ad227a10041ce83c106821f143b881fb00d6005471f83d1029600f421acea501c60662200ce290766005c1b280131ec645041bf913b031644fc215852d075a44f427785792216100422d843521be4d840fc93ad0ede15143f38347001a101221ac3ad076638a489e8401072e0e4400b836500263d8c8a0837f22760ed48a180cd093a10f2200c3ad076638a489e84ef002a01ac0098f631c7e07ec00b837f227645040c5913f08560d9473a814b0802437c095c7bb02560ff2200c0e325b1) (q (ReplayFast.packedGroup 6 0x26fc7788923272a0ba416d89e312fe180c37a866125ca1aa44ec857d2029029e06a8efb08b6040c3eb8987090a272c053939505ca2142053c4850e3638ec172895912823b4c053887c9da70cbc19883d90da2508414a8e089c7712149ca4e1d865e0ccc802842b20111c6e04e84490de60be40a981030956121471d82e51c3a1c6c40384349c3b0cb41978333085e10cc70e4e3ba8c2588a4e5c6f302a61214abd89cb07be3bc4450892f011e4ee24c3c15311da046c4c38d972af624bc4e583df02ba0bfc4b3809d1c764b442524e3b852a0aac9f98970930f261c08d4a89811e38324c3cd9713bd259e6cb88a092b30ba417289548faf3bec06a8485078e27cc4eb87d70ff3365c08d47d7870e11943c4c2e5129111961978331066646d421591be878f054c08183c7023611946cb86bb13bd0f1e1c3815302061bcc26288070fee1e243ea83c68f131bcc0a992f305ca2452232c8ed0236365c49743c788d2119435c842b078d1aee1c382ff264a167c05087d709761fe421784648acf0e1c96740d59df6159c35d832d0662108c06a88c70896113446788c109460f9c46c823111a617c4ab340d58d76108c2b380d50f120c6427e8243065a0cc44ac86371c75256627e8243225e3b4c14d89628f1313f497d82ab061223b497f92ec81ab0b5c242811b054a1bb40a883130f4a1ea43c3874101aa3c0c4ac844b1f22266c4f545678d760b5c24283310666159c14a831902361e2415788d510da1ea43a092f91e06261c9c289e890db1eb4a81954d13e627fc36f886c8f130c6408d829505ae12143c488c702a259144acc33106664be4781897f270a274a3c4c11b05ae121419883330f124f4c45b8151061e1ea43a092f91e0625649c289668f13046c16b84850f221e243a087a10f5a3e445448f0311b21b9c1884f9185ae121434e886d0942233c4f28f0382a2040c08c4a898236266c4e989eb12ce4f4c3c487a12a06232a4ddc6530dce1a0a4cdc33106664e1417a45678d760b5c27e83310666266c1218245270a159c4ef861b13a6231c08184230c8a507c36f8d6113ad159e21189ba838701bc2b381c293770cb4198833313762a24215921120760e9c8f84a89865a0cbc198920120560e9c8f049bb865a0cbc19889bb151209648c08ff5074e45ca544c32d065e0cc485190b1074e3efa4ddc32d06620ccc21589bb04b2429c85d83a71f8526ee19683310666462c7fc83a722ed266e35d832f06662a244cd84231da609644dd4ed3865e0ccc8ac842b229d2a2635d832d0662108c54486a52a2a3b6412c8ec1a2aa3fbc1d3914695131aec4ef92fd12c60cb41988a8902360a5c71dd1211fc20e9c8924a8993c6231c24282ed043625fc448814f279526ee891842b224d266e197833320f210ac83b498b805638ea35dc423090a1aec48acefb12851aee16b84fd00420cc4199899b1166090c1228a89270a251435d844d0892151c4a482af0c36507a35dc915020612b4196832f066624fc4d189bb00ce21f40a7898b02321ce435d871b085e387670e91d8922b0be417f88ed122938761978333169242ca35dc7f7095a10ac21986ba9377040c98590671292046c4d3c6f31ac1268e196832f1c39266e199899b1346269c21589ba934f0cbc4d349bb969241e24d3cb4920ed268e4cd832f06620d9c8a483a71fcd266e196832f066644fc215913a8efb050436e428d8c360a3211cc0d9056e08e43be92ae8a570da48db43bb82ca14442b0940b02fd063e133818e803b0eec1b2852b019a14ac00e80689317027c4c5885192823bc448a43bb8a560cb419883331336109c07980f70776196442889a3134e128c968956300ce163c1fa8ef10445269e27584f906620ccc2c9821d134e046a428c32f066614ac19680ed088203dc079842709d613e419886a50b261704323927502360bd49c284a507ce0fb449f89bd135a26ec42888889c8b087408d49a7aac6267c9c283e70949268e19683312b31267e7698ec08cb34ffc32c91e5075a40624cdc32d0662108c1dd88f5a3e623d48f283ab20310eee29580210775265e97096570c11264e8948253233d263e3de847a93170274050887d07be25024bcd3a101b919661d2865892bb42f41d38fc491eb0e8c1d8902e8cb30ecc817452b865a0cbc7cd95d3065a221c2958f9111ea42a2295c659110e14aa47ac1b311e9196632c893d836620b248ec7b90e56391245fc51720e5221e275925a8a570cb419890a9217a0e9c1d2852b1f89196619683311f223e841d283a71f5607bc794459585e6365a25fc6c90d51046e89e899b117e054c4c5899311da247424a84c1100e1f549a18997264a263c08d888707ca267c83d898a8237046c4d3865912f20bc4443832f227a266c4c58993117e054c24a84c1100e1f54476891d2686265c992898f014e0cc41ec83e5133e1b2c2ca923b0c061aa42be84be8cb3221c197913d1336262c4c988bf02a6125426088070faa23b448e9343132e4c944c780a706620f6449e83e5133e1bbc2ca879505fe13f415a865905be0914781906513464bf44ae534382364d0c4d3533b890e54d24c5c88713160f7c08d89a72676265c9a1c4a120614cee89e898f133623b448e8487070e4c943eb87d50ff2201c45f884f0d6610d289ec88702364ce44d3488791da088c476891d110e) (ReplayFast.packedGroup 6 0x354214957b065e1a9434d810f2d16233c3c4811a878f0354197857d07da10a422483c72af610cc352869b021e5a2cab144339182054c24289bd094a1b942fc845b2a5e25ea1e3c0d5065e0fb427584f90ce6164c352810f0866035419784eb09f219cc2c986a5021e1a7c224844b0852029c24284a1078e1d0c04784df049e09447e5474392ce046c172887c878f086c1ef811b05ca25041e389448ce703542e2832e8bf30b5c17487f885f30be417f88ed1251119e19f938688cb166c2ce89c51de224a21f6c0d507da0f9c2518231065f0cb4197833308ca1d0c2fc83ad10e6405a232c32f06661dec33983a7207210ac81443ed81aa11941f687ff014e12141968331094612741188ed908ce0f8c42889af137a26dc3eb89a890a30cb419788510e8617e41d6893f10e710ac80945f9865a0cbc19883330bf11d0e1d983a50e85214619786730ef60e9c1b390288ef70cb4197833323de10ac8ef4467865a08c42568225111222741f988a5112a113477885810dc6040c32988a110f2543c97e82ff0b3a2204309881b103e215c3cf93e92216119c285877a87db0cb4197833107c20fb4444888d067e127444a838712291ffe3ff83ed10e51ffe251823111b2234c439849d0b020f8c4658673070e2312232c0d510a212743ff88c507c2128c23282d7119602d41f98ef111b2234c457859d254d1ffe42880d5065a0cbc04784a3123e24fc21587fe927f0cb4197833320460d9c80b491f935226f477883e1123e2b2c4db4851893a035442888cb070e0cb4197833111820cfc48ac37323ad2146196832f011e1d0c1c389af067e1ffe1b990128faf0e1c2c086728e870cbc1988333204210ac81640d59df6035416b87d70e86277c3ff957b118e275c4f186e1090a0cc41998153122a4e144bf81010caa479c44883eb206616044ec47ff93c61b8416b8485093a231c4e9865302061ffc448814f011e4f342f889428fff278c1f689d90c9e0f8c4df474381aa1f5c4f182d7090a24fc4eb849d118e274c4288103137e0e1c32792cf13b21ffc1f687432852224249fc0a701aa1f5c49f811b02b2278c16b82251286266c4e98959049a50dc3d488c70e82576a4acc9d313c6537497e829712c524fe4a1822525fa258c11382ed12fd1f5e16b84850946128446389d713a6054c08192f30de60bcc08d40d581aa277c49f89e309461f5c37589d6927f035446380a7044a19bc4ef84fd09d60cb419889430c120bac2f88fe3236624ce1d391c6922b275c48a89d28faf035446384a313ae1f5cabd40d5918e029c2428d97023603544f184a313ae4e54172894281ab08944a180d525fa258a06ac2e906620ccc113829712fe540c9c287a913a61d0478140a79df6029c46380d5014e11940878433890a233c22588d51b2e0f9408d88d902b21bd42508603119622cc16c843311760e1c33088c50d524b94778857d11a640544574673865e0cc4199867288cb128c24e8465119519ce907842b23fd119646c8653021e12b419883e511aa113430686e111820f9c46982310b020fa41ed8873118a027c2cd838725c63b7c9cb43e59b2e046c17388b2814f029c232844d0ce624cc25183e5137a0bac49f493392660f961f28464926719cc0538465089a24cc26f808f07d221f2499c2e505d623b41f483db090a128c24e8933114a273c4f5814f02061aea339c0a708ca113422584ad1df60354242832f066626cc38d8103021e044426f82e50ce623b408d842b085e24a410d8d851132053cb4b411182060444047889907be08544e286bb125111960538efb01aa11944d989d70dd6256248ac9e302a6552448a495993ae054c242833106661f5c4f184a5270a4f2c4bf47d78fae224403395d28faf12844e98103090a023c92f446588ca128c4f1446588ca22441f689d907d2152c4d6446588ca27645658c3711da248a232c46505d23912232c08f065a0cbc802900307ce0d9c4d640a79df6035419880a708ca128c24e89e313a61f5c42889bf070e193c80389d9011e0fb444848519de20f8c1f0892311222b2c4ec47d785d6250a232c3e5014e0354251895911da046c2328d97125e087410d89f915962282232cd9713fd0f9606a810f88ca0f9470e40a79df612141988333014e043c4eb89d302a64e14250897f2796278a087c0a701aa0cbc199871b0892043c70e84df0ce610ac7df825b084640aa339cfc304b6108c81d44df865a0ccc26f842b1f862d2480b44df865a0cbc8098b491f7d043e224832d065e0cc419987d7021e10cc26f8b490bf3478c21591d689bf0cbc1988333216210ac85d443386620ccc219842b2176096c211921088670cbc19890b104b6108c900410f821e108c215832d065e0e9c85191e104b6262a087c449065a0cbc1998423021e480c85991d904b62d22087c10f02a612b421884330bf21b9417583a700de0cb419990a71d2a47c401586730e2a51143a784df0e2653b41c745f9865a0ccc1d390a723e2096c01585150bf21c523ebc46507cb0e9c196832f06660f9238dc32d065e0cc419989e5270a12844c189f505c6119470e83a707cb46ac21591a6814f3bec06a87d7014e27cc4eb89c51b2e046c3c48e1d07ca1c6c4f743e587ca023c44c471b9c3a11947788929075a4dc2053c7d70206116c77d80d5090a054c4c380a713be)))) (q (q (ReplayFast.packedGroup 6 0x54449586f110ae0c4c3d087950f521d0442f88871232040497c8881057a193427f8495124d221e0b9817105e24bba440c73d1236244c172815112561bc442b83130f521d0442f817302de4be41138485122e125449386f909fe1b24ae0829289ff1cf448d891305ca054449586f110ae0c4c3d4874125f22204242885f09fe1be40f686a69103121442f84ff0e7a246c3cc848f124e249437c865f0d55217e39e891b126222b442ac151122621543d487410232249438c885f1231046639e891b02a221543d4874105d2040c248811890bf1cf448d849925f1215e39e8881123513fe42b84fe8caf217c3d5935e89ff24c42f6873d123613fc0b984ed02de244c30482e7110e249c37f88ad02a221543d087a30f2a211444489250e32127448c84cf279e089c0998657122d222624889ba910f221c45648558e7a246c173817302de215414a829725da245a443c73d12364e7c49848818546236a42bc92b11b6180c2a6892c8f3312549ca473d82e605bc39e8e97122d1cf6489888905621e6439e88811232089c542821d126224ac45686550dc64f3c3ca8857110e1a0a444c889043a24aa444c92d0a9a236a3ccc79912251cf6489873d0f33220448c82df11591cf6456873d12622a1439e893102da05bc46d82f301ee3d3a39ec8891102246432a85ed02de384c48b82b10e02220448c81010c8a18644908913044e0af446d879905321cf2444c92d0be2244a443c485092e37f4493488182e605c417692ef059a0b3c09886bf064624c444088ad12260bac27f816d09da05bc07b8d970c12236c87d90a1034a3e2a440c9130be20ac4496471982161c6243ec5ab042121e6376941c90e71074b2e46898dfe37c4b2b46878d121acc343486d8b625592428c1ad0366415a40accd515f2124466447ff8a5e142c0d385588ff3304c7048bfc8faf1b9ca6b83108f2f1bcca0e4789892e38223bdc1d905a91d0e1718c0a8e7b1e34aae471b82a605440a78a608e3305cc0b8866b05a91946205965c8c2705440a788848bf317140fb40b982a6125404780b889fb3854aec44f98a260cda275c6fd0c8111962ce88152bad10ce36586aa885b198417892e487cb48fc7fe43338d921aaa198d41b25d247ac1d6901e865f1c6402f432d8d720f2217cc159291d08863ed879f070e5884328411b85c64bda053c2cd059e04c435f8322804356c4404401d803a3bec053832d066600841f29657119e109c19785ed129227d417582f913de0cc491689e502361d0442e89bb1c89046e0818f030232046c0a7822111310cc601080a707ca595c19789f5119e25241758333065a109c2f684fd06624e144c1824525fa25ac11393cf0f321e1c70d829911fd0be601080a707ca595c19789f512920be446784f9095a13f4198833308ca1b8c216938508f6260c122864d25fa25ac3098796885b008405383e52cae0cbc4fa86e308ca233c4a482eb06660cb421385ed05f213e4256922d13ca040c32992b510ba215c3cf842d10350f9601083e5086625221f2c3e50042029c27e84eb065a0ccc21384330c12233c47f90310bf223b4494871b0a9a27ba38dc4fd09d6182401080a720622794abd8021119e0fac44c814f020613e41ee89c5091e1aea2fcc9e5054e0544172959d0f521d042478f0287cb008421989f2804313e405384fd09d60cb419984b908960084abd88d5084e151c304903113d20f9416b82e50236057437d89a306450f96aed92830f460f9443682a312110f9639e878d02360574476892f09fa242497f827712e2038c155828b2a4e4b4213bc2992aa50086053832d06620ccc0108427065e22ac2f688b311b209dc1f288ed023622bc97f82b11c2622dc14c818521da43a41d190e687cb0cc419981592a720a8c3d294dd0f0e232c1309385044a22ec97e8227116d09de16b83e48043008416b85f91b2e046c172832f12a9008627c8449014e0cb41998277065e109c2f68673137a09dc0538333065a109c2f686730916040c6b7928310120cbc0a98021254227f41f588a507ba025466389ce8ce7122c0a986e52a610cbe0538efe84ef0cbc13b86f30dca1bbc08d8603043a27f2197c0a72ab509de30185ed09f2029c1988333065e4e149ea847b0ce653bc07e864d092e4bf44aa898912ea089c06f861312220af414c82770f310cbe0a984f913d62514a74932b010e15f419746738bda0cc4199938527aa11eca7780fd0c9a4bf46b787390e821e5442e868312aa26249ef897489f3029c19683310666231c21385ed128610cc4eb815309f2180c4f184970dca0baca9889d3270a25fca7793cb25fa089c4b144f9918e10cc4eb81530666029c1968943084e13f427589df0c121bac81889d30206122c21a92f305ca23b408d89230436224410e88f927422762219c333014e0cb421384fd09d6265a1f6d60b0e5d0f1e1748bac814f029c0108e7a84730abc40b42318bae08e2088c2e92729043e211864681ab4af421580d90bae599c20340a7910e0f1c06a832f07da029c19883331292043c3528231094a4e144cd898302ba1c1493a82272639043e1f683c709f203544a488cf0866029c242810f0e36093c12881111f9513e606a832f0d3e24dc1974433878e03541f68429014e089419883332af64bf44b584331292089c4c184dfa70a1292219c3c707da) (q (ReplayFast.packedGroup 6 0x12d42ee49198cbe47a248bc1b31e9922fe01788be91b31bccada406381c2018a46ac6152c6d232e3799616918b0dec72448c3803a07e408c930091770b7cae448b982a64bca42fc1b323891e4e256879290af0dc4a86471f89264c32385c1691a8916ee0d9960088030b64adf42b9a28a004c7f2427182aa1cbc92592890f4e216c35a831683ff0f7419d41fd823207e40fe885f03fe088a0fec8c5267207f20ffc8c5276607f60b98171118a4bbc0fe827103fe217c0fe817302e22314977898511a20b7c4a541ff8572230c0ff42b991b207fc10d81190b3a15f49a281ef0dde1254438871f114d07fe0ff81fd117a05cc0b888c525de0ae215dc29d1c110ae64bb82df127509c64c08923119907fe0b888c503fa05cc97781ff124e22e20ffc171118a07f40b992ef05b6245a0fec1fd0b7607fc45a82710f32256a138c17302e223149778957116a040410d821d10fe24a44b641ff8b7623640b98171118a4bbc08c816d02de07fc45c879912ee086c10e8883130a239438581850366413a0ffc8c5023205cc0b6816f02e2246486e822703fe167442b894a83ff05cc0b7891921ba089c0ff82bb057204642dd88d909520bfc45d8401040609c446a821d127509c63bb8775025e09c435e44018b7623644628119013a247c2be858f119621c4200889a9197086c465491f82da05c40fb88db803e39ea45dc5bb02da007c0b888db118a15f42c78799117524662dd892b123204640c2891e925704640c2821b043a229c4808875020224a637791e6923304640c288e891b305640ab8153117a086c43848d58dde252a2ddc1fd12d204640b98171118a4bbc4c0816f11fa061486e8227128d07f646285bb03fa225c10f89ed11fa153411c89f083fb16ec4678999119a05cc0b888c525de26040ff811902da05bc05a808f2b4e3f440fb81fd0b1e27b446a8dc49177056446c81188b77233c462811903f205b40b885bb11762464111491b81c60a4a45dc8cf0232087c45d857d119605649ca849511b323442ce95fc9197046445e899d02a6246a45dc16d02de05c446c45bb923e23a20ffc1ff043a07fc46281191176229c47e890104361674377887525521ddc944880f106a4c7c21a85bb090a23ec2be865f0c2122ee0ff817302e2231497788cb1302233445d892385be251a45dc16f02e222ec86b48cb83fe05cc0b888c525de046410d88cb130a220c2ce86ef25524a2441a92b91245232e08c817302de05c46cb88cf119624a40c2822721a524a64b789258a9a25b2491c1ff1187086c0b68171118507fe08c816d003e05c40ff88bd1332054c42f899d0b3a1254492934490bf217c46241ff83fe248c16d892785b222c2492c57d11b5248e0b6816f02e2435c8308923034e23f2491c17102da41840b790d7034e247a490c2532895247e3cc88a69237167420041ff82e605c446292ef130205cc0b888c525de22e40ff811903f2088c0b888c502da24662c788c2922f0b9449c41ff82e605c446292ef12ee046410f898511ca16740a984952542382440381ab03fd24563d4830e91ab1e9c41c87a90e6a04640b681712bae23549d349138c9a194c32a8e5e92130b6448449118dce588c9af88708caf25cc48886571169244645a895711121c644b24909852e310247fc7312506045247cc101022923b61d48f92918b05b400f817111da231408c81f902da13b427d81710446164c06581f691db171446dce7b03ed06ee0b9816f06224d5414a81bb11f923660fb80c71e9d231610d88c48e3f046404e816d02e207dc2be871f119e22d246ac57d010e07da469c54d0a8d233e0b9816f1d2d231610e88c48627006c18948cb8a8e231e2a6894a918b05b427684fb02e2164c461d5a703ed23062a689f0917723f408c817302de061474b8968916f057496841bb853a4bb44b44119823208540dd48b3892a2342457d6152c3122b697688e2915705cc0b792ec914b15344d048a181ca58d2230c6030c8d06ee0dd8217023106ee230811903760fd244ec48b2729226608091e6912b43bc0d3908e89fb055427e489182aa576242ad2dd0a9e27da230c119042e2154230488d82da05bc440d2bb2bea3c6242ac4ed09f63c242c9446184260854ad381bb02da05c40fb82d709f6007c1ce84611136271c4ce88d1013e055404780bd26e61cbc35a86e70faa27ec1e48855070e279a230c16d02e207dc16b84fb003e0e74082885508c2222c4518871110a166c2c0936e88c3118446188d7117a160443bc15528d91186047814f08c2166c04f8b25177e2692230c9cd186e2632082c2d7020a0bc44408461011e053c43b89cd13822eb44c648819116228c449864f10e10416440888b112621c44428883091e184c082935891031184047814f10ee27044c6897d091e1bc4aee48778b36027c59280bd132a4cfc39744619186232445e859b013e0e1c0aa846126b1215637c849f0cbe21a423d84190d4d06ee05885b103751cf61c39156823322b439e891b02322154498431387ce01a208cc3130232217e0b6817110af163c0fb821f2b4d0466189821f10be22b443b808f10ae24c4456873d12260bd408c87191249215e16b873d123622b40a888871232244c5f288572c89217e45684950932249c784893086270c4c45644ffa3a64274129913686271cf448d891305ca) (ReplayFast.packedGroup 6 0x14e4b1845fb85461ada00ec01d0bf51e2e00e95b283f700740fd4605803a1812331c01d0cc5042600e81088eff0074b20476d803a4e223b2c01d26fd1a2600e95e08cff00749bb4673803a3842051c01d0145195e00e92be8b4300749df4093803a024a280c01d246113d600e9308885f00742d0428d803a49f2138c01d248d08ee00e924483ff00749244023803a008a0ddc01d0a0106de246859b0b021b8c329822110ba19fa0b0c1fd02c207b40f581ff052a0c640db8267037617b4159863d0c0608ec2f681fd05ae0bd438c8271134a26542488673051a2664a0786892cba2642146c91303fa0b5c08c878b0f1e21143ba92b50d064cd44ce86e5131a0f844cc42718bda07f416b801f09f6054418787a50f461e34422940f04e222244f088a12cba106420a932110d109c643989d0847707f416b82f5117a22c446b87191192537432988cd0fae1214b2b41bb836e099c0ff81fd06320acc0ff81fd03d607b40b0817302da05bc0dd823b209603dc0d98f4a847718a40b6816f04763ed482d83b520b210843bf423b82de2484015802701ee3c6a0ddc1ff02c205b40b7905d01ee06cc7ad41b783fa07fc18c829503da06dc15781bb0476256c0fe82d7116a054418787a90e8209c437a8f09123225a4aed896484e322d44ad81fd05ae25cc13882f50cee1c64781896484e3256c0fe82d705ea0ad432b423b836e07fc157816d02de03dc2118f570c06595c45a84f512e506de0dd81b7051906ee0ff81fd02de07b40b6876c836f06ec4b781b7023205840ff829503fa0c644d0842f0f424a2499a89c902de05cc0358271043e08ec1f188c084770f8c1ef8838836f07fc14a81bb03fa0c644d0842f0f4a1d940b0816d02de06dc11d9056885f07f416b94df061e27dc0aa821f113d08ee0fe81ff0632268414a8161023207e43d487a10fb64a2499a8379139226e41ef83db10aa088a0ddc1fd03fe0c64159823b03fa07fc18c811903f2088c0b7817300d607ac0f6816102da1e5c7da905b0aa206ec1f383e1085d06ee0b6816f052a06ec4c889990896415a0ddc7a703fa0b5c37681bb0f52203c3ed8855136220e40c5485587ba24ba3d3c88f11091e5e0ff81fd03da05b40b7828d04e21db607b95ec851b07fc0fe81eb01ee2232138c1fd03fe0c6408c829502c20a341d69589131a222c0d982710ff91d6e21286a6885f0584276801f09f605bc1ce833b06270eb41d990fe851b07f40ff8319023207e4111816109da05bc1ee962906760ecc0d98f508477087c0fe81ff06320a540b082d7023221542a689b5133a1bb418887a125124cd41ef89c683ff08ec0b6816102de07fc826842f051a22ac49a428d847605b40b0816f03fe413421782a7115625ba0ffc23b03fa07ac0f6816102e605bc495828d085e436c7e790ef062607f40f6816102de08ec495828d085e43bc0f58fcf0a8e231c0b784ed003e13ec1d683b321d2439c0ff839c885f0a641508546851b22ac11d896f051a0874492428d823221fc04e823b12de256c15481b310f108ee0b9816f051a08ec3ad876d036210ba3b6c21b0ed910be43f842f0edb256c1518934885f046404e816d02de05cc0b0904b1b5e0bfc0fe821d05da25b449a8957116a16741268101029e216c82e8777083a04bcb2e905520ae10bc4b0475b847605bc0b9828d126a05840b78173051a08ec86d816d209a094c8788603084622d44b990ed2cae13d624b89688627094c8788425062508ee0fe81eb03da05840b684ed02de08ec7e790ef0766439c19d83811e6108ee11d8299053a21ec10d893a847707f40f68161003605b40b780b509ea1d6c3b6905b047601a41c0877f876641423b6c1b109e91d6e0fe81eb02c205b40b781b11f6913d605a81fd03d607b40b0801b02de3f3c877823b00d20e04189c3b321cd08ee0b7816d1e61058627a81fd125a0c6446d81ed02c204640fc8223062605b4276801f09f605bc1f395ed07c20cec1ce81a72849058627a87a702de05cc07182930d820fa40b081fd125a0c640f688db023206140b684ed099e0334af6875b111a0cec784841705ea0ad41d9943f0eda1dfc0d3823a89eb07f4496831909ea1e5c10f899d02de1e9c70988a48f2f07f4496831909ea26640b781730f4e01ac4c88119110a02740ab8e1313421bac22584c7035a4c9a27ac92d023213d40b781730f4e01ac14a8e13035a223c04e879710f227c2447c1fd05ae225c44f888f08964902498c6b105e924be0fe82d702320ed41d695212646270a27ac21f02de05cc3d3806b03fa07b446d801b02da13d470988c11072019c1ef888d2bda0d8c1c18421076a3d5a41cc839137226c422589aa918307f416b9241118227b241cc839089e11244ee483993e211344ea47a783fa24b418c829511b604640c282d712b624bc10f896d29be1ea43d3880f107224c44b4815902321674aeb92a10a9e257c03383b5111924c61f4854f12bd24be0fe892d063204640c2895b052a0b5c43f8155061e1ea439a895b10fe22d408c808f274d24b60d588ab02320614495887f11b605b445a81a7011e3ee2495c16d02de0334798475b82de05c40b6875b1e923cca11dc17302da429c83a80d90bae08ea494c181035636ea493c1a721a9248e0d38fce8efb04fc3be488985d222222b3c48d0acd247e184899e8bbb))) (q (ReplayFast.packedGroup 6 0x245acf0d04b23772459d305033d22b66018c050912302a044c089092e122456248a3849a092c6f7489b828e04e407d4893912635341b58e9e90eb21d4743824f1ca11dee3bd82f4912f357c1298d2c91270dbc1b38d38911f31f425a84b71d3e3a341bc93911a71215e11488569117122454f48878422088a442cd4d1a4a35243ddc42b0f75220e015944490f7536c2134879810a008a43ac25304b638da437cccf09162bfa42bc1eb1ac91b6e2a5854f15491b5e4378afe8d9b076410844fb8306547c0d68d2087d7391c2158e4283e736ac1298d7283c31b341f583ab09f60784a6581f283c313ec36683eb0756078436b84b1096e0fbc1bd94cb1b151b5e27d86cd07d60eac0f084b1096e1b5c1f783812996346a36bc4fb1c5a13ec36683eb0756078436284b10da612dc4ed841b0c820fd405a86d70db606cc0138857299610ac6ca46db896a12cc6f78dd70c661174a6a46d7a996366a27dc4fb0d9b12cc25b94cf10ea0e621f5c3eb10f63a4c77283b1299636421f5c1e1096212dc1f583ee89f7078425884b71bee21e21f5c1e1096212dc1fa837b07023ad41f580cb10f10fae6a180b51a2e542a0f0c4b1096612dc2da84fb073207842e288791dca032c43d850507e20d941bd83811dae3ad46a183eb0366079c6e843eb8006155c41085cd2a0e106c7684389806a00dc0f141e183c212dc25984fb073212c42e294ff10f107862e284b7096613ec1cc83a3075221e475583811ab207840d9888483c30ea425b84b309f60e641d18eab06f63b1c1c08d5910f23c1c1f5801f0b6a121436d86d70d9a1b1436983890a860784353888308363bd21c4c389110b079c6f4438980060d941c485c9067206ea1c4c32902ca142c2ab8389104121fe75e837b1d3d1d960448c3889f721fc27784f709f61d92441c4b1096a12cc22e842b19ea124c677487f8dae1b3443a857b03b621e243dc3af07523a4a43cc8791b4a0eac7724879876a0ea46c8487589ce13bc25984b729ee4a2c1cd887500320cec94e836510f221ec1da8d8b1b563654286857f1b3521ee1148da490f3109443ac8751d560ed46c14875875e0ec46d248719bbe24a2388c1030956027c388856690df565c572479b892654823bad4a7271d1c66055888e8a6b1ed43d88833104641ba044cac7092230ba00fc16111ba022400f829502c2087445e82970a69089e249939481b73ee480082531fc1007e0b08089003e07f416b821d117a07b443a88a702aa0c3c3d487a10f2a036c4728719110e23ec464890c81b71d040aa8119013a058445381fd05ae0bfc0b9816f056a040417a822711c601ac47b84ad025e036c14995c725cd089e0808119013a07f416b8227057a023c35993728c271b8c2c094388a6b05cc0b788ac84e7349c270401f811208740b081fd05ae046443a88e9003e241437688a7011e4dd200fc01f011221d447482730de60f8447e427391d207f416b96230f4621141398603121909ce47485ed03fa19bc17a871911f6222445340898112058443a81191202243456588a68117124443c4089823207e429a81fc803f07f416b8119003e16740458273013a182c0449627285e0ed49ca460b82ae027437787dd0faa1cdc4038835017a13141da9438811309cc00f80890c264d3c04581190dde182c41e943907520eb47064685892a2a22309c61303f9182e08c81fd0c16184e4e682f31319182e0ab809d0e6a02f4377880f098a0eac9a74273811207f4451827305e622122e5c40b088109ce445808b0232007c2ce81fd05ae4e549aa81592bfa1ea43ed83a926450226045827310e2022443d93c91105167e2ce855c84e7046400f859d011604160ab855c8117022c0b088a68117046400f859d0116041444588971106028478488a30dc609cc08c887b119e21fc11393cf0f361dd4936887484e7040408c80a1095e07f416b817302de184c44283150f521e849c59289286a036c101860b04e60a4c43f41058232007c2da81fd03f2041429ac2f30445041600f811902c22b2c486408b803e1c640fe82ed0209022638c8893020607f416b82ed134e221200fc089043a007c45e81fd05ae4e540b08495114d007e00f816111f90226468801f13da07f416b808913f6022c4ce88b32729022e17981fc811307f416b8497272a2674176894b2792261200fc01f138e3c2444d88d10112022c4c2808f0202053c08c809d03fa0b5c47f80bc81170bb40fe408993f6226c468814f0232167c257886f03fa0b5c17f82f5133a1c64373891113ce4dd43d487a10f46194c248808901161d043cf87db2512211440d86830d0a4e0c943894d270e4cd429a85cb1aa5007e78483e709f6007c1ce88c1093a231c0b0821d116a229c47d88bd1193023c1e348c189da0cecad388c103f9231e08c88711116228c44995330acd23060f68868917b058447448b582c22432458c049222122ae0478c2a8d031b8c2f882a50d024e64a6f48a58bfe103c213489f848a41c20f0c18303c24b5a2fac5f51a9d223e0578022911b29e4402487982064a5ca78950290e7055c994461d887e4e3c30e824290ab145412c81b11afe3aca41cc217290d1f5e6ad83448f4f013401141418282378a163c2c705e908162cf8204844312342cd82208f2f1274267813327e115762498ee08ab71574268855a8f1f) (q (ReplayFast.packedGroup 6 0x558225ac0010f0112ce00085da89630004b1944a780024b1a236c0012ca5118e00087c288bf000432544078002178a1fbc0010b410fae00093b6807b000401e438d8002218a11bc00125ad08a6000926683c700042b241e1800214a20bec0010db9052e000814a828f054416d8c1725f1035e7d18f8f07623c9a069c0010f024c6a033c77f0c89000e2848336800300040338365028e0cd425b84b500064e4463e8ebc80cf00044ed80d71bb900060f08001082e276c0a380d300ce10ac1b38dd701af035c0a340d3828e0dcc0f1817d01a612f20bec4db0005034e0a380d3034e11b2033c3f707d6019c25884b50d8a1b4c0be9505117a190467c8633045236aa0bec1e10002108c36284b1096a1b4c3208ee90c6633e2033c3f707d6019c001822901ee05f431c823682fb3984a828d7680cf051c1b383f70006034c0f084b50da6303c0338a4102fa30a41c694c687ef034c25a84b718350fae06984b509660e1c61241478e7e051a1e2c36d0a0e15fa0a3c1471d3d0e3615882951c1230021a3cc130896303a0a3c8bd1d620d1c31b81471cb90d1e45e80d30d8a1b4c0a38dfa82fb000c02781e102f908de069854682fb027c439414781ee000e0a3817d046e35344ed8ddd068e0e3428b80d3096212dc00181b324c21d444118bbb07e90e3606984b1096e21fc1fa81b324c2142c2da83898ea2208c720434782fa35344ed8ddd01a602d41a385bb10fd0d1e11b8d4d13b6377401383470eae1edca04417d846e35344ed817d1bb90d1e0698db282fb034c25884b700060e240d992610a1605f43a880b510460fdc2ab42379a9a12d425b836506e20ddc75e8e9f06b606f6272833a828f051c4ed8d2101a606f439f8b491a7106f60f08001037a108469c41bd866a223a0a3c379028e276c06981e10002108c21081bd1bdd07d60818d60828f051c0698e1683e7081c0fb41f1885608da0decb491d61051e36286d3117a190209cc44b0a8d035e5a480d383e6079446088b503e222f40f08001084207d444980d301ae37bc6eb8dc91a42144c01483370f5e1ee43da85cd0fbe1cac3f887bb0d49035e0f080010842224c45e813901ae3ac469c8e9b006e10ac2e78147257a1fb431785cd0fbe1eec1a384071c06149c008827b033608fc0fc8207056a06f4711414783e604e4314838d0f8a1cac1e28146871b18a40f981390f76051e22f8e0281af145c01781e10002108444983370f6a1fc43d785cd03e604e406b8d49110a4af413d86291899035e28b802f123a0cda069c8b503c2000421081f511260cf446081f1117a051c2538e511b72344c72388971c7e0fac2e78027006e4b043d787b90f6a17343ef872b0fe20d1c1a184070806016c95e84530a6214cc04f80d301ae055c31884bb08c64bd20fac8b503c2000421088c1117a07d4447838d1d62357c4518ce6871b14540f08001084213ec69c838d1193009c0d28e3089f7145401783370f62208c27d8d3d0c661ffa27dc8a303c507d645a81e10002108446088bd1bde372469081f500524b041ba80350f721cac27d805e918322d46ee8d4d03c200042108e9f11823b74463c3771147009c45194089183078400084211d3e35340138893123a502245ac0f70271223e1b28373111d228e94983c4913752bc2ac487586e620b20f9c8bd03e50afe1ba882c83e707cc4ed8def1e1a04e40f08001084203dc7588d5f06ea24f20f9c1f3057d0f160138035034a017a15fc9db1b8604e40f080010006108407b8e851cf234cc31992c127860f120f9c1f30b9e276c09c814704b636e439f8dc90a26377407b83730c66348415f92c11bd21ed433c94ea90af00b419b46a59a22173c0f084a703ea232401b92bd080e0d0c229805b0c62034c06b809f02ae37e20f9c9db03e2375c77c825b1cfd07c60f08417000104e609c88bd1ce607c472b825b13b636fa0f8c1f10966078400084b1094907c609c88bd1ce6141c00184b3096a051c71a94db1cc6173c19581e1000212dc33786a51cda07c46df8165045235dc68a928b0be63984a7a884083e304e439f8e5d03c200043528e6d03e20ecc6bb4147828e094412788bd13b637ba0a3c22503e6051a39fc1e1084200020f9c22903c2000421182250e7e07ac0f9473f93b6215a0a3c8bd10ea276c6e1413993b622f446082a705320a540a386c5096212d436984b3096e191409c82d70e7e226c6708cf319f2316c58682912bb6060c39c9289266a084c5ea489b9182078400088b5082e228c44d88c71191226e12c81a31df210ac673473f82720b5c44d829511820a8c15386d30d8a191445a804f096212d425984b715e2329464d8cab1962054caed84490e7e324492594e52562299209cc6d3052a1b140f080010c8a22d420b88c1054e0a8c0a384b502720c8c5ab8ca50522060c464825904aa3a1a464cdd7085607d244dc2951135230645e81e1000223246f788c103ea105c6eb82950d8a12d436988b50c8a10ac31b8b94919322f40f080011182096467388b508423ac41b3882c918322f445a82950da6051c0c18291117a228c0f08001082e04e431c88c704b23be4728824301f610842788eb129fa0dcc9f688c11d99231e31c81e10002105c14a86d3028e060c14881391bae36e412180fb084213c46e494fd06e64fb46e688c1ace24af245ec1e10846) (ReplayFast.packedGroup 6 0x229625088a493171ba44c549bd82a64a8a241c5a90905179e2f389bc8b170e04a5945858b16161410f801f037508de0c182369a3703344284d158dc2372a689d4c929b510be10f801f085d31f603d807f08c531d663a8c7d05ce0ba45634d1184b6094483e4a9395260b941758c89197125ee16b82f50216305c644957712f5342e147954504e134164c082f4876f0edcae884c499e75634578497b92f6322c57293a31925339e4ee8abd054e2bc2102d2890faa081499181b9070a15ea670c399073613bc663c01924f531f660282eb15d931d658d8cb305ca30e2637d01b244d1db6aa2876c90ab487c91290c70b9e215262dcbb117de300c602933b17fd1ece3d9858298a30dbc8b94c4da11620b48bc49eb93d6422c5a491789883072c16a4c29874a463a612c6d30295306e4e28b7d2a422d9a60bcb172a41303e54c8b8305d22d9a5f2c1071c992f5659e8a9916fa1adc5b34bcf95e20a845674bc19ee20ecc7bd4bbb875a463a5d6cbad1776301416f8c68977738ac1728bf4975b2bb47158adc95132afc5448afc96af0eac06b4b3f95f2334c6468c710dda051a59bcfc5075a42f2592cb45174a0bac5504743ab42151a238c47109491c5e3a18bee8803100438b4b139816159c6014a939526113c586d56f15e12a4e57a844b15f907fe0ff8442931b431c9028d171f511b5ea9086d705d20b6c63b442f885e2632544cad915fe1e0c56849ff95fa336c9e48c7493fb27ec79383a51e5927ee1d983a71f4927e666d8afd018231d24fbcbcf030a31424fac07f03a927ce55f8bfd05d230624f8d58b13df247cb0d49ed8926125457940218dca008426249eba30605ecad1837129f23dda4b0c96102f927a63bf8a4893cf1bdc35649e5814a008a4f1c77f130a1a2c0be49e181020e6a4efc667127e12f24eec2a30552151a4edd4a71e6113d646a860314921b2430b84f5132d276632f817c93af1b2c356485190a23d524e9c9d313ab06c40da8f3893a742040d98f6e9387270c84081ab209d270e0d889c293a30db47c049cf830234c40d28dc0939b422c0d98f768ea71d4c0bf49c9aae627224e5c183033608de0c0823693934dac21743bba59a529ca0b835a86530ca41dd47758eea01aa4e3cf7f035a43ca437d0e7035a3dc240ac8150f1e21ba4e2cb8316fa125c54c49c3834e43924e0d09d03663e1a4dfc487092a2a7a4d8c493136126f616582409373221416746d382121b4a050c0a128a926de7bc81b3211915562aa8176936b1bb4aee49b39732123c55049b189322a82310cb39167e2d14591933b16850d463108350935f439c0d39082935b06ac0d890509247248c7dc43fd96ae0ff200ec1fd003a1aa24d5c6032c7126a65528a93053e2a5a024c04901ca0d8a4d3d5ef1e7d039e18281bb127e101c07349a5933626764ce943c9347108c43449a1967a2d9c14b8b4e933f2e949208b74933b0eb491b499ba1f206b47c44999a2de3fc41d991628b7706d47a045579f5643242dd9206837b06f40cd43fd8aae151c15483fc932f1bdc3544995957e12546094991927e4de24c6c57b0375262e37586e11a15145e28985172b2643424c4c07907b1261e1d192148913341424b84891625199633282d493071b244c149858efe19024c1c57b127d260633594ba92ff1c042b4497d89664fba4bdcc9317fa17c46484935869624d24bbc00106c125d6023819892e71b2416182928aff15fc43449458d2625124b8c93f02f9259e4b383772bf525be5b3946916f925b637a846c92d703840264969846e067a4b3d01306e23c8a4b2c28302f918763e8861c92c71b24637856b0cca06ea4b0cbc10c4206ea4afc1270171256e1b9836d202525661b9836d21450d461a8854280bf548c02f4957ab4a3ca24aac3dd2605252e183853325212526a0192f0928f3ffc7fb83a91ff9251634e817c928718cc7fd49418a660d7a49fc6230c3e06ea2d7c4a108f504660fc81190b5e16ac3029528927b15d40be493b8c7a18fc0be4939a1520da485a493786f20db479249359bfa0fd2492c9250c6a18e48e7492f86e60db48d3492d9eba0da41bb8f5e92570db47ce4929aab24062492d1710c6645aa48ec6ab0d92150c146491380aa1962488c53f266d241688c911b0746447247fc6f50d5123965b9844b16d51c7696086330e3a1ec2471c3d907e914d63198535258103c607c80f1096d235ea6386470a321dfa468c1030ca64f32467c50b0a0a3f22466c081029523060e6857a8cc7198c23d48bda846521a45ac1ff088122c6b328450912f1fc42284347868e151a449c08100fa118a447c2c1059207da442c407048521fe23b877c90e70874159486382262aea3e1c65f02190d1e1a387b9889e1134613479382fa1a9c18182f48f1f125c2448af68f0306143c9473f820e008a395c44918011c76411855a8dbb03b407986a48da702041cf46c5a7c64faa333c30501c6052a241c3910cce120c1ec46a5896e0252325c49d27e21b04267464591860842023c0470086052a318c5e92931178e28392528bb701fc0a545a18caa0b8c9ec457f873a0e6c2ba847e8ad31864324456586fe11122abcb57166e151c14f8b3a80030004458453380021e3a298c0010e3914a6000856889f700047564269800209a226dc0012c9912f60008d9e8977000473444b78002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192495687bf0c2e4adc236821f003e15fc39086050c06005c4d082f513e115fe37e8647255a192430c86170afd08d611386fd0c92186430b8647043a188411a8583255a39fc2bf8b6716fa180c4e28e088aff087c1ee8e470032518c2bf4227843a089c3a692ad1cbe057c33383fc8e9b089c38183e7043a087c11a86210b06287c54c815f1e12023c267849d1d55188611a926903ce188211acf3103ce21ba113c21d042e08d41138e9307fa39749b181871f36188c7268e97079a1962113c235043a089c0eb81e5255a0ff49b192ed0d920b4c725422787ba16fc11a821d042e087c00f8f31255a0ff4746936325da061c311861f048a391c00c94630afe1494216893f039a07dc4c182d7070a089c9208a9716ea2c9c3628b68844f3a345a088e5054a089c5d54235843a08d43a681e703ca49a42c1886f17022d9c98c8b3d15320b94492474d9e6218842c18bd48c433ddc8bc908b0c130ddc416458386e60de47b8432b96fa2d9c54c8ed716f508d610e85c707ba08d40eb81e703ca4c6492d84e710de54544cc8399123253244f74235a55a0f741b28217043e007c2da8f31046a099c9b181870c46391c00c946324d215fc292893f0abe0cac2c18eb286573cc430084170b063dc4873917f22ee059c29793dd06561d322c1c82d21221c7479b457f884610742bf42359e6204dc95683dd0b8e16fc1c18365110a08d42c184271da649a475e8eb31cf220b46c18b408b0718042e385bf043a085c2da84850c125454a2f81f7136a19bc48c842d073218842af84f71c4a38ac2c1882f10621edc3ac832509c2420a4dacd050949182604381eb03b63b34166854716762ce44da8a90846b171c2df821d043e12cc211841d046a139c3038ed12a2a517c1cc8df703ed08d630486b11da63ac411a95149daf122c7044ed3843e3b463918ebc9d9b07ac8388ec7a882221275ed465105a45f475ad17b075245d2758c21f003e16d430481bb0cde0a342af86ad03d63acc41696131d613ace8be917b076a3fca758c82d0a1e423a756c07d01653aae5bd8a9916ce0f1c5c14a93868e2a4c63a4e9fa0ea09348574e9b9d3609641268f349d373db41258f469d2f087ca3183609d2b3a5404a4e1ba242420c129917e98a3386c6288f709d2b01e40e7857a8f672604252450f8a1e1ecc19b4e5d9cba2d9c59e82a517013a4e1fe8187068e2de415382a32af23972746cba316de0a945a24dc5ab9a3712743c15f0842133a742c6471cff108cb2b4e79881610e46ca4e738c6e4942726d6511c9939b625186ae9cc724fc0c993629c07476c731481d903a380a734c3791f19398e72283829cc301241c1470582ba1c141914137826e051407d442f8d9218542174e5f826a4cc22dcc5b914512d065a0854708962d1272ec9dd19220a9c5fe4e3f9c7e3c7a0e9c1d3042138fe0d98fb890df38fc4378bc1076606b48774e4da8ae0d6c966853d052127362d88e4c8b7727340d885ba9caf52a47d54e519e820dc485a4e4d81620842724d45702864a4431182909c7f38fc0da95fe92ab25541c14e4787060f741b14e4582fa14cc3134e43803204340234e3f9e3e06b47e74e3b821a000271bc2c9021938d63da88978c66225a718cf7b0366423a4a1c943200138b698183829c5746948478253048644b2712cf371efa094c4428f609c47105c2204e1d92a211063a3875f087e110429f94e69c370dd41b38f729c2b186ca634e11830e0664a53819b01d2593a40ec81d2136095c8654e03a11645ac12d919e9bf7508c3e8968c990b0b7c1758c849bf3576418b91fb1a1137166e28c6d05c632e26f7cdef19260bac5724df7a8460bd26f8cc910a9a323a6f7c2e705ca2bfa3b5c76b06c137a64c081d92d1934160ec8d04981b50ccad48c1888cb30445fe8bb3182a11946064de3a08e3fb47e44ddd821227826ebce390045374627792d910f9373613e82c10295367e6cf814a9b97096c12791469b9342bc12890749aa716246a94231a28247b48f28231222d3716ae68af08ed71dac2994dc38d2a1a2c4b84dbf8da2260a6dcc4e5262536be122954b09750d461a8828c9b073ee484183b124e125665a78e25170124e64ac89388ba71bfc2e94d658daa1b1c32143e5a47e0f946c183a31fed34b66968d649b5735fcad1489b8a16226a6d2c5d11af9367e149810729dd366e2948d869b2b24f41cc4d91967657545a24d8b8a8e362c59e854d1829362e2a8962c93b31bec4ec4d878c065a3a49ec571127920aeab2882a9a5f1f9cb4747ff8ffe142ca5749e38d1e350a46ac46d12d1195e46a865713c534862728d2e8c7f18fc6904d859aea0ecc7354d83a47e3fca033c59100cd35fe1b6837322e535de7e6801321c135ce88083131fa535be24a8afe9a5b15446968cb49acb34b45b84d618d724e726afc6ff0c8125c618289709ab717bc5a4863322fd356646a878a905720ac0be4d538b22278a6a7c6ff07e935363748dd29a930b246c382409a8b188c9b04d438d921afc3204d3d87de0f6469cd4b12d1a521a4f1c6f513c51b6e36d8b1d0aa22a8a699d31b084d34b62a7854b16e5048e27b81229a4f1534570470b8ba21c2a4aecb4912b934966928d2721560eac7de4d2787460e9c7e34d259f8242941d890be9a4318f42948604891312e4244453586ee14d238ec3730e39) (ReplayFast.packedGroup 6 0x8c4384828527de088c18385d90bbe3e4c259428581ee0e0c21382850bca07b40fe81dd03de0fd41a5931b08ee21e2142c223060e08c438480f70706077431686d10bc210e4722894b04fe0a0c14293a48c5b03dc1c18223060e08c4384817d07a60fd2118c2310bef07b40fe86f50c0620446ac453585b22b621abd073105a1d3c87995951efd08f611e92ee84633c2411881ed03fa162411a80f706ae1a5434581ed03fa162411a82370b22086c06780c505660c1449f80e31b3e3b344f243579a220fe2118c5890b2203dc0f681fd03ba07a40f78f0904620d941fc83ef042a086c1598305127e562c494835709f6105c2d986731dca2b54a378f9b1eba17243dc888286af086c15981fd127e3c24213843306ad08c6316823107de0fd410a821b1e8e0aca118c62d0d361a4425084850b12164407b81ed03fa07a414a8231042a086c1ef82b3065624fc4b885b30ce6105c6b485eb09e608f44288b3f1c125792118c62d0d361a442c485910cde03dc0f681fd03ba07a40f783f91e660e0c688830104260f4c1e68f0d0f16105c2e484070a6a151c62282310bee18cc77045359d563d3442395f91b923ad412885351e69211e4168dcb16ad18b60f684330666109c2c4859101ee07f40ee81e903de0d5c1fc83f5070634441e6834b0f1655044528d2511ea3eec2a38b49168218cc0d98f9686af07f410a821b019e0314159862d0cce0fbc423891b097a4a64aa092330a860d5c011484784f6529c977960907b110ce36184328c5b0acc0fe83830c5a529c689891a8bef14245a48eb50bee211c3db885725823c62689cd1325313eee4b384ff136726fc4d94dcb905a372a7cecfbb105a400a199c6c10665286e50d8a009f27088c106891b92360aca7c8c3f3268e0fba7c6d5f729993e062ce859b16553dce56a946f2c964f444904f5f802a0dcc5fd4f5d95aa096ca374f4186e63d027aacf4f125a3b5a4f9cdf513e53a5e2ce936c88873a5c2214f4d9e9e22044968f41074e269a7a0cb571dc209447a04933926640427a4c1b31f153d1e18280f703da07f42c885890d221a6c49f817d0b660e0a7a0cf6321be069483a4d4d834e3d424aeca1f16fe2a645c08d4d165108c64ae82309e670e0c7868f249b8300544168dc09e4b088c4e683f49e372dfc5b38fdd16ed31fe63f8cb105b62c62619c633186508c6118959890f30d3c1ea83cd10f13c363af928f12e13ad675a8fca9e0f048c1214f0383fa164414686aa96af424c898825323650b2e0a582cb048909c6138829288cb0eac1d88ea523510d46365835080db01b4232496789fe34944968fe303662d5a496c24f04b606cc7b640919a4a4f44285817e80db259ca378ad5125a01b428a8090859b0b3c16686bf0262133a77fc3e31df727341114ef98c8a088a77acf8706ee46ba778c9c1213a20b48d74eeba8022ea2774d65d0e8e0aca772c0e508863b7e3608ede809b197c358930708f6042409e8ea500993b76a528edc9cff088c73f83f49dc342bc7cb81a52205344668883829dbf1b2436889609a230d341fa44ff9a2213fa76ec19b12ea179c11b4ed79e8e06b482e4ed39e8e094479a4a1b94560b8c50d4ed1811e02ea5d9cabf147a306460a8acb17652efe2cd8bbe9ba7285c6e98b2284833b44120954b09b53b464dc954b0485215e28488569d9b17fc34585330f153af62b68df49d6b0e9c8614c45968e2d1450b8b230d0a2a425e1cbc316ca06146224add96360b8456e4eb38c7a366a688cd11219e093c8af4eab9d563ac675882511dd53ac68ae824f21953aae8e7913504a6426a74bc6c90da21b544b04e939f8a42a41d390bc9cff27343af87629c9b153461a4c258ada0f44612486d8ada4964298886c951706d478c4a599516023c58c4a1194b20b6c5084e47978e562464d4e3b833608dc33081830302066c0cc8975046e00643e1481990323e541da8f229c672ce454882db16752b56a40837706e247824d4cad51351023601a852f0119306e54b808f14392f3e6078c1a95ab2f3c154829d15a91dae3b580191c7538c61c8893e8d8b30146058abd17fe1b145d84e25847601326f7c93f26c519f633e8e528bb701ec2ed4d8385820a2a682c36112ee314600c810c98530d6c1ae8bc189de5252494c92906f20dcc791435598a23ddc1aa917893e70f440a5467d9b76093c719442f8cfa469433d91a081d3185c21740af81d202ba4dac3b31f252626039898886ab0dac8c140af815e0d52430ca1310c2281a4c1cdef13e5235e5e08f1e802f171400b488b9d66222c1d883b32341222e7ff83af1ff920be917900323620ed48d746218c423ad41d78c288c4345f48d083a32321160e24b888a87e3161c46b40178b06005c10b821d294e18841f8882f1f363972417c3f1002e085c310821d0b06060c0c092ad1cbe20bc74943f1802e085ca5383f11eee46748bc91830052141444285bb2906422a442c1e724d10fc600b82170c4238442c1818303024ab472f83f1105f057c333897487e3085ca53821d043e2de42df83f107b21c8c41781e52632496c4cc84e5152649ec357899710df0064747482f9c621d341d98e3e8e9b3dc40d990828c431bf43df92b708da272a2c1c017070615fe10b94a6846b17fc30381ba844f2874a908a24802f08741138647046a4c6479886470dfa)) (q (ReplayFast.packedGroup 6 0x1642648d2100da18fc4b18d5f2a52186c4dc406d83da077407b823100920244ac580590246348406781ef03d215f49f794c92b160d9415984170e8e035c05a821507c60d6c7cd8f5d0a8e01b42268c0105d230b206bc2b303fa0fcc1118eff09e60644069cdeb0045016611880911ebe07b40fe8d210246016431f93ee80b307b40ee823101ee0124048958b019e0b3421387d104fe357c0f681dd046203dc02480912b16033c16684270fa25324a6d938f0c6207bc494836503d2348406782b51dfe0fcca66835f016a3494018850b1b164f4412d89050c7a41cc3a787570c5e1ca40e1805901ad024604880490462034c37f85d91d661a461808303019d176602480d3012208c40f681dd0dfe190430d95291a86511c4dc84779b2e033a08cc2eb08ed034e1188d2f0232151c0488049046215f40698b47167a2d2c54886e907d20ba46e982131675034e07b823100920244690811903da077406985d90a8e07a44288691169218ccaf845d98dae086c109927b260a2eca0c7d56f19e5046611881231a42024402480f703ba07a40f681ef0afa034c24e85d902321ee40c7856d269a533492c83db07c625720c7c18f1d2618cc38b47b997560bac552418fa7a2096c4169517108e3e5c881874f048614bc01a9255031d1c5e75a90ae8233046436bc2b313060a0ca9d81408233084c08c45d9809207b40ee82310122034c0918d2101ee176231ec25b0366069c7ad45d9893a07a40f681ef0bb2260c1ed83e907065334430841700ba2144440808f161a18f4348c6331dad18f612d95f10366069c1d38f528bb3084c61d8119048611c67aa892d04a23b4c0d6904a81a737f40af8983019e133c1f482cd0d86088c27986448123012404880f703d207b4069863d0dfe11c46e08d9a88e318f437f89cf1b35034e0488d4300921bfca94846d288e07740f689b909b618a407b81e903de11c46cb86ff2a52511c6a1846d1372595c0af849d0bb2034c77f94cd2bf1176672188d488e312e45ab8eab1fc6215c200c7b50fe21162186c3570c663d22048c23102464fbc04840d3969246b49e88b4921e630cc8d94091809208c407b81e903da07bc048821b0426034c2a38357169246cc31991ac81a737f424e81231a4215f408c8f4f12ba0f6ca6680d32bf2099c18641199876066a048c04901ee07740f481ed03de04640484357a13618cc85040918566057c07182671b160fa411188c30cce02447a7830d10da57e2048c4b903fa0f6c1c19305028201746ee8429082e5664229967d01210466118804901ee07740f481ed03de0464159430da7a2142c1ab41199a4215f414a815f02320c347a78eff1e350c362798501061a2d5c7f186671d7a0ec4778411982be099c1ed83e90706088c46181190cce3af420b95f900ba4f442858f4f06ad05061ed8e2c82333bc426786c304224a345ab83b11fc5034e121830c819f179455d891f0801012606981ed1b2e08c40918d2103da07a40ee80f701a601241b283f9042a033c0fe811904863d7cac5863f1a860b3c2f289ef1e823aaa08cc2af01a5033e69080ce8093034c0f68d970091010ea5381992c0e010c1ec40498092034c11880f703d207b41fc82151a420a540678bcf13063d3a067c2af03350126069823101ee11c408c8d2102460f7c10d81ed03fa07740f481ef0706012431f967b002a0bdc2118c828093031406782950092176463a85e52992129458b81410c5b382459d45e5923e1c5c55d45d99e9e176459d963b16890126a238d43055e0124121814b059e17940408ea48bcb0c347a689ee8233034c0f68d97023117667a78ef116962d1424b8a9088ef0b8454a411988e2034c0f681dd044607f408c8211015202b4011447181a603dc232c383055e1d7a186d5f91fc62d5c1d3893304a644ca142c71907b1034e069823101ee07740f6829507f2086c142830d052a2f3c25294c913e10c365e7830d1dea563c232430d93de2c94a648b171c1234b2142c0d307f2033c062821b0566199c10a823102464fbc1f780f703ba07a40f681ef050a3af41868f4f094a5324ab5854d1b890c3624282b3052a13cca53938f07b21b2c167830d1f36260cacc430d95260d1cac58b3f0dae32244ff42858436085414281419eae3d3c0a08470850b0acc27984270eea4c6c23a88f512ce0d1a0a0cc7529922c5a069c285042a08c407b8383294e034c1ef830d0246086c38480c5019e0d940ee81e903da07bc9f782b30cce129475e84bd0282532413f847713de5664afc8847168111de68d8f4f1e9a247c6e28c8108963002069c23102464fbc1428231042a0f7c186821b0e1203dc06944659362267a069c36507060854a538427018a033c10d81dd03d207b40f782b31a6a03bc33384bd02821b2413f80d3059e21ac23889ef1de211947ce44719eae3d3c4318880869f262c37286ef1a1d0a1607b8383050a0c84180823108ee0fd41ea834f0696176407784708bb3048c18082ab1c0511de07b8383050a084c1908301046211dc2ec86cb12f9176618085d90da225f223bc0f707060a1418f84270c5a179418083f5126a0f5498d847703c118b61098321060214cc2ec85e108720aac31345d98a5216cc0be428581ee0e0c11881dd0e12088c18382851e4a3484982928f041651ec488817d08e311c407a814a850b) (q (ReplayFast.packedGroup 6 0x8dc79244b38d2a088c18384b28ad7095c30182572d1e15ac28c95b728b2048c0f781dd128512ce259820d1e49095e2e28948830f32040c3825704aa433a4a4c6470109250e111801f1186191433f89431ba24c2c73f49438c364de423681911436091216ecb3916960b7459d493fa3363fec1d8917882f3142c0bc85588d37092c8b140678b121a6c03346ab892a1aaa48ec07f1a910d3e25c834e8ad31bfc2b441d38152074a387c2ef0e1d2406242886891a305cc011487b803e087c4804273835a09ca3e1c6610f8520760a793328faf0c9c3eb474d89222342388c14f0e211a061738680803b1bd400e44f583fa13d227dc295129111c65ce848b174510ce1219070880f1bec48e423d847a26da142cd092baa32d20c3d09d04b2474a053c15714750216053808512a6101a042c08508662a12053c1e903ba02141098953009211c4091828509f6029ca648243094a061c43d44fb848a41c46224285809207a404282130602254c00f815d24ea1b0c08c80ed00ca0fd41bf8c25050911c60248a850109101e28d8470847b1d341d88e3e8233276c1c1409182322d9416f8aa6810b07a411184fb12a62f3c2c484fb0836250c4a980910a3610844b3893f03de077418383350afa007c0718cf31bde2644461823d080e064483186df260e207461d8381255a03ec042814d070a30b240ecc33103a24942f78bad2ad6096c8d1854d137d250e4a9809103de077400f89431a2241c49778c338a8e249468d8e32927f146c210896708360cd4048857d003e0ff446181dd03de08440c981910046162c9568085242e3e341c98f03258a1b7c1fe80e3255a03ec042814d070a24fc6198c2d17462774658493f8a8e24945d68b57076d13ee1118d1d12a6024400f84fb127e4bb44ec9305004524fe0918245261e129421394db1be60fd227dc3050b121644679893f1bde264410685e909f6109a692c1c504893476111895303de34744a1c3fd0122048c12190710a8e250c49280cf10c231d49878b17011e382455e4d1d86ca254c04883fd03ba007c688907125de34724f5cd5b13d534762a38d5b124a364468dc54d2ad5344611f8bf31a034ab40838065004533ce2c485911cc61e2a642c1572621320e5d68bdb163234249b88cb0990348d48b64c3b975a29647f84c338c722072616c3b7162b12542438b1497e7090c11f92c502452fc60478aac801300240674a4da04e3f1c5fc8f2a9417468c319919a92a7254c219873292a73c240918d21003e07c44a9815f01f6038c07089f10a36008c92d824313b127c60af83db1105254e03294d9003e008c4ec82451a3a041c4a949d9a0e237ac06789250a8d254e23188c30445220e73080fa85430aa41508a4c886707c418c84328d5712644414433809207c42108dfd0a360c7c19080ef086611c690b95b713e110ce2108dfd0602007c2c483330866276435589f1073e282c00c8c24859b11c47a741f1809207c4a59418f831e151a0f8c091009207c4210965683e30acc0248bf1012207740f481ed03de088c133851b0b2656dc90b857d052a108420d96810c8a0dec1ed84f3059a033c4a981f109fe2c367f183ab2266471c129909683e32c34b2481f09483023c57941f1a26e47248e981f1237128465208a1115e52fc6784809181220fe2044c089185902460248091242e0dec1fa876304452f3e28d95b7242e2ece00f83f50e32238a048c0910445195e8e5922504b6431a048c3070b1207740f6801f0092146c792865708420ccc27982b30326106c0484b57890e12545624b25829e023c0819332961b30f46058fdd1845137e26f82f49587112c56148e391c60fe2570c2e511c92b765508aa508962a72021c75f0ec6010a56aca05092a2912561c49515852aee36d84991dd5290624784991959254e80591c10756472a496c4f10cb617ac207892c8f4f254c09e81070f4d286e91980229423123457549ff97e6389c60049f1803e0dec14283f493bf198c23e81970211273e9048fac91c70dec471498b942229924b3c4332b6d035e06b82b292c70b0417a492f860a514a295c92f0a5646b22b9c57307b12576317925510a64454a6090d8929709fc161817c926b096c1278ec092230bd4181891092671a54766491f86f2247a496ce4324f5247e7cc83691f1d24460a582c702f9241603583ba91eb277c15948a59f2e094c7b14883891e3402436ce250045218e2f881b690af2e0c7148b7c908f1ae49a242e1990a2c841708ae08f732b7416f95b88ed7054c263471797562e8c24b8aa48daf023c547463f8d3e4b82318caa5011e28a22ecd5990c660b2e49991b2855b2fc45fe82db157d08c616c8a9483ff121c24a8af681af24fc48d40918f160a342f5405982760b041494045860a0d6c1dd84b1259a0d74278804505950126118804900b237f4690849d06420c7c0f681dd01ee02447af836503fa07a40f780d70c5218fc156963d1a8654a44dc84db0ed651bc7cd8ad51ee64f44490837506de44ea06bc0f703ba08c4024809100b2086c0918d210642084c0f681ef125207a49f783651bfa0fcc61d82430336035c6c541c39586023c52040d7ab163d7c0fe8f5d08e23ac420b83d30f72113406b89b91bd61b240ff94e081af046450d806d811e2a9a02cc1ed03ba03dc11880490122562c7af81fd019e) (ReplayFast.packedGroup 6 0x78448d816f03060e8427a8577260e197c48c810908f61b7c0188385073a08146f1969510be3f0c7e583c51f7d081639283b50f02391c64183110bf61e8455a820516051e0648681b312391c9656e83b5092a2dbc5c48fdd174115de05a89e10aee378cb4a83a91f82345c8104577876a0eac90e90c104a6454a27ac9431fd62ce401283270a5a00dc68b805b20fa41ac86690cf1b4a1c921d0c0b5131a2394186c3b51f56432468b9206850b2d5c27a41df860605cc16080a303c50226932841b084203dc212815b043e52cc06280cb050a1abc0448dfd2cae0f8c19d8ee905661394273866706b608540fb89f507420154a1188151b16087c27f892113c6260c18688e881130a1406580c52966499420d842101ee10940ad821f043608540fb8ee907422d942bb86af052a02240ef8347055e1cac5a28bb71872309c61a8c2f17d2167437186530f011cae704872a83bf456c7d49223244a40f48e590c70ba200940ef43a1a8820e8438581e096cb499414294b3019607dc10a841b08422d942bbcde9290e11f423d857713e92d961429265084a108427f94b30d5e1aaa385c07f1c6d0e86a11824509d20cea142c0cb018a52cc932841b084203dc212815b043e0b5c18c8ee903b20a149d8965707c60cec17a82b309ca140c27384e9056a508c333835b074251f440a8d8b043e02d438589e312422d942a688e991d22bf25b2cafb09323362490c36d06f22aec7b282531f3d1c2e4a18b390a5a345c83e906b219e1c2c85f4815843e02d44c68d8b16222392142c3191dd20b5c14a821f102a0abc142829516f21e2c4d28cc51c12153c2a6849515f90a1610f82850b0d20560ad80c5042a0c6477482d724ca03dc14a821f12422d9417a830328460784aaf881501122f3c58d481597160cac40a8bcf837a3d5a5c5c6ab06f2250a5b2c319056652cc590472b8e562ff259cd14d216e094c906492186320acc31480cb018a52cc9328bfb03c2557c59082f528461aac7d4915b244a40f4863802512412c869738db0962f456c9128253218d2c461da83ab2429267e8838fa91d72431a142c2852baa1e2a4b7cd2d05ca1b6a2f3c6af111e033a120c8fb0bce09022c3c96f0b0e51a469645878b0e2df23c5cd2d1be10a162e1878b0509170e2a8854d19a1161e5d1854b17410b164f7899f15ba0b142e1858709322e92162c5dd16de2e845c482c51fb9267e8e682c5133e51a42c08b708fd71fac5bf858117051fae69686db1dd64d7c2c087a5174e2d545c98b8b0fd650b255dce5106f20db479e49d1a0a6416c1d68fb4923b3eac3198fb28be718cc2f9490da19218cc86848fb923a052a474cccd19b6335c3278cbe8117058445388e911f6022c48648ad8bb2269216ac13b05ea0b540b881cb04751d961bc89d0891337ac06740898eca205404488ad09121124b2149e395762e0c24c8a98934b2de4226854d0f1511366688cf7089a34223c5c54f19a519c618c93528bb333142a6854f1c1232422dbd59115e113d63c5848f185d121e24a8487160d13ae2db8670896b32bc658854d16dd0b165d085811749089e5138581145503a624884971731017611386f700ba16fc25a405d81ee08740428227003e0f741c185bf0dee2464497805d03ca149407486a725ce278c733891a81d303d437b84170d262514774853306c60064000839b021a0b14074405d932e1abc27a86c9082e017448d44b5a88212ec763827f08bd089e11384b5288213ac17a85c70b7e252c76344eb8632089a25ac227010a0c640f580f505ea37a417a830307ce0f742e385bf09be109c25a8d3309d621a226fc4170f66015426f44eb9cea27849374227810a0f9c1ee80ef01ea089ca2086a52882171c2df84bb1d8e2c5c13f84a51b2a21a2165c5bf1d8d089e10e8227084e03dc1c182cb2cea10e42bf891a859703bc07a821d125e1a9411384270b8e16fc25a80f707060f74042931b2d1a21a458896090595089e20b82268597078c0008eac844f0f9c252968d01de03d407b821d019e12141ee85b5010a0a54774892f0706255435285d909d619d4000846f0cb2269416582271642306c047939515412c86801871d1e412c6e59d9395168917664978485052a0acca0b8363000211bc32c89a50bb217745d140e981d236fc1594b179fbe09fcb464b1187060f7402a8e7912aa1912574cf57143722041da95ec93f7198c35549db874a269a476cf9511da3e3a4d8c9fb1e3926467ca8f8f075a3c8a30ed38f0c3925f6249958292bf16c41fa495395e22bb42258ae88f671ecc17a4949a2fe094c89049439e863ec41298f6891cb41047f482531f8902160f680848f37257c8f3478b96ae2b1a053c0a7180912ce4d884b3154d1aae3558b171636123458840b98172049caaa467d9e5206cc7e245ddaa4223922e1d3e71642125468645bd860a1a441fe8e528b0f12544f6844b0f362c3a2b5c49309322b1a1dbc157076d12ce24a8ba481cf31f401140858966039c10e8049084a12cc10e8d97010912ce2e284b301ce109402444b381ce17140f843f1836a06c47a142578e021dfc32440e784ae039c10e8d97150a34ba073c2570a3207a400f84b30b86085c2c785870b7a0f9c1f88c5d1b724fbc4be80e70bba2fec43883fd0cfa2d02259c25703ba007c2b58d2f0d161a5431f84b30f16)))) (q (q (ReplayFast.packedGroup 6 0x5141b186a300622ba4300821f016a058456e81890bba051c8fd8ba28313087c05a88190e4a1d9c0d08fbc828f17740a341618c02267c40c88df10be42a202cc2b3060a09fc6d786c300b105169818293282e1b041b1891918a1047e219833104b63b6200dc15b042a03bc10f80c5003605c40ec811f055e05141f78161004602940c19607030223ec69e41618396020c2b94145843e0024024801b03b2047c09f82af02b6031410a80ef052a2544a2f81610d2231d447d8ed90cb221a4480872b084624d209fc04d1491047e00d81d902e2056c00480c5042a087c02480ef0566199c03f8023023e02942798197027e34e432c8a93086504fe0b8821f07de34f436186cb0b5208d4354411f8566056c10a821f001201244a8811f0e1201141e681611526196208fc15b0566199c10f83ef28be0f4c026891b097a04ac16492990d7e16ba026c6c10d9253cc9a9401b8012031410f804901de056c0fb804d0036078436a86c70db204fa00dc04d055e002400d80c5028a087c02481f7042a03bcaaf83ef023e0bd46f48107004602940cd81890085047e17886030dea54a42928919130a0f641ca810c81af24a408f83ad123d0136062815b0566199c00d821f001201240fb815b01de0a5405a80d705ea077c6f487b3009a1aac4c6897b1349035e10f83ef028a01240fb829505e2035ca3e84f3253253bc27b80a5084e1b4c242865916f257b444083ad123e176459f40d785660c1410f804903ee141c2ff86070d1e1a64339896501ad141e10f804903ee0bc409e82b3060a085429280d7050624b433983d9128a141a06bc2b3014a0a4c06b8023072a15da2f3c8ad16f1161e0d988a48037087c004804903ee03bc0ad80c50036078433386d50d8e1b64159813f9492244200dc15b043e002402481f7027e006c157955f07de0f342ab82f10c061bd46a189190a6634122abc1f70f6621a200dc951043e002402481f7042a0acc2ab83cd07a60164311857700360d8202cc2b300b2246c25e82f529de4a6434e84268aef36fc4d185248aaf2544482835b09e251f2283d609084d13d6237847508f224ec213448792a208444e6958688672674807430d90ae2cf20b0d58b133a427c8d88f89114643e20a2c16111fa23c447b84491f3504ae385866681270ff42c34009819a04ac0ad800901f6038446d8092825704ac19c925b0012056c07d812b08361094323842106f60fa407180e5028a04ec05a8215043625d41fe8f310f020c34219818724ba26ca186c1ed061a101c4d991a12346465c1e29184880f508c498430da3360c347fd43a18c72555a095c009084a056c06884210676018c3b9928109ca13a4276821b01c604ac12180230c8e3cc41fe817b16f24ec426789d90d7e0b52199c17302c223c446e808992420222142c5070be509061588d432c720bd210cc50b0a0e141486842059ed63d141298fb282732b3424a8c38809b0a140264089939e2aec1298f6706e2452a026c3471319002610281fd0146056c004944103c2108404483e90672499420d80f701de109406583df06f608640268139050a1ef44359547090d04e630e81fd043e02d420385e7131a259c09c82af1aa63c1a09cc4f31eae2d02026c0ef03fa028ca20815b03c20864065926501ee087c09c84f512ce0e847c68d5309e601344d98f4f110218f41d589a6827307f4051815b28820784065926501ee03bc10f86570272179c0ee89670482587c09180cf29321e9a120c61d288207f46a9858909e6029447a8f5711a248cc56e8ae129a508660ad821f055608641908240827340348dc91d31f0e270401294708013081421080890672106c21281fd01460fa493280f701de056c10f83df06f60ccc69a81e100120a144358487074252d4a5b40099ad2499410f80b50aae07744b3898d0436101c09c80092c3d04e60fe92ef1aa627fc09c8bac8aaf499414a86af04360854243840718ea38245ff86c5070e300a203c9c116350cce6b480cb03fa028c932815b043e13fc69a81e10aae259c1d08333055608641908e3b080d0cce10f81dd06650e86690921713f50cce4b384ff1d5607f41998f8d25de354c48d82b313be2c341d08bac8aaf499427f84f58d5e1aac243d423019607f410a81f700aa27d427786628743121c2258b14840b022420d8421084a0e8410281eb07be0c6477481ed042a0fa493280f7052a056c05a80c506f634d40f084f5050a37a417a92e70cbe36c423d854712360e140c185770f022b0c2ab83b50cf91e065a08d9089eb03f477482d7052a087c05a898d16363d5c0c184f505ea0b1ca1185fb0a9a151c15789cb0dbe1e0460b88b915791e066028c39176e4ef456345fb980e382461a44f581fa0b5c10f82f125ce36c42a391fb09ea197c23d83850aee382445c89528aef2edcac48c1c89eb087c62d8e091c990e8604481eb07be0c6420d8ee903da085416b842107d2499407b80ef052a056c10f80b502e651040ef80a3047e52fc6d781e106f60abc05286df02120e8450d89b2874326347ab85dd15ba051e5b7814716bd081604481eb03b207b418c842107d2499420d80f7084a02d410282f528461aac1b2837b09e9081621081ed084a4b9c6da82f1011207ac1ef831908363ba40ec821505ae0fa41b2926501ee0a540ad821f016a03141bd8d351b62) (q (ReplayFast.packedGroup 6 0x5844b0645078c7217ba27ac4e92931137e0668a86897b1f44a11823e80bb087c02e44b5899e1c0c1f944b1a54a1a1a23cc4231bf911d61c3934e88e31b8c2c09406887320fc3d487350fb651d405e440d881a1bbc942440d97421ba45d143df87be48aa1f8c6c313ad0f7e1ef953723e903a61f88aa1174a2e4420580e887e30fc424b848b172e102c5cf43f1953a2a9c205858287df057c34443df87620ebc81f43bb893a102c3cb84cf0d925492059c03b01650d861628afe86bb0a0c0cd43598b8a012208bc14f011e045a199c36d06f23e7a195c3a722010b260c481b31db10b1e1d88de2858b12642468af6855b0ea48f2422f845e0cea145c51b009109a657e8c91199a0f1c66d42419e3a004c7b541e19c6236fa0efc4390a7a178431341cf9832160460a41cd8d861b2c35441cb851635149bc41a18a4a26120cbc6610df21aa2035c06b282e0d8a06bc2ad01ae0b9429a418993fa26420b9c471154904de1e78081026e1df2033c69f00cd05b633088fe82c306cc7c7415b8db62a6457e854d15f5051e28b9294827f02041ce413987e226da09bc479073d03f6106896481af319457240a38d8e4f02004c0cb0011024e769824f04b63db2031c56b0271006e1d789868013024c0fe80a3019a006c031809303fa00240ad821f255a4a0409b80fb0cce008c07e8215043607a40ee89750cfe15b45f980d707be0fa4a66813f08461074983968e827f41c432383fd02321e0206bc56d07fe04fc211841d2d1e361c9d886b101ad04fe838864707fa151c6d589ea81fb024c0fe801b00c6008c0ad92ad0cce002410d80fd07be02940fb8083134607dc041864707fa5452052c0a524b503f600d92ad02b6199c09b809303fa018c0119281001203f4211931903ee020c43440fd842a25d410d81fd043e03f409f925b0c8e139427483fd06c2090c6d580d3181a24947b790e5035a2e0209fc21b03ee072c11f864713b103f69d8804d0d5e508424283fd1b1603f492d85e702f503f60fb81cb27f5029627288828127033405282d7003600240ad821f2502024c78483e300c604dc07d80e307d20d7410a821b03ca25d409f83fd1e6236ac5bb8b6716fe1fac7ee409383da086c07e801b02b6024c09f80fa828b2a5c0fa8b6c827f191c95b86030e420b5207ec01b02b648f2049c1e50036056c10a82d70012024c1ef8063026e0ff494088830706476c278853d0486222c4a284de8127056c00d9281043e006c03181991e622de404940d787fa3cc46d5832a818b2df42e18cd2815f1964a8a83311ce63b62052c0cd255a006e066821b003501fe16f940c808b11bc4f0401b8012056c00d816d0146496c0f481e503ae139c27485211e26078403f93b1008a0abcb2b8d43048637d4167808b819e10ca022c01b02da01fc1f483e302b64ec40518f1303c2496c27381e503d203bc00480450c963ba41cc841710d1011629084e909ce087c0228df50866260c4b78d8a80ff006c0b680a302b63c4c0f0821524b6148427484e703ae07940f48009043e01fc77484170d5e022c1578d4304860b3cb04886881170acc3848775271e189427985b3097901fe00d816d0146056c78981e124b6148427484e703ae07940f4800900fe0abc09f8d4304860b3c067808b1bea10ca045d5291a6613d4434407f803605b4051815b1e26078407e821524b6148427381e503d20a54004821f00fe12146fa808b07be0e0c19e865908660cc431980af0a8e02946588c9b178e12844a988cb02a62f9a057c6330a8e029425a8ca512a6326c6558bc702a61aea052c2e51c122c62045c4850012087c2f3865880ff14842748009008b34cc213847510d1006e00d8215008a087c004804901de056c774807f082e595c1594045803600241f48215043e01241f180ef011607f40fb8045055e595c37f84231abe24bc2928d430efe272c25881cf13c9011600d83e3043e0024024808b03ee01541f4815b042a4ec415988690cb210cc2648983008a035a045c01b07d203140ad821507c64ec407782f506060784163810701160abcb2b86ff1396108c25880a50666008a045c00902b6006c9d882f503be37a410a821f00920acc0ad93b105ea00241f180c507d2199c1dd810713c221a42118333004600c476c86590662035c10f80b51b16217c12989b1132101fe18281448037002400d8ee9081610741fd815b042a087c02480ef081a0a544978525028a0accb1e88a10c321bd40458269015e07dc03f810d004607341ac81ba815f087c14a800900363ba41fd840b02b603bc0248215083a24bc0a282b32c7a1bd404588a1081a529c6a1841703b209045f28023015e0d4c1f741458eea28c43128173111e09a2095c4a51a65016653c88fe8037006c1ef80ef0012056c10f8383018a4c0c02c8055009208540ec812b028e051415784330d22033c47d8de8828b0a5415981450cce223c6f44147894a21a2095c04d027e0acc48d866702560b2494c84a1131d051616280cf1e9d016600d83df00120e0c062815b043e01240fb8059028e0bd418181df1bd205140f0414785e2180c37a8a49125e246433a8c5103c1016610f8009009207dc00d83df018a056c159866700b20bd40ef8de9028b27842ab40598566087c004804903ee0b5c10a801b07be0e0c981836501de0a541788059282e) (ReplayFast.packedGroup 6 0x1a0c31584ea8d4b23cc477821305da1eec59446798436176e5b38b83018a4e7c0ad41d5802a176c0ea4657855e174a21cc1550b36027c21c88908c971e2c6968b668c3b087c04245b3802a03c404a456f8e060f22283c3cd185113d63c18b1c86b3005436086c90da20b4c25d432989ea496a183c13b1b050c16247873c860716fc2d943018a0e1da484542f7802a1a92069c1fd01a506062d3895e802b0604194830705ee005436783030db21b1c18286d506021094732854727f607b43c9432985ee37fa183d26500290bde69a842500290ade4fb8b808303108400a40a38c66192a00ac2b7002a0c1c05181ed17f6373c19440a383020bdc0518d188303060430e8181002a021c6c281ed056d06061838871060e005415b81ed030220a43ac88bf065215ba0c0c181002a4fb45fd430783ca0ada17bc2b703ca0bdc00a82b703da0c1c194c3b31bc90c1e4638180856f0adc183801506520d644388dbb10ea2fea30ec0a31ae90ca61838d3b002a0bdc0c0802d17f64fb41b99508860f07a415bc2b726320054181830705ee021c0fb94871a7d0bde05182f6856f00540c0861d28820adc2b7802f06510ade36386cf0d5206041818305060e079c0eb8d791ae236846d38d6b0cf20adc5e14329814635e46b88da11b4e07dc12d852f0ba206e41948d8c8c3b00541828301076634d46b283fd1cd5147612982431fc111de30e8d12840f1bec18f82071c750b3e7d78379244500760eb81e524b64c6427284e70a3a229432b801d059e1b2435f86411c2e47d200ed1b123ea18cc2a38d43003a11da452d25b0a3a07948d88251228a195e92d84e90486099c27a91010a3a07948d880f705563e548fa81ad27ba0de431985dd0cad228e932805c910f06b42f144c38896130a441c76100ba0fd2435c54d170506a60d4822290c70d3c262485782a25212429c365150e14aa427ca951a4e2b7a1bec04106fa3f62140c28112e914a62ce820284c709941318295278d0a360dd828d0a521ab241fc07d0e320e720bfc00502fd0d1601b836f0689032606486dc902b032ca3147ff81ca12dc73d47eb8b7e0fe21aec1fd06b9155e05885568dbb028c36e47738df21dca2f3c6d10bcd01a606680688b570bbc56d458d820e3102145c58d0515074e2d581d28f7b05640048c848f77055c4bc47a7a0d237e23cbc30313711e0628c8dc28efb0fa40424775893a58ba3b9c65f2b5d1d9e09391e68793057c24e84ce870f027c0818387022e1ce43ea87f707921ae4427472b82022072393c95916791c962ee8b7516960b94553470b8e161bac3768c8c8e17334c3798c908d8b513493f46bb8d7e1dea351d2b70f7e15ea34fc24b001516f61e68726890f121c24c849315f1121e6b78cd485bb25444e69625090d05e639983f88293002411140a38d8e1b3c0f780a303d61aa418081e706060c1436a8641125e0ff443893fb05ba394a051c1e701460c143908181010e07ac0a485bd0c5210942b78d3b1ebe377c4648d291a6214bc127817882930524051c00901ee028a0a4c0090291028e0f580a2829310940a445bd860a1c840c081830daa0c0448d41498302060c36c81490602005c2bb40a383de0c0418382230daa531c21180a30b791a760668084885f10bc8b8916d0cee45ba348c0092d0d19fe32a858126590fde004801f07ee1a2233ec9ad135d198e7be82531ec1195e92a92428c9700ac2f9c1a70ffd0a1e285941482df05bc1438dd704890a1e0b78287119a008a1aec73f258908de36486c1046e0d722f3c6c104fe3b1a2f0ca2b142e289c5148a2110c6288a21fd2b70f7e2352192c33b084d09ce76f843e83a329cc535844b14dd06960e88644834700d4139400b8016438c2f3907f064a068c0d2912f01ee3db2192c32522c217cc06585e08be7192c7f785f3228e0c941d991608c9717cc8a3832522c21c8c1d291548be717cc8a788c522aa0c948b084210752457a2f9c5f30e9e195c7f7832522c217343258d230752455232bc32522c217cc3a785cd075a45544628657229d192e00590e322be104c32546578016438c20d864ba2ba45641b687ba864b0c942c58f6d2966179c83f837b0c4e453a192d1470be61d4441187570f6e002c87183251eda03dc89793ed22b917ce2f3907f0a16393c27094151eda3fbc06486dc838300fc744400b8cc6179c83f864b1eda06cc2f98207221a07e410a84e10e9e18bc42991550cae002c8b081ed010a41c459e400b8c963db42f98207221a07e42f3907f09c21d3c317885322aa195c0d9850b0ac6070400594908cc7179c83f864b1eda06cc28585f3040e44340fc8217042a084c27081f10e9e4584317856310a607048aa800b2922195e1bb8371228e23148a7464b8be6179c10b82150c96458407b81ed010a41c43238d8a8c9717cc109803f02de179c83f80f7225e06c40098fef03d644e483880d31c650e2628581b309c20dc41c445f38bce41fca53914f0c4e3db49b0943b0a7e17ca034c38100d1189e28585ff8366524a2f9c0f726f1179e0f485e68bdf390496494a28bcf45840f385e180263fba2eec5dd05d60ba459d45dd95220b9c54b45d99bb222422e1c3cd070516be00480848aef076c44344bf8d8212fa2b9c1d71df115ae84383a5211d155e24387628a6b02141f94521a1f6413c12990dc8a2f))) (q (ReplayFast.packedGroup 6 0x12c13383b508423b6a133c4550096231429185591ad20ed42868ebf0022099c77e450d895a12a4250850c8ab323142ac93fd0d820eea2acc3690ee6012c25784ad0ab2338c2c0856f19bd156625683e107c61564541858114fd1566256808f161e16045854523895e12ac25684a90a4633bc66e83e314f6023c5834523918a35a2286ccfb161216040478a7c88ab004402584551d320ed420b8ea288ab59ac3f087ef1d3a18cc25684a908a9135e1d6804a871f12bc256951280970da478283690022012c7628267895a12a41b6869c80df12bc25684a906de00dc73e834280970da41338ea9118a3b8c025837d1aad012e1b482671d52012c1bc806f06d2004425784ab095a12a419d85030a46379c31981b308a21fb43f88713104a0e3c26b855884cf0da4286404b86d2012c1338ea90a1b00b478283c30021099e1b4801106f60e047628f051aae18cc5fc92651bcd012e1b28011095a12a4025837b070214342b1863308a21fb42e6945d076a099a2b1c5630f8212b4254863328ba1144b3f8eb68ac712b425488968a1b3aec6a5945d0f8a1d6427092651bb5099e2098ebe837f1f043f887b080970ecc0088365095a12a40258d3706fe3a2c34e8e9c809700440df804b09c2371a0dfc3652971012e008850d06ca12bc0258e8b28ba14b401b87c50ee207940eb8e771c4251240b48563287e38f43eb82b50b920912025c01106ca17442578e9d0c66012c32383ad1d220f345c6404b8c66174425684a9009638042f187f3104d012e946854100961d7c71e927b04ce07e40df81d71c4106fe2b181bf03ca39da2e8c50d035a06d47008e5b03ca075c73b8e2102d2158c2e88e8b251a529c3af8e3d03f2099c0df45d1864e517429685450e9617242e894991c791ec625684a908a51c561b2945c8d3b18cc458945c8a2738840388e90878712b425483c289f318cc1b9845089b3144c27c92db0f621364931467b87623bf41b38ebe8b7b0dcc77e436983d20da21e1c3731c6a13e21b4c009010a07bc00881dd03da52cc1b48d6d1b0259e46bd85c504b60f0c1f98d990e9e1c4c5a4807106ce363c1e68d8886d30044004808506d252cc0f685bd0cf639dc2e280491d06395412c869c8cf700440048369010a52cc2de96770e9e1f7c33d966b2cdd19eeb3b874f0fbe096cb35867b0d3b0dcc5a4467b882e3a622dec4ad095217140248ddb1b7a18dc22a87ed0fbe59ac20b8dd486d302140f780110d3a52cc0f681dd0b7a371c6c0802b06d116f60f687150b7a19ec08983a31b1d1c566ce83a71db51a760f6808503de0044a5985c507e601241e6869d1bc2061c7518ebf16920d9c77e469d83da16f433d81131b0259e46c4825b16920d9c6cc45bd8b7a19ee73b83b11af516f625584a90cf6126c40187590786358c1d88dc68787096cb3b8db31b010da67108e911cee1f1c38a428786d25172008c0111e2a0a1cb2f42ad8ec239642648682850f0a1c1e18dec850f0a1c717801103ba3c52143c5bd1dce0a1c6ae80111e2a2394757869d1d960ab43e287590b8a1f2c02481af1ce11a761438d5d0d3a3a044638e1891cb1a7400894b31e2916f634e80111e2a0e9ca598eae850f004478a82871dce162c75788e9074e36a2143c3c31bda23940088f150b163abc34e8e810b7a38646d481a7050e1d5c78587b706e636b2472c0111e2a23940f48dec91cb3b2c0088f150b163abc1b4945d0b9a1ebc6d6469d80223c54472869d1ab923961e18ded06ca06cc4728ecb06f620b475748e5878637b41b288e491d30044b2d47c78f8e01c2472d3bb28b90f0e0089662869301041bf8fd880730dec19d4011802237b49328eaf03ce0ecc6d44011807236a40088348855b12bc256803706d60d0a01cc0111d5e032c15640118072009c28881b32cd212bc25584ad0b9a1c4c3ef94ad1d9623147738561071e0ea40088f11080a104c77b40399aba03346ae80c91b5200e41a4c3b31d5d00e60648da9005614441c088e51dce231476580390786386201cc52d095e12b40d3803920e610441a448e581920eb46d442ad874a1c8c773401b80360ab48fa48dfa1060ecc84748dd9122554470348db82aa553a46ac733044523367cd837306da39a23ffc7ff0cf915960728565250122fe0a7874c917320a401148ad82fa197c36745438dc64d02146d3530a860a32452c9711d8d0af608082bc8a3b400428e8fb891274984013948a82f317141f981ed03ba05e477d48759056248a438c1b110e105e610e8178905706c441547ff8ffe06c441583b310e306ac82d482b83563ed23ffc8950766248a00ac0150ffd0a0600a8280851b005414643f7802a0fda0b7c01502dd03c600a80f0905300544494273802a09ca21fc015087d1e4e00a8dcc81fb005407e478b802a252a073c01501cd1da600a89328e7b00544f946d9802a20aa36ac01512791b3e00a8d948d8f00544b046a9802a2512352c01512ed1a0e00a89408cf300544b445db802a25d2023c015008d000600a80008a67005429944db802a136a25dc015097512de00a84b6894f005425344eb802a49ba231c01508c500f600a803c871b00541c641e3802a078a0bec01502f9052e00a814a85f702140fb42e38cf2287c2ed8b8116fe2e0c062834f0952056c4e293eb100e202442286a516ba0bec32a82e32856) (q (ReplayFast.packedGroup 6 0x25fa235c08f11b5117631b961488af06ac82e440983b227320bfc25b0a2a173cb42845d108221243ef875902fe102222ac009003e4a0402080eb0045114e10f84510c8e531c30b92b70b7e07bc10f801f1d2a181204ac0eb0129110e3218a57080b186c4e544038dda236a1f4c6eb0d890f0e4ed95e88763005c10f8450871f16fc0be436b86e60de47ca43698b0a1a9a1adc03b07b10d0e210875a86832cdc86443378ad6420a168d19d23360ed47fd42b58c6e411a059c3d101650ab60af8666850f38cc1188a9705be2d6a118c2e50461099e1d583b51f4908ae2ef82f1048907069269410837f0f4c1ad41af800219d2002c00525e905de0028748825f001409740d9800a1af203ac00510c901c6002881e80df001440d40478d321a3c0be403991a2342a008c047033d00368d1908d04a644aa002c01106d200340028ddb03661822008c00d05a1001600680111d3a147c00680051d7600e474e400d801a01c4008806f00ea01e403b80f301ea079c1e184551b8e34dc72d8e911c421f3401381af0ee21d649578177056a092ca778e3c80eb39ec038406f801a0024038809500e20044039807900ea199c2758721083a01bc20f84551d32036471e406f801212bc25584ad095211f45838cdd14f633bc1f084cf1bfa33c437c8c9f186e33d2006c011083a0032025c01f0045003600680c900e100361b9801100de351c1b48d1f1b5a1ebc3ef804b001a34aa037c3730a1212b4254802929c60cda002c06f050e17343d781bf06ce0014038826703ce36b46ea41bf800a004420e8eec80df01bc74e836d037e5172037c06f284e0042037c3810022001420c8eed00de351a002c011084a07040028e9c8383001425684a904561f843ae87ef071e0ab470081c108a50ab611587e10eba004428f871506750706038836506de070469b422b800a012c156807106de0044212822b0dba34da156c011084a38f4006c72107d253ba002c4af095612b4156836706821014201800500190d0625784ad0fc21f943ae87b506820d0c2688e04855b0ab43d785cd050d0ab625584ad055a1014201800509aa0cdc1b582d180e203246a542ad8fc21d74143400d801a13546aa834284e700241fc41138012283206cc4d3009501c606c8011084601c416883a707623b6a06cc0d908ae036415680110a3215b4235841d0936087c30e801f0226110c1398133079a133c3b0411380e20b4425684a90226330c1d885bc8227087c16884af095a0f84089449b802215b4235851900e20cd425584ad09525a3c02486a10d163e340fe83cf0f021b1c24d8f0919dd126e00886a1095a12a4a1186b102624ec493a8c2718ae31e44848ca088d7146434a85c10b250ab6008872129de0ab41f4445780e20b441d983b11e1d0fa600884af095612b42548423083a508c3a38cef19ba0f6c66042ad80221c8403882d106ca108c20e87470a0e19ea038c011084a01c474e83791a6e0d941b684df1d1508b61e68041055908ae1b780cd1a6d044e580808f14ed01c6008842305a200442128ea300e2135c2e280110a32044c2128ea307563a441e69459298a1da2038c2d1022601c4008842506fe115a038c011084a1d3c38980711d220f341f487df0c5e517c710849b045650fc75485190c3a11aa115c011056a53bc71e822d04563b2420a8e9889370044212874f0e2601c47488ea30936135e1da8ea889370f3400885191d4a1874a2c94cd083a4c1a1f4c4af095230741f48a3f011e2b02089c01102261094745411387860044a2e87c50eb2044c75484d708af34dc27093191b8d044e1e1945d0f82200422b81131d21115e00883ab08463a8a089c5c50ada004428c84ab0952516422b866f0d423a8c73b81130935135ea2e87c50eb214141b48dc7282a06c407b8e5a80e301c41d68e2103ba3aa21e1c42500210b4600882d1084a3602168cd99095a12a416884530fe21ed46d68d6306d34c6400842d186e63662133c41d0021036621180108097175c06c8ec880070dcc001401180960da41688da304ce00441e18d930b9e1084b358d991b3a1f7c33b88410509114604a80ef01ea12da168c0c909ae13e400885cf095612b4228850d05a23aea286c3fb06f2158a228c26706d2004446284212cd61f843f784511daa3bf41d48f0488a312b4254845089f300442e7826706d2352c6ab86332cd61f7c42084211e2e354226bc26709ae173420d826701920da42568d471de6383c75b88c508423b3c1d48eee89af079c064874f0786351c2708dd48787106c133c4f904ce012c1b483c31b023aa475183a90e463a421e1c4d709f2099c1b483c31e1e0e943918eda8787135c1e18369075e3c121e1c36900220ebc0f38de7005e0f0a26bc26709ad13e6133804b09f2032c6c044f98196135e02583691b460ebc6ce445580f201dc2894267882e00441b484551d52099c74c85cf2cd61f7c42084d71cee48a40f38dc689af099c22a80111d3259ac3f187c903b238840388d231d21115626b84551a9600a41bb80112cda59ba22ac00909ae099c27c84550e46350222ac455002113e6008845506d20e946ab44d78192099e02582671b01115625684a925820dd4a7142678096105c6c9804b00223664b3587e10fde12b425484f88097012c1d9826708361152228c63306f21142133c45509ae) (ReplayFast.packedGroup 6 0xbe41b489e717422d14746942f024e55c21b4c0850b1e0fe217ccb6f05ca2d12062c01b1e1212144d980090cbe0be4060821d2b5a2e84042854b01890be632f82f3100904ee00d8f091541006e4df8495090a0da400d813b0b5e19c209dc58f003712144df849506d2030432f801b0e1a279c16b8a9102762a647508616827717b41b480c10276102c54e82f90c2f0bcc54b401b890a12e44df849500120da432f8675153204ec2058add0c2e10641ef8723003519d624a8485137e0da436d46718db62a6230bc6af0d4e0b5c37d9241152d04ee25c83690cbe16bc09d86af0d4e4b9c16b86fb27262a5c56e92408277229ca5b865f08fe04c409d840f052a16bc1b480c1001228040ab85ed28a22a7495986711dd1103e07d806511710da6004865f0c0626ac1b484270a36021419d4369881e002432f86f50c0613e4524861706d2191c15881f0855b4ab472f82ac8cd34d7ca78894c8cc729e44d546438dca1d9c9fc46378932540c1748c208c6322f4a58461d90323cac4da8fae8c1343cc0d18f7e8baf18e406045b3a18606cc7d344c38896486497584c28ac7153461e42918ac60a4227dd40309f602d2275c4eb048513b626b899283f719a446040c389da07ea059c0c30165031e06385b2850304ec14045398c2e192227cc60309f106fe29c81be82df05bc12140a5a4ca029205cc08f0171174618487a6870f123c1c345c389ae2522233c8711129113649b8956826f1b5409b41cb81c6072a199ccc5089905c619989ce81cf05c407344579d8e0a241b0424dac1e06c422b41738632036e06d84d7049a3f2a088c09d103903060b98bab022208745528ba70a8e0bac37180c117462a940048a29029e044438383c9173a1604318812087773584afe411181822e8c784811082e703047848ba2822317440608ba307ce2dcc0888b8d043e28a431880c117461c0c5c0821716664e9c39787d508ce4c945ca83bb1739044606083e1174503060b98bab154a04440608b62822312e40b9871717562a942e1811116e5170e2e18b33097205cc38b890712060bb410d8a2901ba08745d345c382e6084c10b85d082e712e42e18b730c3a0bc4304930f02e62a942eb93948c13170c30481488b87002451486090b862e9a317d33d282518765b18609174e18745b9821b1452170e55286850b851876552810105b618740048a288c3b12e4304840d23ce2a92304caa5043e28a410e8b730de618245b182db1131182610e8b730de6163c10f8a29154a198417889e70a8e12841728b9d0bc7040c8f345d785ca151a2e8cba717562dcc55282e902a212642c08d6126dd170e1098b328b831c0c74345bd8c6646222dcc5ad0efa0cea2d6c5af0b8a09ca2d3c0770c89168e1e68761008a396426584c900021a0a2c2c2ed074d150e2c085428af307acade456b92b6409206ec0dd263d158e9f092ec88fb11f423d813b27c915662e18868849b09347db453585ae033c0e281f68a671bf46a7402f805e4f4479d80251f79148ea9485a90b5a181205bc5a70b4616946639564801b02dc006451585da0bcc54445138b8a14d2286c6e72d1226ea284c3790cb1111602a85790e7907f607b81fd067f109432341fd870249942c58421084a1abc2228925083607f47ec8019008200fc45a89c3171a2eac5ca8b81067e46f48dd8677237111161c081fd088a034419d84e709d2147c38c846301ee191c4928547113e041c085873f073e0d6a222c6c3019a3a1c3f544138b8a1ffa1d3c7330e0a09ca1adc04106b50d9e072845508890c9e59e8b67169e24245ae42d186f2178a123c17513a905ee1b38d67265e36b2065c7bd0e362bb205bc29509ae49c2034c03f00d102d605a8f770196031c0f7919d048e02dc8bc40cb816a3ddc066817b0b8a032a0bdc0b51eee05eca7c9268848f02d47bb817b29f1032e05a8f7702f6032ca7c91788197032c0bd8335048e46740f78ffb127e0e9c8c684a328b1091e19a857d048d032e05a8f7702f653e41fc917901964674123d269016f0e94391918c816b02d405b837b2306189c12340b7816e02d41b2804f24d2079c2dd8c4c848f499484540b5816a02dc2848884816b02dc8ce80b521d6013c84585bb09c214248bc948d074a460c740918c816f07a42be850d22f2422c05a90eb019613843a785cd048e463474091831a2e0e24a3394ac816b02d428a919d03de3fec28683a722f102d68c68523006a060c05b919d03d2032c845885f016a05e205bd18d0a4606b402780b71ff6079c2898c4c816f009401a81ad231a148c16880b7231a14bc2e69255031a0ecc8bc88c523060c9ca568d7d187d0b46043857d24d2021c2be82d10826107c8ca85cf233d148e1b88377230623148bc4515875a3fec02783a522f2079c289cf77211614241bd8627230514360bd919d0676032e06580848a1305ec19d40cb819614242d792688a1316bc21082d08a0f198c79b450581ca253a27cc6f5123113ae3c9824486c305f416184ba858b0b142478360858b0b1466744c7a94e3d5a1a7c34f098d135e12c869e89a714cc1c142a18b720a8426944d5866218cc32c44d39452299414e8a52845b0dfc11644d1ad0607da267c1e511a912be0238db8805f00b4014802f1e3112b6346869702f912ae944964683f7139427381fa89531ae4afe449b8562))))) (q (q (q (ReplayFast.packedGroup 6 0x26a4047856a8377142c2aa41959412296c53a866914d9041e21280d501ea191a06ac4212cae002400f8629020e0cfc14a80490562499407b80ef08365974291836506f60bdc2128d432a5258e42f583f506721c645d981e30102008c4368691032a06ec24186ab149a070c59c8b1712862fe486280d520f9070e2fd86810b02070c910920b0856488a1fac00907e9148e210965704e5041e19f84212cae002400f82af048612f411f84f707ea1c6429181e31766041c1cf462d8c5a2d123a2ca4f14e628f452a878314e91ce621981e505911c8eaf681e51335008642380208527052c4b182928e2f13e45754715a34a45fc1d2919282db0bc40b64137826e04fa2d1c3650b46233231ac63501811c4e0d681888e1b43347e383b32155116e22d96050b06122c55346e783663f2236ec3ad1f45152e2a5854f018119c6033854b018118562c083ba8b2751ec20d84468adb1504280451388421aba208c27b063e0c8476e43e593f2334a1f1c0b509f618d43384355a17e43341d68fc685170bd4067852a847b0bd41454215911616bc1f28215111617141f983cd078207a40ee80cd0dba08f400d8ffd230a444c8468f79295a10443e54215842a222c1f2851306aa086c0f485af019a15b41f1823d17a915b644585af07ca53342898355043607a40ee821f019a15f40f694c9047a18540338b672c3a3a5a289c5af043e15b41e694971f221d8437c859286ab0d54066c0cd1116144c373888b07ca16bc1fc8dfd03ba3bec382c03f0d891b9e2e2888a8dbb222c8bd81e9047a006a1b8c3711125150e2a18e3e8db707144c046c780120fca362c009003e22e235ec0f300124ec41fc46b3894e03ac08646b180121142353c8df1f7104be09787770a51071e0e3864482f702d48b4911f22c645940bd90808d4b1c0c96f46a191562452288c5110ea51a7e67c8e0919491a760aa8151141d1a26004801f0d1100560af80148d330bc49a44697892a47e234ac0e525a90bbe2d582ef00924b42347c6e509264542346c223063207da345cafd0e16334c3cd8a728d071e2c76346819816382461c428b819e07f2024c5c500920a2c2dc463b95ca2bfc9cd8af68c2b019c5938a8f1f021d122b2c2f110b112a60e289cc87d30a7421c436985e24b4a03dc07b01060f621b3ce09154108260d38f4a83e3516c95686a482e705cc7f140978aca0d9a033c06717522a8c04b820905d62d1a04bc3e90d062e841b480c1012e113c5bf844b172603940f8806717522a8c1558b55168e1e0c2f88b6109524e8c5cd44a98216172c33594c926fa0d2c02a43e986d203040f8806717520b5c10482ab16aa2d1c3c182ed16c108260f8868317420da4060809702ba112c5c9806717522a8c3728009144e4a04027879a812f07c40338ba90d062e84551849706d203044de880710124a24422815d07d22d1c17585f125860a6c2d086b90ca62d545b08b9b01c6042c0a582ed012e53240dc820904022cc21f4c6831742019c5d48aa306d2030431d8b4683e32a8c0338ba903e22dc21b4caa306d22dc40338ba90d062e845a393c9010a2d821b4caa300ce2ea40f8c683273e2e82042c2ed1b2d019e3418ba1010a2dc43798009144e019c16b82f10c2a2a8a042c2f300cf019c446808480cf1a0c5d080850c062a8c2508b9b020607c443d82f300b2019c145858913d107c65518009144e21ec5b886f323ce0b5caf1866111fe07c4033408587d22a8c341840d168e021434084a90012289c5d081570036023c1b444a980120b7c2548b608d0300245518683081a289c5d084a11736138e04781032aa90216551868317422dc41728681010a1214a90408587d200245b88aa305ca1a0c5d086810f5a1ea4042880f0f4a21342068a2709c60bc430ac89916c1138e55180c10d062e8435793530bda138c5c993930c2a2e6a1f4cb4707d20a543408a8516e10fa65a38683001203045d08b7f089e289c551808f0d6e2dc410983e916611a0e00d8f0915461a0c3468b9b093a1a2c5d4468d8012289c0478b71078e2ea2345cb470012289c047868316e20ba4b2b80c1054a540c61587a88d072d1c0048a2704262cc404e870725be3c24ae2848517522e6c1758b248d030a5415282970182205c5aa461582a2122c6db44698206023ca148c670e721acc3fb84688bd718542f5467b99220ba457e4019803206443b643e9813a0fa2025c065019a012a33ac44f2af919c682083b323ed185e31c917e84930924753910901ee19d2124c67121a2079c92d84e509d207948ea80f700ca03cc8d284fb0c8e185c0d5854722120924280816f001519d627d8647234a06ac06046718ce203dc8d24671852a13ec32381b10181185e27d858f8c8e03022a1c1b1151512ce24c88aa895302142d54369898a4e048f342f985d6190a13cc1b5035a09e209dc1e50e6503160a7808f0a85006e004801b02762a9c24680c5153d04ee00d8499091e2e7c062c01b096612140628aa71bfa280454b81552cae15bc0608aa30b022a5c54885dd09521a02062c01b0966121424c8a2b169637f45ba96570ade03045d482a508722e3c1ed854b1705006e784801b018a04ec4d9800905f20bc45af810103da2d145b78a25011e13e40608e8d0dda55c217ccf09003603145b7813b090a26cc0048a25011e197c40280c10dda) (ReplayFast.packedGroup 6 0x3f64932925b0aaa13a436886c30d960064ae580cf0d660a2c49283c907c900b60798009263207a435e80eb094e1f0c4cb400380063dfc016826b1f1100b60f78f21005a0ed47c3402d800610847bf400380060a9479c400383de3c840ba800313a601241d98f88800707bc15e87570f6e3c8401680031f09091e31980c083df0b6c0f78f7f1f0a091c0608633084a3e2a16dc1e70d62274a0f7c1ef1f120e946918f82848f00242288647048e079c79c4247848e0b6c1b2845300120fcc1fc83d507a615a439989510aed091e7b78247084a20b47bf431783ae3bea152c1e91f12079c1528f2085b71d947c242bd8a161384a0a8f20854b0ecc9328f7e84ef1bf4a6392b7042e10120ffd1a504a644b20f0c6f707ba22b20acc159084203241d841bb8842005a0c1c2a3054a03020acc0c90b8a07ac3578425076101d60f5861c808f0024023815907c2087452d8c87043a0ce4572808f18121cbc3fb8f09043a2b94649856700e9056610e8047191a2b940ac924b101a06ec38581828377011c9f582391925060e648876b086a32249e28c8a82b3011c5728009191a296c047842b24fd011e0c1829500120abc02383e102b228245348a7310ae1ea43cf8f0914ea159c2b78a6c82b3011c78480470612060c4c1829502aa0c3c3d4800907c20abc39a84130dda0d5c0ac85f102aa1c0c96f856f090a14342598af682b312cc55f404783060abc14a8159061200245be8a6f15f2334c60988570f4a1ea439a846b04ee060c157815919a60a5457c88570f52304c17283090e160024537801f008e33240048a6f091e22aa023c6f70cde171448c84a10cbe181c4f389c9082a011c0ec81e083070c240dd86291cba1bb418b815900124d8c9bc8347030608940aa94850f424a243ca81ff15f20af465e933508a90af60aa85a5011e236c093863719aa1bdc22f817d18e2193416d82bc83ff0f840ff446b9da22be20ddc31702b2531c07181ba862f0564004861b01c60d1c18b81bb8376334a1a3c0e3037629ba18bc6ed0612186c72e815903fe0f8457c808f11b6049cab88c1284ef1e1c66a95df0be206cc13241ff81c61d840ddc15f007a03ea0acc1bb047209dc704848503761714004801f02b2272437b817d0cbe07fa0acc1590de609dc18b87a9101e575425c8625068e1adc291427786120a5470a8e5c837709dc00486f306ae4e7c25c83091cba06ec70495d508961e3c9e28af484ef0c2425c81c300121bcc1ab939f04ee0a8c55f42778dfa0024379835702b212e418483171c121e243d284850f1a11ac32881c315ea09dc30d82af0c9109de55f8ad1097a50c413b8ad90db62aba235c78f1c110d5e1ab8a7488ab085c5e5441586ae3c243b0441395fa17ec65f43f78b8a13e21abcb8307ee05541ab43f7854630621abc3170f521cd457f808f274e085c5e8421ba4e65572098c2ab0e410446139867b0436323c57d81510222335c0988ccb09220ba428685f11829086e2f581118262332c57d9657090a128c66c82df191e086c088808f14e10b7e0a883c70cd20ba41d6939a826304c424e96572b8a0d5c647413199a20b7c66c813107ee190c57d42df8826323c0eec2f30cbe12843088049116d04c62098c8f05ae105466c84a10cbe184457d8c1500920b7c9688c7302620774169441595f60bac60a441388261a0457d441399a21e6457d43f7801229c21abc46b15f50bde2d783a685431b9c79642298452427c135c51b0b7108a684d81fd1e720de421290a10842427433b841b213608a42be86af2132173c0fe8f3906ae0a1466d88411086191c2e688232a0e221c84a904f0a82164c4a8422986f6425484d8425083642841e29098843f24942c741c396fa2d9c4e28c0f272906ee648826b19a5033606694f90a3e191a066c03d0dfa114c2e281bb10d2033410b821d298e191c95b83df0c3608a420e8721263218c420981f700360b5c3868b1b1342092c1b99142837700f43b094c70c8e32ec20a86fd0a72191c10f801f0376120c30241bb88c2129201ec5c10ea60f9c1f0821d0b8a087c04a845502be1a940dd8fd91d4e00f498c81e5008a191c72e81c30a564d8c25f84d5031d06ee10f83e702be03ac04a85c503763a9c15092ed26c6187c1fb947d03ed0a861f38753043e025422a86a5043a043c0e1c21f1cba070c15041bb87ce3a9c10f83e707c2015422a80950ea608743ad82f70ba61c842e289130ffe3b644d081bb06e6092c15c42f78b8a244c3ff85d6837724e42b5802b0b8a16d448987ff06e618e417b81ba8eb7087c1f383e100aa02542e28647015d1d4e10f83e70d4a057c2e083e1012a17147ec803d008a545222ac3e702be0f8422a93908e970c841558ec68e93595412d8e6f10611a4650e9395144911ae2358cd10f321a061728c1488d7019c0048a712afe335c1548681024e11aa340c00914e2023c0a886370cf73c2466c45fb811e30222f5d5c502c617ac9d88cd88bd7332c57d8cd7043629c460a86e105d617c404788be8223126410d8a71020617ac39982d7042604422f5c1030ca6126410d8a71029e0ac460a8cd705d62faa088c1111799155646181a88a472bf457a8af908962362215c09d042e2f12135c67b26ce2bf203ac56f1915001604e8075000a1de4135885a8673053c0aa8ae485ef14b429790fc8387)) (q (ReplayFast.packedGroup 6 0x23346918c47042904ee96f86bf02be08f495680fb10ce07c41ff84e509e236e4240931b064902be0af823d01f6048c4338173015e23344a883ff037e070434485a7029102be09d8733084607ac2d180ae82e713240af823d02460ab495680fb0d8e219c12b813b0e660b5c21181eb015e0ffc1e78ec7069205cc2c28515011e1aca0b9c12302e6151c0e782b5207d0d2646b86a70c4e45cc7fa83b3230d095e623898304ae54544cc8385079e076417a842303ca3b1c4c0866508d238ac28e83b31c35095e6918578847b057c25380f7007a057c11e92df0d8e0d247ec803f093a095c2548148869303dc11e92df0e66057c24e82ed04ad08f609e80f701921b0436186f90e0e1bfc1e084c906920f64362803f26c620a41fe8215067608f4273810b073d0f0601e86c6870f0f5c363418b83e214f43244177820605da089c5af1641029e2bb8abd029e029c1e0818b180e173c04781130a1216b46054113957a15dc04780a70316301c04f8c050dde1a5a053cbff02260e1c1ed818b180e15dc60280a717621a1455e40a7957a029c02c82d70316301c60286ef0aee0ef624a808f0e8a479a053cc050316301c2bb8c0b27d6125c40487cf0b02023c1de8385014e1d8a1c3c18b0ac9044e2a3818b0226301a0c5c38703160f845ff418b8aee0e1c55e818b071e1cbc3fb856f16250e1e55e8c050316302c372851917fa15a49f5418b9e12301455e818b17fa0e1c28c418b980a15dc2618547089e062c2b4c80d249615dc2b48ed08a332af42bb83dd17fe023c24a809f23f10e1e09186df0dd61b9428c854718162ff430189190aee2af460185f707ba0e1c5ff45f78aee2af40478c030206301c37795548b9f15dc6018c0717fe11d43ee8737071e2af2246c581091a0ef2182c09f060916b604f8bbe8acb15945fe456980ae2cea284c4a125c1044e2a68b3a814f15dc047856517fa0cf46028c070dde15dc053843717fe0d2c60081130a8e142460584970ea5142660281230aee016416b82f117de04049a8848b0a1110de3178e068227112c30684370252044a2b2cc070a9e2cea28cc6eb0dca151c2618c0a8a1313e46014507aaba2d6a261c6f508c2012430184c308c21084301952900b21a4c02486f503ca07640d0857b01ee168a261d2e70c81016630185f700b103e607c80d48977038c148448f8dd6130a244c6d70a810b7e24782de871f053c2fd41378daa04da1b8c68309750b4631982d0850319842b240b380fa02ca099c13305010076024801c86c3048cad6424984923eca057c123015d0c7645d83e485a306b416842f79d36141a137c2d7091109b60d9837083d3171c1c741c18a120622097c2ff04da09bc0974113838249fa065c5cf0f7a044c0654179863a0d820b7c20d08ad058e01f8022824716bc0f481630092191c09185c503da41c46c5416383da012417b81630c7e16b20b1c5c51a5e14642e280490b5a51649eb85af0ad2058c2ab86c682c717140a441238b5a058c091824309e201240af816e82c7048c11f85ad0b8a1df40b1814909521b1a0b7d2d9255a00420b1c16302dd048e2d785ad02be048a0b7c0490e0e49d2091c5ad00920ab40bc85ad0b8a00fc06493b1024605bc3adc5d70d8d05e602481788327064c0a44757830e151c1d0c3a114151d4e92f8745824e47e239fc22921251c6e08383828c2f249c82f456b8da6078a1f1c3e30c66185a234cabf18222ff42b5848f08d119e6106814882270554089428d87e20a3207ec0fd0cf11c664ca87f889eb011c439431795a62c7c56484f515bd00260048316832b00240ca46b380121d12348c0090d211a76004869c84af0024359401f803e095a385c01f1a011a36004868c881f007c20746ed803e21b20d0c01f034114ce00485328197002406544cf8012133a04ac00901290bee00482fa82f300240bc428d803e0a32373c01f1149060600481808da7007c41f41a9801206a235bc00911051a2e00f873e8bc300242f044b5801212d20e8c00903a109c600f82708ae700242b943ef803e0fba113c009044d029e00480a68d0300244c5467b80122b52339c00911c519460048a5886a3007c1a84637803e21e2318c009183508d600f82348c4b007c6f7461f80122182302c01f1bb917ae00f86d28baf007c38c45cf80121c6a2e0c01f0c09042600f8108825b002409645b9803e1dfa253c009094d164e0048a128b1f007c339423b803e08ea2c1c009149515de0048a3a8ad7002451e455580122912011c01f004515060048a148a73002450b452b80122862291c0091401147e0048a1c8a370024501450d801228b226ac009147112fe0048a2e89470024519449180122882241c00914b911ae0048a1e88bf0024540445b8012298a22ac009148d11460048a248857002451b441580122812209c009145510160048a0687f3002454643f3801228d21f2c00914c10f560048a6487a7002453343c78012290a1d8c00914450d5e0048a5e803f002400f4347800606cc11442db970e2a6c5c783c716d10af60d98fa4854b116c5cf858317310a2e0d990908447251c1da8bba83df501424040eb83fa14aa016c1e501ee002402783a7005a4c64075864724ca00f40f78983124a1a2a0f7c6470012214c3928551031d03ae01680f7074e03cc75380092632075c1118647150e) (q (ReplayFast.packedGroup 6 0x95e0d988ec82c30ebc1d4816082ff0f0c0d981a71ea60e947a841718366000a0acc6b108a6005c0b8817f043a079c0ed81eb02b2109412b89d30b7618e40c742578182087c00d89ef10960e820b8c01702fe08740f3821707c20f9ca13833b1cba139440a835f24f605c4798863482ff005c0f381eb0b8a348c12b908f22de4644210841b084a46848cc817f2349095e0b981e703b607ac8878257210e009c8b385c50b6a1084212842f2326096c288425783ce07ac1d48421084a1d5a128cf19075a3cfa117c10b296108b62428223128e0eac8c841fb80560de405a41ef821207ba089c603022507c620d8fc2837f4c3c0a4402b834205cc01580c91fe500ae0d08173037e021c10a80b5210600ac0438123247208b46bf91730a5a07c444d87050cf907c621183e2837f06840b9931903ae07948b1802d0b5e45f405a837f22e645fc32386330a8e09448908477078a45da0d0c17300f606561c0802c80f706540b98381084a191c03480b5084203241be841b00f635a45bc8875076a145a0cac1730b1601a4877852f08ce109427d80b5211e03247ff802b06fa461c1b6889a82e705cc7b8811f04d63dea08fc1731ee2065479b81e7023e3c7a0cac1951e3e05cc08f8f70832b02d40f58003032a3df4323951c832b05cc2128f7082e705cc0918f7a82e705cc1d28f7482e7348c19a857d11ad047e21083b51ef1028e958862711b902264e381e5036657a200ec6b101ee010c044811f02e606540d081f10b5e0cc41b284b9037e18cc00e8ed90592028c88081412ce603020f8c0430b5e1ac40ca89a28343010c2d786b1032a21a40b9811f011206842d7886901ee0d9425c863308b21fc441288870626388c0a04195823e05cc0128043011210940ca83b5075a108490d837b23fa51c40d99265217d073e1bd90b0832b05cc08f80430d6210842d7837b032a189c93294d106a906568ff83ab241505ce08f8043011205cc0ca80430b5e1ac4212904701ee49947e482a1004e51c41bd9028832b1ac40b980430b5e407408f808906ca12e40ca8331037f18cc20092c0832b010c2d786b1134505ce08f804301121ac42d7817310d206540d0c423066106562d780f706ca12e42f6863308b21fd43f887590f6a209496088871fa60504b39819509c23b620cac3290a8e0ae4128925682e7010c1bd8043084a0224358842102e60ea481a9021078a106c8164173884a411481383c5083640da08fc0430d6203dc2d78189023e3c9c79683a908423caa08fc0430b5e1ac407b818904ce047c2108fae823f03dc2d782670d6206241d684211f4502262d7808881c33e8479483ad1f5502263588659011240fc81783a9084240f2044c65916220224210922281130eb421092128087057c11e807b0092010c04486b101c2108420d80d12cae1a9496f84b50d821b0c2eb92b307b2254408f837910a219c208fc11f1e563c9c1d48f2c823f099c36e82ce81c301240e0408980f6348c7848043047a038419a833b0842106c21280d1118a139c2748dfd0ad61b4c040839f0dda042c6fb9499019e1cfc04480030eca09b48db40e18092057c2d184b507be18741e6837506de51ac8ee83b52025010e784811f008601ec077815f06320bd40b980e11bd2042c390814b0cae01f43f385d7073903860b9807b00860794358811f01c208f41628423009218040af84b50c3a1c341e685ff036620b48ee417380f6010c0f286b106320bd408f838501c20b5c024823d02be05cc25a861d079a0f440f1810b05820b14234870d0c4e2ce20b9c4c9090a010c03d831905ea0794077811f02e60e1416b86b100920a540af813b0ae20dc43bd8de9008a11a40ca83e1067204440d0858115fe1a8464941a18672378c047863a832f2e0c54c8c3716cd05ce0af86bf0aea04ec96f411f81c2010c03d86b101de01240af886909920c640f2842302e61b24365869312220bd408f875a82e73c24070807b0d620124198804303ca051c76c831910d2132411e81890cb20b5c17a81d9023e1b1c0b9819706e21ce40d08de90c66018413481bb811e2bf20cbc07b0d621b1c021831905ea08f433c95ab037e0e1c4b58e39004505ce2d4857a823f012427a85bf03f60682070c04300f61ac4024823d02be0cec210841b084a0344784850309ce13a435292df096a37f417a85d709d61b0435f86c32846078c2c692b3058a0764345839f0aae00c41aa83d9098e52444a181cf1f5d010e03d86b1009208f40af80430676108420d842501a23c2428184e725be12d46fe80e10bae1afc001822903c606cc08f85eb0062524208fc47b058a40348e883ad2385010e03d86b1009208f40b9821d055637f438386c7023e010c219411f81de057c222813b07a20f3c2ba83950722078c3cb810c80870ac4155821d009219640c480431b16084c08f925b263213a4198824304a218cc15b8d76823f087415880491b16180476c811f1192093c0988d7682e701ec35880ef02be05cc784898282e70124219882f088a07dc119813b9bea1cf4b48814a81c3035c0cb8982815f595c20b844680f701ec381823d03764b7a03dce8502be08f407d80e102460ab43638867015e0cec21080d1045e0fbc78492df09d237f435f86c304860b5403d898903ed02be784823d055a397c36380af25be37f4361813b07b2) (ReplayFast.packedGroup 6 0xd14705805b0862023c5788ab50de60282059c07b00ea05642e282a11f963efc1e281f080fb005c10e807500ba00f403d829502b217142da80c1019a233c7ed83790c66009c27a837b0bde40aa02ec03d001a005c10e807b00ea0a5437e82af1a86017421080b306f202dc03e837b17a902ce03d8017052a056410b89cb0166006c0668f2a80fb01ec006803d00ba05642108629002e087414a807d016f1bf4320807b002e02cc10b823680bb01d4b3a8017043a0a5400981590b8a16d4164802f0c020cc40c481c10e3a2f5404689551ae500360068381001a017400b407ba63208740ac9265002617140f28433016e00340e0807a816f228c00b407b802e13d402c898280eb004c0ac85c50cb2005c14a801302b217142da926500f602dc070850b00ea06cc00d803d043a0334805903f207a40bc20f85610e9231ba03dc01324ca02dc03d80e18702003203dc0750366006c0098159002e0c6416b801d084201ec81e40d1a95e156a05bc1590b8a0d0201ec3e70085005e0098017007a05642e284212a2900f62e28159045a088c8d04017807a005c19f80b7036a004c0608639003605642e280d1083e484c81e83ad244503460ac85c518de191c31a40b7802617140ac803d031201d431c9265010606c419f80c0810705642e282511e8901d60ac85c501c100f610b803d043a032c00683dd0702013c00981590b8a545432c8869120218e40328075018206c40d58ed903ae0794219808306ba31fc3408bd3017e1cbc9259289101a131435a86f304062f1a041c4a52992371203ac64708c24adc0f784a4808f3f547eb83a51fa5004e009807507ba00341f08083043a011c00b80d106f205cc05b8f31079a0cfc67e80c1271e113c29b40b7842e01d41ee800d0026020c023801701a215fc55d827706f205cc1f08e1103622de2023c01300ea0f74006801700ea0f7410e83e1016e006cb018047134102de03a83dd01a2004c0068f31042e011c0de4083802601d41ee800d002e004c03a83dd01a200342dd80b500361084212841b10a901ee318801b0d2249040478aa0802702dc157807b0026085c0ac85c5010649940fb94b1097a34e2041c07507ba087403d80b7002601641e6800d02b217144668983105d01ee05b801300b201d410b83d1079a1bf41f083dd001a020c03d896b094a0e4c0114083816e01d42d286fd07ba00340ac85c508da011c747808303ee03442d14013816e0abc0098075016e079410e8217079a18a41f0829507ba00340ac81bd084202cc03ec01b019a2932009c0750b4a02dc37e81d903ca087410b83e1052a0f7400681590b8a01f40868bd50e3204dc03d88812bda0eccaf480131d8e1eca009c3b30dfa180c21695f109b6094c009413780ea0f7405b83e1001a05642e2861d016606cc11b870d1492121a03ec075079a0f74006807c826704f43bd40b790e601d41ee8047079a08741f08295001a05642e2844d271e02dc5bc837902660ed449541338aa21944224869e816f01d41e683dd001a056422680b70b8a395c1da84212b0102de03a83dd016d043603a83cd07ba003446640b7801a0f3446684f4816705642e28ae880eb01d40218760811314fc9b0407580ea085c05980650c0a118a03ac075021a01540ac85c5026602dc0fb8217043a022495684250836191c1fe81371e62095a09bc6c919c20a2423f84a10ef504ce04486c90d8201d40b983e7021a01540ac85c503ee085c10e80b7118a04cc0668f3119c20664144898106860bd2066c01b019a18c40478366826705642da8ff507123ee205bc075002d0226086805502b217140fb821d0b8e07a436781371cb211cc203407d919a011a03ac07d026621cc09f865f03d2188c0ac8055021a17140fb814b06ca1bdc33780b71232128411a855f072e012c16b81590b8a16d40118425006200bc03a801b0e46143c0448d4d2bd101d62e2860102b23d5c03a94910e19052e37b83c90ec104fe10e813310e6056402a810d0b8a07dc17a8de90cd609fc0f44133843a056402a810d0b8a07dc157807d02660bd46f486fd059504ce1fb807d8736278403e81e28127024c00140b7821a01540ac85c503ee087410b8ce1046e066413d8981016e0e3417a40b7842e338402a819904f626040998237043a056408685c503ee02dc1ce813f00fa052c0af82f503c21d82086c10d00fa0742086c10d03a308cc1ce410d821a02040f141bb9536023c248419983362f040cc410da4ca005c00680650d89033628f8e0908a101ee4e5886f033100ee04d80be801b08747ec823d0ec209a401d800d03a2118a006cfd90076118c0168fd9007e06ec07b80cd047a1d841348e1f02b2171403d82f10216223c18387b3073e1aac1fe87e70a2e0034316407b9fb208f43b08269007e03dc066807b1c3e0564086846f09760ff410a41d1845e20e20ddc1590bf101ee19d84e7284e3f6401f8e1f0476137c016804f02b201ec11e876104d20e7c13380f70b9609344578875019a068422e81bb03a101ee7ec807b04d208f43b042698b4a0d6a03dc33b09ce509c7ec803f1c3e08ec26f802d009e05641ce839f07c2172c07b80cd00f6099c415824d115e117432886750892023c22f426781ee0334a1382578182006c21083a082b303240ac40fd81fa08420b0c48528ca058412b83a30579)))) (q (q (ReplayFast.packedGroup 6 0x7442aa80a70bb2023c563418b83a2304c2a78b44825f074415888d28257503c613411f8a8e15345a24041968a01042a3854d03a10106083812b182604bc261855503a2029c44887a3108a304c27e8c1d18722b1c09180b51b564adc32385ed079a22246178041023e0daa020c04103dd04be60987010936057405a818b1afd047e6098555023e015c5a2412b80ca4ab4091812b256e0c1c05387010936365c0ae84d3000249dc0f59514825707442aa8ac708c230dc61c410f80ca05ca085c2df078d042678489dd1695017e158810f1bf9013639095291d8d00d60c6803500bd00b6026802c81cf15440df40c58e1a0ed4a5040ab81ce32e41ea81e115e202ac5658bc68157039c65c83d503c202ac578823d018a31b4335810b27ea1b6c00b818108ae1022073c0ab19620f540f08af10d0a2f1c07380ed82161372073c1e10dde0f546368743113102ae57880ab18da07841ea80c51e1232e2055c0ab021619acb4986f9093e410c34c8369283216242c885e900aa163c37340ab83c232e41ea8af1029e023c2d6827307b6326a002c59d013a0bfc097800481531a9c691833680cb013c01580f301da019419a85af0046103c25b9514809b4c6402640258c520164012409780ca039a012c0cf1b2e0092026c1950099022e1658b4a809b03dc0f281d70392019406981e70b5e1b1407980970d820134191808a812f03cc0768065004607940eb81c924b613a427280d30c8e16bc14788b30152118c084837f012e4c6c05580171cda1ccc06783fd22d245948b8916f078a02d2055c3db00122a1409540a9815202ac16280168393079c025882924b6392c27284e90e1638e412183590a024d8a0d5d0490356185a0b4c16502d241b204dc33d086d02660e4887c800f023c76888db0132026c003832e85770aec0218cd485770aec25c8486857704441988c5305b61bbc57f82bb010a365c63b82d70e750cc616d84b90baa324c2438983272903ee1578e1301c63a9c07d42db99b621ac08842bb97060aec64942978322008a010c461003600845ba829705b6019c209890b121e1bbc06584c5272a0b5c4f787bb0e164adc9fa8b34852f0084033865707b611845ba8413171e2d6421c829716950b6e2308ba4804300841988a9680430b6c06580670c520d94199939f092e4fac28f8809101a1f3c92586310b024fe417c8ed1077e008400384d886670b6c5b7833185b6032c3378067003616041dd82d713de052438592b727e90cae033859b0dc6147c54b809f029e023c76142dbacae0f6c32b866f093a06ec033859b0bba0b6c1958b51076210e414b8b4286574a9c03342db80ce2a5c3278b6c837706ec16d4325a73e2a420dfc54b00cd003600681be862f003418b40f9801a03e2189c00d0cf1064e0068192860f003438d4111801a0442004c00d0011041e006810681ab003406a42e3801a1a7216ac00d0d790b3e006868c80cf003403342cb801a158a162c00d099d0af6006834e8573003417142b7801a213a15ac00d10c506a600681a8855300342f042a1801a15ca13bc00d0819056e006815a84e70034325426d801a0cca113c00d044d09ae006867284d300342e84267801a55a212bc00d1195094e00687e884a30034ab54249801a47ea0a4c00d029108f60068708847700345644237801a2fda119c00d177108be0068c1e845b003464c4223801a315210ec00d19d108660068c7a842f003462c4215801a116a101c00d08a907c60068aee83d3003462541e1801a32d20e8c00d1869073e0068cae8383003463541bd801a32a20dac00d17bd066600683f882f700341f94159801a310a0a5c00d187904fe0068bd8826f0034559410d801a340a070c00d1a1103460068c5e816f003465140b3801a2c72050c00d196d02360068cfe81070034675407d801a318203dc00d17c101d60068d0e80bb0034618405b801a2f5a01ec1eb005d00de0068272805f3c2402c81e7010e076c064802f090a2054691835d0d6222dc2118421024600dc01e89d300b61c5412d833680b70a9c0c1874319cd00f6143821e806f151c0538037124a0aa41434037801a032c05385d11c121ea45d68ac718561552017c6b1001a048c357935307e203240ed805903ce22dc0a48425083a4ab4322941929de4de43af83fd0706233406b817a804b0b842a34017801a0fd2005c24f0015004e189832b220900360068425002605642e28017004a01ec07b82c8804b005c07b85c502b2004c03d8ed90c0216d401781c1004a18a40684025802617140ac81890b6a01ec30081c1005e02340068017043a0a5443984f501c60f9c066804702b2171400985bf10d2005c4aa8283095a573a006c07b00ea004c0ac85c5001a017401282c9048e0cc2012c017043a003403a805d10e600f403d801302b2171401285c70b7e020c01b805b00fa16cc1d6824880fb004c03d808302b2171403a80170c66151c12d8253068e0dc4120405babea3cbc13d86332d2a151a01bc15900ea005c14a80c1019a18cc7974025802e01d402e802506f60de427a402580fa005c006807500ba21cc01e807b002605642e2821906f206b40d984f513a20a0c0f4864d016600dc01286330b660eb48684025843a01d42da8651042e009201bc5c5039e0eb485c4025804a0de401b852d0aa6208441385cd0e52) (q (ReplayFast.packedGroup 6 0x6f417e80df0e2104960a78ca7193a313c656809f05fa037c0bb4121829e023c2d682eb0dc61d3464a411d842a0f4c24181b706ad030e0f88af315ce06dc575401580aa003406180150c321bfc1ed86cf114216bc1bd837f0591030e37f80c324b5046e0d9861c803b0074985405580aa057c3ba80ab015f1534006405582be3c2410a81f10142023c24c849d0eea02ac1ed822d013e0154129872b0381015604f849926ba0e1402a94c905ae0e3c455872f10ba00143ea832d258501461b1930309de49e40bf400d803600345b78f0916ea019c057851f00a22a5a085c6530609003600d8a97001a0a1c033851f263e2024941800d05ae046ca648b6d01cb040c08b400d80ce02bc374810b01ca2d6c00681448237239c475851f00ce0714593801b01b9042e03380af02160bc454b800516ea17c438f410b96b60396033851f015e1ba444c8a9680bb017423840af81ca02bc08540e985f20012057ca970182008400282af169a0a5428f80e5015e2dac07482f916e903a6091851f00ce044c3018485263e202c0b6878d0a0d03965b78f0916ea03941ed811a81cb010c5b740af8182039407480af16dd046e1958b6881d30304450833d2cba10a428f806709721bbc0ab811b06962da404f859b0796121408980e88237019c060965d07f6039430c8b6709862dd49f88a9708762db2085c4b9006d04260f98148800300041b140e790e200b47ac40d98c52039a053ce1b0b863a7a045d0710009020e26b81fe803f1394277853b0a7e007c257407d8d461702031c4b3107a21749ab405d844220f2028c00505d622ac2c0885d1a2900f66fe8485007a37f4242808f11561e4402882230c1e09e40948125103901466fe8485011e0e3c398928302390106784800505d6153403e8083071e084c39784ab00f500f602f8f09007a0bac6768c6300ea084c04f838f07da2f8a01ec05f1e1200f4676808f013e207408195c51a0d00f602f803d043a023c04f881d02065714086403d8dc6053c02f808f0b0216b409095c519c900160028041007a08ec0a78051045e0f6c02140518082018c0028051014e00f46fe823b093a023c02e85670ff6492c6044041811600140208051014e0f6c031803d159603641098bb481b300f4045808f00c6053c2d6408b800a010402880a71bfa12741ed85af00be151c03186e1007a2b0456285810b3606dc32984750c661f643158f0101b1018e0028051014e017c2a38f0901150146020803d000a3c24031854700a2042432b83db17da308c21c829d1695042602880630a8e0104002865707b600f461b8ab915820fa454840638c52010401e80051e120144031810908720f6c611406380a2001402080630b02042c1ed8ac0821700f418480051e1221dc042c54d0e49018e0288c370079014601e80051e12052c11d82e926be12cc3d440418086001201ec03d000a017c784841502be029c2c18775021500f629c85470a9a080a002c03d082a00f4020800502a6018c05382130a1a167402885950aba160a031c005007a021408d80631c11046e01e867a810b00f4002939f0b06048c02c84f905ae22741e3406393ba14e2028c547007a01042a68538807b00f40a4804100c601446cb8547000a1a142a68a9080a3018c028800500820bcc3428acc80c700f40288bbd0b2a151c020854d1645014601e804100c62c8c469803d00c601040028aa9092e02140288bae80c700140ab859f008100f601e84850246046c33180630079046e01e80410a8e153400d403d8082001498f88130f5600f410980a7262a224408d89dd0e49046e00280410426029c98a82d7263e204c3d5811b007a224414a85e50c36006495b868b27e900f60028041263e204c3d58123007a04ac10980a7262a224416b805913ba0a1c0e284dd03ee00b4956412b800a010498f88130f560a54448812a8237084c08d8005025e2fb405393151c120b5c02c83fc825f046c0028ab9273e04aa08dc00500824c7c40987ab0426029c98a8e0910760a7c19282d70a8e01645a54051a63e20249418157023500ee028803a8257084c0534041800a0104053812f05e604ac0a5412f800a04bc2a386eb0082029c101823b042608cc04e8161811e1a5a097c0411b2e029a095c2ed046e49ac11d40418082151c002812b10261eac396806682571bcc1018157098a125411d4041800a01049aa93950f521214407812b0296130c089811082574fac11d404185ae01640a582e9047500160028555014e07440b080a70aaa05540e886f1025e0c543d4874100820bc45638bf5011e23e2020c0a702560102097c0a700820b5c63a812b80b227745a2411f85ae016463a400580820a540e8855502562b1c5428c390dc6047c0428bf5042619540808bb7000a17545f4411f823e0742095c555029e2b1a020c12b03a215545a2804103ca04bc053854d0a8e01640b0cc39186e2b1a095cb45025604bc020412b83a215545a2818d0316010409180a711221ea43d087350fb64a240df8bb702560cf41bd8e07183a0f340b08ac7032a30dc455875f04f630e41408bac825715540e880a711221ea439a812b1da22b1a095c55503a22d1405388910f4a1e3402081d10a9a06b42a382af114204ac5f441bf8b3a1ff40d6885a832b2d142548409175a3d3a0c6c041031a04bc5a2418d809e) (ReplayFast.packedGroup 6 0x19c09192a1100e01bc32694f30c210076242848b0039017654282ab052a16540608067007a0274038805d0d0a22a2038c06702ce05ac47085292b7609d202ec15d0df62a141558e3b052a0bcc01e80670b3a048c0ee805d090a383498f92cb01ba0eb440386850fee2a549b28a9e80bb019c30581570b2a030417986fb06c24aac32e865b0bda181c11a828d28a20d4419e834d270e2e1202dc70700be3c2401e92df07b6121403380c11f02001402d8523154e2a6c04e86130b0217c441a8837036e4a244228a9f04021a1c0dc82d72992024202dc06700be030437480051e12016c20982270be20bac258405b80ce3c2404e814f1596023c5c780bd0e5e1f5423a95c5173d00f601e80a080af06dc31586331e0201c2003c8910f521cd4378800701fe22443d4874105ca023c08a404182461094289403d807a010402b805b085603a455a405b80ae01040a48d9705ae016c0bd929b0a35016e0a48d9705da0b5c02080570926190c555867f026d015e020814900ae017c6cb84a3027e0b5c02e8ab080af010401e81b508562ad4039805c808300f402b804100b62f8c7848bda80b7015c020814900be365c1798bdc80af00f40a4842b0b2a1352020c03d0292010454282b1156a00f49d581b4808300f40a48be300f6365c37782d7077a2ada01ec54d00b6013c0a4817b00ae044409b80ab027e0f6c8338005008200f2055c17b026e023c37584950ea5016e02d854d02f604fc37580b9026d016e00280ab0be23c2405781490a9a05ec09b82eb011e22fcae2805a81573c2405540af8dd21b8403d40ab8a9a01ea04bc617036206aa044c0e302ba419c0e5830b01124d8c14886c105da0c8a044c02d02ba3a9c0448163012e05e425b82fa81432a3c0508b2f0156003402f8541029e3c2459a8067091216b4595801107b62ca2055c54100ce02845978f09186e2cd2050c1490a822a3c00280a105f22cd2050ca8f00ce1bbc2a081dd09c62cb204fc149002a04f49fa4077838e052203ac4bd0d55018e10985da80ab1c3406282c72159014ea1184bd290e11f2028c379000500461b28043002101160068183000900ee07b83a68023036401d800d002203041b283730a96056c070826d13ba07ec7048ee90916102c086403b84260524060803b0a9603840da81990166015c0a7809d017e1cbc9259289101a131415a86b5150a216c155818501a100ee2a580e10166122c24b810d03ba01d200ec12d06c1004606080110292152c09180e1036a066404e805702ae02fc925880d057a130437d82f3090a1ab432f810d091602ca008c0c10a960384109800d13ba5752006c055013e01dc0558005001a32b417c8aea801b015404f8077000a003405082f903e1003602a809f02ae01dc12b80ab12fa131440487cf008a0044006833501aa052409a818104d60e141db83b90b022902006c09f00aa055c03b8257015625f4262800d00c6202494180050022048c2528051003a0394579401d86ca055c12b84c5101a492c01d88090f9e201c3fb82f90a92007402985588157027c02a807704ae00344f68005015e0be40478161014238340938bc901564d42057c15704ae27b426281f115e616049d0855d155a1ae499680ab85ae4c3c067405182ae095c4f684c5101a492c027802d1da202fc05d81f115e6027404380510b02157429a86b92659027e202807707a6015410a861f253501de02a8045024601dc20284f906ae0854377805905ae07d203bc04500aa048c03b809f09f206f204fc1230e2e1bbc02c82d7077901de022805500220034065805905ae0bc4002807703e2070424588ab0f3a419411c81e880ef130c02c82d70dde01dc0fa8ae480ef1bbc02c82d7022629e4242931f100e4e843ca87d508ea178c56b8aad15ce41942d8896d159d01ce175800480a716040ab855d0b32165c04381e703b61234347924f077e05a41c5812700a617d494b4063802200da02ac011001a073c02a854f19190156008805507ca01140398c97013e018c659805902260b5c178848518d20404047881c80e7001402a8011008a003434a8ca100c632cc02c823902260bc46248c690532086c18e40638022011402a811f07ca073c02ec6e30b021264031405580222bb2022c055015632ac022801119621bbc57885b7086a202494180ab1956040c08b83d480ab02bc022405197e212fa022c011042a073c0f88005008a0be4050404583e2085404781f1042a00440f08249039e052402280ed037a122c3a9404583e208540e082511131005621e81488023010c00880551e1200341ed8015003a153465c8cab07aa042c64d4015842a07c4050822d037a159c3fd924b071d00461ed80111e12079c02a8a11001a011400a8e7b083e07ac2fe8381068e04e47ab949904dd005600880c9001a005400881e700a23cc42e9931680a320542d780c70706050402895ec808b004440a86ff1cf601cc03b81491a86191ca9480fc8023595c21083db00aa3c24008801d011e08541e9848300ba0d5a00ec1f115e62b9c02e8aea8023015400a9657016e003432b84cb0dfe204400888b30b5e1bfc0238045028600740d38ed8803b00b400e40458b5e052404c86410da216e40d4852480232044022839b073200440e98148816f3c242f680c3000a195c08e808f024a048405b822d03d2))) (q (ReplayFast.packedGroup 6 0x84c044872680e3030408882d7001a052472e94df0f521cd403889cd084a00ac0b9841b0c4e02d470e85bc80f301e40d9820880f305241038db9033501c6088800d08d62ddc19c80a280d300ac1e6818880bf017c127869a80bf004489882552241014e015800304aa05ca028c01102ea036c04183b3014d013e00880b504aa092c89a404d80220de421284ec8093001402680490022068c0278d77049e3f441d990f8809f0014008804f049e437a026c0110056562c1bb8379049e4502025cf090d764b7a021c02b00a2068a01cc365006d002e008825b0015009e36086c3034a09c200cc011005605d41028943076a5a52008c019084a009c00c80110072084c0f58733000a05d40208421011201d40c340398d620042013c019084a00440a481eb0d6201a2008c019084a009c00c81750072004439981230836191c02084210eae084c0fb80530d55004601c8027000a006401f80110056012a01fc32104f610441068ec6802310846fe80410642013400882b90e96060400e4039804e0c640214027803210940028019005605d401c8049007e05240fb81f3038a09140208421004e012e31e8046804f01240a4817503e600ac01381070e4a00440258002804f00ac002825b0006009c27485c90092545c02f90f503460d9419d405f8ea2208c3aa883305a20a1487c867721ed012e0d190fa807f00e402480190292076401f827f04fa09ec21088c30c8a36d407a8292807f006408382b2807300e403481488073001400c822505ae07b4210841b0c8e052400681d90306068405a803902de1b7c18887a50f0e09840d982468073191c01589170c8a030436186cb1b6a4ab41d092df08fe0a92018c01d074d00660028019009600fc0158213001a00c401c928d09e6016402382e505ce0e0c4668afe808f00ac0b840398032012c0188005009200fc01581751e9e18f42ef8d250d6207da018c04b042605d400c80490c0200fc0158039056618a402c87250006562c0139491113600c4293819f008d00e601f804b042605d400c80490c0209ec15780110072177c69281f7005e1c940234039807e00140ba80490c02017a00cc04b007e00ac0ba8213001a001409180690e4253bc0e281f708464ab41ac82d3003200e495b807903061882034c005001a00ac0ba8647030605cc03489d304b60a2a034c21f255a0a1c26e872480bf017c023404b809605242088321000a012401f81750c02013400880470262017e12d802b0c7a20b47cb88c9220501362ea804c808f00ac0ba80031e9e20b4023404f80561822025c03f029205d401583a702320072023c8c921e500fe015803f0bce0c640a4804704861f44aaf82b309e24acc0f192910162083c1b886ff07061d82023c03f052a001416b82250632003403987a50f0e09842f6814904f6102413e85e701ea230c1498f090d6d00fe01f804385da084c044823e807f0014006803f0e42090c278803706ca048c0ba81470056191c45981831e6200ac0b9882d1192439a01fc149005607640918043045610743a380470706012c0c8816f0326050401f823c8097392436686d126c5011e021841d0e8e177ca3e94ef0586108c23f802b045617b4002812302ea18040a481f9001a07ac9e881d905ae089416e88cd02220aec3788047041608341f5814d062a1e943c382610546397432b81c2808f00ac0ba8f3120e620b454c8b7b0e9e25743344043829200ac0ec812302ea191c29280470706012c105820d032205bc144804305820bc41f584cd0479012e72480990c49011e0158005001a191c0c180b50292011c106816f0512012c17882ad0479012e94c82f50d52109a023c02b02ea3cc4a2b82ad16f1010e94c8a5105ea109c8ed86a8807f191c03e841d0e8e49da015c0f70086013c08780050056011c021802b004300fc010404780ba060c109800c808703dc015804700862a14109858501120044393404380ce0b54008819708d500de0218036808f3a9c07980f708c21efc95b80fb0c8e1c84025804709be1c9404f80eb064d012e02f8036808f1dec17a8015827a005201dc46b00ce0a545ea8f09032d004e0098046805703dc01d81230056012c0ba8e1f02c61ffa01dc0f7009e06c4087402b800a01c401d804f00d20cd40ba831900560964212824c80e300ec2c583350096013c00683811d4e05240ec81f900e203dc015407182ea0a54151882b01ce4a7c04b403b80e20e0401d407183fa162c0258175029207dc0e2807101f200441c080d680e3003419a804f00e200aa025c0950362013c08780f1009501ce18794df05c501c6151800480af019c3748aa7153e2a6c2c086530b36088402b406f80ce006c30a403d842600f201fc2130039007e00f802d03d600fc18d812301aa1ffa01fc701007e10fa00fc7010426079479884430baa007c0cd405d803a052202dc49702a617c402d821902b20a6c247405b8be21e0c2d0844b042d007602d803d00ce167400e805d00de148c0828aa680df016c00e805d007a054c033859d00de1574209406f8d0a019a02ec03d08a2019c5d28acb1541007602d803d150a0aac00e8aa100ba07745cc405d8b2a03045a9860f000a09dc033859d024601fc5af85ab08461c3a00eca850556016c2ca827701820bcc01e80670b3a0bfc02e85230a56054c00e860f0df6) (q (ReplayFast.packedGroup 6 0x1c0018a8500ca001401685af007a003c008800b054e0a642338c630b020342004c0070012000c0ae92ad007a004479881e724ca075c052863707050026003800302ba4ab48338062800f16bc0004003801216bc0018647263200242d78003000e003400240078012041c2d78006801316bc004401183f20072007c1f90111002e0fc943a801301140018065255a00241c1800703ae079c92d84e513e218dc00b4007800e000c0544009800e000c0049265210201042128301031d0026004800300ca0014005800d801a0a8c010400b800a0024001806503060032004c1e5001207ac002800b000e000c00680210a860a8c46f400b801207640f58005000e000c3238419001a052401081f90a860a8c2dd8173211e417c84493ad06f61dbc84285452a0d002600281eb03b20524003800303f200340c18173211e417c05a8fb9275a1dbc2a283b321060dec842950708364222001c037000303dc001831f0012084c92d84e724ca079c000800f01de017409d871300250026000842300060aac19083190002003c002821300ba0b341218ec7084213dc18183828007003c0a4800303ae4c6400495290c8900260038003263249941c181d7001e00240a4800d000a0a54159801501de0062001c149001e001414a8011001601640fc836500061ac429a400b800e052400682d7081201cc3d2878704ba099411285ed2a52350c366813d00161dea008c14903f20034000800f06ca001414a82b301de00440018423002b0a54002800f0292006c7848001001a0acc0778011090a07347048bad0cc2027a008c00705ae076420480730f4a1e1c12e82250086002e78480168003002c18c831f064200440f3926507064c6492d821303ae1abc27284e709d20c0c21382ab0562090c0ef817d000219b4699835301a5000643f85050c6e0002008c00b1bfa0c7c18c82ab01de084c02e80110c220bbc32e81d5005e0b3a008c007001e3d5caf68005002210941d795e880233d5c03a82cc80170044007800501de005493280092632075c1c1800b2a520a82005c0070292003414a82b3001600660358073044a1e1200ac011029207e4006800f06ca001400182e705ca002c0128113020e595c25482670b2614d41c1811f160a021c04d400b8292006c78486af26a60fc42f6891b00320054a774003800e3d3c39f80030052002a00dc00d2ade02141334019800e0a5400680cb04d21e943c3935309ba246c112825f04a255b42a682868023001c0a4800d001e001414a82d703b201cc3d2878704ca09742f68225003203bc0084019822654a46a18133042100460ec81490566246c9738042801f003c242801124ca0a5492d819d0426003470483830ada1d7c98281e50652034c27386b101ea199c6fa8417088205045d684328023003c35880110632108426883828023003c3588109002205241058313056603d4333828303221aa403f400f801e49941c194a7042600340079265260a0ca40f2800503ce4c6435780d315c620ba007c6b1001e0424158800f021237f4002803f20ce1d7c1c1841b0882109400382291d561abc27f86ab1bf6024417087b90a9a112c18b805b0119003e0078011820e1192007c007052a0b5c18c800d00e61e943c3814904160c4c00284f30566038c14181e304c617b402a81490322082c0138023010209aa005c007000600d4827400782460014005801102ea00cc00381eb0116014c0278425057e017a003c00b006600140088175001e022c02981f7003210940e282130c0200e41438006801f0b5c0198175007610943008039001e001c10982ed05e611e400e830c801f00140058011005605cc1258240800f003400d800b00ce00140b2949100c200c4007931502aa3c242308aa11d1a001a01dc00b005600cc002801102ea014426b82f70c8e13b4313804d00e203041bd85bc8067002c03d403180ce1bc4a48806100660554037806d26e5006601881488017001401d8019008e002c12781750d6207dc008802b0092084c6cb82ab00f10126023800b02ea07dc00681490a6a0b6417281c50c060ada021c2f5274a25cc09940198092006401d81eb0846010a024c019007601f40f580110056012c97e80490ebe0e0c01b404b81de03d401d801900fa0c640a481eb005605d415982c90a620a5c024c02b02ea57b41d98880803300ec21281eb084206cc00c40279e120bd496f804b004e064434540438056046a01dc0050d62010c01d80490426007401b404982ea07dc015800d029207cc0e280490462000a01dc02b008600e407a86b100220c640a4803b0706015c97e875f0812005c03484232c5d01a618c8533005600ec1c1801125fa1d7c314814927a205d429295290be6226c29386cd00ee004c09e81af0db1015e021802b00720c6401d8383067a00340ba86010d62019c14a801100ae3c241ed82f51bd206ec46e82a880af0304006801700d20184a4880cd0066100a021c005084a002c01b805d0d620a54008802b02ea084c02b809302123aac021852080af019c0838335006e0174109800d29be1ea439a80c100220dec0418f0907b60bd46f481bb00ae0aa40a880a28107019c00694df0f521f4c00b8763003603341c283b880ff1a2c17a406ba74a02b4035407d802200ac2c3407b805606c40d9817280e3076403882ed05e6) (ReplayFast.packedGroup 0 0x370b5e000c00280011b2e007c01040058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38308 : (runProg 6 (evenMask 217) (s38308,get4 s38308 0) p38308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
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
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h52 h74 h76 h84 h86 h88 h104 h106 h108
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u116 := (R u52 Z2647 52)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38308 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,Z6981,(R u1 Z3 1)⟩,⟨(R Z1153 u24 24),(R (R Z4751 u78 78) u84 84),Z7775,(R Z1153 u24 24)⟩,⟨Z2102,(R Z5536 u90 90),Z2102,Z2102⟩,⟨Z3002,Z6255,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z238 65),Z4000,Z7227,(R u65 Z238 65)⟩,⟨Z1375,Z4892,Z1375,Z1375⟩,⟨Z2345,Z5704,Z2345,Z2345⟩,⟨Z3199,(R Z6514 u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R Z4242 u84 84),Z7360,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5166 u78 78),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),Z5865,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R Z6681 u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),Z4498,Z7652,(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u104 Z1857 104),(R Z5275 u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u38 Z2767 38),Z6063,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3560,Z6830,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,Z7001,(R u65 Z30 65)⟩,⟨(R u88 Z1228 88),(R Z4776 u84 84),Z7838,(R u88 Z1228 88)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z5564 u90 90),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3061 127),Z6311,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4044,Z7247,(R u15 Z320 15)⟩,⟨Z1403,(R (R Z5069 u78 78) u84 84),Z1403,Z1403⟩,⟨(R u106 Z2380 106),Z5739,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3221,Z6554,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),Z4346,Z7568,(R u15 Z726 15)⟩,⟨(R u88 Z1650 88),(R Z5192 u78 78),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2576 113),Z5964,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3339,Z6720,Z3339,Z3339⟩⟩,⟨⟨Z969,Z4546,Z7683,Z969⟩,⟨Z1923,(R Z5307 u84 84),Z1923,Z1923⟩,⟨(R u127 Z2834 127),Z6094,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,(R Z6858 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R Z7030 u108 108),(R u65 Z118 65)⟩,⟨(R Z1283 u90 90),(R Z4820 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z5587,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6414,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4152 u78 78),Z7270,(R (R Z379 u24 24) u40 40)⟩,⟨Z1479,(R (R Z5107 u78 78) u90 90),Z1479,Z1479⟩,⟨(R Z2476 u40 40),Z5774,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),Z6588,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4392 u90 90),(R Z7592 u108 108),(R u79 Z750 79)⟩,⟨Z1786,(R (R Z5229 u84 84) u90 90),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z5999,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z6759 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z1046 u22 22),Z4630,(R Z7707 u108 108),(R Z1046 u22 22)⟩,⟨Z1977,Z5443,Z1977,Z1977⟩,⟨(R u104 Z2899 104),Z6190,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3647,Z6909,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3880,Z7191,(R Z167 u12 12)⟩,⟨(R Z1311 u10 10),Z4855,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2304,Z5651,Z2304,Z2304⟩,⟨(R u127 Z3154 127),Z6464,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4201 u84 84),Z7330,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1507,(R Z5136 u78 78),Z1507,Z1507⟩,⟨(R u49 Z2522 49),Z5826,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),Z6622,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4446,Z7632,(R u79 Z793 79)⟩,⟨Z1815,(R Z5255 u84 84),Z1815,Z1815⟩,⟨(R u49 Z2706 49),Z6034,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3505,Z6806,Z3505,Z3505⟩⟩,⟨⟨(R u86 Z1111 86),Z4690,Z7740,(R u86 Z1111 86)⟩,⟨(R u104 Z2064 104),Z5507,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z6219,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3699,Z6959,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3759,Z6986,(R u1 Z7 1)⟩,⟨(R u88 Z1158 88),(R Z4758 u78 78),(R Z7790 u108 108),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z5540 u90 90),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z3013 u90 90),Z6272,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z249,Z4012,Z7232,Z249⟩,⟨Z1382,Z4896,Z1382,Z1382⟩,⟨Z2351,Z5711,Z2351,Z2351⟩,⟨Z3203,Z6534,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R Z4248 u84 84),Z7397,(R u79 Z659 79)⟩,⟨Z1606,(R Z5179 u78 78),Z1606,Z1606⟩,⟨(R u52 (R u49 Z2544 49) 52),Z5869,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3316,(R Z6686 u108 108),Z3316,Z3316⟩⟩,⟨⟨Z924,Z4512,Z7659,Z924⟩,⟨(R u38 Z1874 38),(R Z5288 u84 84),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u86 Z2788 86),Z6067,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3572,Z6837,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,Z7007,(R u1 Z39 1)⟩,⟨Z1238,(R Z4782 u84 84),Z1238,Z1238⟩,⟨Z2189,(R Z5574 u90 90),Z2189,Z2189⟩,⟨Z3071,(R Z6330 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4123 u78 78) u84 84),(R Z7252 u108 108),(R u79 Z340 79)⟩,⟨Z1412,(R (R Z5088 u78 78) u90 90),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5744,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6563,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),Z4356,(R Z7573 u108 108),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5212 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z5978,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3357,(R Z6726 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z978,Z4560,Z7689,Z978⟩,⟨(R u38 Z1932 38),(R Z5311 u84 84),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),Z6099,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z6874 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,Z7173,(R u65 Z129 65)⟩,⟨Z1289,(R Z4824 u90 90),Z1289,Z1289⟩,⟨Z2247,Z5604,Z2247,Z2247⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6430 u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4170 u78 78),(R Z7285 u108 108),(R u104 Z392 104)⟩,⟨Z1490,(R (R Z5112 u78 78) u90 90),Z1490,Z1490⟩,⟨(R u104 Z2494 104),Z5779,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3253 127),Z6598,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4408 u90 90),Z7597,(R u79 Z754 79)⟩,⟨Z1791,(R (R Z5233 u84 84) u90 90),Z1791,Z1791⟩,⟨(R u52 Z2660 52),Z6008,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3464,Z6764,Z3464,Z3464⟩⟩,⟨⟨(R u86 Z1053 86),Z4642,Z7719,(R u86 Z1053 86)⟩,⟨(R Z2001 u40 40),Z5463,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,Z6196,Z2912,Z2912⟩,⟨Z3665,Z6915,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3884,(R Z7197 u108 108),(R (R Z190 u66 66) u84 84)⟩,⟨Z1343,Z4860,Z1343,Z1343⟩,⟨Z2319,Z5659,Z2319,Z2319⟩,⟨(R u127 Z3165 127),Z6480,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4210 u84 84),Z7335,(R u79 Z556 79)⟩,⟨Z1516,(R Z5142 u78 78),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z5835,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6628,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4454,Z7637,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u52 Z1821 52),(R Z5260 u84 84),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2727 113),Z6040,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3519,Z6814,Z3519,Z3519⟩⟩,⟨⟨(R u88 (R u86 Z1115 86) 88),Z4704,Z7746,(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u104 Z2074 104),(R Z5517 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),Z6228,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3706,(R Z6966 u108 108),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,Z6991,(R u1 Z12 1)⟩,⟨Z1181,(R Z4766 u78 78),Z7807,Z1181⟩,⟨(R Z2135 u73 73),(R Z5546 u90 90),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u63 Z3031 63),Z6280,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z268 u22 22),Z4028,Z7237,(R Z268 u22 22)⟩,⟨Z1392,(R (R (R Z5059 u78 78) u84 84) u90 90),Z1392,Z1392⟩,⟨Z2358,Z5715,Z2358,Z2358⟩,⟨Z3211,Z6539,Z3211,Z3211⟩⟩,⟨⟨Z685,(R Z4252 u84 84),(R Z7429 u108 108),Z685⟩,⟨(R Z1628 u24 24),(R Z5183 u78 78),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2548 49),Z5886,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,Z6699,Z3320,Z3320⟩⟩,⟨⟨Z960,Z4530,Z7665,Z960⟩,⟨Z1911,(R Z5299 u84 84),Z1911,Z1911⟩,⟨(R u86 Z2797 86),Z6072,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3578,(R Z6843 u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3817,Z7012,Z88⟩,⟨Z1254,Z4808,Z1254,Z1254⟩,⟨Z2197,(R Z5578 u90 90),Z2197,Z2197⟩,⟨Z3083,Z6348,Z3083,Z3083⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4134 u78 78) u90 90),Z7257,(R u79 Z346 79)⟩,⟨(R u76 Z1439 76),(R Z5098 u78 78),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5748,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3229,Z6568,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z742 79),Z4366,Z7578,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5219 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2606 49),Z5986,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3393,Z6748,Z3393,Z3393⟩⟩,⟨⟨(R u52 Z985 52),Z4574,Z7695,(R u52 Z985 52)⟩,⟨(R u38 Z1942 38),(R Z5420 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2852 127),Z6172,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,Z6880,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z147,Z3864,Z7178,Z147⟩,⟨Z1295,Z4833,Z1295,Z1295⟩,⟨(R Z2263 u42 42),Z5615,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3126 63),Z6448,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4178 u78 78),Z7292,(R u1 Z420 1)⟩,⟨Z1496,(R Z5117 u78 78),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z5783,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6608,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4415 u90 90),Z7608,(R u15 Z761 15)⟩,⟨Z1799,(R Z5242 u84 84),Z1799,Z1799⟩,⟨(R u52 Z2667 52),Z6015,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3489,Z6769,Z3489,Z3489⟩⟩,⟨⟨Z1063,Z4674,Z7728,Z1063⟩,⟨(R u104 Z2007 104),Z5472,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),Z6204,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3675,Z6921,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3978 u78 78),Z7215,(R u1 Z213 1)⟩,⟨Z1357,Z4865,Z1357,Z1357⟩,⟨Z2331,Z5668,Z2331,Z2331⟩,⟨Z3182,Z6491,Z3182,Z3182⟩⟩,⟨⟨(R u76 Z599 76),(R Z4214 u84 84),Z7342,(R u76 Z599 76)⟩,⟨(R u86 Z1535 86),(R Z5146 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z5854,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z6660,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4464,Z7642,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u52 Z1828 52),(R Z5265 u84 84),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2738 113),Z6050,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,Z6819,Z3525,Z3525⟩⟩,⟨⟨(R u86 Z1119 86),Z4714,Z7758,(R u86 Z1119 86)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5522 u90 90),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z2978,Z6236,Z2978,Z2978⟩,⟨Z3729,Z6971,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R Z6996 u108 108),(R u65 Z24 65)⟩,⟨(R u88 Z1216 88),(R Z4771 u84 84),Z7813,(R u88 Z1216 88)⟩,⟨(R u106 Z2170 106),(R Z5550 u90 90),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3050 127),Z6291,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4036,Z7242,(R u15 Z302 15)⟩,⟨Z1396,(R (R Z5063 u78 78) u84 84),Z1396,Z1396⟩,⟨(R u38 Z2368 38),Z5729,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3216,Z6547,Z3216,Z3216⟩⟩,⟨⟨(R Z694 u10 10),Z4322,Z7452,(R Z694 u10 10)⟩,⟨(R u88 Z1643 88),(R Z5188 u78 78),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2572 113),Z5954,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z6714,Z3326,Z3326⟩⟩,⟨⟨(R Z964 u84 84),Z4538,Z7676,(R Z964 u84 84)⟩,⟨(R Z1918 u102 102),(R Z5303 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2811 63),(R Z6083 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3593,Z6848,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7025,(R u1 Z104 1)⟩,⟨Z1260,Z4812,Z1260,Z1260⟩,⟨Z2229,(R Z5583 u90 90),Z2229,Z2229⟩,⟨(R u52 Z3091 52),Z6409,(R u52 Z3091 52),(R u52 Z3091 52)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4142 u78 78),Z7263,(R Z375 u40 40)⟩,⟨Z1464,(R (R Z5102 u78 78) u90 90),Z1464,Z1464⟩,⟨Z2454,Z5752,Z2454,Z2454⟩,⟨(R u63 Z3238 63),Z6580,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4374 u90 90),Z7587,(R u79 Z746 79)⟩,⟨(R u106 Z1752 106),(R (R Z5223 u84 84) u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2632 113),Z5992,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z6753,Z3451,Z3451⟩⟩,⟨⟨Z1023,Z4582,Z7701,Z1023⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5428 u90 90),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u52 Z2870 52),Z6184,(R u52 Z2870 52),(R u52 Z2870 52)⟩,⟨Z3641,Z6905,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,Z7184,(R Z162 u12 12)⟩,⟨Z1303,Z4847,Z1303,Z1303⟩,⟨(R (R Z2268 u12 12) u42 42),Z5640,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3140 63),Z6454,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4188 u78 78),Z7297,(R u1 Z426 1)⟩,⟨Z1501,(R Z5128 u78 78),Z1501,Z1501⟩,⟨(R u49 Z2515 49),Z5787,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z6614,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4424,Z7622,(R u15 Z768 15)⟩,⟨Z1811,(R Z5246 u84 84),Z1811,Z1811⟩,⟨(R u52 Z2671 52),Z6024,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3496,Z6777,Z3496,Z3496⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),Z4684,Z7735,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2029,Z5503,Z2029,Z2029⟩,⟨(R u113 Z2940 113),(R Z6214 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,Z6936,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3992,Z7221,(R u65 Z227 65)⟩,⟨Z1366,Z4878,Z1366,Z1366⟩,⟨Z2341,Z5694,Z2341,Z2341⟩,⟨Z3195,Z6496,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z608 76),(R Z4232 u84 84),Z7351,(R u76 Z608 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5153 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z5858,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6672,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z886 u22 22),Z4472,(R Z7647 u108 108),(R Z886 u22 22)⟩,⟨(R u52 Z1838 52),(R Z5271 u84 84),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2745 113),Z6058,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,Z6825,Z3543,Z3543⟩⟩,⟨⟨Z1129,Z4724,Z7764,Z1129⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5530 u90 90),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R Z2991 u42 42),Z6248,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3735,Z6976,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,Z6982,(R u1 Z4 1)⟩,⟨(R Z1154 u24 24),(R Z4753 u78 78),Z7786,(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5537 u90 90),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3003 106),Z6256,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z239 65),Z4002,Z7228,(R u65 Z239 65)⟩,⟨Z1376,Z4893,Z1376,Z1376⟩,⟨Z2347,Z5706,Z2347,Z2347⟩,⟨Z3200,(R Z6515 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R Z4245 u84 84),Z7361,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5170 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z5866,Z2541,Z2541⟩,⟨(R u127 Z3298 127),(R Z6682 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z917,Z4500,(R Z7655 u108 108),Z917⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5276 u84 84),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2775 u22 22),Z6064,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3563,Z6831,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3794,Z7003,(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4779 u84 84),(R Z7844 u108 108),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 (R u74 Z2181 74) 106),(R Z5565 u90 90),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3062 127),Z6312,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,Z7248,(R u79 Z328 79)⟩,⟨Z1405,(R (R Z5070 u78 78) u84 84),Z1405,Z1405⟩,⟨(R u106 Z2386 106),Z5740,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3222,Z6555,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4348,Z7569,(R u15 Z728 15)⟩,⟨Z1655,(R (R Z5208 u84 84) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2577 113),Z5966,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3341,Z6721,Z3341,Z3341⟩⟩,⟨⟨Z972,Z4548,Z7684,Z972⟩,⟨(R u38 Z1929 38),(R Z5308 u84 84),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),Z6095,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,Z6859,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,Z7032,(R u65 Z126 65)⟩,⟨(R (R Z1285 u73 73) u90 90),(R Z4821 u90 90),(R (R Z1285 u73 73) u90 90),(R (R Z1285 u73 73) u90 90)⟩,⟨(R Z2238 u108 108),Z5595,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3119 u116 116),Z6416,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4158 u78 78),Z7271,(R u104 Z386 104)⟩,⟨Z1480,(R (R Z5109 u78 78) u90 90),Z1480,Z1480⟩,⟨Z2477,Z5775,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z6594,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4400 u90 90),Z7593,(R u79 Z751 79)⟩,⟨Z1787,(R (R Z5230 u84 84) u90 90),Z1787,Z1787⟩,⟨(R Z2645 u116 116),Z6000,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3458,Z6760,Z3458,Z3458⟩⟩,⟨⟨(R Z1048 u22 22),Z4634,Z7708,(R Z1048 u22 22)⟩,⟨Z1989,Z5453,Z1989,Z1989⟩,⟨(R u88 Z2900 88),Z6192,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3649,Z6911,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3881,Z7192,(R u76 Z172 76)⟩,⟨(R Z1313 u10 10),Z4856,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2312,Z5652,Z2312,Z2312⟩,⟨(R u127 Z3162 127),Z6472,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4202 u84 84),Z7331,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1510,(R Z5137 u78 78),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z5827,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6623,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4448,Z7633,(R u79 Z794 79)⟩,⟨Z1817,(R Z5256 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6035,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3506,Z6808,Z3506,Z3506⟩⟩,⟨⟨(R u86 Z1112 86),Z4692,Z7742,(R u86 Z1112 86)⟩,⟨(R u104 Z2065 104),Z5508,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),Z6220,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3701,Z6960,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3760,(R Z6987 u108 108),(R u1 Z8 1)⟩,⟨(R u88 Z1161 88),(R Z4763 u78 78),Z7792,(R u88 Z1161 88)⟩,⟨(R u106 Z2110 106),(R Z5541 u90 90),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3018,(R Z6274 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z258,Z4018,(R Z7233 u108 108),Z258⟩,⟨Z1388,Z4899,Z1388,Z1388⟩,⟨Z2352,Z5712,Z2352,Z2352⟩,⟨Z3208,Z6535,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R Z4249 u84 84),Z7413,(R u79 Z660 79)⟩,⟨Z1618,(R Z5180 u78 78),Z1618,Z1618⟩,⟨(R u52 (R u49 Z2545 49) 52),Z5870,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3317,(R Z6687 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z934,Z4516,Z7661,Z934⟩,⟨(R u38 Z1880 38),(R Z5289 u84 84),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2790,Z6068,Z2790,Z2790⟩,⟨Z3574,Z6838,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,Z7008,(R u1 Z41 1)⟩,⟨Z1241,(R Z4783 u84 84),Z1241,Z1241⟩,⟨Z2191,(R Z5575 u90 90),Z2191,Z2191⟩,⟨(R u52 Z3073 52),Z6336,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4124 u78 78) u84 84),Z7253,(R u79 Z341 79)⟩,⟨(R u76 Z1426 76),(R Z5090 u78 78),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5745,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3226,Z6564,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z738 15),Z4358,Z7574,(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5214 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 (R u49 Z2596 49) 52),Z5979,(R u52 (R u49 Z2596 49) 52),(R u52 (R u49 Z2596 49) 52)⟩,⟨Z3359,Z6727,Z3359,Z3359⟩⟩,⟨⟨(R u52 Z979 52),Z4566,Z7691,(R u52 Z979 52)⟩,⟨(R u38 Z1933 38),(R Z5312 u84 84),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),Z6100,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R Z6876 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,Z7175,(R u65 Z130 65)⟩,⟨Z1290,(R Z4825 u90 90),Z1290,Z1290⟩,⟨Z2248,Z5605,Z2248,Z2248⟩,⟨(R (R Z3123 u108 108) u116 116),Z6436,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4172 u78 78),(R Z7286 u108 108),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1492,(R (R Z5113 u78 78) u90 90),Z1492,Z1492⟩,⟨(R u104 Z2495 104),Z5780,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3254 127),Z6599,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4410 u90 90),(R Z7600 u108 108),(R u79 Z757 79)⟩,⟨Z1796,(R (R Z5234 u84 84) u90 90),Z1796,Z1796⟩,⟨(R u52 Z2664 52),(R Z6011 u108 108),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3465,Z6766,Z3465,Z3465⟩⟩,⟨⟨(R u86 Z1057 86),Z4644,(R Z7723 u108 108),(R u86 Z1057 86)⟩,⟨(R Z2002 u40 40),Z5469,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2914 49),Z6198,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3668,Z6916,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z194,Z3885,Z7198,Z194⟩,⟨Z1349,Z4862,Z1349,Z1349⟩,⟨Z2326,Z5660,Z2326,Z2326⟩,⟨(R u127 Z3166 127),Z6486,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4211 u84 84),(R Z7338 u108 108),(R u79 Z557 79)⟩,⟨Z1519,(R Z5143 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2528 113),Z5836,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z6654 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4456,(R Z7638 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R Z5262 u84 84),Z1822,Z1822⟩,⟨(R u113 Z2731 113),Z6042,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3521,Z6816,Z3521,Z3521⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),Z4708,Z7747,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2075 104),(R Z5519 u90 90),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2961,Z6230,Z2961,Z2961⟩,⟨Z3719,Z6967,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,Z6992,(R u1 Z15 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4767 u78 78),(R Z7808 u108 108),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2167 106),(R Z5547 u90 90),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3037 63),Z6286,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4030,Z7238,(R u86 Z276 86)⟩,⟨Z1393,(R (R Z5060 u78 78) u84 84),Z1393,Z1393⟩,⟨(R u38 Z2362 38),Z5716,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3213,Z6540,Z3213,Z3213⟩⟩,⟨⟨Z691,(R Z4314 u90 90),Z7430,Z691⟩,⟨Z1629,(R Z5184 u78 78),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z5902,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3322,Z6700,Z3322,Z3322⟩⟩,⟨⟨Z961,Z4532,Z7666,Z961⟩,⟨Z1912,(R Z5300 u84 84),Z1912,Z1912⟩,⟨(R Z2800 u102 102),Z6079,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3579,Z6844,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,Z7014,(R u1 Z89 1)⟩,⟨Z1256,Z4809,Z1256,Z1256⟩,⟨Z2198,(R Z5579 u90 90),Z2198,Z2198⟩,⟨(R u52 Z3085 52),Z6402,(R u52 Z3085 52),(R u52 Z3085 52)⟩⟩,⟨⟨Z349,(R (R Z4136 u78 78) u90 90),Z7259,Z349⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5099 u78 78),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5749,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z6570,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4368,Z7580,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5220 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z5988,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,Z6749,Z3395,Z3395⟩⟩,⟨⟨(R u52 Z986 52),Z4576,Z7696,(R u52 Z986 52)⟩,⟨(R u38 Z1943 38),(R Z5421 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2855,Z6174,Z2855,Z2855⟩,⟨Z3635,Z6883,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z153,Z3866,Z7180,Z153⟩,⟨Z1297,Z4836,Z1297,Z1297⟩,⟨(R (R Z2264 u12 12) u42 42),Z5616,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u63 Z3127 63),Z6450,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4180 u78 78),Z7294,(R u1 Z421 1)⟩,⟨Z1497,(R Z5124 u78 78),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z5784,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),(R Z6610 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4416 u90 90),Z7610,(R u15 Z762 15)⟩,⟨Z1800,(R Z5243 u84 84),Z1800,Z1800⟩,⟨(R u52 Z2668 52),Z6016,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3491,Z6771,Z3491,Z3491⟩⟩,⟨⟨Z1065,Z4676,Z7729,Z1065⟩,⟨(R u104 Z2009 104),Z5486,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2927 49),Z6210,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3677,Z6922,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3980 u78 78),Z7216,(R u65 Z221 65)⟩,⟨Z1361,Z4866,Z1361,Z1361⟩,⟨Z2338,Z5669,Z2338,Z2338⟩,⟨Z3184,Z6492,Z3184,Z3184⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z4215 u84 84),Z7343,(R u76 (R u74 Z602 74) 76)⟩,⟨(R u86 Z1541 86),(R Z5147 u78 78),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2532 113),Z5855,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),Z6667,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4466,Z7643,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u52 Z1832 52),(R Z5266 u84 84),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u113 Z2739 113),Z6052,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,Z6820,Z3536,Z3536⟩⟩,⟨⟨(R u86 Z1120 86),Z4716,(R Z7759 u108 108),(R u86 Z1120 86)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5526 u90 90),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R Z2986 u42 42),Z6242,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3730,Z6972,Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3771,Z6997,(R u65 Z26 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4772 u84 84),Z7814,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5560 u90 90),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u127 Z3051 127),Z6292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4038,(R Z7243 u108 108),(R u15 Z305 15)⟩,⟨Z1398,(R (R Z5065 u78 78) u84 84),Z1398,Z1398⟩,⟨(R Z2371 u42 42),Z5730,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3217,Z6548,Z3217,Z3217⟩⟩,⟨⟨Z695,Z4326,Z7467,Z695⟩,⟨(R u88 Z1646 88),(R Z5189 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2573 113),Z5956,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,Z6715,Z3327,Z3327⟩⟩,⟨⟨(R Z965 u84 84),Z4540,(R Z7678 u108 108),(R Z965 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5304 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6084 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3594,(R Z6851 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7026,(R u65 Z115 65)⟩,⟨Z1261,(R Z4815 u90 90),Z1261,Z1261⟩,⟨Z2230,(R Z5584 u90 90),Z2230,Z2230⟩,⟨Z3094,Z6410,Z3094,Z3094⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4144 u78 78),Z7266,(R (R Z376 u24 24) u40 40)⟩,⟨Z1465,(R (R Z5103 u78 78) u90 90),Z1465,Z1465⟩,⟨Z2466,Z5762,Z2466,Z2466⟩,⟨(R u63 Z3240 63),(R Z6583 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4378 u90 90),Z7588,(R u79 Z747 79)⟩,⟨(R (R Z1761 u66 66) u102 102),(R (R Z5224 u84 84) u90 90),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2633 113),Z5994,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6754,Z3452,Z3452⟩⟩,⟨⟨Z1038,Z4584,Z7703,Z1038⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5429 u90 90),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6186,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3642,Z6906,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,Z7186,(R Z163 u12 12)⟩,⟨Z1306,Z4849,Z1306,Z1306⟩,⟨Z2295,Z5641,Z2295,Z2295⟩,⟨(R u127 Z3151 127),Z6455,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z512,(R Z4194 u84 84),Z7320,Z512⟩,⟨Z1503,(R Z5133 u78 78),Z1503,Z1503⟩,⟨(R u49 Z2516 49),Z5788,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3262 127),Z6615,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4426,(R Z7623 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1812,(R Z5247 u84 84),Z1812,Z1812⟩,⟨(R u52 Z2672 52),Z6026,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3498,Z6778,Z3498,Z3498⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),Z4685,(R Z7736 u108 108),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u104 Z2061 104),Z5504,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),(R Z6215 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3686,(R Z6941 u108 108),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3994 u90 90),(R Z7222 u108 108),(R u65 Z232 65)⟩,⟨Z1369,Z4889,Z1369,Z1369⟩,⟨Z2342,Z5695,Z2342,Z2342⟩,⟨Z3196,Z6498,Z3196,Z3196⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4234 u84 84),Z7352,(R (R u76 Z616 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5154 u78 78),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z5859,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z6674 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4476,Z7648,(R Z887 u22 22)⟩,⟨(R u104 Z1845 104),(R Z5272 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2750,Z6059,Z2750,Z2750⟩,⟨Z3553,Z6827,Z3553,Z3553⟩⟩,⟨⟨Z1141,Z4726,Z7768,Z1141⟩,⟨Z2083,(R Z5531 u90 90),Z2083,Z2083⟩,⟨Z2992,Z6250,Z2992,Z2992⟩,⟨Z3738,(R Z6977 u108 108),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6983,(R u1 Z5 1)⟩,⟨Z1155,(R (R Z4754 u78 78) u90 90),(R Z7787 u108 108),Z1155⟩,⟨(R Z2105 u42 42),(R Z5538 u90 90),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z3005 106),Z6260,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z244,Z4006,Z7229,Z244⟩,⟨Z1377,Z4894,Z1377,Z1377⟩,⟨Z2348,Z5707,Z2348,Z2348⟩,⟨Z3201,(R Z6516 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R Z4246 u84 84),Z7375,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5171 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u49 Z2542 49) 52),Z5867,(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨(R u127 Z3299 127),(R Z6683 u108 108),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z922,Z4502,Z7656,Z922⟩,⟨Z1871,(R Z5286 u84 84),Z1871,Z1871⟩,⟨Z2781,Z6065,Z2781,Z2781⟩,⟨Z3564,(R Z6834 u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3797,(R Z7004 u108 108),(R u1 Z36 1)⟩,⟨Z1235,(R Z4780 u84 84),(R Z7845 u108 108),Z1235⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z5572 u90 90),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3063 127),Z6314,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4048,Z7249,(R u79 Z331 79)⟩,⟨Z1407,(R (R Z5071 u78 78) u84 84),Z1407,Z1407⟩,⟨(R (R Z2398 u78 78) u102 102),Z5741,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3223,Z6556,Z3223,Z3223⟩⟩,⟨⟨(R u15 Z731 15),Z4350,Z7570,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u116 116),Z5968,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3351,Z6722,Z3351,Z3351⟩⟩,⟨⟨Z973,Z4550,Z7687,Z973⟩,⟨(R u38 Z1930 38),(R Z5309 u84 84),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),Z6096,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z6861,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7033,(R u65 Z127 65)⟩,⟨(R (R Z1286 u73 73) u90 90),(R Z4822 u90 90),(R (R Z1286 u73 73) u90 90),(R (R Z1286 u73 73) u90 90)⟩,⟨(R Z2240 u108 108),Z5597,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3120 u108 108),Z6420,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4160 u78 78),Z7279,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1481,(R (R Z5110 u78 78) u90 90),Z1481,Z1481⟩,⟨(R Z2478 u40 40),Z5776,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6595,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4404 u90 90),Z7595,(R u79 Z752 79)⟩,⟨Z1788,(R (R Z5231 u84 84) u90 90),Z1788,Z1788⟩,⟨(R u52 Z2652 52),Z6006,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3460,Z6762,Z3460,Z3460⟩⟩,⟨⟨(R u86 Z1051 86),Z4636,Z7710,(R u86 Z1051 86)⟩,⟨Z1990,Z5454,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6194,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3651,(R Z6912 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3882,Z7193,(R u76 Z176 76)⟩,⟨(R Z1314 u10 10),Z4857,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2317,Z5653,Z2317,Z2317⟩,⟨(R u127 Z3163 127),(R Z6474 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4206 u84 84),Z7332,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1512,(R Z5138 u78 78),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z5830,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6624,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4450,Z7634,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1818,(R Z5257 u84 84),Z1818,Z1818⟩,⟨(R u49 Z2713 49),Z6036,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3510,Z6809,Z3510,Z3510⟩⟩,⟨⟨(R u88 (R u86 Z1113 86) 88),Z4696,(R Z7743 u108 108),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u104 Z2066 104),(R Z5509 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),Z6226,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3703,Z6961,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3761,Z6988,(R u1 Z9 1)⟩,⟨(R u88 Z1162 88),(R Z4764 u78 78),Z7793,(R u88 Z1162 88)⟩,⟨(R u106 Z2112 106),(R Z5543 u90 90),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3024 63),(R Z6276 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z260 38),Z4020,Z7234,(R u38 Z260 38)⟩,⟨Z1389,Z4901,Z1389,Z1389⟩,⟨(R u38 Z2356 38),Z5713,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3209,Z6536,Z3209,Z3209⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4250 u84 84),Z7422,(R (R Z669 u73 73) u78 78)⟩,⟨Z1619,(R Z5181 u78 78),Z1619,Z1619⟩,⟨(R u49 Z2546 49),Z5871,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z6688 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z940,Z4522,(R Z7662 u108 108),Z940⟩,⟨Z1885,(R Z5290 u84 84),Z1885,Z1885⟩,⟨(R u86 Z2792 86),Z6070,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3575,Z6839,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,Z7010,(R u1 Z42 1)⟩,⟨Z1242,(R Z4799 u90 90),Z1242,Z1242⟩,⟨Z2192,(R Z5576 u90 90),Z2192,Z2192⟩,⟨(R u52 Z3079 52),Z6344,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4130 u78 78),Z7255,(R u79 Z343 79)⟩,⟨Z1427,(R Z5091 u78 78),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5746,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3227,Z6566,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z739 15),Z4362,Z7576,(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5217 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z5980,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3375,Z6729,Z3375,Z3375⟩⟩,⟨⟨(R u52 Z980 52),Z4568,(R Z7692 u108 108),(R u52 Z980 52)⟩,⟨(R u38 Z1934 38),(R Z5418 u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6170,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R Z6877 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,Z3860,Z7176,Z139⟩,⟨Z1292,Z4827,Z1292,Z1292⟩,⟨Z2250,Z5606,Z2250,Z2250⟩,⟨Z3124,Z6444,Z3124,Z3124⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4174 u78 78),Z7288,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1494,(R (R Z5114 u78 78) u90 90),Z1494,Z1494⟩,⟨(R u104 Z2500 104),Z5781,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3255 127),Z6600,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,(R Z4413 u90 90),Z7601,Z758⟩,⟨Z1797,(R Z5236 u84 84),Z1797,Z1797⟩,⟨(R u52 Z2665 52),(R Z6012 u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3467,Z6767,Z3467,Z3467⟩⟩,⟨⟨(R u86 Z1058 86),Z4646,(R Z7725 u108 108),(R u86 Z1058 86)⟩,⟨(R u104 Z2004 104),Z5470,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2917 49),Z6200,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3670,Z6919,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3886,Z7200,(R u1 Z200 1)⟩,⟨Z1350,Z4863,Z1350,Z1350⟩,⟨Z2329,Z5661,Z2329,Z2329⟩,⟨Z3175,Z6488,Z3175,Z3175⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z4212 u84 84),Z7339,(R u76 (R u74 Z593 74) 76)⟩,⟨(R u86 Z1528 86),(R Z5144 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2529 113),Z5837,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z6655 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4458,Z7639,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u52 Z1826 52),(R Z5263 u84 84),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u113 Z2732 113),Z6043,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3522,Z6817,Z3522,Z3522⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),Z4710,(R Z7754 u108 108),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u104 Z2076 104),(R Z5520 u90 90),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2965,Z6231,Z2965,Z2965⟩,⟨Z3725,Z6969,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3765,Z6993,(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4769 u84 84),(R Z7810 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2168 106),(R Z5548 u90 90),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3045 127),Z6288,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),Z4032,Z7239,(R (R (R Z295 u66 66) u78 78) u102 102)⟩,⟨Z1394,(R (R Z5061 u78 78) u84 84),Z1394,Z1394⟩,⟨(R u38 Z2363 38),Z5727,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3214,Z6545,Z3214,Z3214⟩⟩,⟨⟨(R Z692 u10 10),(R Z4316 u90 90),Z7444,(R Z692 u10 10)⟩,⟨(R Z1630 u24 24),(R Z5185 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),Z5914,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6711,Z3324,Z3324⟩⟩,⟨⟨Z962,Z4534,(R Z7673 u108 108),Z962⟩,⟨Z1913,(R Z5301 u84 84),Z1913,Z1913⟩,⟨Z2806,Z6080,Z2806,Z2806⟩,⟨Z3589,Z6846,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,Z7015,(R u1 Z91 1)⟩,⟨Z1257,Z4810,Z1257,Z1257⟩,⟨Z2204,(R Z5581 u90 90),Z2204,Z2204⟩,⟨(R u52 Z3086 52),Z6404,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z353,(R Z4138 u78 78),(R Z7260 u108 108),Z353⟩,⟨Z1447,(R Z5100 u78 78),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5750,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z6572,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4370 u90 90),(R Z7583 u108 108),(R u79 Z744 79)⟩,⟨Z1712,(R Z5221 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2609 49),Z5990,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z6751,Z3397,Z3397⟩⟩,⟨⟨(R u52 Z990 52),Z4578,Z7697,(R u52 Z990 52)⟩,⟨(R u38 Z1944 38),(R Z5423 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2859,Z6176,Z2859,Z2859⟩,⟨Z3637,Z6901,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z154,Z3868,Z7182,Z154⟩,⟨Z1299,Z4839,Z1299,Z1299⟩,⟨(R (R Z2265 u12 12) u42 42),Z5629,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u63 Z3128 63),Z6451,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4184 u78 78),Z7295,(R u1 Z423 1)⟩,⟨Z1499,(R Z5125 u78 78),Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z5785,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z6611 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4420 u90 90),Z7611,(R u15 Z766 15)⟩,⟨Z1809,(R Z5244 u84 84),Z1809,Z1809⟩,⟨(R u52 Z2669 52),Z6022,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3493,(R Z6774 u108 108),Z3493,Z3493⟩⟩,⟨⟨Z1075,Z4678,Z7732,Z1075⟩,⟨(R u104 Z2010 104),Z5497,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2930 49),Z6211,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3680,Z6924,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3982 u84 84),Z7217,(R u65 Z225 65)⟩,⟨Z1363,Z4867,Z1363,Z1363⟩,⟨Z2339,Z5670,Z2339,Z2339⟩,⟨Z3188,Z6494,Z3188,Z3188⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),(R Z4216 u84 84),(R Z7348 u108 108),(R u76 (R u74 Z603 74) 76)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5151 u78 78),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2533 113),Z5856,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z6668,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z864,Z4468,Z7644,Z864⟩,⟨Z1833,(R Z5267 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2743 113),Z6054,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z6821,Z3540,Z3540⟩⟩,⟨⟨(R u86 Z1122 86),Z4720,(R Z7761 u108 108),(R u86 Z1122 86)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5528 u90 90),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2989 u42 42),Z6244,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3732,Z6973,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,Z6999,(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4773 u84 84),Z7817,(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z5562 u90 90),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u127 Z3056 127),Z6300,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4040,Z7244,(R u15 Z308 15)⟩,⟨Z1399,(R (R Z5067 u78 78) u84 84),Z1399,Z1399⟩,⟨(R u106 Z2375 106),Z5731,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3219,(R Z6551 u108 108),Z3219,Z3219⟩⟩,⟨⟨(R Z696 u10 10),Z4328,Z7485,(R Z696 u10 10)⟩,⟨(R u88 Z1647 88),(R Z5190 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2574 113),Z5962,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3328,Z6718,Z3328,Z3328⟩⟩,⟨⟨(R Z966 u84 84),Z4542,(R Z7680 u108 108),(R Z966 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5305 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6087,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z6854,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R Z7027 u108 108),(R u65 Z116 65)⟩,⟨Z1274,(R Z4816 u90 90),Z1274,Z1274⟩,⟨Z2235,(R Z5585 u90 90),Z2235,Z2235⟩,⟨Z3101,Z6411,Z3101,Z3101⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4146 u78 78),(R Z7267 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1470,(R (R Z5104 u78 78) u90 90),Z1470,Z1470⟩,⟨Z2467,Z5764,Z2467,Z2467⟩,⟨(R u63 Z3247 63),(R Z6584 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4380 u90 90),Z7589,(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5225 u84 84) u90 90),Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z6755,Z3454,Z3454⟩⟩,⟨⟨(R Z1044 u22 22),Z4588,Z7704,(R Z1044 u22 22)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5430 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u88 Z2889 88),Z6187,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3644,Z6907,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z3878,Z7187,Z164⟩,⟨(R Z1309 u10 10),Z4851,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2300,Z5645,Z2300,Z2300⟩,⟨(R u127 Z3152 127),Z6456,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4198 u84 84) u90 90),Z7321,(R u15 Z524 15)⟩,⟨Z1504,(R Z5134 u78 78),Z1504,Z1504⟩,⟨(R u49 Z2517 49),Z5823,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3263 127),Z6616,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4428,(R Z7626 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1813,(R Z5248 u84 84),Z1813,Z1813⟩,⟨(R u52 Z2673 52),Z6027,(R u52 Z2673 52),(R u52 Z2673 52)⟩,⟨Z3500,Z6783,Z3500,Z3500⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z4686,Z7737,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2062 104),Z5505,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2946 113),(R Z6216 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3688,Z6944,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3996 u90 90),Z7223,(R u65 Z233 65)⟩,⟨Z1370,Z4890,Z1370,Z1370⟩,⟨Z2343,Z5701,Z2343,Z2343⟩,⟨Z3197,Z6500,Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4238 u84 84),Z7353,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5155 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5860,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R Z6675 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z888,Z4482,Z7650,Z888⟩,⟨Z1848,(R Z5273 u84 84),Z1848,Z1848⟩,⟨Z2753,Z6060,Z2753,Z2753⟩,⟨Z3557,Z6828,Z3557,Z3557⟩⟩,⟨⟨Z1142,Z4728,Z7772,Z1142⟩,⟨Z2096,(R Z5532 u90 90),Z2096,Z2096⟩,⟨(R u106 Z2994 106),Z6252,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3739,Z6978,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3758,Z6984,(R u1 Z6 1)⟩,⟨(R u88 Z1156 88),(R Z4757 u78 78),(R Z7789 u108 108),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R Z5539 u90 90),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3008 106),Z6264,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z247,Z4008,Z7230,Z247⟩,⟨Z1381,Z4895,Z1381,Z1381⟩,⟨(R u38 Z2350 38),Z5709,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3202,Z6532,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z658 79),(R Z4247 u84 84),(R Z7388 u108 108),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5178 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u49 Z2543 49) 52),Z5868,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨(R u127 Z3300 127),(R Z6684 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z923,Z4508,Z7658,Z923⟩,⟨(R u38 Z1873 38),(R Z5287 u84 84),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u86 Z2783 86),Z6066,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3566,Z6835,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7005,(R u1 Z38 1)⟩,⟨Z1236,(R Z4781 u84 84),(R Z7848 u108 108),Z1236⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z5573 u90 90),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3068,Z6316,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4122 u78 78) u84 84),Z7251,(R u79 Z335 79)⟩,⟨Z1409,(R (R Z5072 u78 78) u84 84),Z1409,Z1409⟩,⟨Z2401,Z5742,Z2401,Z2401⟩,⟨Z3224,Z6562,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4354,Z7572,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5211 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z5970,Z2594,Z2594⟩,⟨Z3352,Z6723,Z3352,Z3352⟩⟩,⟨⟨(R u52 Z974 52),Z4552,Z7688,(R u52 Z974 52)⟩,⟨(R u38 Z1931 38),(R Z5310 u84 84),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),Z6098,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,Z6862,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z7036,(R u65 Z128 65)⟩,⟨(R Z1287 u73 73),(R Z4823 u90 90),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨Z2241,Z5598,Z2241,Z2241⟩,⟨(R (R Z3121 u108 108) u116 116),Z6428,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4168 u78 78),(R Z7283 u108 108),(R u88 Z391 88)⟩,⟨Z1483,(R (R Z5111 u78 78) u90 90),Z1483,Z1483⟩,⟨(R Z2479 u40 40),Z5777,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),Z6596,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4406 u90 90),Z7596,(R u79 Z753 79)⟩,⟨Z1789,(R (R Z5232 u84 84) u90 90),Z1789,Z1789⟩,⟨(R u52 Z2654 52),Z6007,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3462,Z6763,Z3462,Z3462⟩⟩,⟨⟨(R u86 Z1052 86),Z4638,Z7711,(R u86 Z1052 86)⟩,⟨(R Z1998 u40 40),Z5462,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6195,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3661,Z6913,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3883,Z7194,(R u76 Z185 76)⟩,⟨Z1341,Z4858,Z1341,Z1341⟩,⟨Z2318,Z5658,Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z6476 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4209 u84 84),Z7333,(R u79 Z555 79)⟩,⟨Z1513,(R Z5140 u78 78),Z1513,Z1513⟩,⟨(R u113 Z2526 113),Z5833,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),Z6627,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4452,Z7635,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1820,(R Z5258 u84 84),Z1820,Z1820⟩,⟨(R u49 Z2719 49),Z6038,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3517,(R Z6813 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u88 (R u86 Z1114 86) 88),Z4698,Z7744,(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u104 Z2073 104),(R Z5510 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z6227,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3704,Z6962,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3762,Z6990,(R u1 Z11 1)⟩,⟨(R u88 Z1165 88),(R Z4765 u78 78),Z7806,(R u88 Z1165 88)⟩,⟨(R u106 Z2115 106),(R Z5545 u90 90),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3025 63),Z6278,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4026,Z7236,(R u38 Z262 38)⟩,⟨Z1390,(R (R Z5058 u78 78) u84 84),Z1390,Z1390⟩,⟨(R u38 Z2357 38),Z5714,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3210,Z6538,Z3210,Z3210⟩⟩,⟨⟨Z679,(R Z4251 u84 84),Z7426,Z679⟩,⟨(R Z1627 u24 24),(R Z5182 u78 78),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2547 49),Z5872,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6695,Z3319,Z3319⟩⟩,⟨⟨Z941,Z4524,Z7663,Z941⟩,⟨Z1897,(R Z5291 u84 84),Z1897,Z1897⟩,⟨(R u86 Z2794 86),Z6071,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3577,Z6840,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R Z7011 u108 108),(R u1 Z45 1)⟩,⟨Z1247,Z4802,Z1247,Z1247⟩,⟨Z2193,(R Z5577 u90 90),Z2193,Z2193⟩,⟨(R u52 Z3082 52),Z6347,(R u52 Z3082 52),(R u52 Z3082 52)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4132 u78 78),Z7256,(R u79 Z344 79)⟩,⟨(R u76 Z1430 76),(R Z5092 u78 78),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5747,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3228,Z6567,Z3228,Z3228⟩⟩,⟨⟨(R u15 Z741 15),Z4364,Z7577,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5218 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z5982,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3392,Z6730,Z3392,Z3392⟩⟩,⟨⟨Z984,Z4572,Z7693,Z984⟩,⟨(R u38 Z1941 38),(R Z5419 u90 90),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2850 127),Z6171,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,Z6879,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z141,Z3861,Z7177,Z141⟩,⟨Z1293,Z4828,Z1293,Z1293⟩,⟨Z2259,Z5607,Z2259,Z2259⟩,⟨(R u63 Z3125 63),Z6446,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4176 u78 78),Z7289,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1495,(R Z5116 u78 78),Z1495,Z1495⟩,⟨(R Z2503 u108 108),Z5782,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3256 127),Z6607,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4414 u90 90),Z7604,(R u15 Z760 15)⟩,⟨Z1798,(R Z5237 u84 84),Z1798,Z1798⟩,⟨(R u52 Z2666 52),Z6014,(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3488,Z6768,Z3488,Z3488⟩⟩,⟨⟨(R u86 Z1059 86),Z4648,(R Z7726 u108 108),(R u86 Z1059 86)⟩,⟨(R u104 Z2006 104),Z5471,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),Z6202,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3672,Z6920,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3963,Z7201,(R u1 Z201 1)⟩,⟨Z1351,Z4864,Z1351,Z1351⟩,⟨Z2330,Z5662,Z2330,Z2330⟩,⟨Z3177,Z6490,Z3177,Z3177⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),(R Z4213 u84 84),Z7341,(R u76 (R u74 Z594 74) 76)⟩,⟨Z1530,(R Z5145 u78 78),Z1530,Z1530⟩,⟨(R u113 Z2530 113),Z5853,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z6659,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4462,Z7641,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1827,(R Z5264 u84 84),Z1827,Z1827⟩,⟨(R u113 Z2733 113),Z6044,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3524,Z6818,Z3524,Z3524⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),Z4712,Z7757,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5521 u90 90),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨Z2966,Z6232,Z2966,Z2966⟩,⟨Z3726,Z6970,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z6995,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4770 u84 84) u90 90),(R Z7811 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5549 u90 90),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R u127 Z3049 127),Z6290,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z300,Z4034,Z7240,Z300⟩,⟨Z1395,(R (R Z5062 u78 78) u84 84),Z1395,Z1395⟩,⟨Z2364,Z5728,Z2364,Z2364⟩,⟨Z3215,Z6546,Z3215,Z3215⟩⟩,⟨⟨(R Z693 u10 10),Z4318,(R Z7448 u108 108),(R Z693 u10 10)⟩,⟨(R Z1631 u24 24),(R Z5186 u78 78),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z5915,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z6712,Z3325,Z3325⟩⟩,⟨⟨Z963,Z4536,Z7674,Z963⟩,⟨Z1917,(R Z5302 u84 84),Z1917,Z1917⟩,⟨(R u63 Z2808 63),(R Z6082 u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3591,Z6847,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,Z7023,(R u1 Z92 1)⟩,⟨Z1259,Z4811,Z1259,Z1259⟩,⟨Z2214,(R Z5582 u90 90),Z2214,Z2214⟩,⟨Z3087,Z6408,Z3087,Z3087⟩⟩,⟨⟨Z364,(R Z4140 u78 78),Z7261,Z364⟩,⟨Z1452,(R Z5101 u78 78),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5751,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3237 63),Z6579,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4371 u90 90),Z7584,(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R (R Z5222 u84 84) u90 90),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),Z5991,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z6752,Z3399,Z3399⟩⟩,⟨⟨(R Z991 u24 24),Z4580,(R Z7700 u108 108),(R Z991 u24 24)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5427 u90 90),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u52 Z2860 52),Z6182,(R u52 Z2860 52),(R u52 Z2860 52)⟩,⟨Z3639,Z6904,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z160,Z3873,(R Z7183 u108 108),Z160⟩,⟨Z1301,Z4844,Z1301,Z1301⟩,⟨(R (R Z2266 u12 12) u42 42),Z5639,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u63 Z3137 63),Z6452,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4186 u78 78),Z7296,(R u1 Z424 1)⟩,⟨Z1500,(R Z5127 u78 78),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z5786,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z6612 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4422,Z7619,(R u15 Z767 15)⟩,⟨Z1810,(R Z5245 u84 84),Z1810,Z1810⟩,⟨(R u52 Z2670 52),Z6023,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3495,Z6775,Z3495,Z3495⟩⟩,⟨⟨(R u88 (R u86 Z1103 86) 88),Z4680,Z7733,(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u104 Z2013 104),Z5500,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2932 49),Z6212,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3682,Z6930,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3990,Z7218,(R u65 Z226 65)⟩,⟨Z1364,Z4877,Z1364,Z1364⟩,⟨Z2340,Z5671,Z2340,Z2340⟩,⟨Z3194,Z6495,Z3194,Z3194⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),(R Z4230 u84 84),Z7349,(R u76 (R u74 Z605 74) 76)⟩,⟨Z1553,(R Z5152 u78 78),Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z5857,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6671,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z885 u22 22),Z4470,Z7646,(R Z885 u22 22)⟩,⟨(R u52 Z1834 52),(R Z5269 u84 84),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2744 113),Z6056,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z6824 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u86 Z1127 86),Z4722,(R Z7762 u108 108),(R u86 Z1127 86)⟩,⟨(R u104 Z2081 104),(R Z5529 u90 90),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2990 u42 42),Z6246,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3733,Z6974,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,Z7000,(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4774 u84 84),(R Z7833 u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2179 106),(R Z5563 u90 90),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3057 127),Z6310,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4042,Z7246,(R u15 Z309 15)⟩,⟨Z1401,(R (R Z5068 u78 78) u84 84),Z1401,Z1401⟩,⟨Z2377,Z5738,Z2377,Z2377⟩,⟨Z3220,(R Z6552 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z697 u10 10),Z4332,Z7567,(R Z697 u10 10)⟩,⟨(R u88 Z1649 88),(R Z5191 u78 78),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2575 113),Z5963,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3331,Z6719,Z3331,Z3331⟩⟩,⟨⟨(R Z967 u84 84),Z4544,(R Z7681 u108 108),(R Z967 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5306 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),Z6088,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z6855,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R Z7029 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z4818 u90 90),(R (R Z1282 u73 73) u90 90),(R (R Z1282 u73 73) u90 90)⟩,⟨(R Z2236 u108 108),(R Z5586 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3110,Z6412,Z3110,Z3110⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4148 u78 78),Z7268,(R (R Z378 u24 24) u40 40)⟩,⟨Z1478,(R (R Z5105 u78 78) u90 90),Z1478,Z1478⟩,⟨(R Z2475 u40 40),Z5766,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),Z6587,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4384 u90 90),Z7591,(R u79 Z749 79)⟩,⟨Z1770,(R (R Z5227 u84 84) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z5998,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z6756,Z3455,Z3455⟩⟩,⟨⟨(R Z1045 u22 22),Z4628,Z7706,(R Z1045 u22 22)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5431,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6188,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3645,Z6908,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3879,Z7190,(R Z165 u12 12)⟩,⟨Z1310,Z4854,Z1310,Z1310⟩,⟨Z2303,Z5650,Z2303,Z2303⟩,⟨(R u127 Z3153 127),Z6460,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4199 u84 84) u90 90),Z7322,(R u15 Z531 15)⟩,⟨Z1506,(R Z5135 u78 78),Z1506,Z1506⟩,⟨(R u49 Z2518 49),Z5825,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6621,Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4430,Z7629,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1814,(R Z5254 u84 84),Z1814,Z1814⟩,⟨Z2700,Z6028,Z2700,Z2700⟩,⟨Z3501,Z6784,Z3501,Z3501⟩⟩,⟨⟨(R u86 Z1108 86),Z4688,Z7739,(R u86 Z1108 86)⟩,⟨(R u104 Z2063 104),Z5506,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),Z6218,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3697,Z6945,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,Z7226,(R u65 Z237 65)⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨Z2344,Z5703,Z2344,Z2344⟩,⟨Z3198,Z6512,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),(R Z4240 u84 84),Z7354,(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5156 u78 78),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z5861,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R Z6676 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z889 u22 22),Z4492,Z7651,(R Z889 u22 22)⟩,⟨(R u104 Z1851 104),(R Z5274 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2755,Z6062,Z2755,Z2755⟩,⟨Z3559,Z6829,Z3559,Z3559⟩⟩,⟨⟨(R Z1151 u24 24),Z4732,Z7774,(R Z1151 u24 24)⟩,⟨Z2099,(R Z5534 u90 90),Z2099,Z2099⟩,⟨(R u106 Z2997 106),Z6254,(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3741,Z6980,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38308 ok38308)
