import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s33512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 936859778536783908) (lf 57349)) (node (lf 55528357437477) (lf 756690507358601244) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 12483035194) (lf 15503843527) (lf 15503843527)) (node (lf 7449927759) (lf 1098987173548294214) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731907719) (lf 981874339434151964) (lf 120958225186866) (lf 9731907719)) (node (lf 33538124898317) (lf 6862963506918730334248) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 860264503768612872) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 7305658325498614562824) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 102265521111098) (lf 9002893911361545863218) (lf 1187857)) (node (lf 64324987412501) (lf 783720899605282860) (lf 64324987412501) (lf 64324987412501)) (node (lf 778331) (lf 122606686879780) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 7231952416195958210572) (lf 2105567) (lf 2105567))) (node (node (lf 10537361547) (lf 756683907872915472) (lf 9003002014245277368400) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 819754092523339828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781927) (lf 14966931530) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 1062958370958917652) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7453250308979743342630) (lf 1204363)) (node (lf 127005875364007) (lf 6862999529118679597084) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613961) (lf 16912449600) (lf 1613961) (lf 1613961)) (node (lf 111225898279995991999184976) (lf 1062972121699680338) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033271307) (lf 92364614426664) (lf 13556596796) (lf 5033271307)) (node (lf 61026049810471) (lf 810740296198815784) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 891817738707189768) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 129751499767816) (lf 2056315) (lf 2056315))) (node (node (lf 936836693155233932) (lf 688163) (lf 8117504242315940200504) (lf 936836693155233932)) (node (lf 16376070325) (lf 102266124582956) (lf 16376070325) (lf 16376070325)) (node (lf 106994141370981130044981282) (lf 122609103093796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 108856349065236) (lf 8658034801) (lf 8658034801))) (node (node (lf 85837127663781805736280084) (lf 95667175669776) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 98962489475124) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145189) (lf 882810542271004722) (lf 16175145189) (lf 16175145189)) (node (lf 3473719) (lf 945847186716147748) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 8560118003799113007142) (lf 9463472261)) (node (lf 57727112224777) (lf 837755298235498524) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 138552290541646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011597586640) (lf 7305541231908302716936) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9887652990688889487364) (lf 107213927219244) (lf 115462009143366) (lf 9887652990688889487364)) (node (lf 30240126951443) (lf 837761895305265192) (lf 30240126951443) (lf 30240126951443)) (node (lf 138003542139083) (lf 860285394758287372) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 9002893888271801679880) (lf 2072701) (lf 2072701))) (node (node (lf 46731190509573) (lf 113262784593998) (lf 990907372917112892) (lf 46731190509573)) (node (lf 100617327796375) (lf 11543412780) (lf 100617327796375) (lf 100617327796375)) (node (lf 8929278100447367282850) (lf 1004410480183771174) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 491540) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 79171280175120) (lf 1319063) (lf 1319063)) (node (lf 516151) (lf 1080962874132299828) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 1004411580903374904) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 15838576676) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11408998442) (lf 11208351879)) (node (lf 102816082665643) (lf 131951865233436) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 16912449656) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 765686706262540296) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1171471) (lf 100066497396790) (lf 129756465823826) (lf 1171471)) (node (lf 133603213598867) (lf 927833888658145320) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398294557) (lf 122607492284436) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224653533) (lf 990868890009763852) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159251) (lf 6641530507245635469328) (lf 8707908145663846449220) (lf 12282159251)) (node (lf 66524279119913) (lf 1135001672419835948) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906676933) (lf 990896932791222314) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 101159096746004) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 79172890951696) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 12214599734) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 1004417079266902084) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 115454224334884) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 1098992666072973348) (lf 155655)) (node (lf 88255274414891845003001860) (lf 774704902110019612) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630405) (lf 102261024522298) (lf 1630405) (lf 1630405)) (node (lf 16175194343) (lf 1044946177043005514) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907717) (lf 89620667629596) (lf 12348522552) (lf 9731907717)) (node (lf 59927477723173) (lf 774711500521963560) (lf 59927477723173) (lf 59927477723173)) (node (lf 133055538421954) (lf 105012487553032) (lf 133055538421954) (lf 133055538421954)) (node (lf 7986798647) (lf 8707610875103090622472) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389073414974177288) (lf 524323) (lf 882806686598266936) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 810742495222071340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827023) (lf 1564708) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 936825693676208140) (lf 2056415) (lf 2056415))) (node (node (lf 14698111123) (lf 9297915697060171284496) (lf 9003056064037875679324) (lf 14698111123)) (node (lf 855786745484361882) (lf 837768491032854580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66528037642343) (lf 14966997074) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260715) (lf 990907372917112852) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 810733700471226396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1908873) (lf 131948912214080) (lf 1908873) (lf 1908873)) (node (lf 13577380161132188991568) (lf 1099000919389798492) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11476770955) (lf 107213658980392) (lf 15570108476) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 810740298346299432) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544308438262509879316) (lf 1004418174752014344) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255266875) (lf 7231952413996934955016) (lf 8255266875) (lf 8255266875))) (node (node (lf 3422724115) (lf 1335382) (lf 8707809059874974351416) (lf 3422724115)) (node (lf 65424767508519) (lf 8855274919476792344620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1876163) (lf 122609640030244) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 127550328438804) (lf 8657969217) (lf 8657969217))) (node (node (lf 87971467575436) (lf 810727103401459728) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738221977629) (lf 12080283700) (lf 35738221977629) (lf 35738221977629)) (node (lf 1080992019110461608) (lf 936853737799548978) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178813) (lf 11408850980) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1044926379994873894) (lf 1105927)) (node (lf 128104447402121) (lf 9297996768450533867548) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 16107044948) (lf 131405666967755) (lf 131405666967755)) (node (lf 7718199347) (lf 74769206771720) (lf 7718199347) (lf 7718199347))) (node (node (lf 95117487743115) (lf 13087653934) (lf 114362765934666) (lf 95117487743115)) (node (lf 63225878437907) (lf 92364614402088) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003407855771) (lf 909832137485139980) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 9002956938666584981512) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10182981059645553156114) (lf 1080977171206242382) (lf 1062970465587003452) (lf 10182981059645553156114)) (node (lf 9076653869361651925142) (lf 11543707692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047258181) (lf 1004418176765280294) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 13959299092) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 9664380944) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 9298140896832749518900) (lf 1564847) (lf 1564847)) (node (lf 1941613) (lf 122608700391484) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 882803388063301668) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 756694358065217564) (lf 115460130095146) (lf 13356032135)) (node (lf 129205167038635) (lf 8855364982673246896156) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192721) (lf 1080977167783460942) (lf 62128917192721) (lf 62128917192721)) (node (lf 66528305913909) (lf 74770817515528) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301739535) (lf 100066497658934) (lf 134155183489116) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 1080956277062533160) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725987057693) (lf 107764957872148) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 8560036924712169029644) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1515671) (lf 7600761199080276983824) (lf 8117513257211776352326) (lf 1515671)) (node (lf 12416639157) (lf 837765192497971246) (lf 12416639157) (lf 12416639157)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167)) (node (lf 3490077) (lf 990893079265738772) (lf 3490077) (lf 3490077))) (node (node (lf 6510092321) (lf 9298140877041540218896) (lf 6510092321) (lf 6510092321)) (node (lf 1613893) (lf 100063611879478) (lf 1613893) (lf 1613893)) (node (lf 1135039063399416036) (lf 1004423676336767044) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3408215) (lf 134148203708452) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 1044956066809085988) (lf 1138821)) (node (lf 30239724199943) (lf 8855211860285916020764) (lf 30239724199943) (lf 30239724199943)) (node (lf 15638077639) (lf 1135009369001230394) (lf 15638077639) (lf 15638077639)) (node (lf 16040943791) (lf 1004418179583852624) (lf 16040943791) (lf 16040943791))) (node (node (lf 1122437) (lf 774711505823563816) (lf 114361557975096) (lf 1122437)) (node (lf 11611226252) (lf 774711502937882664) (lf 11611226252) (lf 11611226252)) (node (lf 1089990970752647314) (lf 12818907144) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 135805928259766) (lf 9127297032) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724190736521) (lf 113260637044800) (lf 1044936275599523896) (lf 79724190736521)) (node (lf 64325524299813) (lf 810742497369554988) (lf 64325524299813) (lf 64325524299813)) (node (lf 106390194929471084095471648) (lf 122607894986788) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023615) (lf 8707754992490189996044) (lf 2023615) (lf 2023615))) (node (node (lf 8043618171440365453450) (lf 6862963493724590800912) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 837768493180338228) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 15571083368) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 1098999263142838292) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 115459861659686) (lf 2483101701)) (node (lf 31338833174565) (lf 9297969746852769595420) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979607051) (lf 8053850176) (lf 58829979607051) (lf 58829979607051)) (node (lf 132507057856721) (lf 1099008066416705644) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 11476885643) (lf 94562295316515) (lf 111063828348996) (lf 11476885643)) (node (lf 131403384938639) (lf 819747495453573160) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248573974) (lf 1062954524547579912) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 945830694041911304) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161207443) (lf 1335392) (lf 945863679390810172) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 94563637657644) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1892547) (lf 129757338239012) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 882796790993436692) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408716) (lf 819734301314039824) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723839311901) (lf 131953475846196) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315742763) (lf 1004423675128807474) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 491556) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764803079) (lf 3506559) (lf 8707755006783841157158) (lf 4764803079)) (node (lf 1044936279962468488) (lf 1080949679992602652) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 983126) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 882780298318872584) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293082253) (lf 12080021539) (lf 129755928952906) (lf 95118293082253)) (node (lf 100617462112403) (lf 113260972589096) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029675162) (lf 1099000914021089292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 76968230027276) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1237015) (lf 131954482479190) (lf 8117477227315245695044) (lf 1237015)) (node (lf 35737953558581) (lf 94564443127852) (lf 35737953558581) (lf 35737953558581)) (node (lf 7315693605) (lf 12819185706) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 15838576660) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 9664659472) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 837769591886659638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623630630956) (lf 115461539381308) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162443) (lf 1098976173398310948) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740061023700435124228) (lf 819744752848519196) (lf 7674647268860702900266) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 1134992876326518812) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14027448465) (lf 131948912312404) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576181) (lf 990866690986508296) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745239183) (lf 12483584058) (lf 828760191998033970) (lf 11745239183)) (node (lf 31339638579237) (lf 1080956277062631464) (lf 31339638579237) (lf 31339638579237)) (node (lf 16913244378) (lf 111063492804628) (lf 16913244378) (lf 16913244378)) (node (lf 1056879) (lf 107761535320076) (lf 1056879) (lf 1056879))) (node (node (lf 1515657) (lf 702640714760290320) (lf 8117504252211544850506) (lf 1515657)) (node (lf 1531963) (lf 95665565204526) (lf 1531963) (lf 1531963)) (node (lf 6912794663) (lf 1564732) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 120952453562388) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 6346436651858344083484) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 102260219052090) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135037413930598572) (lf 1098986074036666436) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391835) (lf 990899676335603748) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 1099005860212703268) (lf 1138823)) (node (lf 96218610196615) (lf 783712101364776988) (lf 96218610196615) (lf 96218610196615)) (node (lf 1712325) (lf 14630469696) (lf 1712325) (lf 1712325)) (node (lf 8855513644349823500462) (lf 1099000918584492112) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11342585993) (lf 92369916002344) (lf 129754720993336) (lf 11342585993)) (node (lf 129753983303820) (lf 95668786282536) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 105012487749640) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 114358336749576) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114909770817677) (lf 10939727936) (lf 8117450199120411656248) (lf 114909770817677)) (node (lf 12349513906) (lf 100067101294636) (lf 12349513906) (lf 12349513906)) (node (lf 942181) (lf 122608700391460) (lf 942181) (lf 942181)) (node (lf 2105473) (lf 294932) (lf 2105473) (lf 2105473))) (node (node (lf 51129237020685) (lf 774698306516647952) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311931) (lf 927840484519837748) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860028456) (lf 860288695843356722) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277107) (lf 828753594659684388) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630618117) (lf 3424633) (lf 134151559610406) (lf 4630618117)) (node (lf 57728185999399) (lf 819740899725983772) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053962173398212802) (lf 13825130574) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1153054011731837160) (lf 76974940848136) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944059559947) (lf 11544059948) (lf 127556503011396) (lf 15944059559947)) (node (lf 1071961176664227982) (lf 819747499211669544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 105012755988492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846250203) (lf 7674728314962298044424) (lf 16846250203) (lf 16846250203))) (node (node (lf 945853788618670227) (lf 1597560) (lf 1062958370958917692) (lf 945853788618670227)) (node (lf 101717107957911) (lf 1080958476085624876) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925283) (lf 14966636582) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 1098969576328445972) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 102264245534736) (lf 221207) (lf 221207)) (node (lf 68723570745373) (lf 927840485727911988) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906726091) (lf 1098983324385181746) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 13959299108) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 810737552788455440) (lf 9002956955159259398182) (lf 9597689991)) (node (lf 32438747504683) (lf 10469670940) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 983136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1044909887320129544) (lf 16846315699) (lf 16846315699))) (node (node (lf 774698310208405636) (lf 107214464008244) (lf 129756331606096) (lf 774698310208405636)) (node (lf 133602810945683) (lf 131952670539816) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332555817045) (lf 105014769303572) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 1062926485121302540) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 1135026965952036954) (lf 8117513256112264724548) (lf 5838921751)) (node (lf 66524816023607) (lf 94564443144236) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 891817740988891178) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 891810587452260372) (lf 3457297) (lf 3457297))) (node (node (lf 1826959) (lf 8043708236831480463376) (lf 1826959) (lf 1826959)) (node (lf 565315) (lf 100061330014262) (lf 565315) (lf 565315)) (node (lf 13429788193594314358828) (lf 134155384815676) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211601) (lf 1044936275599491108) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1188972292932182022) (lf 10940022812) (lf 11945869362) (lf 1188972292932182022)) (node (lf 1417261) (lf 1080949680529866780) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1135039055815180400) (lf 1728595) (lf 1728595)) (node (lf 138554908754100) (lf 91268592222216) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11745222791) (lf 927848738104918074) (lf 936846584397135922) (lf 11745222791)) (node (lf 33538661834773) (lf 1134999473396580392) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553297944732) (lf 127556167467028) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 120955675049996) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 6862945479326081286160) (lf 8117513262709334491216) (lf 6107144219)) (node (lf 32439015923739) (lf 131953073193006) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 14966882372) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 990899676335603732) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 756690503600504860) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 102262634971194) (lf 1630279) (lf 1630279)) (node (lf 7584211047) (lf 945864786217418822) (lf 7584211047) (lf 7584211047)) (node (lf 3375457) (lf 990900775847247908) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 1062960569982205988) (lf 90117)) (node (lf 88253503491431971867082756) (lf 9297915703657241051164) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893165191) (lf 131953878499386) (lf 13893165191) (lf 13893165191)) (node (lf 7449927727) (lf 1099000917913403462) (lf 7449927727) (lf 7449927727))) (node (node (lf 11342520455) (lf 981891931620196380) (lf 127555295051826) (lf 11342520455)) (node (lf 59927477723179) (lf 774711499179786280) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438002440724053245970) (lf 1004379691844468744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 7453232278088559411208) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 107214866939962) (lf 9002902918560800620594) (lf 44531361882121)) (node (lf 33538930286629) (lf 9297942734051098345516) (lf 33538930286629) (lf 33538930286629)) (node (lf 778327) (lf 105014769303588) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 7674674273965792755724) (lf 2105535) (lf 2105535))) (node (node (lf 12550643867) (lf 756683908678221840) (lf 9003002015344788996178) (lf 12550643867)) (node (lf 102816351084699) (lf 100067638165556) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 13960208464) (lf 15503777959) (lf 15503777959)) (node (lf 3326247) (lf 1098987168514752532) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3375473) (lf 97867675353126) (lf 1335435)) (node (lf 127005338427527) (lf 810733699129049116) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637979273) (lf 113255335444544) (lf 15637979273) (lf 15637979273)) (node (lf 13577312605488510992464) (lf 1098993770618060882) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033517067) (lf 981877088682983464) (lf 13959299132) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 98967321215016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045589) (lf 1004411577682149384) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615707) (lf 134149546344456) (lf 8389615707) (lf 8389615707))) (node (node (lf 936836693155233928) (lf 1335380) (lf 8560226100085774745656) (lf 936836693155233928)) (node (lf 1499191) (lf 837764094328520748) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 114362027737124) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 114354578292756) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127663781805736280076) (lf 6715425569931664982032) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 1080962874132135988) (lf 68723570860077) (lf 68723570860077)) (node (lf 132506789388457) (lf 891817741525762098) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506487) (lf 990883183660941348) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 891803990382575654) (lf 13221568645)) (node (lf 57728185999369) (lf 837755299040804892) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 704596) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8117197971152999383048) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997285959254020) (lf 1080958479508570156) (lf 120959567364166) (lf 9887652997285959254020)) (node (lf 63225610018867) (lf 837761896110571560) (lf 63225610018867) (lf 63225610018867)) (node (lf 121510733373595) (lf 882810539720867852) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727732019261) (lf 8117459179931387346952) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 46732801187861) (lf 981897981551394894) (lf 1044950569250865212) (lf 46732801187861)) (node (lf 135801968418983) (lf 11543429164) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876069) (lf 1004411579695415334) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 13153894420) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 79172890787856) (lf 1319055) (lf 1319055)) (node (lf 516143) (lf 1135006070466052148) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 1004418177973239864) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 16375513124) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 107763548586026) (lf 13355835527)) (node (lf 96218878664843) (lf 10469965852) (lf 96218878664843) (lf 96218878664843)) (node (lf 62128917192783) (lf 113255469711438) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867093) (lf 9127100424) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973579) (lf 12215148598) (lf 134154512400466) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 8855364989270316662824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718605853) (lf 122607894986772) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664527069) (lf 1044912086343516172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12282159239) (lf 6862891436130552741904) (lf 9003056050843736145988) (lf 12282159239)) (node (lf 66524816023593) (lf 810743594733699118) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547845) (lf 1044940128319766570) (lf 16443547845) (lf 16443547845)) (node (lf 3293461) (lf 882806686598234132) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 1134986279256752144) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 131953610063926) (lf 1630403) (lf 1630403)) (node (lf 132507057823917) (lf 945863686705791044) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424597) (lf 120952453562404) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155659) (lf 3228003) (lf 990907372917112868) (lf 155659)) (node (lf 88255274414894044026257412) (lf 94568469331996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15637995717) (lf 102262635135034) (lf 15637995717) (lf 15637995717)) (node (lf 16175194319) (lf 1062960575552520266) (lf 16175194319) (lf 16175194319))) (node (node (lf 92918464454789) (lf 107212853674012) (lf 107764488110136) (lf 92918464454789)) (node (lf 59926403915789) (lf 774711500656181288) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860928987282) (lf 122604673597448) (lf 119860928987282) (lf 119860928987282)) (node (lf 7986667575) (lf 93467615510536) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389081661512728588) (lf 1335360) (lf 936849882932019256) (lf 10035389081661512728588)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 12987084341976450695248) (lf 1826852) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056383) (lf 990868890009960460) (lf 2056383) (lf 2056383))) (node (node (lf 12550627467) (lf 6420241635954756255760) (lf 9003074085033454960744) (lf 12550627467)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66527500754985) (lf 14765514844) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309867) (lf 1044950569250865172) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1089541) (lf 3506545) (lf 108862791794726) (lf 1089541)) (node (lf 8486322021408760414342) (lf 810733700605444124) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476048404616) (lf 8053751872) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 132507192107241) (lf 1062977068226936936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 810742501865848876) (lf 15838576700) (lf 13624254603)) (node (lf 96218744414351) (lf 8855247895680004816936) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 990896930509520904) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255135803) (lf 7674674271766769500168) (lf 8255135803) (lf 8255135803))) (node (node (lf 5570207763) (lf 1597526) (lf 9002956965054864048184) (lf 5570207763)) (node (lf 65424767508503) (lf 837764096744439852) (lf 65424767508503) (lf 65424767508503)) (node (lf 1876131) (lf 122610311200804) (lf 1876131) (lf 1876131)) (node (lf 8657838145) (lf 129749620129812) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489084556) (lf 810727104206766096) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311925) (lf 12080300084) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925227) (lf 1004417078058942514) (lf 1925227) (lf 1925227)) (node (lf 3277117) (lf 936842186350477348) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 101166412513416) (lf 10469507100) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 983124) (lf 114912858300559) (lf 114912858300559)) (node (lf 16577896691) (lf 9126969352) (lf 16577896691) (lf 16577896691))) (node (node (lf 95118293049483) (lf 819754099167117364) (lf 115462277578826) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 92365419708456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003407790235) (lf 1004417075508805644) (lf 138003407790235) (lf 138003407790235)) (node (lf 68726792364093) (lf 8560280116893024223240) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182981059645083369476) (lf 1135020368882270286) (lf 1098999263142838332) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 138550008840236) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 1004423674323501094) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 14093533204) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 119856431841296) (lf 1269903) (lf 1269903)) (node (lf 70922862567481) (lf 1080962874132398132) (lf 70922862567481) (lf 70922862567481)) (node (lf 68727060930661) (lf 122608834625596) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 891810587452260388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 878294296783290396) (lf 120957688315946) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 981870486714220572) (lf 102816082649227) (lf 102816082649227)) (node (lf 1513271053890756686) (lf 113257751412814) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 68727329169461) (lf 882780298319003656) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301985295) (lf 1080963977066709046) (lf 129757942218856) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 92367030485032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718556701) (lf 122608700391444) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 93467883945996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12416458889) (lf 702640712344371216) (lf 8560280150977884684358) (lf 12416458889)) (node (lf 12416639145) (lf 837765193840148526) (lf 12416639145) (lf 12416639145)) (node (lf 7986815079) (lf 12819251250) (lf 7986815079) (lf 7986815079)) (node (lf 3522845) (lf 1098979471933243412) (lf 3522845) (lf 3522845))) (node (node (lf 1319069) (lf 79172891050000) (lf 1319069) (lf 1319069)) (node (lf 1459221260487139394) (lf 100062001283126) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9298240007368016167084) (lf 1044942878508122180) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3424599) (lf 891820483057057828) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1062970465587003428) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 774704905868115996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1908935) (lf 13825065024) (lf 1908935) (lf 1908935)) (node (lf 16040911055) (lf 1004423677142073424) (lf 16040911055) (lf 16040911055))) (node (node (lf 11342520453) (lf 810740302842593320) (lf 115461069619256) (lf 11342520453)) (node (lf 15839109290) (lf 9297933724652820332584) (lf 15839109290) (lf 15839109290)) (node (lf 51132995625029) (lf 14966390792) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 107761266884616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 114908697059469) (lf 119857706909760) (lf 1098979471933276216) (lf 114908697059469)) (node (lf 64325524299797) (lf 8855247897879028072492) (lf 64325524299797) (lf 64325524299797)) (node (lf 12987084341976450596896) (lf 12818284580) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1958111) (lf 8117504218126684389388) (lf 1958111) (lf 1958111))) (node (node (lf 1286173) (lf 774698305040252944) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 8855274923874838855732) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282160193960349040680) (lf 15839256684) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522863) (lf 1062977062656868372) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 120957419880486) (lf 4630585349)) (node (lf 22542605918217) (lf 6863008536317934354460) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256455500754599946) (lf 138546787385408) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303419347153) (lf 630578715964833800) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 13624369291) (lf 94568939257900) (lf 114362363281476) (lf 13624369291)) (node (lf 855780147877691534) (lf 100066832859176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1794139) (lf 1098983321566609416) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 990866690986704904) (lf 16980598971) (lf 16980598971))) (node (node (lf 12013756563) (lf 1597536) (lf 990899676335603772) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 94563771875372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 134153237332004) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 891803990382395412) (lf 3187075) (lf 3187075))) (node (node (lf 120957017759884) (lf 100065222246416) (lf 120957017759884) (lf 120957017759884)) (node (lf 33538661785629) (lf 12080578612) (lf 33538661785629) (lf 33538661785629)) (node (lf 7181262891) (lf 1044940128856637490) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 13153894436) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 7748542329347709157414) (lf 4764852231)) (node (lf 1044936279962468488) (lf 85769960554524) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 113813078204559) (lf 14630518874) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 891787497707831304) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049477) (lf 12080930868) (lf 115462680232016) (lf 95118293049477)) (node (lf 133602945179827) (lf 11274977320) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029609626) (lf 12818087956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 9395404812) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3691175955) (lf 138551552344150) (lf 9002920942854914785348) (lf 3691175955)) (node (lf 31339772813353) (lf 1080958476085788716) (lf 31339772813353) (lf 31339772813353)) (node (lf 7852564549) (lf 860285396771553322) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 16375513108) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 138548129792016) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 837769592020877366) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13429734148749317144620) (lf 122609640030268) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3195211) (lf 101159096746020) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1188959098322862084) (lf 837759151358033948) (lf 7674728333653995716650) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 1080949679992864796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178595473) (lf 8053850196) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104664461493) (lf 1044909887320260616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892722831) (lf 12482797626) (lf 7674674294856513683506) (lf 13892722831)) (node (lf 31339638579221) (lf 92367030583336) (lf 31339638579221) (lf 31339638579221)) (node (lf 14832844956) (lf 114362027737108) (lf 14832844956) (lf 14832844956)) (node (lf 1007735) (lf 108861046964236) (lf 1007735) (lf 1007735))) (node (node (lf 101165808402568) (lf 6346436645261274316816) (lf 8117513259410799607882) (lf 101165808402568)) (node (lf 33539064487979) (lf 11677630510) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 778300) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 134148203708436) (lf 3178789) (lf 3178789))) (node (node (lf 319523) (lf 6641584557038233780252) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 981886979388473402) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399366828) (lf 1099000917779185732) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3490139) (lf 1044942872669356068) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1099008059235991588) (lf 1204359)) (node (lf 127005338443943) (lf 95667980976156) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638077637) (lf 786496) (lf 15638077637) (lf 15638077637)) (node (lf 1974385) (lf 1004423677276291154) (lf 1974385) (lf 1974385))) (node (node (lf 1384585) (lf 107213658521640) (lf 134152767569976) (lf 1384585)) (node (lf 15839109260) (lf 7600842277067709333544) (lf 15839109260) (lf 15839109260)) (node (lf 46734814781461) (lf 122604673794056) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 115457848393736) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720655664502898824) (lf 13087211584) (lf 9002893914660080746552) (lf 720655664502898824)) (node (lf 134152768102578) (lf 819749696624312364) (lf 134152768102578) (lf 134152768102578)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 97859890610196) (lf 8658067577) (lf 8658067577))) (node (node (lf 51131384569877) (lf 774698307187736592) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 98961684168756) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145191) (lf 1004403883919212594) (lf 16175145191) (lf 16175145191)) (node (lf 3309875) (lf 91263491948580) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 801731997163995174) (lf 2483200005)) (node (lf 57727112241161) (lf 819740902141902876) (lf 57727112241161) (lf 57727112241161)) (node (lf 981897982089117834) (lf 13825212494) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1085498367919587536) (lf 6789032397843495747592) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 24740957921293) (lf 13087637548) (lf 129755526299716) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 9297978760649094119464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510733439179) (lf 122604942032908) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 7748515291257270468616) (lf 16846250171) (lf 16846250171))) (node (node (lf 46731190509587) (lf 16912769148) (lf 945870276460675132) (lf 46731190509587)) (node (lf 135802102669491) (lf 94566053576748) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990851) (lf 1004400584578973734) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 11408850964) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 837748701165731856) (lf 221199) (lf 221199)) (node (lf 95509714816837451367415836) (lf 8855364995867386429492) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906726059) (lf 1099000916571226162) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 14093533220) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 837759150552727568) (lf 8560280133385698639910) (lf 10134560903)) (node (lf 32438747488267) (lf 10469687324) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 16912449632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16309182643) (lf 1062924286098046984) (lf 16309182643) (lf 16309182643))) (node (node (lf 774704907479523466) (lf 98966986031156) (lf 134154378182736) (lf 774704907479523466)) (node (lf 102816619585683) (lf 11275272232) (lf 102816619585683) (lf 102816619585683)) (node (lf 68725987057755) (lf 1564692) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067180253) (lf 747674506507878412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1237139) (lf 131952334995552) (lf 8560235113882099269700) (lf 1237139)) (node (lf 66524279136297) (lf 1135001672419557420) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 909832139498405930) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 990889780730806292) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 981863889644453904) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 581699) (lf 100062001102902) (lf 581699) (lf 581699)) (node (lf 139104396091627) (lf 891820491177246788) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244369) (lf 1098979471933243428) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1188972292932182020) (lf 10469531676) (lf 107764085456946) (lf 1188972292932182020)) (node (lf 33538124898341) (lf 1134992876326813724) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 14965792804) (lf 50033618231379) (lf 50033618231379)) (node (lf 134706416615604) (lf 6789149491433807593480) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 13892706439) (lf 107214866661434) (lf 1098976173398392882) (lf 13892706439)) (node (lf 64325524299827) (lf 6641611587432091074604) (lf 64325524299827) (lf 64325524299827)) (node (lf 16913244316) (lf 129755190755348) (lf 16913244316) (lf 16913244316)) (node (lf 2105595) (lf 127552744914956) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 756683906530738192) (lf 9002956978249003581520) (lf 3959644179)) (node (lf 67623924949035) (lf 11677925422) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 13289119814) (lf 16040911047) (lf 16040911047)) (node (lf 3309861) (lf 1044942872669356052) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 92369446043676) (lf 1400995) (lf 1400995)) (node (lf 56630687948871) (lf 1135009369000771642) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211023) (lf 1004418178912763974) (lf 7584211023) (lf 7584211023)) (node (lf 3408225) (lf 1044943972181000228) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 945870276460675108) (lf 155653)) (node (lf 88255274414894044227608610) (lf 6641602571436743295004) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503777927) (lf 12483231802) (lf 15503777927) (lf 15503777927)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119))) (node (node (lf 1122439) (lf 89620667432988) (lf 129754318340146) (lf 1122439)) (node (lf 59926403964941) (lf 94569274638376) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 105012487421960) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 8117315064743311228936) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 1135009371618508858) (lf 8117504239017405317170) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 6715425585324827770924) (lf 33538930286613) (lf 33538930286613)) (node (lf 778319) (lf 122606955348004) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8560117989505461846028) (lf 2056439) (lf 2056439))) (node (node (lf 14698127515) (lf 8855193839290336739344) (lf 8707908153360427843666) (lf 14698127515)) (node (lf 138001260109995) (lf 819754093865517108) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076870068535266164902) (lf 14966980688) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162411) (lf 990906273405468692) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3441009) (lf 101166210285606) (lf 1597579)) (node (lf 6715398561535624495238) (lf 98966515908636) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1908945) (lf 5772050496) (lf 1908945) (lf 1908945)) (node (lf 13577380161132323242064) (lf 1099000918718709842) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9597722763) (lf 92369916264488) (lf 14093533244) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 810740297540993064) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 909832137216704520) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389615675) (lf 9002812823478508863496) (lf 8389615675) (lf 8389615675))) (node (node (lf 936836693155217544) (lf 688195) (lf 9002947957855609290808) (lf 936836693155217544)) (node (lf 31339772796967) (lf 8043618180232095678508) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 122609505796132) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 115454224138260) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572230797) (lf 810727102059282448) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1135006070465888308) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241449) (lf 1004411580500721714) (lf 15638241449) (lf 15638241449)) (node (lf 3178809) (lf 1044926379994693668) (lf 3178809) (lf 3178809)))) (node (node (node (lf 13221601413) (lf 3391869) (lf 936839987327369254) (lf 13221601413)) (node (lf 101716168335497) (lf 8855274910680699322396) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 14630469716) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 8559919828922833928200) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887652997286160605188) (lf 1135001675037114412) (lf 127556637229126) (lf 9887652997286160605188)) (node (lf 63225878454323) (lf 9297996775047603634216) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003542139035) (lf 1004410478438940684) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329366109) (lf 8117504215927661133832) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10182836931262867980292) (lf 113260637192270) (lf 1098993765584617532) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 11543511084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315726437) (lf 1004413778718703654) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 13288128532) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 113259361976336) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 98962489655348) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 1062954527768805432) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 828760191729549348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 89619862126608) (lf 108863060230186) (lf 11208417415)) (node (lf 129204361732267) (lf 138548935098396) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750412305) (lf 981897974504915022) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867061) (lf 801715503818375176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973575) (lf 13087719478) (lf 127558113624156) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 92364748783656) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057749) (lf 12818284564) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 1062926485121433612) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12416376969) (lf 702640711002193936) (lf 9003074065242245660740) (lf 12416376969)) (node (lf 11511308765289750364200) (lf 98967723868206) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1099008067021611204) (lf 1062954526829281322) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326229) (lf 936849882931986452) (lf 3326229) (lf 3326229))) (node (node (lf 4362346513) (lf 79171280355344) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 12214796342) (lf 1663171) (lf 1663171)) (node (lf 139104396091565) (lf 1004418178778546244) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490133) (lf 127550328635428) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 1044950569250865188) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 774704903586414620) (lf 1368103) (lf 1368103)) (node (lf 13356277897) (lf 1135009369000935482) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 1099000918181838922) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907717) (lf 1134996726765027356) (lf 108863999754296) (lf 9731907717)) (node (lf 59927477723149) (lf 774711501327269928) (lf 59927477723149) (lf 59927477723149)) (node (lf 133055068520594) (lf 1004393985495842824) (lf 133055068520594) (lf 133055068520594)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728584) (lf 548928) (lf 945857082320977976) (lf 10035389081661512728584)) (node (lf 64325255864341) (lf 810742496564248620) (lf 64325255864341) (lf 64325255864341)) (node (lf 12986944728738600452128) (lf 105015306240036) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2023663) (lf 1062926485121630220) (lf 2023663) (lf 2023663))) (node (node (lf 14698111115) (lf 6641602564839673528336) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998078618) (lf 837768492375031860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66528037642341) (lf 14967079004) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 1098993765584617492) (lf 3359023) (lf 3359023)))) (node (node (node (lf 872488965) (lf 3539313) (lf 111061815083046) (lf 872488965)) (node (lf 8486322024707295297670) (lf 810733701276532764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 138546787287104) (lf 1663051) (lf 1663051)) (node (lf 132507192107217) (lf 1099005865245966440) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 11476787339) (lf 819749701120606252) (lf 16375513148) (lf 11476787339)) (node (lf 131403384971431) (lf 9297969753449839362088) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856248672326) (lf 1004423672310235144) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980599027) (lf 8560117987306438590472) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570453523) (lf 14631067738) (lf 9003002001051137835064) (lf 5570453523)) (node (lf 30239992635415) (lf 9297996777246626889772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 127556167467044) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 134148203511828) (lf 17249050865) (lf 17249050865))) (node (node (lf 120957017759898) (lf 8855247882485865283600) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221912093) (lf 119858847760436) (lf 35738221912093) (lf 35738221912093)) (node (lf 7449976939) (lf 945860937054306354) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 11945787428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 9002893904764476096550) (lf 1543577607)) (node (lf 127555698237606) (lf 85767544635420) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 16912449620) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846332147) (lf 801715503818244104) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321394720901) (lf 837768497676632116) (lf 120959835799626) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 92367030321192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956933029675210) (lf 1044940126306500620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 83418980840616371454885892) (lf 13087014996) (lf 8117459212916736180292) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 927836087681400876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852630117) (lf 1062972118746890278) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 14764703764) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 9664462864) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 1135006070466150452) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68727060930605) (lf 122609103093820) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293511) (lf 936846584397053988) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 774708756574732316) (lf 127554758180906) (lf 1122313)) (node (lf 129205167055019) (lf 85768350105628) (lf 129205167055019) (lf 129205167055019)) (node (lf 1513271052884099088) (lf 1080983764853276756) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 112434528969722038816768052) (lf 891787497707962376) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956875) (lf 102265520652346) (lf 134155988795496) (lf 9731956875)) (node (lf 1482805) (lf 1134999473396285480) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 108864469516308) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153060609204256988) (lf 101164465455116) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1319049) (lf 702640713149677584) (lf 9003002008747719229510) (lf 1319049)) (node (lf 12416622761) (lf 11677466670) (lf 12416622761) (lf 12416622761)) (node (lf 7047274567) (lf 12819300408) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 107756703416340) (lf 3359007) (lf 3359007))) (node (node (lf 10805813393) (lf 1134986279256850448) (lf 10805813393) (lf 10805813393)) (node (lf 1459212463387459588) (lf 100063611977782) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1080994218402152620) (lf 1062957277017636932) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490135) (lf 936856480001851428) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1098999263142838308) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 9297933718055750565916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630345) (lf 688192) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 1044949475577888848) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342585993) (lf 878301994170105896) (lf 120958627840056) (lf 11342585993)) (node (lf 129753983303820) (lf 6641611585233067819048) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045651) (lf 860285394489851912) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077753) (lf 108860778528776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520417976457) (lf 10939531328) (lf 7674728341350577111096) (lf 88520417976457)) (node (lf 64324987297813) (lf 9297969755648862617644) (lf 64324987297813) (lf 64324987297813)) (node (lf 843877) (lf 14965768228) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 8117513225325939146764) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 94567664025616) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738222026797) (lf 9297996781644673400884) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196222757368004648) (lf 16376127604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 1099005860212703252) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 127554489745446) (lf 1409392645)) (node (lf 57727112241189) (lf 819740898383806492) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328513094792527882) (lf 138546787582016) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 141303419314385) (lf 630578717038575624) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624500363) (lf 94562496806956) (lf 115461874925636) (lf 13624500363)) (node (lf 1071961176664260774) (lf 819747496795750440) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51133398278219) (lf 1099000913752653832) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1044909887320457224) (lf 16846315739) (lf 16846315739))) (node (node (lf 14161240211) (lf 16107724912) (lf 1098986069003108412) (lf 14161240211)) (node (lf 93696104730989123407757334) (lf 981879282807078956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 134155384815652) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 945847186716147732) (lf 3195139) (lf 3195139))) (node (node (lf 270359) (lf 819734303461523472) (lf 270359) (lf 270359)) (node (lf 68723570810925) (lf 138550545711156) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040960235) (lf 1062954527366152242) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 13288128548) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764917767) (lf 1597475) (lf 8707773021182350671910) (lf 4764917767)) (node (lf 127555698237576) (lf 1134992876326354972) (lf 127555698237576) (lf 127555698237576)) (node (lf 131405532717199) (lf 138553095848026) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 945830694041583624) (lf 16577880243) (lf 16577880243))) (node (node (lf 6346382602072256233604) (lf 12080144436) (lf 120960238452816) (lf 6346382602072256233604)) (node (lf 102816485367955) (lf 119858042454056) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 14965571604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 882782497342128140) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 5838659603) (lf 119859854442586) (lf 7748569367438147846212) (lf 5838659603)) (node (lf 66524279136309) (lf 94566053740588) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564517) (lf 860288695306485802) (lf 7852564517) (lf 7852564517)) (node (lf 3326221) (lf 97860561813524) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 927820693713305616) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705568800) (lf 12214337590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13429788193594314407980) (lf 120959097602108) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293515) (lf 936849882931986468) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 89620667170844) (lf 8117504234619358806058) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 85769960816668) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16174948497) (lf 138546787385428) (lf 16174948497) (lf 16174948497)) (node (lf 138554908754148) (lf 1062924286098178056) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222795) (lf 13087752250) (lf 8117396152626348228658) (lf 11745222795)) (node (lf 64325255864371) (lf 1134999473396383784) (lf 64325255864371) (lf 64325255864371)) (node (lf 138553297944732) (lf 122609505796116) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 111060070252556) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 6641584550441164013584) (lf 9002956974950468698186) (lf 1269787)) (node (lf 33539064422427) (lf 11677646894) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577798375) (lf 13153894463) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 936856480001851412) (lf 3195173) (lf 3195173))) (node (node (lf 352291) (lf 6715371533333206204444) (lf 352291) (lf 352291)) (node (lf 15369543813) (lf 102261024358458) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 909835989198389318) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 1062957271447273508) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 93469628776486) (lf 1335431)) (node (lf 127005875314855) (lf 783712102706954268) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027366537) (lf 16107044928) (lf 14027366537) (lf 14027366537)) (node (lf 62129856946281) (lf 1044950575089516626) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 11275624488) (lf 13153894460) (lf 1138699)) (node (lf 1433647) (lf 6715425583125804515368) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 882810539452432392) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 120955406614536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 7674566190327676371080) (lf 138549404860480) (lf 7674755362948341383224) (lf 7674566190327676371080)) (node (lf 134152768102578) (lf 819749698234925100) (lf 134152768102578) (lf 134152768102578)) (node (lf 942183) (lf 122608834625572) (lf 942183) (lf 942183)) (node (lf 8658067553) (lf 4026826772) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569869) (lf 774698308798349328) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 98961818386484) (lf 33539064504349) (lf 33539064504349)) (node (lf 132506789404841) (lf 105015306321970) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359031) (lf 891803990382395428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 7453286337776762372134) (lf 4630683653)) (node (lf 31338833158153) (lf 837755296893321244) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 131955220676686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837136) (lf 630578718649188360) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 80999653353768227677749252) (lf 981879287706239020) (lf 134153572876356) (lf 80999653353768227677749252)) (node (lf 1466419) (lf 837761893963087912) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 860280996711710732) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099))) (node (node (lf 46732801122323) (lf 16913031292) (lf 990906273405468732) (lf 46732801122323)) (node (lf 101717107859607) (lf 1135001672419377196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990819) (lf 1004403883113906214) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 11945787412) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 9664200720) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 532543) (lf 981883680853753908) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 882810542673657912) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 14764703780) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 89619861864464) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 119857237147676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 16107110512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1098953083653881864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 1080962877555081268) (lf 120960372670546) (lf 774704907278172292)) (node (lf 133603213631667) (lf 138549740404776) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332555816989) (lf 1826836) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 9395535884) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1237127) (lf 138551552344160) (lf 9002956971651933814852) (lf 1237127)) (node (lf 35737953542185) (lf 94566053838892) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241477) (lf 936853737262678058) (lf 15638241477) (lf 15638241477)) (node (lf 3522833) (lf 1044932977064558612) (lf 3522833) (lf 3522833))) (node (node (lf 1318945) (lf 79171280338960) (lf 1318945) (lf 1318945)) (node (lf 614467) (lf 100063611715638) (lf 614467) (lf 614467)) (node (lf 132507057873069) (lf 1004411581708681284) (lf 132507057873069) (lf 132507057873069)) (node (lf 3342673) (lf 108856349261860) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9731907719) (lf 13087506460) (lf 114361155321906) (lf 9731907719)) (node (lf 24741897609229) (lf 6641602578033813061672) (lf 24741897609229) (lf 24741897609229)) (node (lf 63227757764691) (lf 122606687084582) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135041812513980596) (lf 747672308961034248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892968591) (lf 102265520914490) (lf 7674728338052042227762) (lf 13892968591)) (node (lf 29140480991253) (lf 783720897457799212) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 134153237331988) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 129751768203276) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 92368640737296) (lf 8560280156475442823248) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 138550143057966) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16040911015) (lf 14966898758) (lf 16040911015) (lf 16040911015)) (node (lf 3326245) (lf 1098986069003108372) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 756690504942682140) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 12482936890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584210991) (lf 1044943978019749958) (lf 7584210991) (lf 7584210991)) (node (lf 3440993) (lf 1062958370958917668) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 990906273405468708) (lf 90119)) (node (lf 88255274378863047984037892) (lf 6862963500321660567580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035941177349128326) (lf 138550948364346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 1004423676739420234) (lf 16175194347) (lf 16175194347))) (node (node (lf 11342520455) (lf 107212853477404) (lf 134152364916786) (lf 11342520455)) (node (lf 33538124849165) (lf 7600833269868454576168) (lf 33538124849165) (lf 33538124849165)) (node (lf 133605361344659) (lf 122604673466376) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 8560036922513145774088) (lf 7986896951) (lf 7986896951))) (node (node (lf 82209907356971112272592904) (lf 1135014320964337722) (lf 9003056040948131495986) (lf 82209907356971112272592904)) (node (lf 64325524332597) (lf 6862999537914772619308) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827035) (lf 516132) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 882782497342455820) (lf 2056431) (lf 2056431))) (node (node (lf 12550627475) (lf 756683910288834576) (lf 9003056058540317540434) (lf 12550627475)) (node (lf 138001260109979) (lf 819754094670823476) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908841) (lf 14094426194) (lf 1908841) (lf 1908841)) (node (lf 3244331) (lf 1098992666072973332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335443) (lf 3457393) (lf 11140562982) (lf 1335443)) (node (lf 8486322024707362447522) (lf 7600869292068403839004) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1712265) (lf 6443139136) (lf 1712265) (lf 1712265)) (node (lf 13577380161132323209296) (lf 1044956072647655516) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403029131) (lf 107213658783784) (lf 14764703804) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 810740297675210792) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544308438262509879364) (lf 1004413776705437704) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255332411) (lf 828737102253850632) (lf 8255332411) (lf 8255332411))) (node (node (lf 1204243) (lf 1597524) (lf 8117513249515194957880) (lf 1204243)) (node (lf 31339772698647) (lf 837764095133827116) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990885) (lf 115461539381284) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 120952453365780) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682637) (lf 98965710602256) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 113261777895476) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175145129) (lf 909832140035276850) (lf 16175145129) (lf 16175145129)) (node (lf 3359035) (lf 1062940778772611108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 107761535877253) (lf 3416479) (lf 990883183661121574) (lf 107761535877253)) (node (lf 128105521160359) (lf 837755300651417628) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 786516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 8707493781512778776584) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720907) (lf 11678277678) (lf 129755660517446) (lf 86321394720907)) (node (lf 63225610002451) (lf 11274813480) (lf 63225610002451) (lf 63225610002451)) (node (lf 120410684874907) (lf 891817738975625228) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 8117513223126915891208) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10182981046450943836164) (lf 113262784675918) (lf 1044956066809086012) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 131952938975276) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852597349) (lf 1004417077253636134) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 13556596756) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 9664364560) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 981883681256456244) (lf 1564855) (lf 1564855)) (node (lf 9224444023324234301610) (lf 107764957872188) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 97860561813540) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 1080953530431176720) (lf 114360618450986) (lf 13355901063)) (node (lf 102815948431499) (lf 927827291588378652) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434513) (lf 113256140800078) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306045013) (lf 828737101985251336) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3154255887) (lf 981884785264377910) (lf 129757136912476) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 92365419872296) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555767837) (lf 14965768212) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 6789149493632830849036) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237129) (lf 85771570872336) (lf 8117504250012521594950) (lf 1237129)) (node (lf 101717107974313) (lf 810743596075876398) (lf 101717107974313) (lf 101717107974313)) (node (lf 1892455) (lf 1098983323848310826) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 945857082320945172) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 981863890047156240) (lf 6509830161) (lf 6509830161)) (node (lf 1728707) (lf 927841584434233398) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 990899682979577924) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 129749620326436) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 1098993765584617508) (lf 1106053)) (node (lf 30239724216359) (lf 774704904257503260) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712327) (lf 1135009369001033786) (lf 1712327) (lf 1712327)) (node (lf 16040943823) (lf 945870283775557712) (lf 16040943823) (lf 16040943823))) (node (node (lf 11342520453) (lf 1135014318951071772) (lf 111063023042616) (lf 11342520453)) (node (lf 130303739125901) (lf 8855211866882985787432) (lf 130303739125901) (lf 130303739125901)) (node (lf 1089990970752647314) (lf 860280996443275272) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 101164197019656) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512712200) (lf 1597504) (lf 990893079265771576) (lf 10035389081661512712200)) (node (lf 33538661720085) (lf 8043591158634331406380) (lf 33538661720085) (lf 33538661720085)) (node (lf 12987084341976450695200) (lf 122607492284452) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 8117450174931155845132) (lf 2023647) (lf 2023647))) (node (node (lf 14698373275) (lf 6715389541134645952528) (lf 14698373275) (lf 14698373275)) (node (lf 1126004372998013082) (lf 837768492509249588) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66528037642281) (lf 15570821224) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 1044956066809085972) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1409359877) (lf 3195253) (lf 114360350015526) (lf 1409359877)) (node (lf 1384489) (lf 8855247889082935050268) (lf 1384489) (lf 1384489)) (node (lf 58829174300683) (lf 131948912312384) (lf 58829174300683) (lf 58829174300683)) (node (lf 141303419347177) (lf 1099008064269221996) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 837764099630121004) (lf 108864805060676) (lf 13624270987)) (node (lf 131403384971407) (lf 6863008542915004121128) (lf 131403384971407) (lf 131403384971407)) (node (lf 12618104422856248672278) (lf 1044940126038065160) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 936823494652952584) (lf 16980599019) (lf 16980599019))) (node (node (lf 12013723795) (lf 14631329882) (lf 936856480001851452) (lf 12013723795)) (node (lf 65424633258023) (lf 11543248940) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 129755190755364) (lf 1990887) (lf 1990887)) (node (lf 17249042672) (lf 11140382740) (lf 17249042672) (lf 17249042672))) (node (node (lf 990879889489084556) (lf 9297969740255699828752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311917) (lf 12080382004) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315742795) (lf 990896933328093234) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 12348489764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 7674737338654227218470) (lf 2617319431)) (node (lf 127554691580040) (lf 85768349941788) (lf 127554691580040) (lf 127554691580040)) (node (lf 131405666967695) (lf 786518) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443662547) (lf 74770817384456) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 98966985769012) (lf 127556905664586) (lf 95117487743109)) (node (lf 102816619602099) (lf 1134999473396121640) (lf 102816619602099) (lf 102816619602099)) (node (lf 8191345281055680184474) (lf 1062954524816015372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419772) (lf 8707908112678497615880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182981059645553156100) (lf 131954482479188) (lf 7674755369545411149892) (lf 10182981059645553156100)) (node (lf 1515577) (lf 94563772039212) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 1099000915765919782) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 15570108436) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 131951059927056) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 102266795671606) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788193594314408036) (lf 122609505796156) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 1044932977064558628) (lf 3342663) (lf 3342663)))) (node (node (node (lf 22541129293831) (lf 810737553593761820) (lf 129753781469226) (lf 22541129293831)) (node (lf 6862972516324592599178) (lf 85769960718364) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16174948559) (lf 119854821228628) (lf 16174948559) (lf 16174948559)) (node (lf 112434676543674628493180980) (lf 945830694041714696) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956871) (lf 12482723875) (lf 134156257230956) (lf 9731956871)) (node (lf 33538930286643) (lf 92365419888680) (lf 33538930286643) (lf 33538930286643)) (node (lf 139103053766813) (lf 122608834625556) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056887) (lf 9395732492) (lf 1056887) (lf 1056887))) (node (node (lf 1515681) (lf 8855139796094808195088) (lf 8707908146763358076998) (lf 1515681)) (node (lf 101717040857256) (lf 95663149285422) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047274535) (lf 14966784056) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 114354578489364) (lf 3440927) (lf 3440927))) (node (node (lf 1319057) (lf 1080943083460100112) (lf 1319057) (lf 1319057)) (node (lf 1459221259480481796) (lf 12482773050) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1135039063399415980) (lf 1062972120760156228) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359067) (lf 945863679390810148) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 1062977062656868388) (lf 1597573)) (node (lf 100617059377319) (lf 6641611578635998052380) (lf 100617059377319) (lf 100617059377319)) (node (lf 15637995657) (lf 704576) (lf 15637995657) (lf 15637995657)) (node (lf 16040714415) (lf 1062972121565462608) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187977) (lf 878304193193394216) (lf 127555697705016) (lf 1187977)) (node (lf 129753983303820) (lf 783718698434543656) (lf 129753983303820) (lf 129753983303820)) (node (lf 51132995624981) (lf 860288693024784392) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515496) (lf 111059801817096) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 114908697043081) (lf 131952334995520) (lf 7748515317645549535288) (lf 114908697043081)) (node (lf 134702591025331) (lf 819749694476828716) (lf 134702591025331) (lf 134702591025331)) (node (lf 876645) (lf 107764957872164) (lf 876645) (lf 876645)) (node (lf 9445859000902036996286) (lf 8707908114877520871436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537050976269) (lf 774698306382430224) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738222026781) (lf 12080119860) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044840) (lf 16376389748) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227955) (lf 11140382756) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 129753513033766) (lf 2483134469)) (node (lf 31338833174537) (lf 100066027552796) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410416439435) (lf 13825114190) (lf 120410416439435) (lf 120410416439435)) (node (lf 9445818464107210014928) (lf 6272523563778688778248) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1155085) (lf 107213926957100) (lf 120959433146436) (lf 1155085)) (node (lf 1071961176664260750) (lf 819747497601056808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 105012755857420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315707) (lf 1062924286098374664) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161436819) (lf 1335416) (lf 945864778902454332) (lf 14161436819)) (node (lf 101717107957927) (lf 94564442964012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 12819152934) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 1044926379994693652) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 819734305072136208) (lf 270351) (lf 270351)) (node (lf 68723570810909) (lf 927840484922605620) (lf 68723570810909) (lf 68723570810909)) (node (lf 16846266603) (lf 1062972119552196658) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 13556596772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 774708755769425936) (lf 8117504232420335550502) (lf 4765048839)) (node (lf 1400875) (lf 113260167282716) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 16107044960) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315731) (lf 990866690986377224) (lf 16846315731) (lf 16846315731))) (node (node (lf 702640716170477700) (lf 13087703092) (lf 127557308317776) (lf 702640716170477700)) (node (lf 133603213615283) (lf 11275075624) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810525) (lf 122606686879764) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 936825693675880460) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5838659591) (lf 1080983770423492698) (lf 8117504248913009967172) (lf 5838659591)) (node (lf 35737953558569) (lf 1135001672419541036) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 882810541734133802) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 882803388063301652) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 927820693847523344) (lf 1564815) (lf 1564815)) (node (lf 1597507) (lf 100061195796534) (lf 1597507) (lf 1597507)) (node (lf 13429788191944845590572) (lf 127556167467068) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359055) (lf 990893079265738788) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188972292462395396) (lf 10469269532) (lf 101167015591986) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 1134992876326617116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131955422773392) (lf 131949449314400) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135041812513980596) (lf 1098953083654012936) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892706443) (lf 927843788759089210) (lf 9002839868166017318962) (lf 13892706443)) (node (lf 33538661834789) (lf 1080956277599633448) (lf 33538661834789) (lf 33538661834789)) (node (lf 138553297944732) (lf 122609640030228) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 114358605185036) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 6715371526736136437776) (lf 9003002010946742485066) (lf 3959660571)) (node (lf 67624059232299) (lf 11677728814) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257863) (lf 13154902084) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 945863679390810132) (lf 3227941) (lf 3227941))) (node (node (lf 417827) (lf 6862945485923151052828) (lf 417827) (lf 417827)) (node (lf 125357547602052) (lf 1080966172667019322) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584211051) (lf 936857586962661446) (lf 7584211051) (lf 7584211051)) (node (lf 3318163) (lf 1098986069003108388) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3342701) (lf 765703200144965670) (lf 1597575)) (node (lf 100617059360903) (lf 6715425576528734748700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1908933) (lf 983104) (lf 1908933) (lf 1908933)) (node (lf 62129722695761) (lf 1062964973599031378) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 92364614205475) (lf 13288128572) (lf 2885787659)) (node (lf 25841409253391) (lf 6862999535715749363752) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 1004410478170505224) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 127552476479496) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 936828446616682632) (lf 13825761358) (lf 7748569360841078079544) (lf 936828446616682632)) (node (lf 16376045746) (lf 837764092986343468) (lf 16376045746) (lf 16376045746)) (node (lf 942187) (lf 111063492804644) (lf 942187) (lf 942187)) (node (lf 8658067521) (lf 107756703219732) (lf 8658067521) (lf 8658067521))) (node (node (lf 85837127537679366701088780) (lf 9297933711458680799248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860085) (lf 981883680853590068) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257833) (lf 122607492366386) (lf 15638257833) (lf 15638257833)) (node (lf 3424567) (lf 909818389160312868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 7674674288259443916838) (lf 4630814725)) (node (lf 57728185999397) (lf 102265050841116) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 13825409102) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1153054011731804368) (lf 7231754255613330292744) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887580933094851559428) (lf 94568939520044) (lf 114362497499206) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 102265856147496) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 12818939916) (lf 121510733439131) (lf 121510733439131)) (node (lf 9298289549712696230074) (lf 8560172030501967134728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139004465157) (lf 113255335444515) (lf 1098992666072973372) (lf 29139004465157)) (node (lf 135802102669479) (lf 113261241024556) (lf 135802102669479) (lf 135802102669479)) (node (lf 1597603) (lf 122606687060006) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 12348489748) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 79170474868752) (lf 1319067) (lf 1319067)) (node (lf 516155) (lf 98962489638964) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 1004410481391730744) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 15570108452) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 10939924496) (lf 101166478721066) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 10469769244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 747672307484622856) (lf 2007157) (lf 2007157))) (node (node (lf 774704907479523460) (lf 1135006073083625524) (lf 127557442535506) (lf 774704907479523460)) (node (lf 133602945163411) (lf 927833887852838952) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725718605909) (lf 105015306240020) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719069) (lf 882782497342259212) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1499287) (lf 6198808649475800924176) (lf 8560280149878373056580) (lf 1499287)) (node (lf 66524816023605) (lf 1135001672419639340) (lf 66524816023605) (lf 66524816023605)) (node (lf 16443613413) (lf 945860936517435434) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 1098976173398310932) (lf 3195157) (lf 3195157))) (node (node (lf 2214830097) (lf 1080943082922999824) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 12214501430) (lf 680003) (lf 680003)) (node (lf 139104127639725) (lf 936856487451033668) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162451) (lf 114354578489380) (lf 3162451) (lf 3162451)))) (node (node (node (lf 92918464454791) (lf 107212853379100) (lf 115460666966066) (lf 92918464454791)) (node (lf 59926403964965) (lf 6715389554328785485864) (lf 59926403964965) (lf 59926403964965)) (node (lf 47834460741651) (lf 122608834625599) (lf 47834460741651) (lf 47834460741651)) (node (lf 138554908639412) (lf 7231871349203642138632) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7600842263877932630150) (lf 1080966176089964602) (lf 7748515314347014651954) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 794719) (lf 134155384815636) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583))) (node (node (lf 10537361555) (lf 7600815242275805528080) (lf 8707854109065387671632) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 6863008549512073887796) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577781959) (lf 13557555274) (lf 16577781959) (lf 16577781959)) (node (lf 3162407) (lf 1044943972181000212) (lf 3162407) (lf 3162407))) (node (node (lf 29140078370853) (lf 756690505747988508) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504384708614) (lf 12482953274) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960527) (lf 1062958376529264710) (lf 7449960527) (lf 7449960527)) (node (lf 3473761) (lf 1098987168514752548) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p33512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cac721819b033a38ca721ce57032e390a71ec5790b512cae7278e3d03323aca481c3d9007a052c40583f0891b196c246488b9206222a523cb2b14a6291c1ca8a12a0b3060406581a8a09b1cb42f286e49e733ce482c849b209937ce67f8e25093637ca949cf73228a126c89a50e3a17a3d4c24d90e2891b04dc246529194c64a3e2738c5898171cb4903927d0a81246e27f872b0a1e483433f490392360e5c4814b2b98162cec1cb8b2aa51b14c400f822a871b0f141c6528b837e07240b95289838e07540b95287a4f24a160f581c903594a0e175802904d6062c1c7528180ba08aa93fc507091149f62c0857d0e2d49ee130838a859707dc165527983d605ca605c3a1075a2fe2537ca6f18160e5c6155277851a3b72805c6b307193c9e8058f2509263c9a805c4a10936402a602cc1f14c60e5c60252078e5a481a93ac3e7091949ce2b680510b2a49c603b926f902a1d2e3fb874aa42f07e42bc82269047039c1e085fd0e4e11a490b86270f1b208c3c6526d81ce0aa21c7c3c5071d49ae1e286b3071d49a60c181aea4cf171405a827485730f2415c52658a921652931c2b524c31854308854087db0f641f6525f83ea027c12f525d8a920fc292dce8f02063bb239fc3dd0b661cfc92cc1f50146097a1f9c54f07e51f163fb87c4a4af04ac01d8315093a4744566d1cb02951d8e3fb876290171f1c3b2c7ad0ec91e1e296852f0d7d1e062c18acc8eb3050c0d0468788d2079c39384ff0bfa0f0c07383710ff21ffc42788290eda1e344268759104e4954154810b021a189431382570ade013c04f802d0b62151412f878b0f0e1fdc41a873d10161e040068521042a054c34381bd0df205d4350838ea4ab17f41e180e7054d0f4e38e83bd03d20ebc1e952538e3e0f42928c4ff0e4e11a4288524f87b2153c1f7524d8a9a1b1c2eb524b8aa216c40fa809f23ca0974924c7850ee5491e1f18509080d4916051825c8f2b21043ca4125968a173462d411f824a070c08f5243a48615542a89164a4873fd42a68ff6a4833ecc1199028a47f455c2a99180892304dc248433387820cca91ec03307de01cc91dc7470f7d482e1de920aa47300cc1f7523787c6018c07e8406a0e307d40fb9070a46b0cdc5665233815610ea918c185030210ea917c46908c62712916c7af2457213c3c65229838a075c08e52279e3208cc797419f89fe14440cf92258ff61d9e4238766a4471abc3568540a44303c409140df9f7240bc1198e9881b7036c00880de845307e4114521f815610f2566c1f9159948762ad85a8a4371ac427786e8a43317f431352178bfa083c154445b8a1203f422d5215815610fa909c4ef0dd548462ac85b90bd9483e27f81e924161444906c7b71003200c400520b83d20f52904c3c50d76481e3038716a40b141c1e286bd0e2d480e32d813705cd06ce325867a836306c40df81b2a3cf14848f385d6a4030c042528129029947fe2a58208a3fb08cc8fdc20723f301d48fbc7750e8f210c3a351f58c1a18f28f9c05100ed47c63598716a3df20743bb51ed8482081a8f5c02d020603028f4c7330f79479e40c8841100d47960f880370516082a8f1c5af0ba547860f8831104f6082a8efc5b1050a174a8eec3ef0bae476e3e0881d906a207239dc73b106219ba3e8c7d110821ef28ecc553007a12941f951d78a76149c1fb51d58c5e18ac38b51d3893a04ac0a651d18aaa0c5410551cf83c606f4287876d109e1fe28e6c14d23971de43b0c8210ec14726305863ca38f183415c51c38d3a1e763ce884f106d190635884d08bb30f948e145d58af2091c19e80650455145e2ec85170ba918ee31d86ff0c8147162d785d6a387171405a843ca383150430c864d0e2d46fe28d859288b7185c22d51bd87920ada376c5090c2e117a375c6eb0df61bb28ddc15f06d205ca3c1c50908b51d0e3a187828f9b1fdc3e64823909e208a3e4c8410fa11cce39987c8a3731f2442088108fab0f843ea478590821e128dbc7cb0fa51f8639d87e0a36b15b41fe48138b2a1cde39b88128f331cec3cc47cb8e6e1f2a39fc4350e7e1e2a3eac56307ed0ace1e482b28e7f1cfc3ea477f90821dfa3d2c77f10821e923cbc797236720d43c351b1821e46be3ff85f390521d622f7c5f30a4a17ba8d6c16302c200a28d5c15d02b600a28d4c6b1030a13428d3c0e702192f7631e85590c7d2b36034822a8cff0ef41e946798cfe149c33c4ab9959a0d7c1a8835d15712b368d38bdd06a62b328d3c35506c22ac28d2ceeb051641ba5f9cedd1f820a147d44b2597e60e9c1c98b25164e13645914bf3a34a2fcc1cd8b3509b22cda5f9cbf509b22fca8d2cb3123470e6c5f8519d838207240d751978302061421f4fdb8386072c0d7420783e2081a183c3071fb643da87cd19721f20bbc1818fcca1f343e41788fde9fb746747f482f121f50c1e7ed830705de0c0c7e8519ba3360c1c1818fc2a34324bc23d892aa33f1c0c37d81830719467617a830b1f8d444e7d882ff20f143de8898fdb9fb60bec1888fc49fb73f6c17b90f6a3373ebc188909aa2273f4c87882ff22254666855861f2151465e8798fd505ee442a8cac06100ca076a8c9c7010df6063c2685191808a0fda768d191232600b40188ed0a327464472480371c6546460178035007638d28c7c28305123ea28c6c1e907a1) (ReplayFast.packedGroup 6 0x4c3e2d3863aa61b095c14a530b82be0d2a984c09725754c1e02e8228a60b03cc22e863f2607105c09153018af208a297fc18509a512e635184b8a5c3154414591e523de175a378d2e10c4918a60c786bd09a5188e31486f10c454bf697992fb8f6e200428952f98e5219fa97bc75b0f6d4bd607891bca5e71cac33f52f190021e42977c0f125b14bb6395867f25d748341ff52e9904e189a973c04101560372972c6b109a520b63dc882ca5c71cc43de52e1a5ba144a96fc5fb0c4d4b76400882aa5b703c413092d98c1a46f296bc61723794b5630282a8a5a702dc2e482948ebb04343ae86268fc31f843e144b78d4612da95ac8210ff54a7e92891af02194a0e11d8fbea4f71edc40092a6a4ef1f143b7405b80b2016c0ed526d8ab216a28d8c46923624942931c1bd1019497608586250ebb1d7441652578c161172929c5531065492e2ac8e3ca48b182c31b523d9f66154c7e1523989323d0a907c4750c75481e30682b4a40304dc32d82e8a3ff3a842a78e92a3fb1b442a686d28d0f0f143434c0b83f2302a8f0c1fd25050ac61e482b0a39f13fc8e751dd87b2477215bc1f9056d246e341891aa3a30f24931419f83c6067a8dac3d92479469e01891fca31b07e495a450f8e46143a429c3bd241d1406283929e82fb14040be485180664972357c6af240d1cfe051873e909f0a2493b484d878649b2423c3c924f521161de9252908707c492b43f387b20fca420c28b249520ee1ec9238906b16cc922483187b646d2414c03b23a1200e2aa91e08fef07c48ff47f3807a4802101c1f104050f561de83d4854f0f0c153425f83ea097a12ec1f504b914460f291a687ff13fc288433587b60ffa10ac3c1066907ce0f98214842707cc10942a987860aa2151c3c3054510d61ee843486630f0419842a587860a92104c1f1041108160f88204841707c410542cd83ee0b323ddc3bd23190f461de83d0879f0ef41e743cd877a0f321f7c3d907dd0fae1ec83ea89070f7c24143fd87b60ff225cc50109711ee63dd87b88f271eec3c9475d8f761d720dec80303791f9640187e48ed3200c3b447ad90061fca3adc8030eb500363d6800c8efb1eb43be47558f5a1d523a6c7ad0e991cf63fb873c8ea71fdc3a948279052209a3c7c8290f1d1f8e41d87e28fd720ec3f54821908e21123f8c8470fe1202642788088e83213c3a047ef909e1fba3f3c84f0fcd1f5e42787d68f4f213c3d3480f904220c23d5c8210f551fd641a87f48fb720d43ed4751906a1d423ecc8430fb1201e42088068e63210439847df90821f7a37cc8530df1203642886f89013213437c452190121482403c8070a411dc640785208edf203429041bd8ee206f23b6c76f03791d063b681bc801b1d04006473d8e7a003239cc73900191cd639a800c8e631cc4006437d877e0df21bfc3bf06fd0e061df8380896f140425b44ad8a0612b2257c503095d12c628184b0888f1414223443387ba10ca242c3df09094b4627f850e8a1713fc285450d89fe1432959c3e125654abe28392aea54f07a49535297878a4a5a320c5070c814a060fc9280a3230f848c8500b878a402a91ac583246949460f39250a55b1cac90552598b664962918c3e5246148ce1f292328923196c248521587ca48528ecc3d923b147962a891e4a43f0f9490f51d7808a475a8e3c3c9238d46a627791a8856b0f2415a42bb87920aea22fc50908bd09be0fd826e84e707ec139427183f609c2266c50709990fde1f083f688830f94220443b87ca10ea21cc3e508711166284845888af142422b445d8a1211721a3c3c7068d0d2e1e3834a869b0f1c1a6448987ce12221c8c3c507210e2e1e2838a87130f141c4422b83f208aa113c1f9044d08b60fc822c84eb07ec13a42e383fa0b8a173c1fd05cd122e1f3848a844b07e41124345878e0d121a4c3c706910bae0fe82ea85cb07f417242e983fa0ba213bc1fb04ed101e1f18406887b0f9421e443f87ca10fa247c3e7091d135628384d489a3141c26844cf8a0e133a269c50709a5465e1f29196a51b0f8c956527f87ce49fa933c1fb24cd14fe29f928ca40707f490145d583f21752967c55b0ced4b3620c811ea597183431f52c98246018411442b7844a08ac2be82b6a58f0534962c80b07e11e8e3d187ed90061fb23cfc83b0f3d4b0e03081daa583183431c52bf81e24af623a92bb83de048a95cc183035120ce33683f10f8a20ca79cc12912053cc67988f38a56f1d8c41952b580c24aa411452b38ac20fda958c5db0bc21502957c18d0c810ac638b82b103b54ab60348583080d4aae0fe86b30d5a0baa954c0f901ea00a21f8c3d907e1007e298801f04514a9e27f872b0a1d412e7a690a7032e3be279ac397254512361f3848c9e633cc479a84a520953cc624e84991e614a961d692a389ce1aaa950c3c901e2471a8adc4a5093a456a94fc18d253b03b40ed491b8e46140c0be847b0fde1fc442788470ff21fa428781b5095d1dae3dd876a8d5707a448d417d82fa1aac23d84b6a537025c94cc1ef02e54a5e359838aa52b3c9c7f78f1f092e3fc2289c4ff0a25396630486070a81395e1e3815f0689393e0f184e709fe1c8c28786971c671ff441cc83b1071225e27f81e309ce143a435c86b1136229c71988969c8b3ad472281971cb1390e0f08ac115ce38ce1cb891a9657)) (q (ReplayFast.packedGroup 6 0x34dca30871503ae0f1c1e4841908ba0f741fb800f002208b4296843c87bb34dca3081d70e2a106422e841f139201b438583c5039a0f1c1e483f7001e0044009802b008a08941169229045e14b4297856704ee0bac93a8c8109aa1cf405083dd139601446d48cb920e238547078d231aba3334095800d0a9616cc3248770939737dc6fc8103138e11ec4e54bab896a29724e4cd3700da51840e983c50e2a075c0e283c70792107c20c845d07ee2ffc60b8b751872313c628800f008a1c8c0f4822502e648a41b689c91756360c2328393263136a608184451389360e38a87030c7e36a44e689cf245e360a6d4c1031b05369e29782ea99e747dc03b4cf1a3ee081a666c4191b51332609482fd2839331e20c8df6997310646794cb7a4ea36b239eccf11bea356c6528d1f1b4e0f6c0fa827d013e014417e81290e7a501a640cccd196e331c6608cc9190232e465e83db03ee0bf4094805101461fdc39ec73d0ef551861e383c928bf160c034822ca8bb14b4a2dc019045951662dc9214a8af154410591ef2389515600c80d6a8a70a4c06e545181421dec3a980c2a89f4dd4105544d89764852a25c563232151263278674a88f0f141e39445826e196c17554438b7217a2a20c55d23214c3605b930c8ba320742e8543f8006001412f8797059950f62398122a8770f141e4941ea8730f141e4933aa86f052c95b866ca86b19441725433872e2e52a18d361018550be04f80c2a3bb153c8ee542d8d8219f2a15c7510eed50a62ad867aa84f1b8c33c47a38f460852a12c64f0dc619f2a11c561282950865118a21073228c2a0fc0a904dd50760a591cb0fed506e0958555283300ec0a591cb041149962b69264a82f158ca0ac04307ed504e1e383c928230174112525788e6495aa07c3ab10890efe1df86a510114c5e0f29316a81b00fc1f5932b040d502e0fd81f90569195632c8654a8131a1415f835506613f5635286d29ecb3d9489283151fa94e6e01492a92735501e01d8202a80b46f415c826504361502a01c5bb0bd1500637e870d0c714ffe018823d0aaa0c2c9fec07727f747dc10453f9809e00cc03b923b07d94fde0c786bd09a14ebe38e93aea7eb03b40778028a7e7022403e8028a5ef4bdc1ea437f82ee1a941bf53f18d1e0d329bbc1e708ca4dda10ac68b02b208529f7c4e903454fb611e8fbea7d7155c1f853e99f8208fc87553e79d1e425c1208fae8c431ff43ff8839104e1a7437b8620a7cb46b401482d106914f8e2128254a7c33bec1458fbe8fdb3bb41458fae824b049462b41b58d064f7c41e88010fda144c0da84aea5bf163c96f53df8d061a629eec17f035104c609a813103b549a60d79269030209d29edc00f003203729ecc3c50306076a9bec0fb0c164df29ebc183071d2f7637d86b70d762f742a04c6b98d611944f053d588c630fa9e9c61701fa11729e8cfb11dde09f4830440d881a102c12753a582b24e929e7c0a9279b16ec13942a7a45a0a9a979c1e925e54f269e489d0a797060c80553c998b211a462e53c786a226da9e2c6510cf54f0e0f292550e5248ac3d783d4a7834d149dfd1af0215497639381e724b94ef607c821f0571464e37d9192a653079c994810ca777157c33b53b9809e07ca9d4c61727514ede15981d106994ed6207845ea7671a8c36953b1a6821a1a9d7d2d1256a1b429d6d2a905714eae1f383e5099d4ea607e82b8a74f060c0d653a58d160cca9d1c45b24ce4b5a9d0c18903b54c4698881a2a73f0834426539d8a920fba9cdc26323794cf61df87a70e820dfc0a882bd0691464e0c7933d232505ee0bd837ea733098496bc0fd25ad4e5e39e878aa72b1cdc3df5393841a4e462c38252a71f0114959538d8d7609a41c7535b878a4d6a9c5d2b525a14e260e58122a70f179431e538588061162976c1e925d94e0e0768120a703063c1c6537f8a4a14d433d536d84ce4db29bec40308b94dee0f581aea6f319fc0d187690f6d4dde074810aa6eb4cac1f8525d8bf603a492e5373a1b20a247dc53718e5a17948fa536f8e0e4c4a9b6c2db00514dae0bf818100514da60c381daa6cf060c93553578bfa039c3fc87ff245617cc413925526ae042a9b2c6fd0e0a1ba29b1c5d726c31d5440f535f8b4e18e29aec25920c14d6e35b838d0cab195438b53598c0a0a9a9abc2850c494d5639b8774a6a71aec1c7535181ce17f492e534f84c24c4c9a6c1cb24d54d2e1d8871f0cfd09760ef9345074a09729a4c5a725814d1e073810aa68b13a438e83fea687098437d86ff071e072c98953418ffe209c2f987f92456039c2fe9219109a08ec086533f8c82480c805533da4060e3299dc5bb04e14ce60f4872b0a254cde38f93358cfe1b4c999c8210f614cc610b834b03a2471a40dc7371035184615982b90c2209d2997c1a30ece1fec286532d84124cae3be87c6a65346bc2894757a4561d5a993c1d102e5022e04580cf023d4c968d6834aa6471af426a53218c1a47f62d3863e8d13178c2a04603819e032401443818d160564258425d8d4a05dc1df84e90e3a078c27f87f90ff61e9c3b3882107020dfc0d081a30da61b448fe809f0b62191c09485d310321e143ca880704ba0b2c344860310114c7e0f7811aa63b11a4976531b82be0d2298cc0e7262f19fc97b810aa62b03bc091531384c246f2988c76b1095) (ReplayFast.packedGroup 6 0xfc6814c8f85360a442dd8276990b0f1c1e49217048e35b261cc7cd0edd20c629685f090070f141e383c904e25174137470b8e9647ca0fbc3dd03ee1c2c2a585491a2d1c2e6f585571a5907de0fb8d8e858714b42f441f79a6e0f7468481f7187232146ad803f0e1608243bd87c510760b0c32f8c9119620c82385c03f07b207c41e283c7079208bc1208225044e504c699870b003214b464a82770c8e323c40187730e66201c2d9883090070f141e48277191e200c64c4c859a6e0f7468481f7187235641e383c9045e090411394131a6632cc291852f193a325433a8c850dc604a465584a1120535666ac8d5a9abb157c33a85350bd1356e1ee8d769ab334dc1ee8d0903ee30e468f4be986ae2fa2697c5b9243d349e2af8d0d8dc619d2676c19309f5325e25d8488858734240fb8c3928c20b0c64b8ddb1c0251846bd8da31a2633b264bcd0d192e363a689c4a51e71325e64b8cb1007e0f1c1b7822f04121dec3a587c507e247cc65984a51909325e01f8bb31a26325c691c0511a45325e6598695192d344e04d94129a1b37ac6f88d0d193a32c46de8caf8d2a2eca161cd771a2607dc61c8d5d0cbe0b0c1e38d27195e347c117823f28260dbc64b4caf8076157c1e383c9195e504c02e822f045a0824297877b0f8a0fc4250867d0dc6389a693c1291a4e240c25094271c4d346e01d823d27f9344e0fb8c391aee344c68d8d8f1a4f014401f8d2384824ff268dc03f187251846fe82411901344e6bb8d1f045e504c6424d0d848200c402893fc99a714d433b4c3985da35ec61c8d171ab6368261ccc3905da35ec6868cd305f2344a61cc2ed18720b0c17b82fd19c932c61229412858735ec6dc8db3058608bc120941319290b0e658803f0586081a658c2792872354c13d8d9c8587157c3bd87c507e219ec33c864f0dc636b42498dae83ef0b0c0fb8d0918730bb46bd82ff1ad507de6bb82c3187235746c781f71a5e00fc68d8cb1282609141178dc504121a543ba873724c9346e01f82411a460fba0fbcd8f1a12191c1e283c70792347c1178241044a089ca0981f7003214b42d88277191d30e61618c391a5a36cc01f94471a6638741178d269873518461c8d1b1b4637fc01f94471a6637e4117849904121dec3e283f2987335aca238d33045e30e46978e1f007e349e24c8d03a6ea082261ccd33045e511c2b683d9078a0f1c1e48d1f1a4e191424c8c39045a14b429782eb004209dc6698d03007a07d42d8927707e130e61ec83c5078e0f240248019003601741758c890a6a214413b87bd1a0607d461c4d33878a0f1c1e48225044e006c6d34d1f807e320668f820885870f141e383c9058632046bf82ed1ad6360c00d805d05d614bc32882271be232cc699822f006635641044d839afe35dc1e383c9044a08bc1768d09007e347c3fb4d7f9ad635ee1e283c70792355617282e30a5e33e600d822c994b0f141e38df1286a3682650c277052532061e283c71bd634b47168e2b1b6600fca23865105ca38741768cf91bae126c144944e85870b0c6c742c7815209da161c2c71a1235dc1618d928ee3272c10542c3858635fc01f8771045e20c439987bd07dd1dc6663803f0ee2323c13f85c68ee300fc1e383c900ba08b42968c810b8f347c10341f7858600fc1ec870b03ee0f1429087710f961df4418822f0fee081c178827904fe171c9338d55048a323a418d461078e0f2411282272826012400c852d1942329421e844310610b0e01f83d90e1607dc21685af0b8e35ec16182c50edd1c2ea3083c70792159c2b6822d00ba32822e3c70b078a1c541e383c904f2320429685c7045a00641374d7b807e358e1058d1f8ef60b163e283ee85870f141e382c505862f3a640c3c5079209e413f82711aa10b1ea3083c5078e0f24640822f048208941138d171a3634bc02480190a5a159c01982771a060b1c68f843d088620c439987bd10750b1e2d883d903ee0f141e380a307de1ef4403873105920b1c5e74c8199023576a308d7a9903320468b803300a2333666683ee9ab31dec3e2883a990315b402894610e2a075c0188d591bda357464087730ef61dd46ab87330e961cdc663883100ea164c22f81010c36119c23b8dde9abb1fdc6adc2f71b8d356641d8d2380620144666c7c70e9a01da663c3c5079232de2e280b504ed3206028827f17ff33cc10343dd9a6e51841e283c707920f7429185430a4a149c2ae85630ac2089c116822f0092006400d805d04ee0bac5ff8c811c0238b46dc8d331c5e359c1ed856d03ee00c42d8827f040e1dcc403864924ea388a640c3c5078e0bac1e482771902368c6868db31aa636d41ed856d03e200c42d8827f040e1dcc4038645196d32061e283c904ee1c540eb8c81198e34b47158d63083200c417f85b108ba3854104843d0ee638243e48445014610d2663c3db0c8e07dc1e283c904ee15b46638733100e30e44188d65088616bc21e8d5a998f1dcc4088593197234bc20c861f1a4532e601882ff0fed30e62b683db187132061e283c904ee37f46638d1b1bfe356430f803105fe16c413f87f718a31ddc40e85d298731ccc40388310b6616c4221843d1c152ffe6598cb1194232bc6448c8f192a16c41ed856d03e209fc32382ff100e1dcc10249cba6aa164a1eec3dd084232424e4c5b308691cf600983f687bb))) (q (q (ReplayFast.packedGroup 6 0x162c996547d848a01746ce547b8076052aa3bc7c1103a173aa3acda5251a34eaa39c12b0936240a6fdc5091a924a346fd5375a51251cc974856d082a37ec66b947728ea15bc6e08515084237749ba94750a2a3474a3cc23f041151de2b6856f093612746ee94171c0551d601e84211bb951ce0ea870f069215b42b78567251210546a1809b2501328e2848ca3251a323269fc509251a34fa6e0c5091b824a3469e5471806233caa37c23504823232a36c5350a4e17c268ec5091a3951ae05482729be3124c6f85469866e0b92a33c1d9038e048a8d8c1e7236148ce9198d80a8cb0cdc11251a7809e469a6d3c445256d206622288190f92369a109c56f009e08ec10951ed8a9647b293dc5bb04e934762b7856d1a024a3468e4cef83d21cac93d83d499af14242b7856d19ae4a3467749d7888a040c4eb532988ca03a49944ddd8a1215bc2b68d41251a3772701c5091a9e4a3470154618a0e1384a305463a5ba1892a30c4e718a551762a5943f806e082a33ec4b50cf933062ab8cc0a85b141c2849232a84b512c83852b780ae15c41fe51d38c8a4adc8e949d9808a4acc38449d78a0e14244eb847b13b1491e719869c8edb1fac3b6405f80be491a384c7090e02141c37284f0a83b149c39e54138e761f0a418c523106129ae05b81c7039e141c0cc81ab096a125c5355071838e073c2839070a7fb141c28480b50b8a11029bcc65105d14d66081896a81ab006406a533582564b140a353338a0e142421d8439002214941fb531990721a72974c5071cc94ade95b866ea4ef0d241a582d3043a1502905c0eb26b1181692683fe854f1cac90580eb0c0a0a9a932c7290bf607942339229a4520f5292fc72708d24944926d2dd0c4d48a697487b4a3e34ccc3684cf199e201ea8dbc64f24fd41c60d484f29ccb0f9c2484e3f862a0822717c5070a1238b62dc84388dab1c7436a4e2b8d7a063c1c74e278e3e1a8c99a4e2383f2093270fc46f08b9387627f84e50cc6143c71986989c2b1cb48f84e0f86d60d2a705c3eb1c134e542c94e01826249d26ffc057042537f62bc8d9c9bf337e417f83011c9137e672683151cc9379e1438de69bef107c12a4df58d6213326f8c4b5188937b62dd85ec9bd70a1c7484de7861e065c8e6820a9bc716e421e4ddf84e614b41144ddb8b8a10fa6ebc5451af64d5410340c5820603126e3c16f02d2076a6e2c4f1030a13ea6dcc4f109f636d60c284d49b5f16bc30f85d29b4f02846d34dad8ada01441fe4da78b5e10d269bc56d1a6d368e2d8828524bd367619b822a9b3315bc9dc4d678ada16526b2c33705cd358e38286fd1ac319cc3724cc1807e082a3ccc037006238fa3c4c12d05ee0b34660820a8a3300ec1b9812904be1e243c287990ee60b3428c820a9aa7008406e47e18fc20fc267dc42704950f4639283d11b7a1a62667c809106e1a72661c02101b133063ca8772997b07849bc467d825a19242424195832a35c22a1c6e3277506566848543032a330c660803f0aae0bdc6b1827904f60a2465e9439199d065668485431aee19f40ca4cdf8b7217c233ec03f0aae0bb433e8cd98ef61f1464ac557007e0fba33ec20b04f209eca1d8d50832b0f140ca867d19be0bdc5c6837319b119f62ab803f078a0c3c5c68b9b072a513a0cac557007e07dc1e3819519be0c3c24d84a5094219f46cc8cfb04f60dbc1058171045e1dec64a874b1b4519f666f84a51b72126c2508daf061e155c01f81f7046208243bb881d0cfa09ec33c86c10dc636d467ec5b10bad19f66dc8dad0c9e354c67e943b1b4e36d413c85ab0a4a19f436085d6832b0bdc0ca8cd9093612942508cfb99fa155c01f8cfb0512358a6afc399161133f66ce8d671abe35842af942499f738bc70f8d650c9e369c292867a99b3155c01f8cd9287636746d3827919f616ac292853504161ddc40e924d0bae50b467e419585ee155c01f827b04161dec3b18cdb06e60f141e38b7f03ee0cbc1928129094a0f145c48145176606546ab4dbd8f7220fa6abc7250d3220fc3dc83d49a1b1c941ea4ce987622cb2655c5c90525329629285350ce92f3e51b8bd5072e2f3a566c51d0595150e6849447057a07dc56685430aae15542a88cc31bc632946f88ded05da0c5c3288d9d1b7a371c6748d57046200ec655827b280e1dec3b1814b092e34346f34db380320362681c0130042035a65fc04f04664ff2566ccdb159a35dca238cbf0936361a65fc1f7007e08c41848d029957049c6554acd9aee336c5668cbe9b530f141e38da8959b36cc18a8acc9b670f141e38d951ada36a6328831705c92b3601f94471b52082c5668d869b5309e4a1d8d5104f635c2566c49d02562b326d3c3c507920b1a6d1c04f00ed368634a866c9b3b0f141e485bb058d364e14582069b071dcc3bd87750e661d2c39b8d7f8ada01442c9807508ce0ff269bc0511a6d35ee2b68d5b8c3e164a6acc07524de164a69bc44507f934b61b9943e9a2f15b42c9481b8b26206c2e94cb3a36e10d23c5c78b0ea650ba644d1f7280d0f76327927485e30f141e48c8e83ef34dc1e383c907ba07dc90b8249190a35dc178803f00663222178cd0919660bb418182f11af63672659c557078e0f2490b822f049208243bd87c510763242658c53504ed32ae09583c5078e511c17586511c45327691d83f09933) (ReplayFast.packedGroup 6 0x15642a0406380c6076a63ec24327d931a60f680ef03b5319624f84a51f1d075609481d498c7318c17f82fd1f05318e7ac831522052f9e5f39107062a3d725f3c2ff05fa3e52535c1f704663242515d27d232a08aa4efc1cf039a275e32a82e89397142407981da927f07e41f185832445214e26e92d090530e4c1cb8a2c8fcf0e4c1cb8a2a8f9f171405a84ef087d1f3630785408f97039c23493bf24a11e8e3958852888f03a423385fb088d1e6e3288674898702cc261843e8edb00fca27473d815209d2387c50727411c2e35982cf071a07241a241a183c60682384c72327bd162ea0e848a8a4300ec18a91d28a3b38349fe8d68894f0c541808d0e89230a3c06c4481862e0b9a220c12905fa240a0ecc6510ced075601d91cd041100360068d7903aa051c38987010a12161c220805119ba04f4017841903b217242a28637090235ec30f881518d231c43a5846500e9120620c8d8483b3337420c8441005e04f42b1941703aa46dc0ec8e111a4a385c095854b271e332c6f38dce83b304f40a381d9038e464408e8481088a4ccc6c04481809614246d68c6713aa1ccc0818469102232ec2a58592888333748db94171952158c1fb8045190650949998cad14d6329a218cadf15ce118c57441d599ba003409e81d50862512c68c4431801a0904218944b193d10c6a0b8d7883ab10c42a58241007646dc0ea94171bca3724662812b1bcd0756654812b03a910c60e381cf0352076468c8d151976505c0cb8c8b083204749ac8d2483ab326c6f38c82813b1f9c41b405f86120822006c00d236e3622006c09d19ba04ac66e803d0a9204f41f887c70e9a1d94006842f029500360a3800d066e0c5c02f836f045e0752217c42f1a1e0c3c6cf442f85fa0be468a409d813a35bc11f8d0a866b31a4638846513bd02762a4809d19ba00f41f887c70efa342c10482c5861235ba0ead1f31925027609e8cdc801b33740a3813d066a00346a08549058a0fc43e3874d120634041848d3d02e23234a3791f2801b07546a48335027a051c2838509013a505c20c8c8d1a8e00bc9998d45088a00346328545096a35346a5938f20e1003602883db0096141c2848445127e318c6328dad09021f3c3e5800d0862148204ec1d51a9204f40a383db009614246a785470c8a10646a393331a8a111449f8421191a02746d685ab18710276017814700a207546a486450a8e0cd409e83db0096141c284893f1b5a31943e787cb001a148404e8431088235120eac13d028e075438785070a120f9c23c8491069a10bc6a084190842351c93f848b251214d4010834f088235142228c6317ce1a2c0ac87a3095d10be28383e7092234ec19a813d0a9246dc6a7830112050cd6283812b025235247328d3a858b00fc68041f183e220a4924883480bf091402f413d827a0cd4162842f061e37248db849b1ba510be16283350076152c09e8147085e129c6918c9e894f46dc01d854b0936348c65444838e161dea217c2c5236e0cd401d854b085e126c0b88dc3047e3202217c2c5236e0cd401d854b027a012c0ea870f1a82379424b8de902e236fc11f82090eea1cdc24184270692164c6f086510c3e10ba241c05d0096109c04d85931bc208ac30f852f085f349c6f742c5827a35e419a803b0a9604f40a3804b0a0e14242528df31a9e0f9c248848b24fe36ec0938021003614bc321853505fa110470682c505960c8c115842f013632d2217c54b03e20f6c02888330ee61ccc3988807085e36b2162c2c50f350cd609e83351a32129469a4335866a46dc6944335827a126c68c413d827a149c93f85630b161584384413da82a051c2838483232204f439e848a827b04f4654849d284a32d209eced126660fa40ec81c7027a32ec6908d29083204744eb8d24827b014426b83db009607c42a5824123e649cc3a2874d0e8e1ccc40b87751b5a0cd42c988330d061c8418a830f061204f434c8731107a1f94253847d100e10bc6e644838a3a106424184971a5232a470882410062014403b87450e6636b422293331c09120e20c804b0a0e34ac70d8cad1c26152c120805109061d143a68733102e36b419a859308f6118c629458b8b1638a424e8e1a8b17128c24b8e248a3b0f842838509092246dc245927f004214d422084190a3a128c69a8cb51b76383470c854b048200c417e844509fa082228ecd2b1c5232b47098e071b6209042228cb909fb36b43e6877a890732b401791f2828f14246be928d1a71017e19b836e809b272c104404b8ace15bc2b6804b1946017c66e856f0ada012c651858b0ace350c68e82fd06120134a3e8dc08097162c2b6856f0096380c68e83111a7e372a026c50928e9012e2b6856f19ae31fc6ee803318fa15ac28a851d09fa46dc6fd849b02560fc43de87c70fbe1d943a68483090a051c0bc804b04823472025c07b00ee077c026804b0eda12c263fccdd0812162c176856d0ade31fc70185630cf619446d282f91b9531fe2c5856d0626372a2c5c56d0b1637742048d7c90670904104458b8ada15bc66e858b094a126c70191b71bf5162e66e856d0ade1454284858b251a3ce469d92e91bf604ac481458b99ba00f428a93750ada15bc4198e0307e21f1c3be8f391b4a0c5c5d9858b04123472419ccdd007a20cc68e4c7d8a1231fc9468c7c9067145428e883307e2)) (q (ReplayFast.packedGroup 6 0x346e2a88d1aa9ff0194a7254fd8b7e09daa7dc1ed01a2046a7aec1c11eb92fae2918beaa9f319c482654f783fa150416f8602a9eb0e4c1d483ab149153260e094c8a9e7154467854f1983a306c2318c1297d7149430c4b938d0a2faa519c54f1c1928be1d48393146514de29b8a2f072e2e4a29bc3a907262912298c5310a6d539638a87070e261bfca7254ef8b7a10f2a76c0a7014a076a65cccb912f953ae007801101fd53a6203842aa9cf02c40ed54e5a4fa08b2a71c1eb06da4a1c0d6808f010605fc0c0802903fa0c62a70c159239d4e2623a930e837f06fc9c44349859e402c0e48348a9bf072c1c854dd82a20d3270ec0f3013238728e7c4dd02f2473a73bc4e91cee3522a6dc1e724b953662df8270a9af17345da4e0785ae381a923d4850d06491a9dbc1fb03f207f49db54d591663962a55c3692955534e2d38254a7370d7c9cd484583c20ec44228dbd296d5346214811ea99f14bc29a8618a99b1c1c37f86e6a7030b5c9c04a07940e28141cb8b06940f0ea41c98a0682c70d241a38163045136961c58da50719532e0c58272a993074409145378a6e18623acc177073a1d62a63c57b085553160c182cf0719530e0fc81fd068d53062df946a8ae715cc2d454bf813209528fcc03123f234eaa5ec5b50bd91f3630987cca9770c4c38454b985ae0e32a5bc71b0cc61a62a5ac017004a0372504c3b7141152ce10c806aa7df0d449f754b18e0e1bfc37254af83fa0f9c32d8540a95b109412748c1917e23042a054ab85a64c6a377c2ad06991a7e0fd81f91c091a6e34f86ef0d3552a61b5822ca94f0db412a54a58cc61b42a51c0ff03b5528629185a1260e11d404b8561293f4aec21580ef080d527623a949b812e047aa4cc6690cca2bb2a4bc47909a952560568272a92749d426a549198c219a45da548f8cd62ecaa46c6650cc62a92a45c00f003207b406e538ba7163f52a44c3b1141d4c1e23a85a10c754b2698392c8a90f13bc97f54858e46144aa41c42704a952069839319085551fe04b93b2a44b05642574fcf9f1e1842790c217049939de91292d097cf2f9c7908fcf203137e66fc8e769f9f0c0418a8fcea8fb1c7427292d0a20f061c883838ca8f313a41d88f58a8eb0b3c805546fa016513e0e4834c8e6b1d1c39a542589a613340c49274a5d71cac97587baa83b1c9c28954058e4e142a790cbe71e51318e6318f20a7f74a3421553ef87523ce2038d3fb00e14fb601f83f09c5301447148d16a7c31c54389870d069a4f3e1c181daa76703cc23892ba99e300c467853a18266076a9cdc3a91eb14df60c78187091d4dd60188d3b00a247e29acc03f041137fe38386ff0dd1171e01f85c68ba317443bb4107a35e041a2b8c5711bfd470e8e18214a69707841d88844a623118c5464ea582f24c449d94df99bf2397417e8ea49ac31c1c37f8d60a68b0c54252876c97774a3491b82b2935b2eec4d68465179526164d88355134925fe4c2897f1fff118c4c14fcb80ca08aa790cfff1e420c047e5533381560362996cc490b9a313298ec5cd18414c660348228a51348ec03d51d380ca474a93fc04501b949ce2e68adc9f1f03d47c74e779bf239da92ec6851a9d495e7bd8c651f2947b638d86650d31035600780d4a35346a458e83511675474e19e822aa39b00bc73551c5a6321eca8d4c35506be2c5a883c12f03b5440e0e891ab1f1f02a41594f838ade164a79cc1e91e71385670a8f5d83a2046a7acd2a7241a1eea79cc72b25f61eea714d26f00e9387e30b84769c3b11c40914e1b961a2d5c3328b549c2f026c12a4d2b842e34aa224c4490bb1385629285230e2a379408d89cb01e21862709c6850d3938360198e0c9c1f063c26a4e0d80ea48ec41d4e099c66144a703c1830719333e3428cce904b20e44124e0581e20aca701c2ad0c31357e6af8b2d9c060eac1c98b2c9c072c7c1cf8b3c9c032a0c5498399150137ee07881ed024537ce05480d89bdf2d2c5908399165d37a6335866916c1379e23886189bcb06fc0e5811a9bc30e3c9eb818b01b9357e58a8d5f160d377602080d89b9f07b40d44dcd8892487a6e5cacf07462af26e0ce0907dd36fe56783b913f136c62d791dc9b5f20dc34c4da5816209ca6d0c5270a460cdc6ce801b05d536660bf81388f1319243c449038a92240a6c9d1b71c01146617c85189af7502c9cd4d6fa4c250125eec70717b935a62a38da09ab715146ad4d4f8e363872062c02d0189332601d8cc89a370c2468d4d4da7c243aa6a5c46724b935260f193ee98ff15cc63f49df8266277a429c1e310a51f2e0f387ca8edb155c3b648338a9620ca6a3c0371b25017e01d805e9a8b0f1470a4d438a9e47126a0c5451b5d34fe0f293469a7b079c98e450f89fe143a69dc03123d92766a2589d89a7308ec6cc4d2b82be383a692c60b1c3d1e6601f879886ff0e941bf4d2383c24d2a690c1e3268921461ec8850906b07d441a47bb8e561eea68ec28f279d3406079925699af11bc9be491d8a0e46a2482c1bf03960482446c91d19ae24141cb888c99af0e641d88872923b23b448e83a510e9332e2a4883a998b155c250876c8a4312742904cb995a2119456b4cb5897610fa656c61104dd32a62a4803f28f1329e2b985750e2d328e32883170cf532361308e2a990702a405291bc990306142684c7f8b6a) (q (ReplayFast.packedGroup 6 0x1c5438991170ae644ac91e8a1103da033406381a5148e11c408981db0c2214c4a8b91aa8c23560417681010e0e1a7c3089549298a4f2c18b958d112a4a0c73c82311cc52256454889506b2226a523c0c7019a56045f585730ce21c54389842b07c6291c00e90de948f1f34a8791ab18d128465f595811d9244ac91e84d70ae652d400a9549298255ecab78e431cfa4a0c5238a110b1e3a7a721ce43150627c45468f35150154262a78549202d531e2a585510aae458291ed5810e2a1c4c2be923d03da0694a63811303b6474c7e583410631531e09193b381e24b2291ec1f9296a4f6caa4911aa2573b246ff511b8afa08a288bcec92961440e87784a51ea1437e215857b276653a2764cbeb29793b0611a8e7a98ff1c540df94c90246272c07895090b6a533c30c951718fe531a72ec6171cb93aee91e85550aae42f272ec57d17752fae5f58d618bce358272ace55094a126c8954e55a236127488b4e519d76394472a84991cb93aee75d84a509363b2275dcec1093a3aea807c49b201d390e4fe8e4315912fae6b086730a5614a438a87070e261bfc5f580f12b52046486f80cd0dce56640d282ad2206076aad3d2831d3e569c7315283ab5a4a0c7cb55ad848208cc81a50dfa1be2faaad5ce9f047e398a86fd3db0a4a185c90f95810ce6149c29187070dfe433c1158e050e7a1b9c86f8383063d56a607892baab4b56948714f479e8e3d347a18df11e95569624e84a521692fae2ac856117d603cc2388123037e10ac0f684512b49354e0098d52ab4f090411a8e78ab4b1c1c33985270dfe437c3734a119422307286fd0df292613ca824c6450cdd39f68248eb51cd208d473e5049a0923f9411d8f9aa09308cc12090488fa31f4421a4fef9fde3c7c24e8ff6ab473a84731827f1d15563684c90251d1e3ebc119958cab43409474782331f5d567e86c827f20cd56768da9240a65f078c997559ba0da42a413d8fbeab331c1c37f86730dce14ac29485270e2a1c4c9b380cd018e069418f81db025e46b417555978a96469a86fc6e309e6135409b831ea19f0da40af9298998b433c86f8e9d1cc63a4c6628e4aa1bf562c86f924123f23eca86fc0330a9201cc3a687470f8e1dd41f88d3b2529433e86790b921ca37c486f55938ce6564aacac7070dfe1b946b095938ce239624ffcacb13fe0e5c56146058e4e1812755d123207e08ec75555918c1e48545fb4e379c6e09fc71a558d809e5632ac7c54b00e156362a88071806201c2944c83b00664a22a91c1fd2a45494e01e84a524a5562e028804f2055562618b86e4a0c71dec3bb87c5103a32542eb827f20c5506e24e941aab0f00ec72853638aa20822060c5b1050a027c9b180c0ab0b153c921532b8066332c9958832aae755cc527504f80a2013c8275581812a0db40f79581084a560ea648172ab030254a53557ba31e55eaabfc6730ac955f6831827f1f6541967da827f20c9463e8c7906f04f63f02abdd061215609fc7d855798e0e1bfc3728d610ce21f32abbc53108e25422abac727249955ce5fa83a1166d55c626e8c44aadf1c1c37f8e2b09e61ba2ab6c397075a2c82a9fc7252a7e0f52ab5c3a117dd2ca638a8713148b04c42454a11965228441ca8a44802b005401180dc9f133e2424c8f78aad31094a5355678e520f525c9c6831725171e2ab85c6aacb3bec34a8efeaac71a1419846258e521892ab0d38f29d148e691c8f4aaabf501496ed2dd0c454bee97d92ac8de31c9c378555da8c61432aadc1e925fb1cac97e5559aab2290c1ca8a0e96530eb41cb8b28aab30eb41cb8b26a4ef0d9ca619276a9974a5ca65900a895b1a0c2565557aaae0e641d88a42aaaf303c1cb8a76aaab098416b9296aaa702dc14853a1a7420baaaa8c2eb063d553e1308292aa9b1854aa486712a51552e01495290ce25472aa4c7070dfe1b946b0867124c130461c98c10aa0f0624a8353d5a7aa3172aa3cbeb2a59503e0478254a3db47b4a07549782ea525aaa2c7231c121c22aa1c09b04a5546638a87130b7e09dca8c80ad03b54ebe33184e5275d55061cf8beeaa7f36f434d51ed9b7a47b2a9ec1fb052106bea8c81aeaa77149ca9655398ce20c7aa9bc39d073e29524b1c3a90726258a5fcc3ab073e2fe2a9ac4f10359547616c831e8f431c94a8e478f8f1e1e82a99c04101ad54c60548292a7bf36f49ef552f861e3e1aa96c5b50bd152160f39484a1e3026c1274f619ec243c417e8fd2aa57139c9cd55298b6a549e2f38540aa4b20843665523a74200a2a7fc09b294d4b0e38a871329fe4b0c1164107820e0ffa9e3c70729f217946b08e58a48f1c8c92349a38852092a4c2c9a3130a270a4d1d3c706be0d644d153c7a78e2ecaa90c4691839470638a87070e261bfc38682930dca07ec33887cd0b7e4702a8fc40300d551560079454aa3b1c6c619538b89d24e2aa8dc55f0bd14e8638a8713025e4e8294ec7150e2653f494e9519816253f2a8bc5330a721862a84c3e32a11441e38a87070e260a4c88394fcaa2b293c5fa83a518655446a888a652a270e6451f5511a8f20e5c603550f8af6101aa86cb9d17122e7c0be8b9aaa171944173550987ca14c45fbc0f308b114de29b8ba317ee0e745284c2f8e461c9461750579d8a401c8d39056aa0f13ec269550581de01aaa81c707071a53f2a80c03123f5) (ReplayFast.packedGroup 6 0x5128eec1e52a7d47163278488a38342cc86a84a11e91468e8d191c1161a0e4c59151c1874e0e545c651a39662468c5cd4edb9db6458a8d2cebf216e43a42528f4ca16b128485a51878ca20baa7cad0971f2a3eba895d1c507a9445e85b90dd09363d3221cc5c10871441e38386fb0c7143fe2cd85a12445438e1638292a1bf1c942d1c1e925f5167638386fb0c79053e2ce85a3244500360068d908293155c24d812b283100160a780050291433e2ac852d0b5141b6095812921fd418e1cc89f6a0bb06640ce8f409ed70f8c7b54abd93f22b3c1d28abca0b7555ca8a45218aaa148248dc4d9123533662df8cd8a083155ca8450358b9256123d0c7230f4130be3908c2ea0331ab4a7c50178d7a4e02419c0311065351e2a88d46a01f1a34a554e078d6e381a7ecc6b1290d3e9e2c19318908321047ec8fa7183d3f661ab836317c93e9e1ad8bd49f4b55d4a0e4fa3a06a08c47df4f998dc60c827cac23520493dae2bd85408b9f173c7b3d1db07d52fce08b863a8b572fcc2d591a504fa3bf27b1d44b0535300e59f8b4508c62d1a4a8c95113f5255e60e8c03072e29824a8cabf072e2b1a4a7c95112ae11ec4a745bd8b7a10e279bcb2f2ada282a00fc097003d3c96aaa92609a3f3ee43b690b296df15642f64b6b80ba446a3fac7f50f812a3e2ab8d1e950f2a1c5474a1d96d62dbc1cb8a1c9dd330541d68a589db7461c24d8f949d973b2c8078f2c9d9712642528f249d93569491c90e29d7f3afc7a9849f1e853afe25184a1217903067dc90d7046a40ba00fc0c1003e31fe23a811e8eab1d5440f8516956b0d6455a48c1965631fc0ce8241118131fe73e8e4518fe065c79482331e6d38562c78a629b9b38541ab836317d903060608dcd1d7d3b063939463280933c6078811a98030e5c60048b799e222dc120823320b53afe00f829a9cc315f41134dcd803e047c06085b51b9a10947304e798e4e5572730c11f052211c466c95a6955f2abc1cb89f49b9b373400f8f5d253120b641695669c6f39e456c4e038b8e3afa6e6c7070dfe030400f8291023e373418b86e709ae11841a78e609b9b007c7ae8de5201607bc08d80f1253933662be8e02912b22547474cc58a9601440384ab395062a441ac8a7e90832b6c56383591565030600f8f5d01824a6a2d5cbf304fe4692060ccc508321094238846119b237fc26b834f003e1b0417681011b9a21047648ecb0b5638e474991ff01823a2a2d5ce37250615f430c85ab1db63b747608fb29db71e64a63906304153b2638386ff1d913b2e1a78cd91bfe135c2308e609083560442082ad2b4e3a12420c29d19b2007c36082ed10823982060c0390181210671b88411f523b747318fb30b623b0601691dc90833b0471c88411d153b061208efb108241b271bcd4d17e6090471b4e61ab023a126e6ccc5084a336438386ff1cc23b046e68ec98b7e5364ac494ca9d833364744ce8721d5373666c8dff09ae0d3c00f95811dfa37347e0827d20dd3a1e75082411f813986078801f263d38de7308e369d0b2b1c3d18ad69cc30a141458e60950f4c445434e7995ae118c56848a7914e417480b82331d9d229e4538e75046a3a22453c241114d11362bd844d0c31399eaac95729c2b30c41ad8bda956f2b2c55b835915e520b641686249393028c4e44e0fa55e378a6e6ca8319de2a32678ce851ce208d47654cd9a97a007c0f78e14998b007c08f4c7f9dc608cc7744beb8ac252f2460cee304763b6a45bd01104763e8a454d1ab25310f662a99018803f1c1c00f860d08ea0f642f2904d037e5324064929b062e540c14948a79f4e08ec80b489b809e3cc2445cf631ed612647b343d9803e11d4a6483d9253121ae1b1835b162d14fe11e8e7887b3007c1ec93070c1a53043048607069e37fc26b94b10ce255ec4608cef116e5352298c0a325c50f6600f938f08ea18ac3058609293d07c666c8cc0803f007c37f85310e0e0f6437484d72b022fac0f885730ce2034429f95772a9e569c43588a703d2226a29fc2930b7e07ec37f87070dd2033c1fb80d101924984abc854104ee53bc2bd842b0226046488384f324ea383a00fc53107b256045f5857d05260ab400f91c087b356045f581f10ae614c406783f70ce209e417681010e2a1c1c2da86e307b214fc0898119081e3734a128d93198914fe0f78c7e87b3560433881f90afa54a4867853e83e314c40f887070dfe1b949c783210e0e1bfc372828f1c0a1b9c06881ef06d251fc63f84f3299e0c7c0898e2b274107c638386ff0dca4e3c29887070dfe1b9475d857d051e16d437380d104f22facac08573115211c430c81f107b214fa41ac321066e0c7a1ecc10109e638ac1b4888b07b23ec47e18faf106a3efa445cea31d223a7c74788358d2a222a1ecccf1047a4f9a0f8c29d0e0e1bfc37285b51b9a04642be81f9051e1b9c06880c9019e0bb408087130e1a54a4aa595550092006c03282b1032212fc75d827903e2398c7d98fb71f523c647dd83d90066028c41a81f502564e5a0f8ce5f1d463a2c74b81f11c95397e018807323ee082a72ed44b0dc9390e2aa90ee942328445238e731cbe08e47334a47948e08fc1188e86948f3b047564a11912a090c11b823d1f4922a62be842b1cba520244ac6111f3208ec7ec4611848208cc820453197d646447648beb2b02))))) (q (q (q (ReplayFast.packedGroup 6 0x171c845412d8c9204b23cbc1cf0e2d19f601f85570fc219f2166c55726b104b60968373059a1e5c92c43eba8260faaadcc183071153d699184f8a86753d4a1951cf8e3a473a343c68708d24d02628c0310aa231441034e778e3a39da1a3c2cf068e0d1438295b8ac2b153c41d56138aae081ab08c7050dc9223e1f183e5111d555e1f283e72aad042e0f3810aac1f02dc085495587c60f94b02488f88e22fda441c88312aa223a3aec0e908ce17ec2c7875cac1b0cfc115560b8e46142a4aec1e70de125564ae84dd12b125361f283e71be9221e2fd86f09107220c27184e912a9220e44384db110521fe43f84eb09d2253243fc87f09ca221a18dc2cf063511fe0aa847f095d04360f3810d2c1317cc3ff9304ac0f185c1f183e501fa117ab02c60b08ad4eae0c293aa8ddb03f4376560383d606b2b00c17f035957fe32b8488abe357c456b55fd8f024ea2afdc1eb27b153d61d89420a8675084a7a9432a75f13ac52f4fd187324eba796cf2d06223d7a796cfd11e5a0bec78d4fd185f20c4c7e855f98dc21b6c38b55f78abe4f3a3edc7db08d957d6329848eabe706a40c18c8eabe327eca3c8adca2031cb44184fd587323f52090c0f308e6048235fc4bd0d7d3d5e7ab9100abdf16d42db8716abdb139456e55eba8f2257aa51d4ed29450b0e29182c2a81b155ca0655db8c1a576a9b4c2ab26d249ea9e7d2610a8216ec8de434186824f3aaf4d36b03da076c09080c72359579e2da85bb25e92bc69d494ef2bcd2b8e571846515e1579e2ec82b4a083193c2474ff5a98e41047fa85451fe557969d485d8abc70edc5fd55c98a6a57223cdc79b0631578607980ed0879577e01c95dd8a9215bc6e055db8e5a18faaecc97b06b225daaebc55f0f3554c6a98829aabab1bf4386863eaba717941494c998aae3262ae8c60b2a1d573e079860b08e61e0aae6c5bb051e1cf2962c35b17013f2e39692c085eb057c7e541f38c8e0bd40f94efda58a0012427c84f1f820a1c77e5101a2023fda3c5c78b1b45572e2389528ab9309948e844c18b82130421f55c79bb64b5c21d55c58456485c03091bca1f734ec12084829ee712ec2474f5585fe0c4418a8f549ebf3d7c17e830f21f53d7e7b982f71ebd19ae176866aab87452c2529132ab83139c3d14ea589c63a92669c52519a54dd61209374ab7f512c0d45421a84253d4a9b8a3cab7b19541754f258a4e17a26b0cd611e4956ee2af85ec86fb05dc1be54378c8a04aca1b41b7a0be41dc1b99088821f07b40d64109821206dc087539f8e421ecc3da8839104e4e7c34e55b983920e320bcc71f02f2138c65e5395a72a2142a70c72329c152e635b94b8ab6f19e485655b586023f0a96ec46925ba4942a73c26f015a539aad9c363255956c611882331d1d14fe29f9024a6af17f4926c727260a11a49264e558e4e4c1423493569117395444554c5a91a2ab2a48d4c5291e5242a7cc12d29f156be2a58204ab5b1c345b5834aab5316e421f55a58a7214ac2f84b21ab4a2d2c1cc8b20ab4b0ebc1ca8c06a2033d5c88082fd1ef950ae2a785490aa6462a1ecc54907b102f601b820b285602f2accc5590bd2563629685250b515626299852b0b51561629c852b0bd10aee0fd82baa0bb4dac0d44035806a065c06149df8aa231446a34811874a2fba2cac15f078e1c5c985834d06d20e1c4ef4325a0ba3b4c0cd8eee8597296462684e9188d07ce2b7832504721654408877f0f2a07cc00482ca8fa31f4464a55818ac2510a906c1890271359e2a582411a764d546b347f1a60a4834ab347e98fe21fa230ac3c90c2a1c5aaaece590c7d06360c6955c908b0d6442255798c9a193c6405575831e4c8c2469574aaef063cabac6bd071955ce0e081a8aadf14ac29e8674aadb156c33a555d831200a2aacc1cb08a61352011c0230a81555e35884d4a647063c991555583961162aa5c6b50d721502aa4c60b0f0554a6079845caa4f02cc21f55178e5a1b92055c0450156035aa8ac52d0bd935a61868d688fa71f643e95509862a20ca281c50309fe313a3eec0a501561e0a03ac0750e9a1f7202fc23f00bd53e632482caa3f700c406e80d704f204048fd52eb8e4e0ffa5dcc46908ce2ee28cac1e925d51a262ee86889bb702d46ed4cc38026330a7e4d19504593d5e7e4831505fe3d5a924d24904153f2678f83011f9152cea5982b4a9b31954172548f8cc6523aa6ac5d901ea10f2329c6570ca61c5aa62cc4d1752199462554b59bc6176407ac0f5237952ce07a82748f3b1e74a5b54ab8af208aa3edc7db0f81527e326864b0e2d4f7e0f2872527be0f520d1c1df077202ec0d1548783ca0e5433f52d5871a04e435e86b7091103ae07592d4811307bc04480cf19e152062ef952686670794199546383ca03a439485fb08ce1d72199d2f702190b061608332a60b1c9c98253a18e4211a498287fd0ffe20e44138697273f1bdc313530583ce11a42894023804610fa7d1c60b08e61cb40f693048feb02dc0ca407b890e135203cc07b000201e2276c4a323b21fd42764f959f2a3e8c11f82391f2d4e5e2bf87168cd752643355381a81600a4954805d05714c6676d915b24ad19ae5d98aeb0cd62be215dc1f905754c4604194b2a5f70e7c1d58bf0a5c7079433f529da4564e7a941d2f7021548f60af8172a47300ec10491cba396) (ReplayFast.packedGroup 6 0x14146a5828305123eaa282c1fb05020a1c7d5432f918e1fa44a2875d12b617ec28281fd03f207ec34f940b0566219449e870d0e0e03840e593b7072223a447e8915078207f40fc81fb0e52079483e9067205e0de4196c37b065a0cbc931475d83f207ec90340c1918e07e40fd9207018114468bf900704fe41d2199c6810699030646387e90d3e218c060893d10ce11944a440c190c6231ca05870d276e07ec0fc82b301c21a7c0608867122e23ac395835701be01b419940c190c61c9c0fc80c10b0e231c0fd82b301c21a7c06f8fb9205e01b4118851106661d72431c8c70d3e1fa40fc894512b6219449e80df1f7240bc036823528c624523aec8c70fd2217448889150e4e079c3ae89188a23231c3f4886510c6144442e493d918e1fa44a0893d10c9250646387e908d2119c4a2493d88c6218a49cc399115d24d649a886d072e22ba49ac395075a21ca15dc1fd03f60e241c581cb0e0e0aea46fc8cf11be0e6446647e981fa185c15d417d8fd205f2499c1fb27a11dae0fd82930522172405b8ea481731dac05c48f9860223e2497c1fd03f656e2495c0d12a79249e0fd95d2921f07e48134907ab0a0a4a47cc1fd1ebe3fa205cc1e309d2201405c45a3831e168a47ac1fd03f64a5a472c097257901f600b81ef11ca01f49f986032705239600b811f257603bc30148d98e560cca46bc71f079d232600b8d6091771c8c709488f8c2e53ba441c57904924a0243fc38d0712170ca35451183d2118c2fd851090fb03cca1e48618a3651da42ac62d0c66527a429c4a10936449a421c5570a923efa40dcbbf08d226a23ddd0d321b63d244218fb88eb311a44ca4757807a4cd239cc1c3039606b2398c71f23e20f3a366c3ab14c91a8e192904a8c033c2489e81991edd17fe0f181e103be27022d1c1fd03f61af41c8453f89d21b4a267c4d5099e1ac427d453b8a760eac1d48a708a772f0c1d88a288a532b9c4fe8ac928f22bb2288c7292451143e2ac85e8896f0864a8243e78aa60fc21f2c46926a10f8e39585a287c31a2cb1443d789ce1d620dcd5b10a7d055e28887571099055612b82a481731c7496840358cd20d7c9ef40258066333200bc8bb127200941eb83e1002e0f941f388f5124e215449984b7264658ac49585ff0d060f8c43081e70a1e1ff43f587e3037212bc43e84f301ae05540ab91591e2a00e405d80b90e721cc43a887bd22820fbc01a855309510f8e2ff892b126612dcb1583e303721ff49ac41b9917623d40c181b912721a0c49984b72c561c8c493853b0a520f9c3f587e3107258a447294750cf6235c33491450d320c1425443e3812e040449c892b0d0617fc49984b72c561c8c1f383e5117623d499183e107c621f4279885322d2456476387fd00a246d441c85530a921a5a2ffc883124d06e649987bb11f2241c0dc836911b106e646481b90d4612da0dcc939121e232443f892709ca582c3fe8839296e0d8c391888f0d2e0ef43fd88210ff206e428286d10d9a20241d785450bf617fc300881a920f1eec46b48fb89ca33ba46cc8bb12721a0434188d911f60b3c98d48f9927221fc49388c909ca582c3fe883912aa23923ddc93910fe249c46484e52c1620143dc87bb121d2326447893910fe249c1f383e51176241c991895909b2582c3fe88392a4a0d3c3f596230a7614a433a895308f6460c8bd84af09ea109c0a89278911f24e4b0c8926837324cc0dc893c896f22ec1f283e711ea4c8c49741b9927221fc49384e52c161c8c0dc9607129e22ec237888f11ea21544648935276221820dcc92710fe22ec49c83e507ce252c47c894726461394b0589430ffa1fe43f587ef12821a0c23d84af037212da4aac685256a52da4a7c92712725864493887f0a7614a433a83e722f6220e8bb91a090ff249c4a79153127258644a7853b0a5219d443f83e712aa460a43fc8bb07ca0f9c441887f2c2d25568b9853b0a5219d42498fd0929f24cc8ba893d2c5a4eac8a884610a7614a433a83e307ca0f9c272916d23061114a7a895517ee253c2348860a9eb250423d8942a2eb45dc278517391760f941f391731272586429d85290cea0f841f391a122b9454e45d83e507ce53d447a51518a7614a433a893907c20f948a8961922a5454645d83e507ce45cc29d85290cea0f94b1683e722ea124c2789150ac5b24e4b0cc663127945de45d83e507ce45ce99188f4a2a30f841f283e722a245cc24c9176aaaf109431c54878d0a0d6434c52b586b2243a953c42724f13f461f083e71a7b43a486e8499216d253600f863c92373f5495a92a6917724e445d89271266243c35281e91fa122ee49e8d3d1236253426b955702ea24e4b1688bb12365864aab4d3d92360f9c48e887c9177246c1f3891d117621f239ac73500ed22ee012891b002e0f9c48e80d7129a135c49c8927126621843918897100a1ee44878397290e34f445d89350bca0a6ab16c90f016e1c941cb8cbcac57136449346a990121a9c35491e6ac5311ec912491b9272249c499892f123624aa9d8c3d703ce39549d8562783d20d7caa248538e46214ab12c1ed01a233c2b11c68312a539560f38e548f770eac1af87ba91b31a0c46c56218f720f3ab0fc4e90d5558761b19478ac370db419056199bca109c4825617a646241aa92c70912a54d66953890ea4b354943fd47e19f5e)) (q (ReplayFast.packedGroup 6 0x7e449892ad0f661edc3d7879f10721d6c91585a30d421e8c69f88d909ae02dc03686a52b4e0f3c8ce802303fa07e4318953d26ca0d3445646a590c605e2350c72b02f20e5428c8023004e1cb423084651172247c2f2924512521a8434189368d43161c34e89368b47039c10782a3109a0dcc37b83308343083c0d0451982f2008c01381fb10ba0e54ae9885685333bac13d8edc804f0a6428c85a3053214640fe81fb00464a5c060885b11fe233447e81e50bfa0e9c23488af004e559c1af89008b4703040fd83950726236c42c88ab11ba1a842d142998a32245c0fe81fb00464a5c47688cf073622cc42e891503ce03042fe80e703f611a498286f10ffe17242f9960f0531146625c8519113a07e434fcf9502e2569a2d1c1e92a7a0a4c05b88668a33562425cc1fd09710f3e485887903fa07ec0119297079e0e5c47843cf8b46238c0bc890f079e146434f86a506fe030414f82a109fe008c1e181fb06f20cb4ae986a08d4b07a40f188748d431cac39389168d3f168c28c83cf03fa07ec011929701820f0c0fc88fd110a23a40bb837f0a7e24544ad81e10e5217f42819027053e0cb22d1c9310b460f3c0bc837906fd168e1e780c103f2168c14f90268b4713fc0fe81f9004603041e1890b03d24bcc3d987b7107206f40a88345069a0d3c37e87050d56135c373865f12521c2449b453f924e008a28cc3cf03fa07ec0119297018207e428c88af10da22fc0bb81e30a7e0dfc813837b05420a7c2d188ad017222ca2d1c0c1053e0a8427f83c3065a1cac459453f83fa07ec0119297126a22ca05cc4ff01820f0c0fe81f90e564bcc3db87af037a02e44044519879e07f40fd8023252e030412c88730a320eb44764519802a24ca1e7c17912160f3c1cb8878879f07ec830417983fa07ec011929711e1008e011827903f65694abd40278f6a209c3db875b018207ec31292d31a7d008e0fe81fb121605e44628023004e0ec41c4818310d9008e1e7802306da05e429e852b115619dc28c90ac879f244401141799216008c1e78e230b4e05e21e7c93b06da0f3c497853f0756237a29fc3cf0e3e0db41a781fb0526172446985190a7e1a943679621109514fe49788f08a3307f488943cf86da0d3c29f83cf11a607ec14981fd22264d2c3d888210e3e172428c86ce879f0db429f886f0a7a14ac33b83cf111114fe1d583b110dd14660fe81fb0d421a941c588f089730db418c43cf8cca42b21bfc1fd20f10dc62d3824e834307f40fc81fb203a0dcc8114027927222ca011c023004e22cc4628891115e22fc38f839909fe07a497987b70f5e03041e181fd03f207ec813906120f2083c150829f06f222b41df81bd01731a04a6e40278046009c485893b073223c2013c90b1276009c06081f90e3e06843db87b10eb6208405c889d2a7a02dc43c80d106e2219407381e5020a409c1198fb086e3139449141a183fa07e41e792f3069e1a7c45240b98e3e008c0fd80b919561b4a05cc6a511e1009e0118193111a24ec013817711da587c47e40278046064c446893b06e2009c3db88491a46245405c81fb11da2454352871d1a924b4c29f40278ed2008c0c9888d12760dc40fd8027122a554c6a440278ed20dc40fe81fb1a461ec4410802711fa13a46a481a1016e0a642e486d50cbe0c7c4668f5511f23f1a013c02709d224c21b8c1fd116622bc45f871f1a461a940bb84e90f6e1ebc3d887690f4e20840d0837f0da20c0432f831f115505e60fd8906804f348c3d888210e3e05dc0fd8fd525a632f2011c93b03fa07ec1c48183112603040fc817909721cc4107873f10ea1dac0118f97203a408c2d980a30a323cba011c017075603042d1820f0a7a14ac29c81f90a661e2401185a306e214f40fe802703f207ec82a8f9f204240f42a885b10c92123c8294789a8b240b23b5c1fd03f60e240c1873f052221b239fc0c103fa07ec1c4818302f212e44498731041e168c1d8891309c6168c0fc84f7206519263248d2d0f111cc647083b110e112e644c83b110d105e606081790972083c39f889082f307f40fd838903060e2c35088930b46238445688e710e207842718178897307e47cd81fd207607ec80f838903060e2c35085a306e21cc425c873f83fa07ec1c481830b46226445188690e3e07843b5417982f24b4c99b44b986e2168c0fe81fb0712060c0fc901f02ea030445e887511021c7c1ab83cf0f6e1ebc3d6922b01d6231c39f84b8918f136c44248bd83f207ec0fe83890306168c45e84f7208d22f62d184e312591cc64598891117a21b41ab84e303c205e43988e27006e0bfc2aa92491b45224e0fe81f903f60e2c1c48705289d219e2e483e48fd31c74289475d84663a4234fc3571cae23a2060c8c703f207ec70280c08a0b163c313432f91260d5c46542bb83f2109ca5640c18182231c3f4875d08ed0306463832f01821a7c49e850508ca1d7443340c1918e030434f885e81830aec0608899118e0aeca05870d276e238446382bb03fa502c38381fb03f20acc0e5839111da24441b688cf057e41f2488c1f911ef026c12542bb865e079c97e82bb10c707f40fd907d06e6419a15dc8c7065e0aec0fe81f903f6502c90382b30e0e537c47f45058fd207e40fd920712910aee0f392fd0fd207ec15d88f70a0a22bca9e8293016e17246a5450583f6) (q (ReplayFast.packedGroup 6 0x11840e38d8d13b21c4c3808509001618fc215928d2b4e093c71b400b838e36344ec8d791926104c6be894b129e342c1628c950f8e1d943de8733151e01bc2ab8033088a0ff428d87d1001633740a58943094a365a4a7c413129e11146be494f8a1227124a5c46128cd25263ba87371a2d251e29385a8928b040c150482f806232fa409c813105d250e16291b728e63622499c55312652506297867a926f00c49f5923b128910be14585c685ff47dc4a242c5858a05c417f8c9b19160c3c64342ff928625040068d91129233744a082ff085e0bb41878dd3126e158c4a289471b9125266c88941001a08ec48782ff058a10bc6878d2919ba00bc651856300ee34644a3c74d09361f1c428494392820b14217855b1286328c68749439282156c162842f05da24dc651830f19c125064a08d351bb20c3c67f49419282250a4a2c031009e08cc03b49439a2a0c54673494186220c4c66a493d848e37f217fc479236e0bfa49dc02104e910be21782f905ee3352217c2bd085e339a49cc00f045124de33d86511b3d24d69748d9a92670c0468946498c9200f40198c868c9333ac0178c9e858b19241628ce30606339a324cd1119aa0c1468a450786e61922253c03d1df90fb601e814d10160fb217fc50705fe39942538cf6925f1914323892f1a5124c62838db71cca3882497d2e91a1d24b611a8d0a92570d8c5f448f191e2319a494c4651845228e0f486831145241e3ff85f30215073e4ed84e513d1071e48384d7038e073c0d64927924e314c62d84df188d249e49384e509b23152493cc4d09b6311248fc91b18b6314c2718a5e9237246c53284db14b9246e26e84e918a92466b138b2e922f141c2849232894f389418a8d2885ff129c67f8cd505fe3382253c4a71b760bf469a49078a0e241c48ac91509ce55c248aca5d09b22962489c5350a4e17b2488c5610bd9243e0278051028d242e0078db2920f297ca308c46920303cc238930308b923fe1a5834d06d20ba247ec72d270d1a2e345922491f30e647ac48f188ca119c63848eda592522c11448eb8e5a179442e863c91d30c34a1b43f38aa6127c362941307e5239e71582ea83b3156c0ec48e3831e1af4715838d11862386901932291bf02ec9e048dd82be0d3246dc60b08de47f246cd4711a75235e393862691a71edc467c801260923367a98f3d05fe3c620d1c7670345019e332962680c7019c03148cb831e1af49fb848d0719231e05d9316918b063c99f48c3816a171413948bf872a556a45ec1eb251606a245cc0fb005122ce0c284ef2c0522be44882691ac61502456c1eb039206a4455c0c7019a16f2454c46903ce4a7a452c4671ffd1246054849080030004004814a8b3330e41fe448582561212299c5330af215dc03580288b2f1ac437245158b3214542cb457b8af64e5a0bec17d07c1228e1af91ec802f005c9e74899802e57a2449c0172bed224600b9480911b005c9d64889802e5532442c0172b91220600b954a831b005c0c64879802e417243ac0172ab921ce00b938090e3005c9b5414f802e053a437c017264921b600b90fe8d13005c3444869802e22a2433c0172a45219600b959290c7005caca485f802e49da42ec017278d216e00b936c90b3005ca7b4857802e538a3e6c0170f99212e00b8d7a9093005c9fa47f1802e35ba3d6c01727c91e5e00b92608f1b005c5ee4603802e180a3c4c01723191dae00b92b08ed3005c72c473f802e302a398c01723c11b5600b91d08da7005c91146d1802e46b22dec017235500a600b80288a83005c2a040f58bb2571c2de80f48d9f56d47d646a58f1a4862350c58f273d19f63ec846c8c2300e477045a38e0e18fa29fc1cd0f2d14f638f891a86f3078c1bc453983c639da295c1e507a90f5e0f183d6896f0ebc46b407f80fe12da28cc4930cf90b060f487f082a7054c16044b981f24c42196c32d148d0f96054950287b300fcb0943cf94d634221bfc55707b1017e2a5805e83130794ab3407b831201ea1bdc017053a0304954410783ce041a1bcc71d27150d4eac89528866709048fc432f8c9e364a0dac72303690cb611e861085430904662429f872654da11bc57d258506e607d951e834351fca504179a5ae2eea0a8c1b91f2e3ebc11b8e628173567c7dc402788523a2a011c0c103f6009c0bc935d0172008c0fd95d3117102e60a880b9079e24ac45c415183f602e41e7892b0a5614e40d040b983f6054414985c90522217c05c81e703ca245205cc1f9004e409c0fd906106fe35cc05b80b9053e1c9c3948914853f245c395895a8173030414f817906f60a841bc802707860cb4197891711d602e44ad432f81820f944984151804e0dfc197817901820f0c0fe81f903f6215c46188b301ce17f40f2872925f241848138d730f5e0de41bd8741065a20240a8833311590cbe0bc8027018207ec9ae41a18bda55ea013c027004607f40fd929711e20e5448540279172009c49583ce804f009c0bc81a112160e541c9853f112212e445541a182f203041978353034223821a9c353065e05e401380230a7a07f429581f906d2057c467834d07361c14459867b20990d4e197835302f207f40fd81b686a707f40fc834f1cae23841a98319119d0cbe0bc81fd03f20e4c28c834f1cae0d3c11781fd06320cba28cc179072a146406080e7004e) (ReplayFast.packedGroup 6 0x74c0b94f159d4a092a784c0b104e93bf623a94d09dd71c0490e4ee181024c5235dc7210d391ade2a98557206a406a1c8c3910d6e1aea752c5790f813a2e4a985ec9b830f1421684338866370273bc12f187d396639686388bd7157c66985ea9caf243c06e4e3f8ca649d267ccd65066e33e2718c1c503ae046a2d1c6fb0b4538be29187c09c4f204c33d85230d21389652e82249c4711ac3e04e1999f20b9a422c6851089200e40181c31c31388608c811303b53866a4a852d0f81384e2a592389c23366c2164dfd87920ad48de80611b9d3766030822a9ba70da498d4dcf88d608aa6e4c42d08d6366c1154dc7894228aa6e1c36d17d1370635b854097b72f6c6184dbf8a6a09d26ddc96b137e2774a3c89e29b6f11946094db3a7464a320e7c1cf09b2136c4f146bb8d7615024eac9d508c627726d5c6531b3f04c493a4d9b8d1e1a342a04d978b7a076a6c9c18d09a5364613a853505d5363691789aa9b1302c493d4d85a97a0ae26c0c3c90b7a2b826bec1c503ae048a6bdc0ad01fd35e60f581a883e71a542a381f29ae7254c4a185f09adf37946e74d69884a047a6b0c0230e5a21b43724d598b0258326a5c0230e5a218c31c43ed89420fb26a4c9530a81351611588710da2076a69ac54f0fb620ea698c1c3035934b61d78b9a9a53069c0d281da9a2b008c0788d15002d3466357920509e1345630692ef037e1644ae64959848e38f240dc81b1781220e3068c83008221cc1e480232b9a25640c386d1025e220c1c686fb0c7d344e63e8f229a2336fc1d683af1405343e4e889c70cc6274a685c4a5062a326233ec7bf088a19f2662c5e10e5a215436b8cc48adb15b46734d0585c2150262acc55227d33fe9e98e3699ef1b744094cf58f9e117c23b478d80461e32679c0451be533ae209845699cf15246e04ce38a4608b2670c6d70dba10b266ec04f0ade356266ac6b7071921fe020805d28d602a4296887f04dd1e363c6838e99a311ac1164ccd921e0362662c46b0a8121fe0118029045a061c16d887e997f21c40ed4c7b8d8a1b2c85646cf98f61b3a65eccbd1dca15147714cbd8a96154478b4cbb86120c347e14cab86123ee2653c3c505aa243c0144bdb86aa2f6a582d1a9160a2c2464fc3591765263e4c9898f06b2267264dc18d09a1324e7dc8ef7050e428a645c8810999321e37e870d0c7931f6184830d201131ee18a8f5e98e341948634c698aaa00ec71f47ed8fda4262633c28b0b5e277a1efc3db07be43020f6c68503d909f677b8fb904fa419a62ac3151edd30fe32a82e68993132429f4c399102134a611c30f06223d4a38bc71727b511ce23991c882c3058409c4c0b875a2e920f6c20f06b6470a08ec849023904f60f680f1027a046a5fbd43321112fa60e1932697bb0f1c0af81da977738ac7324ae183de03c40ed4a9d86d249e20a3c4eb028d29ae2ab93ec94bb019403081da8c1f072c91891970c1e1172523c1370cb63592522c4a50881202e1208c988883155c22047f3894a1fcc40583e6945728ac5228f8d093e3dda522c493092a3df2515cf891f2127a607e8d2493b702c40ed49d99f86275e87682411d45170621e843b0b8213424e2c2ad29f927062a8820480c72ae454e8bb306b22a82005c00b00c515ee005857a90ab002c42a495b801653624acc00b26d1255600594a292a7002caf7494f801657d24a5c00b2bf5250e00595f88683002c1a048998016226249ac00b1b8d24c600594e6925f002cade4615801618522cac00b0b2924b60058a44922f002c4eb490f801653b2329c00b0ca5204e005949e8f83002c7e4473f801628aa38bc00b18d11c060058ca68d5f002c6a2465580161952336c00b27b104c600581308b23002c9ad405b8016016a158c00b0561147600586ae8a13002c39f446b801649f221ac00b23a910ce0059208885b002c38b41db8016076a162cc7d2b55071e0c284ef26f5051e38d94a4827b002c06680c70b7a03440f583c901e2076cafd887104323f3a03ac36319dd0156222805100ea11b2029c547102619b2025c51b0869002e0058cdc801b47a46d3400b8a12243c380803d1b224e743e0881d00a64ff4717942d001608d43808549038e341465d804b1a61002e029942d1c5e10b40e38701007a36449ce87c1103a1524006800b1c62334428e804b8c3e477a005cd91027a002c380803d1b224e743e1880f0d2a35a4322804a80171c04005805502e224cc49a8dc28097014c71781c70e0200f46c8939d0f7e1cdc2a4804b058a1644929861f0c8e24c202ac7011b221524162947280a7360448b8d91121e24b463d81c70e0200f46c8939d0f7e1f643e1880f0f7a1f2439985490096243c1628147001a04f42228d3507fa24bc003800900aa014c929866f08660fb42c791cf08d5245e0e38701007a36449ce87c70eca1ef4399804b121e0b1411a8147027a111400083fc921f342c1628a8f0e01071e380800b085236442a48427038d1f4602e824926011c4e61f89d108ca3162380cd790842002a05ec197050e02f2324c46915c11426214800a838f1c0467a400b8016071c8388d8c8017324c0058509038e36344ec8d91121e0b143248cdd0e26090467988328e270b1468c854928e634a48db92e91a6a24cc6874701858a51cc70891b725d238644998daa8a1310946c2400b922e)))) (q (q (ReplayFast.packedGroup 6 0xd845ad8b3a887702cc21d502d94ba08a27cdc64f063d3d9e2d085409d6b031c06680289d4f3ec43b6909c9977466c8448cbb1e8139a625e84f0960310a4ad0420f9636083c5804de183c20f5268ac6850f3e20e419882fb0d3134061d28b1e99d3204ca144cb39f4e10aa5adc35d06c62eca509ca1307622d825a6c39719d12c761d88a0495ff1acca8b4a1587c62d7238bca1516022d6458d8b4d041e1c5c10a4a15a55a1ebc9158aff167e32cc58c4a0da9122d7a480ca0d07622d6a476c3ab07522852441c883113322647f2823d1d69226611f82431cd1220e8888fd304823a9a43fc4a5093a44c2435cb452ab62cba3e8c6d70be11e3e4358b3b06ae2c723b5c54f1ece174a38bc78f01d511b6a0884150b0911ae1068227082f07dc235425996220f8c58440278df61c1c31b400d812e003420b85db0e5a52740118e2904f2186c0808475037e53246be871708da1f44315859b10fe1dac7c888ed1a3a204c2c88f9b26124e3ca3f95e11d76101c01388412b16567412c47d184f2025c23a94c9293a003420b8d7d037e1c5c396863f0c12182cab0446d812e11d46be800d082e1cb4a4e80231c5209e40808fb11d2211b4315859b10fe1f443b588ed102619548139035215a08cc2aa911300e111b623a8097082e1cb4714861b02024b2c23690a890ff18bc2ac8631254215e468a4417801a40b43188417037e18bc2ac949d0b36345468e878d16420034a4e902d0ab2105c318862f0b36345468e8e290c36040483090a30fa2340484f8d2f00aa42823e8ce911f62102c7d388830466409a20bd02d10fe4bbc3e8949d001a044408a80410c5618bc2ac86310102166c20b89011a5e40ec6a8802304f251b42f885b712a6378452488990d2140ee83090a3204e427c05190a0a05b025ca4e800d08ea06fca648d7d205a2b8468e502d812e11d40df85a31c52186c08092ef2b360e3c590846d9f623a44706854b00623e9c236902690ff527408b8115001a09e468e887f254140ae22290a0a03b3f8c7598241228d28c614c8a23075e28c277ec3a114453a0e1ca83ad147d096654c8abf04b20a9a73fc55f0ce90e1e1c3813305d528861ca83ad144139761c78187187e0e2a721c6bd292537ee1e386d10052076c099834c9ba700a46f1807a9b4f0634a934d358042378a629d03321aa41ac86680a3218523e65608ae7159223e4576489b8a52314c44d8e5099bb3054aad8c469967083c0754c95859e374a629c5291ca24a54ac7931889c324546298c4709c2297a5b5cad7157327ec2738ad294ab10ac2bd94e8858b0b149f34a33902619d2500c4870c810fae1bf83ea93eb18345b54519a116423c84a9077212614647d749c9abe22b1a474cc4d0a52305452c8c4b2c3a311a013c0271cc51f6e1e281da8fb3490474947d385a20582031cab900c5003623a800d0c751d3e39686370e0e39722d9ca0113ea0d644fc40bf8e9e02fa236c23b19b9108e291852f0ce909fe01788e881bb1f6c927400d8826003202ac44508da1f4c4e4400d801a431c680841f001a3f0423a90d90c36040485d8c950f7e1f64236844521a201542ec92ee80ab09e4461957a801b104c006859b1c523bf423a85b300aa108c77e8045001a02a406e40559a02176423a827f1f72186c08080550852398a13fc00d0b3638a477e847504fe16ce977901c84ff003413f85b28cfb2b84964427f9dfa02a42118efd008a037623a859b04f238a413f80dc8b6734042ec82890b6610a430d8101004e427c8508d35213909fe6fd88ec804f3a5c74a903b1d25003620f827f004e0034080901b1f2e153c02791b484ff003421495a2804f00340808e43001a09fc013400d801a16cc2148e63082609e495088c30c36040402acfb31f6a34d47db400d8b66003420992a104f2230c30d8101006219f45198233215e0154858467da05240ac69a902c801b16cc2148413254209e4461861b020219f47498e971d2a00fc006924e8cfb39fc7408e83007e19f492745b388ea2952051c5b30145173e2a7849f0d8a173a051c0a3088a32cc6d3503b888a1f6c64a501d84f223b2721c27f203a406c519c04f046628ca52acfb921460a2486c4a499c86292451e83a314a940d6028804f208540be011802882c70f1c2a08d9b0caa058a811cbaf19de2e5a69ac4451a690a9e5638ad715a20a9c54c50218b8610b280fd0891f5e0a2484c4af995ae556c563406380c62ecc1b192c495772aec567835915f1406eabe90ba9c1b3ec48548e91048238327ffcfb1215209047484fd58aea1a42524c395075e29227e8d0e5212a1a548744b2184f22c845f783a31841390e1d683b907422fea10ec21d1f2138a67219389271e51fc23a80990b4e38a42154fcf9e820c548564e29a51a093a706cfb121523a4484f854b006238a2441cfb1204e3a4484e804f0aae383243fc88310fd302e1dc8c0a9aa3354413d8d089f93204c32a831e9f3f3ebc13d905e9f373ee413d906685330e9c1d983b514a90a069e88299050e0a047d44f918bb617843698e10909f213c7d88eef051642aa4a6c72d129921d639685e110e93e362a4854521753e1e01e8f189c87026463f4d13988e1e8c60a4c7d8aa2390a185cd1318fa0c2c7c34f899b364c6a7bec36d06393dde2ac85f09ebf07442ea82b89eb310a45f44f55838a) (ReplayFast.packedGroup 6 0x2e0e05482c7160300a4482c18712092bf66238c3708ca271a051cfb51f6e3e5c7dc80a31f5124ae4958bd706b630aa55ac369261511d61e08c471886296462294e118950c2e1858f6482232b9c576853913f902063288afc801b11d4040815f001a52740888e29004601f400d8ab50bba178c1478d9b25de0d347d39301012e410a55ac08102be0444714863b190e4c6c1a6857902e219f24a6d09f2056428a42cc7a10e3a30d21b0c85906c20d7c5ad8ada86c32b1c1b08c1e90b32a8c5ad8b96822311d40884115a32a4152088c08103de057c08a81fd1c520034643863b00fa004c010801b05be0b4409981371b022f74980834b069e52740688111083e1684a14876911fa13ec4e488e92922226c5158595892e371c8ae435584d20a4a08ac081001a527406481fd019e1b442f185dd1b360f1c1aa930b022a4a621aac00d0102527406481fd019e1b442f185dd1b360cdc2ca807d06aa006c2cd88588b2b0f1c319862d0b2a38821aac081066e0d3c0f7800d293a03240fe80cf1c5203442f185dd1b36179403e801b1bf60444ad389c882c718ac317857902c504560fe8115022201741aa81da91cb30b41db8a4c913b323c07694fa90df530c43743558266180a046c08d06aa2e0c64f8b9686ab02645f28c1f27de298a04cc35f06aa2f52046cc59175e0d7c60d40818102169c0408099297d0206040800d0bca02344a6806288e72bac55a8ac8811b0034472808d01022c0490b80cf019203442f2872d08e6026423a859b260e10a420988fd0b3a532430394ef2a0a568444e8541005201ec2798b6b21292c06006847526e123964728c7e94073ce45cb48e58852023600690610103020407888e481032104040808c920b008c682838e8103020490b8099160111b66d381da85c304cc0ed408d801a02340688a02811b023463f423183ee08c4684411795ae3ce4563408d885202069078e0d011a0204006828f08ea045a0d0c1871c41045e2d181a0810300345f98117051e168c011838b071e04cc0408602811b31fc006829b08ea3834006829104ce008c2d18905071a575400685e325b60204046802905c21a243b4846c946b294c1ad8a349c1b025c006949d01a20264162887d21122adc27d8fa3214d2af655183ab15b9246e82d9511200921f648d887c948717641484a039082272204cc00d013217949c48a029053290c4148ba1073a2fd2414c82907522e42521ca4f1052290a501c09920ca00324a6c4751299246e55e83b1072e2b1243eca0320c627e204cc09927123834a4e809902e20034068834f03de21f400682930bb2008c23a859b0b3a01f482584fb2a0e138448d4e0da41e026604c85a721fd026623a8098834306fc1c740998b4643fc006949d051e4bbc06881a10c36040404c824f037e517c1c7905b1c1943fe006949d004602dc87f841f0c5618bc1b790670b361a2287fc475001a527414792ef034207bc0b881bf1afa3894ad38ad6a18331d46048399184d419e0ca8fc88343068483393889a0b09a4682838ca0cf43040d0906708ea07bc43e800d0bc6033c2d3824f07ee4fea14fc29f2bc5434629a85c3219b3f5421650c1a0ce31fa838c4e51841419e04c81a1801a0684832c02306de11d447550618bca483a82ad32f13f1414e0588276834306841a7800d293a025c2cd80d1209613ec7d1891aa00b2fbc52583a51841246e4e4889b9d3a40cc1198fbc8343008c0f7817110fa0d3c006810108ea527498481a11dc2483c2d1807d01a24e3c69780f12a0e13dc48d94e9044a0dbc29788b705da122433a889a929f04c44a74fa3859613942738a6495171fd471847178e3a49641ff400d88ea003404b8be9261108761d58a92801b11d400641218e5a08340fb81f904390036006820d03ee07bc38b8121048a091c1b592bb037e18ec2d180f119a244043e04121801a414c006863b209604844184717841a07dc02e81bf14b9003623a800d0242169c82a4121812e35f40f78ee1293a0484396863b0b464e3c52a4121ab9e048443e8fa325cd003683085a7200a1c5c0068a9315062a44006871714fa2a344518a8aa00b0d3c38b800d06d20db453f8a9315062a4438b800d2009418682a8095049d401654681e924ba2a2258ecb15163a2c22800c18f09e528261f18a8291db23b45048b3c86f30e941bc4fab9f9a40148008fab025a3f7a82ec59326aa0f6282ac00d0e2e2a1281ec2f503de297457082288e2f1c5c81e84751eb24c2238bd03d045e1c5c829c579209519f610681f703de06fc33e504b83de11d49d993088f1b1cb437447178e2e0f1c0af81ef293a243c04b8475037e40f42cd8ee1034221f4006878d0e1a1c1c30394ef069a52bc26a81fd0ed20b7c328841f1d6a13cc829478d8e2e057c23a903d06d200343c68c870c7a0d3439681d9083e12347648b408f1b025c23a81bf207a527438b92a1001a3474317859b06d20f1c58580230f1a3e44596875d9f621d748134717a0964a8404b847503de0d3c81e858710fa08bc006836f129a1c5a57ec64f02711c5e38b8b3b0f422c5c57e8b3b03da2cca506ca0d166d414e8d28b40a09708bc1b7903d0b36025c1e7862f0c561564825843512a63ddc01186d2a0970f3c7e48fd4a07b025c95f903d045e3e9c04b8475293a483c821d38f085540f604b95a6a06b)) (q (ReplayFast.packedGroup 6 0x10ea98ccb45167e11944ca4def89f61342590cb211bdd4c5e1da83af154121861f7886119cd4c565648cef15cd4c460118dc10e0a4f5a983c1cb00d549c69388592953714348d7810b26ee039c54d4ad595a62b5c56395c113f5137656b8ac713f62b5426e87a2a607243c06b52fd94b230541cb8bfca5df194c24452e9902655b2134c2690a814426306888c9fa711945df45d18ba2081a559d1090b8e3f4a3c7c78f15654b9e52c80bb138d4b7e20b902c9f3f3e7c84452db825e0b9a96acd9b04424c2a969c6692a894b4642087eca59757644c3503596b640d458452c99cc61db474952c788ba03ec98052c59f723a6411e9090a587496c84852bfa5da2cba95ec7010a814ade00680daa56b4d4c2a052b18af25712954c42d0af61a42950cea11cc60a2c71c4073806601ca94fd31d18394a6609782ea83230e0c0c84db39b663e9a6c0cd81251949f61d386aaa4ef173431152738bfa1bc27e6c12f05d13c769398ad89e0f0c3c17c8fcc9dab1f3422b41999daa44cc78e81991e0d3cae497953b05d5309e77281971e5529b65368c27072e3022930d56707aa49666178c76a45355046104c0797220e645e648e587260eac603453b8a7623945cd4ecbaa8a2cca532cc0718420e5c5324a419d96290461683a517e144c695586e697eb56a49149442873f2fd41cf8c3284d7008c13580290da238327b6d29503e244cc7b684972261495e65c8fef958e0f8c56b4311862254ba62acc551fbd3b2e52083b1072e303211acecb1fdd01362a582350ade0132929c9bd08ce304a924c5e510ba18da287c9530a1d24a64df8929184d49068ab81f1200d283e5078177164d462e59887a316a145c62aa918aa20b1ccc95b507588c6221a3b5d17920ea45c409691048e63305462683ab17510ede1db8b97144a0ec45da451b8a361daa366c12f0e610ede3668c21076e292a366c3a90d993b569208f0f03363b52920c19d032e3de2169c2d32a7148ee36e86d71c2148cea8d872f12a548be0e49572a413482484b52298a4e239a912c18d09a9488e1878cc0a4332b248ea83e315cd0c067a090ad060241e2907d0a3061e3ee25dccbb91e310b8601e92c6825f04bc17052098c3e426269ecf41213a42b43f99078945732647dc45959a7a28ac2518594a40f2a8479c8aa89ee7323c1c182909e3b3c74a068f6c9e972a841f18aa889273d0c2498f4a996b32d429a8f72899313244a751f98762556a8fbd50b0ca21f6e099812f0fb60b928f8c30f05fa41e28f6cfb120cb503484e4c65a4ae319483251e9891a13428f0cfaf1e7e0bf483b51dfa99e204a8bdc975155611a45544c3d987a45ea8eacae715d211a44c0516984f245a28e9cbbf19de2e6a61ed22f139e119461e4d8d9e920bf483e4ba7974e2ec42318bae97730c4c7e149ad935a2ee46c64cab99563d228d5d1ab1f7d4746764848d0d9d473e5db8bbf08c62f02669ccd32a3518568598fb921b64d147a442b18c2a474c15851c3a8060a427e7cfcf1f6146de22c845727a6070c0e89518a35b3d2418a90da96a72d4c4cb51ab9e9e0c5487645eb8dc617aa466cbb1134e11a45d746cf8d9e23328bfd17f1185319692b8c6509424622708c3c71c213c4e89e8f13032e3e128d0caf122e9466e2e282772aee376a8cad5fd27a532c61c18cb105d540be132902ea31b4b5c93386eca3072afc563839915b945fe9e985d8a2f7273461d846718ad45de0c190528eb32d1c3ac8b4496a72d442348b52a2eb376cabb8cb6a2e742b47a084a5213909ce13985aaa2d3230c2d549478a5e251a561c3991585457684d8f3f094a422a818cf2f2052126c8185159a1163cfc24d9092a2a71bb423b50cf988e271c2348c4895c707ec09b944504ce00a2538c2910b76143a520ca4114e20e645264a69a19e2dba4bfc32112df575c18c48a594d225bc2328a728c9325fc571897f114a19228a8c7cd08b945163cb82b8a24f3ee40f890b2a2273bec7df82872151444656c897d08d22b5a87fd5e725ea007c2f45065a2c6128c8af4c5f94c2307462b947918bd385670a8a60a0c73ec40f8909c9d17157c36e8e8aa0c31fcc7d6505b863e41562468ec8a0970a0450550438a465452817c2210a813c9629a8f24a05730144ab858f12a140167d3858302f139de7a78fbf05fa420a510c3370caa31fa05ec30f0179231e1d688c684ff127413f48ff82be23fa3abc49b0ead005e01180169127008c4494879804621e2503d4d7161523b65108a0685330a64476457f8afe1a42510c3a71441200e0e98e76827b0aac4014095812a04f23f9c03d0fe52b863929486915b008c45648c991ea2322446d40b111922260118888910b149444247f180461fc236ac0230da908c61188d6c890319442404a9d87922b8235ac15f153912e6391889683b30c5c0ec415d82ba12e21c3c659070d01ee35a807a897712ec292843f0042149c24740938126021c8174f658bc2176c0118540882f083420b4e298b0210b2310c7210c4138360c392d49bf71c8496f4341878e0d023c5c2850f15277e14589de90b707f442d47ada9861eb2431c02310c5371e79f908b1f5e4d1484d4d8188b63e9a682c9bd1b6e306a64fcb45132a2cbc59f846507c531fe2f180230d121da42c24c45983e30843318c1497e7284c59d490192022cca5f2c0ff03b5) (q (ReplayFast.packedGroup 6 0x2ba646c8e830d9d2b7e5648adf1302499457448d99e6212647288235009e2362839cf3109323944acb82348d7f1b6c32b86be90f3011c43c496b937e25ac1cb89baa0bb22443e685849f3720bc7984bc18e0249b25b3c9a917362d9c5e081e51f3540ee897940d1fbd40d660d84d918313fa6a488fe88c831ac49578641099a1b440c681b91bc540861bf85550a96458a7f4cfe90b8e44d2520ca4105963032460c8c1116d303e00d8d9c981b40747f1940d226513ae4fd84eb15b9136e5e184db1779301e97d8c2d072630325e4c4d909ca2f225d6cbad09b22eba1cfcc07073e0eac1c98c0e980f301c5d04ac395ea2b0c56550099c5639948045011975e139c512500987160e2432b937c9fdf570c7b84f9b8bfa20b27ccc58f0c453e2e7c58c468c43163c3104f8b9892305416089c69db72b9c1f18ac89d532bac2ca4e839cca38ac9004e3b844e38941c3841692bb45ec5558aa912ea2a542fe895c9a372ed451283a5171532367328c8d2401315670a8a1b12ce29849ab8a5e980315ec448412da0e643f48a7812d22a92eee90186ce94cf22944b6846714cd2bb62dc95268fb71f6c1734aeb97765112236c5b9089611b2189ce651f36123a188cc55062240241898f22957740d45754a35859e3254382838a9423306c6008a5e92ab057c93c493b841a07dc0d381a514ba22860d381a512a9174e75485d2913f08f41219010912b2a7c4f983971541126676d915b1f1612647bd488b8b860e1449d892e84bb003430d89fd1142260444f8ae715da097456045399102135217fc0230a722f6c17f466b8cd653145d942ff85fe008c44a8a351a3617842ed83d9157614e444a8d1b03d62fa47aa82ff1422094494384d709de1b8c496888b2629382659783e31689346e29c81eb247a28d417f8abb05fe14e444a872d04a228447aa81eb17d24a1c90d84d7262a24b48ac4a35912a14e49438f99112a0bfc6a548958a722254943492b95ae57b45694895912a24ac29c8f5503d62fa491e82ff28da349c6cf82531d9211ca495cf550a7207ac5f4889503260bfca36909721163cfc2a487571b3e424a44ac2ff04a6225445e8538912b14e40f58be9247a22543c7806309e2346c2378a77238e507cabd48959a36118417f88951fdd16ce51a85b288e724ac2394abb84a6018a29cc2ff04a614e251dce832ad6292a29cc539157628ec01185e10bb64ad253bce2b202e176453b4abb85fe094c55d496583ce259255dc2ff0a7228ec6a5806328024c2a53bc18f2aee0b54721468d809e15bc93845398a720bfc129802315761a3455d82ff14ed2aee17f8253139214e417f82530046225453b868d8bba178c95a453985fe094c006868d08c228ec7048539261650042e4903a8a731e3c95b92d10a722aea704c2ff142129de129902094770bfc704905c8d1b0bfc1298e092baa1a3471d4a35946a0d8c1ab8a3a941b29dc50652d19a221e3a95bc78f259602ec2d95245939a02ec52f4c3388de491253bca7718660ee45274a77875e0eb453b48df83ce237a812cfa3275e316a704c2ff204a008c12992b70bba178c70492b587b2210281dc84106c20d1c55f502585fe094c7049021a8021a32704c2ff14224adc13c861b204114e62d992cb156e17fc46f81bb0a71346e31d82ff884a0bfa1a8c35117662e841ac8b8697db1c8c70487230d2d16465d98b9b06b22e12134c59104d24ad2217d09921163ebc2178eec97b74cdc45e4aeb95062a441af8a7c92ff2cdc5ae8359163523ae36986e486a32f6c1a8835f17d9218e39688630c79200e77790a302063a423e8cb2120751a36985884085ff092c3e888030d1a018c17f468d80464c2c34685750d12321a17fc80304f20bfa1eccd9b26150bfe0a88faf21163a3c81282ff07b1200e40187d1049605440068361258625f2401c00d01b607ac3e8824b24f248f40318faf21163a3c8128d1b0aae20bc315862f100647823e8c0230fa223ac4bf8d1a8fa33d5412581510fa24b44317859b15d60c82968cc87150a4c2c96847d19eaa003406d86b51a3618ac2ac862f0642204c7ea89530fa210d268dc24b02a22fa400684131a4a32e484890bf21b23ee47a48e9900a2346a9a8cd77151e34229a5c3c51c7e4c8a99fc01305d14cde06980cb266b16f493c52e989ce33ba04ccc1f01322e5a4edc0ad13b54ad62c892b4a3df2c2c5a4835f165d44ee28b91ef13813dbe7b78fdf225e052489d427f8d2a151c13f4aeb8c56204c7b292e895cb2bac4c08ac927be2b92463c0e7118d4cbe3b4863ca64f112c0ed421da07e29f410e8a82a64b30841f18c5aa63b26244bd839912f14c5e5048a8ca49327ec05d897ca34342b485586c5214d202e74c8fb921ae202c8595123951e3b7282ec8950c36422c7479025212e3bb401695dc9c7722541298e3aa043422c81290971f5e210c2b7905c86f3260c4af898906f225e2782c0b523413c064bd89832bd62622773c97b12be0ec44c44eada876408439e4eab815e10fa754d1db07dd2af655e8ac69c77003430d8eab1c7625f273dc0230e5a492255fcad715ba27ec1bc8abe9c773ab471d81031d52577c73d4e3b9c763c0401991231dcd3ab675681031e09448e2b78f0519ce3c0281fd317159e0e9c5564eab9d56448c88a903f2bbe3c0a21cd3d71c5610e221dd26b1c56) (ReplayFast.packedGroup 6 0x13ec754852905964ada356c2d304f21ab451195a7049e44446ae861494470a4435695a7049e0b4c0988279081e11dc22184fd1aba008c18f8a23145f23645694a23859e0ce4168887d0372287606580d300511ab6169813105221ab4473c42b0b0605e425e46ad841a07dc161847725ae1cbc1998d5d045a0c7c00c801b00c251545fa8f2b26b61c1c9eb4333841a07dc19f923310690b4e0988291004602dc2f385df0666093cad386ad003e0654473842b05a6101636b86dd0ce248ec95442d3852204c4199824f2b4e1ab4473842b020209e418f82d315d641cc56942d380460b4c1688891080a180a473c0b7032a03440118279081e11c4089811911ce0c7c94b95390dc61b5c69a8b6b12a23032473c0cf019204bc30185bd2a091ab614883332b4e093c0988023016e09e488888e70d5a10ac0ca86150dae1b743388c008d5b034c06595a7049e008c1a7840f08ee1ab490c88d90dc616f40dc88712c05239e199824f2b4e44441a78ad491b30c7c5758ec88d5b177c2f3802305a6366c82e43338bce04c4148802304f208340fb89150d5a040406890ff097a10ac0898119063e20d4097860300922bac199836d041a07dc1138e3b0a5e1b8456988e709c24ada356c291004604c448a86ad0196034c18f88d90856160c034889105b200a246cd3670046245423b92d711b1245636b86dd0ce244d246cc31f106a511448e945906da3c8a356c1310522008c13c94550d5a10ac2c184bd11224b5c33893688d5b11dc96b857da94e0da411244bda6f63e9a098c2910262034413c85c9097a15f41618cd32b4e093c3568ad315d22572356d2d705664eb407c94e88afb12f413c85e70bbe008c12795a706de366c46e8ad319463a0c46c44bd852204c406886ad0b920b0c7928cd30e5e12f42be842a897b11dc96b8cf908ee4b5c23081eb041a07dc1a786cf122a2d9c0d284f11d92297425e939f04511ab6148813101a209e42f385df0d59286619b8d54922b46945b346ad8d5a10ac2c1857d80d215f2356c1eb26ce103c23b92d70d5a1b8c33d8ca3035a55e4327919717e23d1c4338ba9175a445a433c2f923e23eb2356c1eb041a07dc356836b1aaa1b3c5d491a5034a1b6c3708e228d5b08340fb836f066e1b3c5d491a5034a1b6c37092de826304c4356824f2b4e0d3c27d8cd30a5240242758fee8d5b09e4148813102de334c27d900909f608340fb8f2505861ab4a3f928d0856044c6cf859505963032356d45516e208b41b582288afb40140bc94a8826343ec2ef85e70262093cad3816900460dbc6cd834d1d06328c7648ac913fa0ea45524131841a0a4405b819502de05a487d85df0bce008c13c834f026215f41b5945f08561184433810128fe044c71081750e121ab415e8aeb025e4b6c17192ab0c06533c7158e5d00921c641998c4709c2142c3fe879f107229640cf89151766558c5c2491587523094a5d8c2a8d5b4a5c2e486cf0d59219e05b819528aa340ca72822d0a5e16046b2867b24ea250c36787ef8b2a2ea22bec0b7032a008c2e4834f229e0dbc2308337252e20a429b857d28fe1ab479687098dba477c33d46ad90520f8c50c81e3144515f62e4945522360f8c50e923b1d7e2a5a098c20d016e065448785e700460d3c96b928d0856118423b80cf25ea03c454e87070afa1e5c760815d06d6180c43386ad031a2414098865f0dc620a429b89150e4e50143fe87f910721fbc5178bb32a1a1c2457087e717a528be517929505ee0c3c7ad4a2f949a29bc68a8a2e9d83179c01192f50f2e17d406785c906de087c8aa818d105214dc48a8ec0a75b4b5c7028476866712647288333046938b68088fee981b38b46064bf19f623a440188bf089fb3ec48548e91213e13f469d50fb84f243ea9d5c24f229b0daca2f50fb9f6242a4748909d0482171a5f8cfb121523a4487d909e96e34b5c23b8c3d21452a5e760955f0bfa2dc42c78a96949b2e6c5f8839d14993af68a693751d794e7e127836b19a14e766cd88dca72f503485b538b88b2115c07d911aa7130dac3e0538797363ce45df5383a8be10aa5f2ca5d067a2f929c0d005270130a68d288e8943b25ac5368a1d03ce0f8c9398c288d5b1ab4a668dd309e54e0636a852f02f1402629d829f201216529becec91f1529460d886a3234a14ec69e49658bfe259232ec8910da619724fcc6a318a918861f1851313f229443108a52a6f70d9ca2f536d8b8e42ca9b5c217049d4da623b935d987a18529add3b508ed4d6695b92d0a6a7072c0e181a8a66f3ee486b82411d314c9e1bd91bca5f750347dc52d19f7a171c85b52b79f7a43941208e9ca56b212498f4f75815e378a68dd0271d224fe484e4825904a1aea14fcd1b284250cc14f4f239f4e0894730806108bd315e7ba940d1e452d8ea9089bc901b17f4406482d96c60f8c4168c56917303dc45c52af972e292c1ce8beea4e34a5c93581870901258e46688290a6e11a44b189bca2b7455ca069006a2ab0b7494b514f9c7a32ca5b4c12f125d2d8e60e8b6d24e6306a50cc53710520f8c37885fd16c62da41ce8a189e532b5c7608ad898ab31544fd4969832e3ca208ec1390239118e2318968a2831a146ab48dd91ba0dba716d1411ee2126c8994e0f9c1e38b269ac48924ea34d4a125135882e2242261c4c3264d43f627d8dc51af1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc91d894305a60a3c15a84250c2a444444d91a50fb21db478c8fb103363152483c6cd00fe241c05b8d030ab249b42b989470aea0bac18f819519c1258e212807e920f1b34169c07f04f20a4416982ed249649b44168577236e232661e912685a711dc20882910ab2492c2b9882d27520b4c22f482dabca32da366c36b00fe232417680230b3e22441178279105a340c17186cf0dc6193c21286cd12c63d04853819923d920b603f8247052220b42308c3d275232dc20991b6905b01fc464882d0046167c448822f0ab209e421283111946193c366c6cd1b1a4a52473c4e121a920b614882ed048e177c37184f311ce30f49d48bbb1059239e14882ed048e0c44367847724064ea441648c986da1ab4117827925a201fc1b688cd04f21b8c2128614815b02b422f482d996e414c26747cdab4e0cdc36746f58dea39e232ec65d15511b3662b8f0720751ab68088ba88beb17d44ee465d954a2ab4a4684e521d119060f185128c430b5c64745f593da137c4f344c389862eba265c9070a15130e5d8927316c911b63918698889f48dc15c444d8482112e72582fd1d1910165dd8ec8866723249a742d5a5ae376c37641d7a22e066624b90b4826300cc01e8e4880ff09e41a7807f051e16ec09881011c6237947ae8199263e2a7405680f3191e35e40eb951b0586551c81e95a721fa14a439788cb25de41ca0ebc07f051e04c46f28f5d153a4c7c0568c8f01de06640fd900b008e4ad442d82d506dd06660cc807f049e0a3c0988f5d1bca38c416181ef153a4e220ccc07f0262093c147811f08e233640eb85e7045e3794718810104f20db4384931f02de0dac6bc80ad0f82323c2c0900b1286291c2ca8a5903322cac1bf928883af0a3c7ae8de5153906be75e915e8263075c03f8257069e04c4215844b026210ac0d7840500fd04c60eb844d035e01fc2dd87150e1a04c414782792a3611dc227846d0666099c26584c311b9132e18f84c39ee624d2236c7072236398400c8337138a55dc1c684f1030611462709358889b075c0d7807f0b76113423085f502620a3c13c85c9069e093c66c8443089e13f4228836d21fa20b41db81dd233a19b2228c7150667414c49a41d783ae01fc0d782ad2b4e093c30b8649026216ec13c951b0c29075e70f81af83ae06bc03f825708560d3c199844b9f4e569c54c8ad912fa4f0c5634333a75610aa0ebc1af026201fc1318333079210ac7928ddb0bb22bc420180fd0896356439781d70859112e57883c9042e1cbc0eb92a8866706bc22d813100fe16ec1478279069e546c61e90fd264a4d6485186c921b506be098807f035e02d41618f251bb60ccc65b919b0e5e481419d8690866701fc0d781310b76546c05a9443051e098457883331b420c7c87e8a50866701fc0d78477089616ec147833283af132c49a41af826201fc0d781d72b4e0a3c1a7935b21fa3f6c4e441d7835e075c098845088a73ecc85c82411d251146161847726b603ec114444995562a844ba93c3152906be127813103ae0dac0d741d7881e454a0d7c2c308ee4d6c07d822c826301fc2f38131085606bc0eb8405089211442ec444988560d3c236870d04f20ab422d8c3d11ba328c30a44058e2a1c1c37f824f00d20ab49cf41d7826210ac03f85bb051e07ec2028cc70bb2114c20181d6880b04c4215834f080a1124236cfa72b4e2b1c56b911107c5112603f81fb026206bc20285e70b7609e422d8c3d086f0dbc91d8614880b10ac127914d0856160c034845b29d106be098842b00fe06bc6ed85d9086e114c1b6844906d246520d7c1310856179c03f85bb03f609e40d78f6b0ce2101412795a722221852202c2ad097906be1768131085609e41b681af097a569c8889126835f01fc0fd81310856179c2dd82790792101422d935c826301fc2dd828f03f611dc09881af198e376c21b844b06660dbc0b4816f126a011c26184c7031e11b4320821f191d0cce6ed8cc703f6093c1998cb7031e24d2199c21903af24d40238da6835f04c4207847708c2179c03f828f03f609e42e4834f0dda075c38387cd0666509c651864f099a17d49ac882d09c207749e581ae866711dc230840f0262075c22785f50dda01fc2e494cd09ae188419995a71e510cce3098f23066e0cca310c07f08ee103c09881d70bce07ec3e6844f0c261bb412787150e0e1bfc1998a1905ba0e0c0b78e2286671c5438685e703f619740b4816f126a54640c78b2883af1bb42f3807f051e117c0e581d7015a03ec64786b3071a328c199836f008e216a199c6b3071a0d3c1278a47273e1b842ca8f8a826311dc2f3807f051e07ec09889150ce24ea43e682d326b6112421b8dda826311dc03f85bb051e17240988ddb086e112c1998449998e32dc8cd838312690cce207844908ee376c225836d198e110c2308279069e4c4c1b4816902de22cc18f84c3091a2da42ca871909fa1a8c4b58a6d03ce1882098c40f08ee179c2dd828f069e1bb41b681312b4e4864169935b0c260c7ca578ec885a707ec0e580ad191e402c16a8047117104c620784770dda0da479141199762269c5cb82c1175d01fe14882d30d5a034403f824f2b4e0d3c4e4407f85a60a4435680d1019e04c447382c3081e044c08c807f06660db4113407f841a07dc79282c3069e4bd44498707063e20d4366806500fe) (ReplayFast.packedGroup 6 0x1b3c1408b0a8c2b071c19086148127024c12546ada77a087c386886e8c2b071c3568cbb119a185256fc47714a918560118bdb0842185254bd0592be526c65da8b9707322e2a44dc1eb17b641649ee8091010a00a244accbb1199185613c861488bf13ac16544118822117a356c1c71976226c44a9599038e0c845d986ad09f63f4244ac1c70642226c2e4889519762ecc4668baf12ba1ab403a8a97174522560e38321113632ec2f381c704f2008c46686ad112a2b7c2108615884e185244ac5e70bbe3d2c5548aa100c64bb44d88f8905ba225256fc2c51c7a05424d8c5df0bce4b54448489b8136071c4d8827904aa109420f8cbb11352b2623b8c3d212126c60e3832090bf057c6cd885e876f0edc7f4435b86c60d6c4d849a39e42085c4d14a71884e4f8a511c12f05c528669298c1c9403004caa849f99ee23f8c18a914a8c271004309845693cf0f1c19d895290973f7c757913f10964112290c52121a5271661e8310928b098414841c780fe107c0e346018f021bb479145e98a76200c6dd4333883a106c1274245848e09141b5845b27560cca224c45b1f4e4e2a199c45708b20184a7242c39df243947de8e9d128a430a0c5c18b0c01071e03f856107ee010c0e3833306d217a416195a722221122310cab91299112603f938f069e0a4412b844908320c42161c07f0ac20fdc1b483c700260044007938f1ab208a419b911b0a5e0b0c367894324ea27e44f345e980fe15841fb804306660da40e3802304f217a4ad38885275244444628477191a1eea2f4c07f0ac20fdc1b483c7001e4e3c6ac83370d9e0a442dd82ad0bd2250c0d886a314490cce03f8561271e470c0e3836f00fe15841fb804300260044007938f04f20c7c199857d0c42569c93a841922221eea199c56104f20ccc1fb800f00260c7c175852f04564ea402195a7288a106465c87ba838f01fc2b083f70086004c007824f041a27141b6836b038e5604a9685e905863c942db85bb045a49d48de8db509e21ce20e3c56107ee004c9c781eb25720b8c0fb8279038e4d4c367892d119a10643dd49f9a796323a4e2c07f0ac24e3c1a7836d06d6470c2b083f70086093c10681f70026003c4e294e5045a14bc2c082e724ea250c36789e797521ab44a649c58ac20fdc009938f0522098417186cf02311f9e5c787e7173925ae5c48b9f170205f45ce49639d3a040c77c494da1ba3d3424e90e8920f0aac112484b8aaa20ba2fac2191095073e0e785f491c3253427e48c9833a2eaa462d39d06dd22ee6b2852f1b390dfe810837f1fee151c7f9407f82e201fa15ac2b505720a3c9a9489d9172117244dc8cd0c2921e6782829090e3126c7dd465b8cb620b67a490d30d9b126c859465ba5f642ca30ccf1910ce3ec22bbc3c505c515d60c685388a1f42e47a790ed1266420a0d0c3c5034109a678c876d1e8506e61e283cf10f902b67e1903904663a8a03fc1b900fe02b405b872f2b320dac0ca8268886f4e5c7de435391c20b92169ccb7236d09a67928fd50a1d099e85090a7096a42920dcc07f015a29c20c5c19b033a3b5a09bc6d71dd502d60118cb7016a2c02056c5df00fe156405681372c4a0344a7d80231c62047c6f280ed1fb6323c36d86e1037104de0c580ad020201fc2ac8279026e099c925926d0ae615dc21281bf1afa54a469792e509c209a436b86dd1dd509a644d8e37247e415a133c6e10db602b40c5807f084a35f45e041b98e02379c134418b815a01fc123818b026e23d4147926b039206fc0c38603082254120c5c0ad03165894068889c831701fc12380ad0bbe09e42cf8137051e381401188910316109420981bf299235f4a82860314020d4c30c8cf7045e13841b681b914b2311c8ad91cf29e24e6c9ea41b98b2a196c3678ba72481062e03f859f026e008c44885590da6091c05680cf0192109420994c92a0a13cca3f8dd2826f01fc6b480ad815a04dc35993d7051e060c6bc40ad80fe062c9368575128e15642b9924b0826109409b802304f202b40dc8267187a3ee406f936c84cf3b5422e860f1a6106e605b8195128502b603f818b0ab215cc9258413084a008c2ef8279015a30f41698436815b4ea41488c8f105a02b20c5c13700fe156413c834f048e10940c580b701a6099c1b6816f02d206540dc8c3d0e1218520dcc023037221c40d684d70dc6408c367920126f9099e09b818b051e01fc212824704f24b5c1598c3d0396070c0d686e30c29062e03f85df026e0a44209818b20a635e20c5c16f02ba21e209bc18b026e01fc2ac8573269e0f14359926d0e021b742ba89430aee09e44b189f926d20a3c9a6845c8317258c03f8247045e04dc35980230bbe156413c859f11221b34133828f24e249ac1c58e2b0396062ca5795a90826116427984e1187a16548ad426780fe15642ef8023026e091c2cf88910d9a1acc4828963045e09e41488267082623240b488c5008e1b8c01488bb26d1232617694b9202e072c6ed8459119123164628906917703ec035409d8d0a0564258809d1175241e27092d08d9b366c16e946e826f1b3403f8907026d23fe6bb83cf281a342209bc0230bbe15642c3834f249649b42b9894706de15d491d83c711fe23744a180211a0604dc647859527522b7c23b8c3d01bd241e17686cd0046177c03f855904f2241c1e38d9b2496)) (q (ReplayFast.packedGroup 6 0x178c0b0938f07ee10842048419083e004c87e81b1086a0d3c1b785e909921b3c559865d090e407424588cb053d1326aea85c9066e569c63f82dd06f1121e559894c886b32ec162865c82c305e408c85dd0bc617240118161085202440b884270b4632ec5598435051e226c27d87ef091a3e2403190f51ed244b44999118886b05c40b3816d04f2008c14880b7032a4c0c9eb8435091a3e240318dc6886b32ec5598a0482c3008c08c85e30bba05e4243836f1b360f1c2e481610b3618bc31584350d12370432c88810cae1b3c27884c882c3008c08c85e30bba05e4243816f06de366c0b4834f02c2168c21586bf051e2e4235fc36f078e0d3c148900527022374ad3848d0aea13ec2ca85288aeb15d42ca8ad28aeb37142788d290016556445044c98b2a2322243c11905fe08340fb816102f217742f18023090e166c317862b0d1219541838f891566018c811448785fe17242158b85058a1e0480285830c1a48dc9898955051e0de20b0c179023217742f180230c6618b4318846f081e121c1b783c71b36384451088c5078e05a40b785c90aea1b3c5ce80d3051e56e44648161035a16540e584c882c30f1c6e28d2912761afc0b0837a890f0464318817900462f6c27d8cbb058a2a845528aad13e60ec47164179890e026c08c85a70bc609e40bc938f07ee102412a824f0522003c008801306d643f417888e10c162e7c46d48e1973a0d3c2f490fd0bb216cc49a88e10d9e0e0c17148e1956625342458629053e23825cfc29113d2115c64791931bb505e6243809b0232169c215825506d62e7c1478a3d02f222925cfc1190b4e026c2438255069e2e4687e8b9d234a17a2243c11908de18b4319809b0b4e10645c88487045e09e41db457589f61b3c5d48e2d0b2a0a7cabb92ee890f05a40b7836b0bba172482c843d173a02dc0ca824f090e06b40e58183030a24b44ad85950d9e2322243c0d3051e178c0118dc509e224ec52e821b264e1a242438574973b43f40d84b9182322e3e04d94d28cbb19745d9437986f221f440147f38fe643a2464c8c915672ebc5d484e5176928167648cbb119328145df45b3855635ea0c5c8c9031616ca3cdc79b0641220e4418ab2970f10048a84b8588563e9c17f4a9f953e2ab41cc8aa089bf1d2c004807689b7136c5e48bcd09be2f1a594d1671d8a401c6b3917c940b2f0c5c6853d173504b67d58a0503e204b247ac3c71651141e2ed88f484f709ec283491583f2245221cc5d9087110ee2ec843a970702c46584b2d804645121dac3b516592e0607d9384920f018448346bf8b6e1afa09ec1cb02792216011888492d716fc4b546878e4e1a1a5b8c1fb17052d9e0fc8d448b331bf471343db87b6166233ec2f50cf92cae2df90d096531cb47c848f583f233120fec1fd194d22be47a88ae8a0f0bdc2834ab79b9a2ada514c18f1c8521d643a863a93ab40d460a48f194522e6c1d6938689b7136c5df4335866a23c44ea4adf8ab229f62cf854094cf0e546044a3d8b3e10ac2c1824e8fe742dc7a687f3210122969c1824e8807100c44e44bd88561e04ad3449f885612f4ad343eb87d6127c51e911288c722945338469114a118c53348f188d223c251ec2411bd638e2323cfb9151e42ca24fc3eb151e42741438ef087d73ec47d98fc31f7a3eb4364849f0c8e0faa504c39d150128168978a8f1fbd23b61d988ed073628f21dac3a707360ed45fd418b83163c4a30ac41304a904665048615023228145348321063e05c42468a7d0ac24e3c6f682810eb21eea53ec34f08563b2491a95a72431282623b840f084e106430a8119140a29a48218321063e0da40b7848d1d922b4c1e795a7044e08ac96b918d07062972502d61b0231271604d95689193442c781911d2242232488f488b94763cda310c2d52aee46321d0cad70502282219cccc301b64d9c1754181911610b2099c9f314fa0e8454f41198c2a04cc53481810672046222ac499046a090472841199766036c08c8abb22261a547e190ad050e3bfa19cc6cf197612340b7817114d2244c2f7836f066e569c19c8ad70c422b4a0eecb0d16122c44ae08a04826718540ee813308a9130e11a8f9b1ca107760ee8615030204cc466808d0231077604d8be90c2a04cc57581dd119a1724261821704a215646c24133997605bc1b589130bde1b3c4e28ae913ce04cca1c8adf160303f449a4adf8b764ceca4a92db2995279e17382e5026649aa4e2c47713891b864768b891dfa2c2222ac34f02310ce619d8339078e13cc370894313ce2b7c7418e2b05d23f340108133099e115421e4af1abca230a56fc3c712d64f847e6496b855e52522c8cbad1751060630a81811986244c2f7938f0b2229a44b58ade95c305940488ccc95bf4f2c0c98d3d15c2468a4b5c0b70bde07ac9c781951216330c48982e705d2057c9b386b30306252c6668d1d035a03f404886e115bd22fe0f586cf19760b9c174833906764d9c0c1894b1a3a06b415789428b2307ac04d8ae9119a2bac17393cb24ea24741a8cb0b06a22eb48d18591270d0d46578896b06a20f8c5c88bc7178a05f45c3435197660d441ac88bf16fd2bc62c891d295d70dac91e4ae98d9e32ec1b582e695c3469476484ef091d060630a818090df2ecc53e8b0900ea2c420c0d353245e252c6bc818124f607ac9ee891305d2) (q (ReplayFast.packedGroup 6 0x58405b80db1986242c11885ef2086244c23b9275032a247416a82292b4e2b4c764855f1d1619ec1b48690846305842378d2f0c5a18cc0218cc301b602dc213842508c20d3c011816f032a38fc1618fd90462197c37185072b4e3d1c0eb8ae4846317842ed80b7032a38fc1a7823106de23d46cd852f0d5e250c45f859523464e1a118c37f1c7e0d3c17683691f920c7c11892ab082e1b9cad384c309ae4c52161c5c928da20c417882c30abe28ca161c34f04620b0a178c183269654d2161ce3f122e1b3c4648455043a481a118c369063e1a444978d19274d05861188161008604642af86e3056b37b435181b1209508c60b0840f084e1094230846f0c5a17842ed804300460ad41b7923b11ea366c118852f0d5e1614a3486ce856b176c396834f0086008c1768231008e0ad437186d70ce206c47b28d35082e10d4ad384dc856b0c7c2468ec9056a135c19281b114b10ad698a918b079e569c140813d056908c62f085db0e5a0d3c01183c7247623d46cd8d730b0a0cdc11842b58e5a0c7c7e48f650b02105c0c092ab00360ada0b0c04302c217ba0c5cc9920c23c620b0c427084a1184021846f0c5a43f40c594b503620582118c3eb193d05861a782310c52058426e42318086172455f888b1ffd062e0d8834f139220c4ad392b70452089c48f8019066e4f34abb8281111621aa0b0c91f256d04b686b8fb9047e4242043c60d2235010e13c802302c2157c09686e30bca021c1e48043031614e433d852f0c9e194467b86171c1e322c04d8477187a092c87c82ad0b221dac89e418b8046058409680430abe021c16183c90bca062c33d806319ee185c564418b8046058409680430abe177c36b80870586179437189150ce222249d48b2d0daa535469a8477187a072c14794252c06062a09bd10f1fae0bdc87a4043810e0f240b0812d0bca1b8c2af802300fe010c1b6841d271e19ec13181b10a5e193c67b888f0c2e322c23b8c3d11cd010e0118161025a021c09b804306dd04de2ef85e500fe157c91d8d9b02be328c377841c8087058409686d70dba179404383c9178201fc371855f122a22241fb93a9056a010c23b8c3d2b4e2dac86a408780460584096813705861b7436b85df0bca1b8c2af82310136021c125853915be167c106822d03ee1c24178842517010bc600c865122ea56a4148957928a90b0e36e86d70bbe157c7c483d90ca244d2118c12d0bca04dc0b086dd0dae1b8c2af85c908d60bc41768231271e107c20c8421081206c47ca8b6b05850bc6031867b1f5e4224328894720ee3e5417b895c846304b409b81610dba1b5c01182ed0ce22244178870104624d42178c12d02c21b7436b846b0bca04dc37182791f2a444417882ed084e0c64246848685e33e54176802317b62b5c55c8fbd216e40cc74e8843105d04de09685e500fe05842af813706da0dac651867b271e0fdc20e852f001e00448ba822d05e2323c199840d0e1255548054137825a179403f81610bbe157c011813706d2328c33d83f7118a14bc49c41378bca01fc36e86d70dc6157c235836f05da0c5c338938f07ee22440d888790022010ca1282f109c204dc2bd84190585021e12a824d010e105c11645398bbe24543388adf049914a67dc90a3061e3d22096c12d1aba058220ed38f0521106e20d841d04a90b0e16190d48a1b10a417f412d82c219e40b0896f02c204b41b68678890f20b468f412d825a19e40b041b99c220dba096c161004604b42cd862f0c561a24409864f0c9a0f240e681c503722a5cadf80b720cd06e60e684fb09a2247c6c5412d82e2121c0dc85a302c20c5c17685dd0abe09e401194490a1a06c4640828f01964e3cad4842b200a569cb0181cb2a9232e4096450d8b4613c46e28db50992182c31f8d790e0624d40b480d3241a22e2243c1b902c2157c319862d090d13ae21194490a71121e20c86751466419c0e6838b816e35e20dcc161062e0d3c0dc957709ee247c24385a307160a3c0bc92b71e01121e0b081b9078a008c42a84230d1106e60b0834f0abe09e40dc836909f65124211850d2b4e21f424388030a524e3c2758c0c8a1b1e04115842b04bb003c1fb41b982c20bb42af827908c218cc31684fb146651241e781b919ca37546e8849704b9132690f8a4282c305842f28118820b079497b810485af089c73087871c51058616b816102e20c82243c9771302260c4bd8989130e4b2c34281e91a9d10d62688c9b099a02cc66b843c86f321f485342d782c20c7c08c85c9004610d42d3859b0c6218bc20f862b0d123f2416b9067079e02dc5ce8378886b0584190834f063e04642f18279090e0da424684c909f610d416b88cb09c214349c783f7081210644a2800f2baa15f463f450d8b2a4adc2944435863e0c842e48435271e0fdc20c800f14020de42978d9d2b4d13260b0831f0232121c246832102d20da42f181eb173a4e3c147850d08de132453b84f1274d143605b81950b4610ac25e93810ae9132608c81610642008c2438b9d271e02dc0ca81eb063e12341b4834f05da186c13c85c908c218cc316840f0caa2da4497868901c258042b384d70992115429e850d21822fc2286c1e7277e143229ec9bb13ba26fc29e89e289930dfc47c8e51046a12640188770890f529c0b0443589f61654520417992c643520b0c1790232) (ReplayFast.packedGroup 6 0x377cad382a68743047c09e842503de046c07880ef076e46ec112834f08c2569c1d043b7823e109409e828103de046c07880ef150a0edcad3870904510ede1a7811f08c20dbc54287cd04b104f608f842504aa07bc08d83b7023e10941b5813d049d2116a478de9162920b620993aa876f047c538811f084a10641b6836b069e08bc0f7811b01e203bc08f8461001a093c116852f0e12410c2d582d513ce0eda16ac82d0d9e0b5229fc6df0db214fa038c0711ca1210e5ef8c4b06b2305235bc6b7248510c62188eda905b0a64367882c8a2345248998eb302ef153c944411182222b040bb89fc8463133c71b84f309c21442099c133046228244f8482da52e1b82401caa10d562aa23f9d1371d623f8415091428fdf078c96947d1a232214c7b4478796821dc67748cdc8ed708340fb923d25161f023b4cfa316891c2629189408e071ac4a1246ef96a2556c59840b1816204bc1c18d9089eb238c93584f48dcf02c41c18dbf1f9911ae37586cf05322acc7f7846a80e71bbc96480730dcd1bbe7ab80731bf11b9e9648e5f1f651afea1586bf22c615348b046bf8a8a1afa368d5a70f022fc235fc54722c9175e1879418889f15342eb91db23b10a6614c844e8d733ec484e875d19311abe7a08fb1213a110483c468996862d1448c8b48811b0234501407380e600cc64e444f889e2c7233bc30d195d197688a893321e519669f490988caf451c759823b208d192e6698913086918a647686e0875b284c1d783ad14f517c64a581ad039a05fc7e6836905d517a663e8fc10a8a3efa2f1cba30f462f2a13dc5b104f5064605881908bbb4fdc93382750d7213322dbc20926c645c22dac1db025e2e0a2c8c4d5260e48922c2c86d220d009e4368026869b008c3688be50699160647292288afb129c9138e4a841f083c5464577872a0ebc5624575937a33bc4e6453d962e33bc58d453983ce2a6a298c8431f66152c85c44dd9f7e326485c44dba17a32647e141618dc60462033c1610136019a263c0db034e3332235c46b1619130e17b8f3c879f157c1e7449f842e4ea20c5c6cf0315121e5cd87a3177d11ae5e18b9b075e4e1a227cc0b146110d682186911d15019e21a855f08d6019c02183ce886b019c08c43dfa2463bc20becb33162e2cd40be8b1e848b30548388c1a8437198c9ef41d59e8247c47d8406782c2169c033862d03aa10aa033c1610b4e093c12281610b4e019c396863f08c211ac1a7820d024207dc28384070d9e0f7c32a895b00363d94359821b19a1101e8d28b9b07c62efa122c1610b4e019c2358245049d0f7e2bb8c3e848b1cb436d942709ae0d3c106841703ee3d9432986550d9e113a033c043106205842d380670e0618cc2158435049e01a420383df275609149d18aed098e4fda21ac161008610ac38188311b8a0f7e1278069080e2c049d543c787be42da033c1610b4e019c215863f03ab18349d54067881e18b4021846102c2236ca3688310b4e186c117834f08d64eec127820d03ee0dac0ea8691085a019c1e391a508690f1e26b84f11cd20d4c76483c723a5019e216816906d60d3c24380670b2a480c71f8cc314a1019e5aa8b4f161a2cc45ab806716a1121e2788d191cd20d4c9068d5f15d20b52235c36d02c110d69928cdd07d70ebc60a41d5a96a16e4a2d843c8317062c7d98f4303aa41ea0c5cc9903163f0a1efcc991f7907d61ef8c991cc63efc78c8fb51f6e3eec7d4803310a2014409581f50a610f1e1bf8be718c63d5c6fc93951a2d0ece8e88aa915423afc67742b5961233bc588426b934a33bc4d5421d976e3f4c4d4416b8d9e16443f94161878e0ecc3718161043a05aa0b0c21d008629a40b0842b078e157c10e8ca302d20ecc0218023056a19ec1b7826b0c960d3215ac42b0dba157c176867106d212f482185410b6a4d4415a43cf922619ea1e3c21d02310ece161821d82c2008c10e855f07661c34306862b0ed219440b8842b078e3e9c46e43c7843a0ecc02185b50abe008c43285f0876708740b0804300460ecc1e3855f28da19da1d9c21d02c20ecc39686710c7e166c7b243c9a8da19d21d9c21d00860bc6a368e7e843b05c40218161043a182c306862b0856574494680191216569c9e682f0843b0ecc10e816100460f1e396863f0b3623d41b743b382e20ecc2cd862b043a008c47a85e10e5a010c21a43b3843a1cb40b0834f2bb618fc30583c8843b05c410e439b944e28b42328960843b0874209859b079e05841a7802306de0e6c1d983ea87370f1c315862f0ab20d3c19f8337073610b436785411102194c26d844f9d92474a10ec3cf02c2010c21595d506de09acad388dd043a12348138fb11d224274764893684d70cdc7d380691b0240146d9826b2aee516402343cf80860f3c2ac859b0c5e18ac1b4843580460c7c246843528723b246b88d5111fd10d67e486911a9110365418a7f13e22a4c4228a90879f05841b4842b0f020d3c0218831079e1bfc22783eb06d22e7468e84bd145d0fae27d8c28879f0d3c31f860b0c1a0f2624f9256876718ac317859b0ab2010c7bb85bb0b724c443e8439b841a07dc2dd8953067e4ac2199c0a501fd0bc61408a84856b16dc954416b8abe010c0b582b485ab2c2479c8b1082d705ac05b819515c10b0e02185ee84630ecc1cd89f682c3103c21384250086)))) (q (q (ReplayFast.packedGroup 6 0x7c33884170d2214fa038c07b06d20bb40b48015001a01fc14d8e2102ea11c414985d90226033c05b8023081e1094230834f00e6025c13c81ef02020c7c15e848d025e06441c183870c0613342c8804909ae13ec10680710b2e1c6403e8a6f14da142c3fe879f2ac628e45eb839717a101f6368811515cd01ee238800d002a01fc14985d902d20a6c7108113019e008c207842500e6025c13c81ef06de01ec33c832f00fa37d4228407b801a005403f829b081e10940b4809704f201ec3758bf10a760a7c2ca81a1031e122a03dc36f08e2003400a807f0526176414d80cf0046103c212846102d20d3c04b810109e60adc25f818d031e164402483370d9e01ec03882e280fb176427982b70b22336419f853e80f70d3c1b780a32b4e0cdc3678bb3270e143c75f858f0bc501ce04b807326122fa404b801500e6047c006807b00fe0a3c20e407b83de00540398e1d011a01ec03e85d9052501f601183e906d6005404b81bf03de488411782790202229451e85a51872171c2708e7102ee404a03dc08d06da0dac1a78015012e01cc0df81ef2442047c770808b1c3a003426b84f309f61ac4011807d0112161c12385a50b3e0a4c48285d916e2133c03d8b2b091a19ec38c86cf174e2ecc42587e7105214dc341850b1c661aea044c3e9011102361b68015012e01cc0df81ef1c3a08bc0068101011a107c2d2859f02ba008c14985d9187213848ab85111ef23fc41878ba682bb01cc04685a50826091c20f836d06d6005498480ed012e07bc08f808b1c3a08bc00684f300460a4c03e85d900f60d4c33d8f570d6e2e9c75c8fed209e47ea046c36b002a025c0f792211dc2022c04482a107ed02261b5809703de4884452407394e2005415d8419081e07bc117827902d201cc078808902ba2a740c684f309c208c2039c015001a1064212807f06d605a404b94a70576103c117827903de04041db80c9019e044c710808d0c0601247fa94530b6a01cc13b818f09e613840c385c7251239c20c3c1af1fe101ce0f781010a4a14d46cf867b15d201c4039408d82d20edc7108113083210941b5834f012e529c23081ef030e1c3c27984e10742023417392fc876f00540068419076701fc14d43a1988e31646278a5f18362ebc341866903c2355a046c08d1e72305460f8c170fde292a1c8d4990cc62ab2171ca6d07c6293215bc4c509e501c61bf845500e208d2150cce3049d08c61738436802b025c00a42019d92123418e41f59e82429424d909c827b3c5412a40b19d922a22051cedb23a23d2a00ac0a303de560c09e84190146003400a8425058a044c23081ef020251fc20780b105da07d4420815f253507d684b8e8f1f5e0a8484640b1a47a018c7a581f523ee4782051c0a303de02c409180f301de48846be8169069e005409e800d1cae0114100930103bb077460180de84030d3c65995a703bb2a1c98b40a383de02c46be8169027a395c02281dd027a354c0f7812301e603bc07681bf2442005400681012602251cac6841314d249d4a4a843d203631c4ad1823100a2028c10091b483bb04f40f780b11afa05a472b8045024603cc07781bf2442005400681dd06d23894ad394e91c6e14b482194950171077609e81ef016235f40b48e57008a07720fac3b30861077600a836f03de02c409180f301de05a41a7800d085653a494693f10e12569c2468ec9086102c600a8425027a044c2308169069e02dc0f7841927b606544878e2101620a9c0ee8369056e08ac2968275031e13cc27092b7150907769ed8d53084a11841a78a851176077473b844d0c3102c609e8169016e10640ca8e2103de243c9ed947f002a109408981f506d20b8c15b822b01621764296852f04ea367c0c784f309c23d1c8728fbd21024adc66482e7a34a0cbc88b41f5827a05a405b8419032a38840f7890f081e51fc0068015084a044c230810106de0b8c19f833703ea13cc25f818f0c5207543f98f41213a126c35741f586de07d433c832f1d161e1c88b84e10bba55ea171c42508c20d3cad38ad4854f569c98b41f5869e0e848d283372b4e10c200ac1ef002a0edcac1401583de00341b5836d076e048c079801518060a9a00ac1f5027a51041a7836b06da091c1db81ef02464884416859f0b4a06fc0b480b7032a243c00680150c9650a429a94952af5005600a8d5301e6003417194950bb2507c29a8a2905ce13cc20342e381e60034220839109ea0b8a1c8c6cf07222e9c37090a28883101c24682e30b824c8c2708c52880f0e843678ba6876f10940fa43a18d9e469447841f583ea095216ad0a5214e42746f890a0855b0ea458641f582d207bc09e824f041a07dc487836d06d60d3c70e928d03ea03c49108a9d08c2106416a85d9055a0e840588bf1076e3cb412c43a183ee02c41db86cf0742101c800927a876f02c419786790b3214fc2ee8f4709c2445c84090b708823ef21d0c6cf08d623c427984bf1d910b560f7922108c203c415381ef001a55ec32589130fb6367c3678ec911e107d612781ef1c3a4a340b4813d041a07dc487836d06d60d3c117800d07422294230811327b608b4296852f0e12410ca35921f0fb6367c16a901b1d921b3c0fa43a1a4fe04f2153cb4516162c6450593ef165d04f60f78f5d02e6047c09e842503de046c07980f101de03b41a783a104ae) (ReplayFast.packedGroup 6 0x19441f282af0b7a34a214fc29b046f010c06880971ad1048e11880d10086002c20f823101a2034c11b87f50ab6032c01186c1084a56342b985a9037210a42099285024606b40e1845d243e30f413c8291a16643647a490c9007a36c2137c6fd2c2108de118800b01a2484cac692152962107c13c86c1084a104c22b8c3d019908c614d821f802a010a0f7c6df0db21c042d441b98dbe1b6440992bc835f034c1fb400b80461794436904d1ec61cb4011886d209a16842cd85a7001614d4303937f085206bc18c82ff1a6614241a1921704ca37f20d7c5a7004621b42cd85a10016181c29a872d01fe4334011886d0b4e166c2d0800b209a0da49bf400b8bca1cb40118541203206bc00581b883bb1674a8b41cd8d2212243e941bf809e08cc08b4123839605fc29940ff839a0e2c0ca400b835e003438687150c1a37fca58860b09ae0dbc0af81eb053602dc0d280d3019634a4450893b069a03fc0058651285210ac23095a7024614e456b41af804606bc38a860d1bfe182c30481bf053600340d381a501a6032c81682ff01fe365a0dfd4b10c0e37fc305860d001a0a4c14d953104ee069c0d293cb0ca250a412a824d01fe0d0411b41af8e5a4d7c72c85a11cb21cb4011859b0da606fc70881ae837f1cb40118e590b364dfc47541af8e5a008c4758ce900c6321428641a18aa217420cccc1517fa0e4c5d4418ba34a062a0c8c03728a2046a0c6d42f26c233f20c3c5270a46303c6b241778e5a156c36b85db0c5633dc95e41758022034c6f7843e82d71874354415d8e461c745b041398b7256ea097c5b104bd04268d78108824700344be411d8c1623f208dc037040d045e0188bfe822b16ec3058115292a11bc3c1411588de116a089d131063d03fe02c80fe8223420c74682411f59043e20c806681e73d3c1208e4a81e33b7471c82411df503be52e8d5881db3c7454240cfa20642ea066d0b32192436c7a490d90b5e113a064c5230a4e3862063c3ad186a0ee452940b9a45e24c4917866c8147285459d409598c2173462e40898d9231ec8774071a1ce1b1c874401f9a022cf200ac097003e00540e68d79016e35f420c8194803f007c04b80150112008c4559278803f003400f80712b1a005404480d114d210941a7809703de048c9108ee128fe5254980957b03b901c600f8425012e005404480d103de0034117824706da0dac91081bf1c3a043c04a80710cf1025626b9441069e408c188840529e2300c1d38d1a81130224a4d408b928e50a2044c425003f025c00f407d961e1364588401f83de007c00a88ad02e5007e03e801f01124aec00a80d1019a0d3c00680f101e602549c783f70a46149433e808a812b03cc07880ef069e003421594e9251a14b4821808bab4e525471b80b9054d022608f807d8832022c089801501a2031c2388461069e007c0c981ef001a103c0b48935129634a40bf81852462008c4968eb52a0a022417686b500fa17bc48984350be20c7a03ec92d1fea3d1c16a807d011a27540cc83e314cd023695b9117078d01f6542807d08a60664253408988c2064c1a7836f043e0cdc19f826f02d63d1c16a86791d16463c4338258803f09541b58089002a07bc08f9221037e0334452801f07ed0226044816908c20dac1b6801503de003415d8095011a197c3258d6f022638844a5818512620d44abd8688811b0054230836b06da07bc04581131c42252c0c28a230d9e0d42045cd6f0029022600a80d11add01fe5988cef16a101ee4278d89050101c6a1486df23bd007e717824e802b025c00a8d7d002a106404b8a8a802b0054038801f00f501c60388419293501c600f801500e201ee0678097004603244344071a936005400f8023012e01c406480cf10d101ce6178af70e4e2bca038c071002a025c0f78cf1084a09e408d80ed191e232c228407189f613cc00a809703de33c4238829b0522379408d8f750bbe03b42678277091a402a00fc01f083205a40398097002a01c4067938f07ee14940444071812e4b3400fc00d00e601ecac68015003e01fc0b4809700e202260df80cf0192008c0f78a9d03b603bc424829304ee383442d81fd06dd01ee00f8097037e007c04b842b002a01cc03d8023001a01fc0b4834f03de076c4e5800b29d2543c291852d0a5e5784044860301161cbc5198c2881171bac3818ca3238a04e2044c16903de076c00a8073003e272c04b842b001653a429695e10a5e148ca878a9d1f4e01ec006834f01121cbc51989c918be23a452a8c650b2a57fc35e902b1c2a163c94786568113008c006807f02d207bc375870319464714023811c80f7007c04b81bf002a13cc27d86b102d207bc280800d00fe01cc54e81db00f65634af084d5091a402c650407b82d207bc0ed80ef139613cc27d86b1003e00341a78073012e10aca748a55251a14b436f95e109aa1234805807b0a1e40ac73e407b92a238dc08b4071812e047c00fc471081e1094006801500fe05a404b827903de008c14d8293019e044c71085d900f60da4038832f003e0224038800d002a01fc0b4829b1c4201ec08981ef065e025c2078023019e11c414985d906d2007c04582ed016e10941a7807304f2063c48d86d11eda0442045c471002a0a4c2ec829b0226109404b827903de37d4044c4e100fb4adc118401f89e613ec15b86df0b22)) (q (ReplayFast.packedGroup 6 0x9a299c0151309144609481448a1f1b6436f84168a131ca46f0445991721162282c129210914061e08cce818b187c3aa80c4847708ecaee44ff90fe4a4a19ec33d1c4902e69a980b889eb55dc27944dfa1123ec41848f40855317f415444cf8e421412266c02715f11316297900f045512fe19b8480897712ec1fb8011002632d213dc55104f512f6601800d263102be05788b90879124601d8c692832137c3bd448b89de3992201c1a71b3d03be38880ee803b0074201447180c216ca235c0150921119e0f4801512c911464608e7c82c707e40b1444f83ce1a1a226c22f0979111e2a28860888b4ab49304403801e100a220c1fb205d10fe2c089b0886f09c413a8f5f13b510d69248a84883b169453e4411a13a3ec4748932b21510a8e91582a2847f4224854823f1f61101e2b08cde880b18ec0218a0a840f00c410391a70ee6119c88243ff8a96187c8df89de87f7152c0df43e5841a07dca2a806100ca34a2044c41f05fd012e3e4873300a2111402583fc80e346840448070876b005406d42c9a71e019a0bdc6a7059205ea068c19b01a10e8e39e8f0903510e561da83a3174a2c541ca8b9487471b046af83a3075e2e221dec04526650ede8f180a128610eb622b896b08b10e962a9866e874316e4488439d845614bc94c43939ac6366a1c5c5771c0105ae4ba8aa915561f2c54a409da6de211a013c39302d60ef41cb8c05002a0e2c1a7836d06d225445e78685013a304c0138957205628644128dfa813b30141c9838b06d22f3c342809d07f60e9204ec16b077a0e5c602839307160db44a88369179e255c81583a116da0d3c1ce93d307f2305c04e8c1a874300544de882318350e760b583bd072e0e74602438b87420eda013c38b14ca0e8401343a587162994013c3a52a2e0e940b583bd072e30141c58a650046009a1d0c16b077a0e5c00a89bd180a0e4c1c58a6511164bf41f283a114220e741fd84b926e21a0437b87f916da4a7455a43a187ca05ac1de8397180a255c390838b14ca0e4c97e8673074a00544de888b00462844234864109ce1fe491583a110be0eb45b6821711090e864ab865f02d60ef41cb8015137a301481583a087cb0f946028bcf0d0a0fee1c58a6507264bf432f816b077a0e5c602888b14220e7472785871cf50f960b583bd072e30145e7868507264bf432f83ff1c9e306a1decc0507f60ef41c983e507ff161ca7f902a87f70ef44ab8015137211a450843e597de00544dc83bd12ae05ac0f088f311de0e2c51d8a1125fa139c7d293a12abe17dc2fc86610cce479a1e3c72506c644aa1dec3bd0b0e0e2c532888b0bca30140b58bef03c2169c6b089510cbe0f1a1dec38b14ca0e4c44585e50046217472c43b786420e4a198c01512cd05ae525816b0716299444585e50726352c1c58a650e5a222c2f283b7077a1ba4198829a878f0d8ca9f43bd87162994011886c876f0e4c1c58a6511160edc2f28862876f292c0b5c95714be30141db83b906b22f3c00a896703d21c9451f887710f60ef41c58a3b260a1fe43ff882714b61a0c1e38a5702d617f424f8a1a82d711a427f8725077a189446b85450b1205aa1e3d3050ffe209c3fc87d708d213fc2fd8887088e235c2a283fb02d50ee600a82c112cd0ede602801512ce11a44a8836321bd0e4e95783b7147e0e4c51243b7872e0ea45c54027873a009a1d2c21f11150e765258bef073a2e5c1c58a651116008c1d285e50e5a2174aab43a5874a292c5f7839d138a2e5a1d6c7cb261a49521d2c015074a197c815895714222424486838b14ca222c51d89bd00861bac26b925f25ba17dc2fc854d23ce198497e43a5a056255c00a89bd07434e84508433188c2135c525801506620d3c1d24331875a0cc41d043ad93f6298c525846109ae0d8c1d2c7a314bd0e861d08a1b04963e3ca9943a194c6118452580b712ce34fc2f987ff03ca135c39283ff14bd0cc61068a4b12ce079451f8393144a118426b80b714221cac1ff87fd0ffe1e7c2f98d3f1436085c51b8a630d0a0d6419882bd06310e2e1c5951314950e2e1d88810870f1c4c682836319710d9e004923886a732ec5514351847a0c240a4434d8a96045e1208051022d0d063a991ea867f003402142e78a9e174a171cd1724de47ca061c09f23661d4440e8da301860e9467e42e18dfa237215dcfcf18462ee215bca5d29550abe006841f00cd06ce0d9842c854f30f414841afa5e24952068c4a105c1024e049804301a24d4ca1194fa8127024c14d8563035d0a8632893ca8127024c14d429f8e5a18da11bc1eb125906e6a588e58819b1bb47e584768127106490981af0a4a48548eb94b100161d3c049848901a230f413c87ba8127102422b400b853e002c2ae81ae8017109411b80930dd60a7c06894b100160a4c3e780cd19d630f2066c23701261bac14987cf084a09e436080cc832b10443c1409381260a7a091cb631835024e2ad80230246167c11b80931bfe032c06981eb0136215c2de867b26fe193c32893cb1b3200a40ca824704321daa0cac0cb0046034c2de8d99111a438a049c123034e512c0d286df019602dc2ad80230b3e1b4c11b8293032a06e49bf85bf085a024c1b38b2a8127099418c82a105a20d0c04942a19d4a23da0dcc0b72896065411b82930246069406580d30b3e156c01185410372) (q (ReplayFast.packedGroup 6 0x2e40118739250a15dc020804500ce49e205cc1eb296202e40b59353237a1bac26b8113019606a4344884f0d9e21ba0b5c0b90dd613bc26b94b10226032c00a81a7190605ac55d843682d70364022804119861bac26b827105762ecc46681f302d6178c243858f1d9245cc2d48947091d07ce7a5816b869e48f403140b98dd6135c13781130196005405c80b712160aec585957b1be602a4a358041065e56340f9816a8173044c06580b90b562aec06581130dd6135c05c85ab086f0aec15a40b983d602e2089c113043e1bac1a784d701960aec811411380161244065801500462f6c21388950471032e1908113019609c66b081b88197044c0658015021e17942ed82af038f1cb418f81b10916005401186c1032618fc43a95db0c16381c138852105024c62089c31f019606c424580150d82064c089810f038e29a42908c3d22221d6434f8281066e1f3c3004113863e032c0d8848b09ae0d3c00a86c103260a6c42787590a42462c20c8ec8819700540658045063e0c8408980670dd6122c00a8ec909ae0d3c8678d128227124c0658013063e4aac1908045002a019ca8b40cb89260054190831f0226069c06582c90e5a0054a58826f15fe06e41bc832f001610dc19c40cb89260c8418f8113002a11ac1a7868b0526024c00580cb0916135c01185bd0caa241c34f859e8d17135c18f8df32af60ce43ac91d711b2462a089c31f0642124c00a86eb022611ae0e3846b12260ce2089c5e50e5a330c08945219f723d2429090da89270da419041d783ae124c88b43c18a0605641e087fd0ff21fac3a094970d151c3e0cd84a68e0b0a249114703808604e22e9cb6f1eee166c3968f650c56174a380c01502311bde01c924e885f281c5d8440b8fda109496190991d1e3ebc217855108165404028908c80970284025458b8b1612221cccc0717362e341cc8bc28dd307941e3434d9d9a40541a6916c8dcf00ec8e5820a8dc3079494146d38046023c04185768a1b104c20f83ff0a191b468078a35115e3252365c3a91e811b2633986710fe11426154922d0a111af66358c728b6f1fdc2db41e1941607840ef8992890720cc01884828d5f3b8c4b48fe4867b197c375405380a60cf221bc053086d100e02984028d53014c94c439d80a60e72353c05313b506ce02981b2846f014c11b417780a605da0f7c05303dd0ade02982b68173014c05c468980a61b9a09ec05302791a1e0298a22898f014c263467d80a640b20c0c05303010b5e02982d68cef014c981466f80a62f0232bc053114119560298d288ca7014c96f464b80a638fa320c0531f9918de029894e8c53014c52a462580a6388a30cc0531b9d180e0298e248a0f014c28345fb80a62d9a2bdc0530af517d602989528bbf014c49a45dd80a6243a2e9c0530ca516ce02988128a3b014c3e0442d80a61cfa1c2c0530e010de6029865480b7014c02d432f80a61472147c0530859076e02981da84c3014c6d541fd88d2556a0fdc0531b91041e0298d9e80e701cc1978015015219e4211879b05da156c06b828f001e503c02084fb058a117c083826106f1041e114903321ce3ef407f8e9c80e7014c19780a903f607ac06985bd266a19e418c8651194a55b403982c722ee07f2039c31905da07ec06980a9266a108403685bd03d60a3c00a80b704c216cc042809b082a123431d80290aee4f4cb0080e108e230f426b8f951ede01cc561810726390cbe33c80a9065e329413a432f80a6005405480db12160c641c281eb274e0364020923d0846174c12a822b17d20cbc5788db88ba755b433c85351c0e1cf208bcf191e8a3d3c72581f7022d17460a18f408b83014c4ed8276847f52cc59641499e8242247d883090291007e524801e829342947a0909d047e05247d8401f94162d3400f45b5a2424604594869522f916ce2de92a685f70be417d8f528b533efc14490ea8b3f3b2498a44338e0a10ca010c011004215722ccc043261d165e0ef81e10b2300544de45818ce219cc2a0457780a607ac65f455d8bea22322a6c30b286a43e229fc5af05cd14ee2d394fe87e300342d3804328010eee36e86df1d423a4429d8e9323fe0eec74e8e4b094200f41f887c70efa3a449118e628a7714ec36f8e9d1d22392c0cd86dd1d4214fc1dd8a0a8a7f158c8c881b08a771b7c74e8e911c96066c36e8ea10e5a024c20f84191d3e3a6430f8a6089b32c3458884e709b2282c48e8b0e87770a2473142f780a60cba0fec05b03f90b6e16d836e84bf014c666400386e60bdc2a886cb0b620eec3d487ab0f0a1de412f8003041514de17b943e875b4f4c46183ac87ff182c9e992c6860b0ffc9aa8d4685df0c0c17783051e3512462f281b888db4b9c5a043898786203204ec2610712072c04e430daa6254cc14d4239a1ae424486d86771e9107de2a8854b21d507ce1178ddf2b4d074e20490c6838b08bc4fa8f9482e70c5424840ff8aa220ba029c1d31b2a03fca0b8d0902e6363c2a58cdb00a635b40e98d951b5235ac17e81c503ed074e0fb8d0919b60c542aa80531ada05c40e2c82f1921014e0298d8f02e7107c07f4053869e03fc0e981c500a6505c0b9405383e635ac66d94471b0e07dc11c856f1b2a1a541868645093a014a0f9c1f70a6e11b40f98d948a6f0d3c7aa446da82e03fa1e2c68508d903fe6b883c501fe) (ReplayFast.packedGroup 6 0xbfc2bf8cf52222191a0eac1eb26ca4a1439c93a7250e177435480410f5a01741a5417d800607ac03d80b900b200543719285250e010412f400380f6005416480b9062e4f2c1b4834f116607ac03d82ed01060164360819302fa1cb436f92850e7258042ee83130006499c39e8cad0a5a56343c0860125020eec0ea820f1e323ef47db8fbf092e12d42188c6f0b1e31b2107c20f04720a242d48f511d0e088a11cd0a91e820904111c12b1c25083e0fb820f022d07567dd90a521c2432c018828928ad05f605c8317279622cc0f5807b05da01640c9817d1bfe4d9439c86371d5a000eabd81d504463eec85290e120fe000c8344223aaf608fc1118f191f623ea411c8fac847f3d44855908520de08e624b83731645088e2a8820f1e7a3d040018f3a841f04ac37341d59f7a4374873906b214e09ec840417d80f6016400a8369010607ac05c83172796069436c842d1166330c189834f0ce619c40be957b0e7a03ec0ea417da896008c0be87970daa08fc0eacead0a5a1a420bec4d700fe40c40be8cef041d01ee04180590362135c0f592b91af201ec5428b49165e01d45a2408383aa02e404181f38dc606c20eac0b901061b8c0ea9287250a1ce436941d584ea020a0e6d0851f820bf47a841bd8a060e220dbc5030a0106ae281926282cb140c1df414f8a064cf20a4c5030379045628186f8819b140c404407d811e033403e8b0c821f26345848b1105822c4a07dc0590172008ca6085bf07460a843cb40f581ea3e1c7d940f5807e00ec7a140838106215c05c805903d606b439c9285030a060c0bf86d326f24a1c1a7904126fe0e8cabd808f09b20332041c0830172016442784d703d648bc9a993dd0da622f4575834f06da12040664083802a01640f580f504de02e436f86d901060e142ad81a51986008c07d865106720bac2a08df304da010409e40fb817207ac02c93cb0632023c9bf83a32af62c1c58281b681eb005402c8cc30172135c0f5834f06da0dac9bf950b27960e8cabd80cd856a023e0ea886709863c62041c0b9002a016466181a52896242c36c86df03d6385c1b6836b26fe542c9e583a30106023c0b2825e8107093c3128fcb25ae11dc3144059843e0a6c10f8293002a008c0f5905901a616f410f800b012609e405c86c100b214b429a85c30b7e09942e28e591fb2020c36f81a50caa4dfc14780cd039a00a2066c0fb08ee0a9a041cfd90a5a002c049802303d641642de80b90e7206b42bb817f26fe410442b81d700b61a7c569405b80ba46ec113405980b6008c0f5905901a616f410f80b90ce219cc2a080591bfe1ce40d69601274e15dc82982231119016600a8023017219c433985410106087c4598ddb0016352c0f5905901a616f404982790d821b7c36c850f0af61a7c8888059062e4f2c14880cd0b81016600a8023017219c433985410106087c0058d4b0a1e1a7c88881eb20b2034c2de8655012609e499a83d90632109c02c8ae30cb5020e00580b910ae0db4287824c80b707ac069800b01721c2402d808322ee026c575851d049d020e01181eb20b216f4005808308d615da041c2190106093a02dc0b90e12002c0498531002a008c0f5905901a616f410f805b1f9603d400d80f90caa37fc43993bd06de2f6a07ac0230b7a07ac0c985770052032c07e81270d3e32e423b8f491f72428c187923880b702e4384800b012614c401181eb20b216f48bb85c1035a19f49e5869f0916016c014885b024e0b6c0318faf1e7e45642eb814880b707ac0d6800b01721c2433e869f09ae005401190590b7a076c02d80fb17b632e41a78e84817302e40a781ab09de043c05c80150d82064c0f9811501ea244c65d88cd17521224764841b0a4103d608a801503e6043c05c8cbb119a03d4538823881eb005405c810f01ea06ac0f981151976161c185957b109e069c6f9946b008214b43b5824a86172c4457d898d26ae2c4a0f9c10f171e02e20d5c6eb0e02043c05c85a7299a1cb4a4191fc81eb06ac0f580f5021e02e4005940f299a58042ae41ab81ea07cc0d586ea83e707ac07a93a6835707cc0d580f5299906ae0f580f5021e02e400a91bd0396074493c81ab011e097a0f9c1eb01ea16ecae6926881eb03d408ac10f064103d605c811501ea071e396932081eb045407a845b038e13bc08780150d82064c61e830b21463ee45858c930512330c86c85211226123a07ac4ef0f9e4b5c07a41c78172053e087802301362f6a08ac0b914e2043e21b814f021e0a6c427834f0229043e00a8119029e179408782bb03d607cc585410f8172169c2ed85e5029e005408781c6829f053c21bc36d0171053e21b86eb029e05a432a446b855643c20a7c0e1086e1bac26b814f016e0d3c00a82bb17662334617826b09961b845d04437802a04640a7c14f04eb0054164414f8e5a02e401181b9029e1b92138c01500cd044e98d806281970aac2fd40b98172044c06582bb161505ae2348f98822b06c426b8436817304541a78113019602e400a81eb03e605ac031826fa47a057c02084c6822b044c05c81eb022a07ce9178281257216ec3538274822b044c06580b905760054661816b09ae13bc9c78115119a244c243848f1d91045605c816b271e13bca2c84d70226005406582bb00ce426c79f908b1f3e129408a821d090d05ae08980151216))))) (q (q (q (ReplayFast.packedGroup 6 0x4244651907c8703434c095812d1d3200bc0a5875f0e8e0e0486b890323e60b1c8594381825a104c16d8e9886f7107c86b412d82e2108421490b3212204b47dc8a8f0606428a1b9c1b10069037e77b8197214502e6214835b0ab642cc869849b1f72483c64c822f01be38f415780b921450d6e86d90d32166154c7dc831528e50c46287842285b747cc85f42c7881242fa134c6d705b5097e12f800d0dc61b6c826800301b642247768035032e3cfa12fc6e30e01092623385ff149d056e22793048103072c1bd80812a3904f60668dae80cb056c2ea857905ea08bc0328f3f027a3ebc849941b213504f62bc82f504921754209815b039207040af813d00ca3cfc2d38015084a107c24693d31efa26b432e912482b717542bc82f5038201940e882f7045e107c09bcfaf2116456464c406584d2175487b806504be09a42ea81c90492056c2d3822f05da50a433c83dd0c9a09fc20585eb071a04dc2688b2509bd09fe00183b480cb097c2d282690baa07240e0824902be04f40ad80150b4e0bb403281d103f209843f88a1d19aa3cfc20984250a9a4f4c19a814308c509a62ea815f05da07440e091f71975098611780430815097e2bc82f4845b1c9434e8dbd0a5504c601f8130843300f401d91cc836b1c9438f8c78834b00ec644807682ff010c203411f9a1e2bf43318c4108ca316a07cc07d0d3d036602183a117d6115a06bc0a70842047a057c1b1014f1084052c015014a01143ea841f08324e3c31d80af002a029c05291d706822fa420140af84aa0b1488880d6814f011420f8419014e4acc31d40a7814a107c12a8015014e0ef413c80ab0006102420c80a5008a1f5420f82c5222224ac2da40a7802a008c02280af01b2029c2c58d9325fe5152053c40908320054052841f058a0d5c02287d5014d03660528df6815f029420f8255015d035e7a4909121ae3a6486d827f21a502be00a840908321c1c22b8c3d014a107c0578269212102be37d8707002a102420c8457187a106400a80a5008a1f5420f8be92322149c053826124ea07ac68140a7a71e1bac495835a814b005402280a501b2010c06b841f00d6029c8c88525049e008c1498739250a15dc4a58219058d029e0358045083e46449c78523015e029605380a50bbd02be12783e501ae069c0578aeb045902be06b80d90526069412782ab0bbd01ae1a780450faa107c204841902d20d040019191271e148c29285270c7607ac12f8279052605fc32a84f100d6006c05780f90d3d02be31d911106221eec23c848d063e2ecc5528aa9154e0e440da406b80461e2403580af145105fe0f58003004606b439c860f02fe17c422c86cf063e30f455990d481f30aac114406b8046177412f8029052601ac07c82c686b73e1489091791d8a45f413f918086af32e4b029110858717b423b85b90dd9031e0638bf282c3058416143518ab209521a5cbe905710c16965835b06090d1e01390a68683011406d80d7008654c219dc29301b50b4e9e982d286730e2c6e58e00866308f484d43138efe1e5456693b885b30b7c16c836e86173f0c3b690bc85af180c0c282d6860b261c4e18357136d06462a8828b03210bae11185ee85b71b7414742d584820c12164c2bb286a023a01cc039006600fc71a411b8206154408d95010ef6001c1a042b5894a42e2156c72b10b10a9e2128c8685431b6436f828e84a3169c1284291801a26f213dc46f055e143213ac00d0b3100d602b8a63006a27ec52d8683001a259c5258a5f04f60f8c23081e7078e161c202805714c600d44fd8a5b0d0600344b38a4b14be09ec1f1846514ae335c30592ad0f661fac2308cef27be079c1e3827904ea27a41fc84ad092a296213ac5870d3e18ec31f91010451015e530827b14c6296c341803513f6385435d883f0f72292c13d8189066100d613d8a4b14be00d41dc8a60806b292c13d8a6314b61a0c52f84671aae1c9495687b310721a742a3879f0fd60f8c117861b001a259c2328057146e0dac13a8a25006a296202bc215070215bc7c1805723720ff213dca4b069e298c1ac836306be28dc4fd8a2514be09d600a89670a7629840fe9305004e1fe41a38a352456085c12b9255143509be69386e3008651b2136c8191a8105ce2a3824102e509a686b82431d3105de967855b0e5a05dc9974267a32a0892126d0911d323d24859835121a504260849484849710fc16a423f957a2be20eac00d0bca075406d423998362f841ac8c588447000c06d420f8ef2147c39d41f38bb20a4c99941838062561a087c0fb04d103062ec92d88173434c7a493730d9a347a041c2ad166101f620b822880f7171c7e04059853a03043cb400380f6000c02c80b9002a01f4041936719864de2041c07b03d6000c02c80b9002a4dfc39e86b3030606b436f8cc32a162f74137896b06760a3a03ec07b0006016405c93cb03e60754001808300b2043c396957b24362aec03e410f83aa000c0418059002a023cabd8abb021d07ce9bf873c83ab000c02c80b90dc607549c781eb250a1ce40d6894b030a05fc9bc904128b2075c04791a304ce2ef20eac1f30171060636b86dd02ee19ba0bec5850f1903ee78c8f5105123d02001c07b017219cc33882ed0106016400a81eb00060c640be81d50dbe1b64a2581a504de10b419c80fb030237cc0208be902a2) (ReplayFast.packedGroup 6 0x6d40e5838d29720b741b7417d82ee09bc0ec85a70c36156c158834f289203d4831817d1f663d0c83d906d21763a4c3ec9029227627046288adb0e361b0c3b985ad036e0c4a0bec1f11f820b9c2d785b11f6e3c147d4417780460ac40be872d0006003401182b10cbe135c15a8425017247240bb8651011e0e6c5d9834f0bfe54fc1358ba108ca2e6215ac2b1084a218a158c01104e10a0e19082e48497108c90e40e5a65a2d02071c0e301ca1cd20bad0ed056a3d3a014cd6100461674141829b052654c414282d302ea1704306802882eb14d444282e90c82006c19940298b820e049de82b905be287401481cb02ea135427b824a850b0b741aa838085070aec7648b0d178634b435c427d814e10aa13dcbb317f22ecc6088c3484df023c0ec82ba84d319b4343423b814e0bfa111c679058e2aec84d421d869a4622100c00d0445041e2e7851f07e503be07781068303149c0c041d184de32520e4c00f0d5907162d383fe83830a1c29b41b58df610ca0d9c0330475014e0e48052812f148c04b41838e5206d201fc03f030506362d3827a81230744048401d803600720c5cebb031502d605a88c282c7058c90b41338a92382a037c06f06cd04ae142818c81870a0c0614113aade13aa083c2b10ca502ce0118392812f14bc5c340918382041a02ec2cf0689010e05980430852025c2108415084e05c409595d5012202140d981c500ba3b248ae848d063a044a02ec69f1976017418e931b04ce087202eccbb06fe1234099826900ba008c1b18b5b04021af2134c023173624a4100c2d1113906ce65d8adb03664c6c2468ec9026e137434a84da836732ec099848d063a018c8ae8aa4816710a404b8421082a109c0b88043025605b40b38cbb01663e548ea820122f502ce65d80850122025c0598161234902ce011833510364f4c133831d05a256b4059413386fe32ec764847300bb3cfc84594732125010e2148043084e017400a869f222204aa021c00d00ba157c021813307910176134855f00ba05c40d9867a84d301742af81710366016416586dd0dae09a418c83430c3106ce0fc852f0456060629a86511f1104ce01181810dae000c36e855f084e105404b804301b61a7c21a8eef026619c40d987031bda3b54542864904f906ce01188748267157c9bf867b03660f3c09986510c1a3692165c679098a19d2148d5651dd9068e46f8d210376068c3fd426f8d1e1b4212ec7ff0fd108fe1a783e280cf004403341c795ae1bf43968ac715f208fc8c183e3192a21020bcc4190171047e20f80d78022106405c863b01ae108412a838481af106406b405980b2446a08cd0250595040620f80110c7501f64d98be108d22f8a008c4190021015e35181b100ad004603e8101002209bc21080a702f20c941b94011823201f40808043083e186c05c85610842029c20483f70022047c30584570c7e1cb4203411f82021c4c6f19319038e02ec08180351d46000c08f41c79dea38e477d8ef31dfe03c42a38d17237234da08cc07d0202046203ec07d0ac2087c2f78ded0006035c4ca80db050101f603e82750c360bf403e856104ba071c1d0919105010976006861b05fa274c4e6825d052101f6006807d13a60cfc203841f0c360bf4006897d01721a7c2248d05139a09760f483d30f6e2004a3e89c680fb00344be872d0ac2107c2d1869f2bb6097403e43a18ac24f3400883f6811310a404443918ac6328a1c5c42701710c0e18483031e810e2633f92f924b10e1616291108703166c7b3403980721e64735802d1dbd00de1c08f0f006e3fc21c0c03f0c2102ce45c802901661e0a1bdc00d0b0e169c1c3953f0e2502ce05981da86b7469457e430b800600d217ecb47001a2652179c7250e422ce216dc2bb0616043c75386c71f824d1485d42c7908a386a0c8c2fd1c9505362d490a882970c7c462412d84f245fc2d540df9e823d8418482f31f8d02e67a480b9029604ac1178fb9025a12ec864814d21b6193c693944b21b23bdc06f8190829b3ee418a841f08120532096cf491f7204ac11790b3025a483c166877b0f8a0b1c8ec90da858f42cc095822f059a1ddc40e80b90296193c693956d21b2428c36082891a86325c864414b825608bc0a590b3238214a4515414b883e1024163412b825a107c859814b01723d248e084a521b6193c2ad812a825b0b1c0968fb91e9202e4246907d05fa4cdc2048646858f14a40a6c12d1d32435c7dc88330ef61d2c018933705b5052e7a480b9025a3a64017814d0ec23ee416391ad029604a4246907c858f04b416385630ab614a440542c7817205343b0812d1d3200bc1c2814b049b049c1ee414d8f861de40968e991f72053486d824d0ac60e14419837a849b29ac859414d9f721f0c3bc812d1d3200bc6349337083e0f9c859412ba85219d4693886303dd02e6869812d1d3202e486d86451f7200c42aa8f49235a04ac24e824d0ee61dec3bc87df0ec6203c242814d209212cc0c984e30d8213e486a424d9e923ee405c90db025a31a499b841f06b502e67a4812d1d323ee401880b9258a4244126841f21ae017c3bd874b23e60b1a05cc0b921a604b47a4849b025642cc2b1841f2322328c86b90a301be219c7dc93371c2502e6096838107123d2499b841f01710e261c0812d25890e067a4920f07010e167dc8cab05fa)) (q (ReplayFast.packedGroup 6 0x8bc4908925006a0ea41e687b30f5e1e7c3d38c4b01360dac5ef868502a6044c09f818f02422ff4a0482bf04223a341be825b0e690486055834f182a02b40f28ba9006a0ea41e687b30f3e063c0998120831f0024055836b17be0d3c15e93a518850486805812082670024055836b17be063c23a4121982a2ea41d486790601044e60a8ba90d9600d2056c015138d02ae033800902422dcc05580ad18920fc49988842815b305405580ad02261edc4008c47002a4c144e340ab80ce00240908b73002a271c04d8c15043e09e41178133189206dc9329097186e4ea430b80fd00ca065493c87e1015609820dbcc15002a271c0f2800900ce087c0998c492ace1ecc3cf812116e6026c2c38253041a085c5ef82151885048660a8121002a271c0f2800900ce087c0998c492ace1ed441385fd0e5206dc8678626836f00544e3800900ce087c0908133189217f460a81e52ace1ebc915884d02bb083404d9390826709e4117861b0b4e047c84b90992116146c09941218012026c60a8067015a044c3db87af100248ac090827504a211bc10680eb186d04866238015138e4c146244113a5e6311a056c00901363054033892317b600d401383a907622ea462681d11085019e0898015219e30546218c4b015a00242d38015022611845a080671086057c04d927904a2311c57e8ee90d56182c08c8121053d019e00a89c703ca02b400480671752044c68687b30f3e026c128820d042a2f7c35a80db24b502b6004806706da2ea2033c01502261184004815d1892169c05680670c7502b60568c47001205746248c1516820e9c97987b30f3e026c0f5825115d608346218bdf10860852056cb41002a30541d38c4701b611b40568fa309f63c2a056c11302ba312439680ac82bb0054089861b219d051623780b8822730545a08771000631341d78cdc810313ec08c8e9c801300246238c1502260f8a004c009010202b6230800d15fa182c8e4818d0c7d020600486ff001a1cb46238c1502262b4c1f18afd08c2007447480810c761a7c021806712aa099a004cc150226312c3928015138e07941ea87b71002311c8679484800b1d94002803d0a22002424d907f007a1d942888005028a049c00484a507ba421a004c03d0eca05140938005093605743be80ad03b206dc00484bf07ba076a0d1c3170cf100260db81d9015a00f43b28145024e0024002849b02ba1df43a681dd0ab622dc0d141dd8eca02b43be800502ba126c0ec81b7194612340edc3e91d8e3c9c3e8823d059906de056803d0eca051409383dd03b202b40db803d0eca0514093800509361df43a181dd0902076a0d1c2cd0345077632883e9064607740f081ed059a330419683170a8639f414488a683db39bc7d08d3920190786048855b19460bfa0eec33703b73eec1668e9b047a424a0ecc48d036e1d94002849b0efa3eec0ec8043085205c48948ca9230907666608289085205c48868ca9228502b60db8765000a12943be83e9015a010c877848d046a33041449292815b1df43b28005094a02b46608fc2815b1d9400284a51f861df43b28005036e129416680ad094a0b341988ea2815b09e44eb80ad0af201fc856926d051243ba0dbc03d0eca0014252851107d206dc82a9086836f1df411782cd036e1d944388004836f00f43b2824d0289068e01e807707ba39ba0aec4a1000904d627481a282272b4c1b18c4a81f756bc66094071ef503566e2811309e102462ad81ef0495004e20f80b90102004c8d2864f03ad01f642082390b4e2d8c9e4835900f9020600a8587138e312c62190cf0d06169c56986e91829004e20993d3002a008c20f8429234a075c2ad867b07ba55b4246809122a23b541768013026a000c80581c317d219dc13891690101031e0118c870b42003420f8afd01aa46940639449065e0e02063c0d50c9e4692040c02720c500a6157807f0536020406385a7001a109420f84130cf202e40149301038a0f941ad4029818e19e40b78413083e05c42d3836f02be1094643807f001a008c46e8029050a4802040c42500fe0abc063808123ea4d0c08c84fb068d020620989e9083e0034011807f055e0a4c1328381053647d42ce860d1ebe169c06984c901f6471c884808105b20b8207dc2ab0caa4bfc11b80d58172075c57e40c7884a0abc2c380c680ff10942c3807f055e031e0bb81dc80ff169c137817101f603541a7800d0b0e0abc2cd80450ed206dc0f0807f06d21034113853d0eba2834063890102ba49740f68b0281f7166c2d380d50b0e00341a78003055e011413781b706d2089c20f817102fa0c7c2468ec901f506de5848bb3131a0b1c8ee40fb85b62d5a06ac42501720abc209804513d212f2022c00d04f2213cabd804528d61cf43068f5f084a03ec1c181b7055624f40ed81eb01a906deabd884f04f2011401181b7070103eeabd884f04f2011439e946b0c1a003431e919f01b50116abd884f04f2169c00686070b86171410081d904d61754147863d089211c413780fb04f2036c6f98193233e19540228b2120f24274853812907d90a3e2d3800d0c6a0a3c4858d5883b309e4427957b0402076429685a7001a09bc4858df31b3a01040229055189a0fac35c426b84f2213c100957b04f2213c0db85a7054e2374ab6831e836f008c2d3852f0a6a149ca35873d238e) (q (ReplayFast.packedGroup 6 0x2202142c02310c90a0e00a9454850300549e44277802a26ba13ac01512e509c600a897c84df00544af426b802a25ea133c015132d098600a899e84bf00544cd425d802a264a12dc0151339094e00a899084a300544bc424d802a262a125c015134108e600a89ea844f00544f24219802a260210ac01513c1084600a89cc840300544e841fb802a260a0fcc015136907be00a899883db00544d341df802a25820eac01512e1070e00a896c837300544f741ab802a273a0d4c01508ed049e00a8994821f00544f640af85623f0485d810f21cd003e00780a721f9003e08f80af006a19e42b187d5001e029c0099415069e0db44e482cb08a1043e158810f21de29ac3e1880f05da155c26b807121560e94824819b01a2190c87084ed024e12cc247410f94d61f1c3b282ed0aae1db41588317021e06a4144850501a106a683c812928f5065602a8ad8831b10840c682d51d21063606c84211d6e040c0c69375081244e20c6c0d9016e213a07cc0f90012358407c8181801206e207cc0090026008c4328e58801b03e4009800c81f300340048d60801b060410080f900120fc41978003001a340c39692c102fa13cc004800d061a54c4149837129a609dc25f95768303124410040f980121cb49608003001a51540c08009220e03e20c0c009001a02dc0be84d70e5a4b04619805508c22b5c29c897c82ff0d741af8ada82fb00243758dff002639620b1c83d0d3505460af80e324f1051633181808283152c2a28fe682770024a00411582fa391a06cc009002a036207ec0091cb1038e214842700a9036e004901e811310a402a4069881a2a2202ac0090c75010e004930e806f00242f7401f828204ec071401781fa1b24190401181ce04540d58793064e2132004c009056200442148089032a49e2008c1450022005a004c011001218ac0a2801788c201a4215809b03d900260a28461001247f4396800d003e1c4c2d3821f05620bc427d81191fa1002600f8145001a0ac40218009058a32e2004c21f00aa20c4a36803705621564317841f1eee022400b85f50452006c00981df001213ec2ca4055828a087c00f8461001a008c15885e10e5a176c31f841f070202240b185d306f252d41c3825f0a3100de10f800d01b6051423080230562072c0e180370e5a015431f91fd0b36022447a82b680ab0ac400f8f75028a01a4006862b0c121834a7580550bc20514230806907ee026c2154037843e20c400f8f75001a036c0a28069056200dc02ac0430386072c230800d0c360d5c0a8867d05560e1c846905f211e496c02a4037828a087c00f84611eea072c00680db00d2186c11785a70b4613ec269891f002200da00fc21f028a1184034800d0c16581422e83ad031a18fc0e581c30b461cb40bf842b03da0e3c0f7822f0352007c140909d0b8e3ec20a2c14503a900de01b81fa83ab0e2c0bc80b903aa0ac431882548067439485b8e9d006607e20fdd0e503f3430c2b690b683ab02e431882b1058a087c54280b90c620ac4162800d12fa02e431882b1058a2b5c0fc82ed017218c415882c5043e2b4431882b1058a0bfc00681d52492000c41882f524f107560f383df26ee07542f9825d15b907e605c863105620b141a982b1017218cc31682ff0b66141c9dd4069856201a420a8409251a0bfa034c415043e01a4a3684010812104c20782b103f62e140fc80fd112507ee158861483f30ac420482ff0826103c10f8b850f024e8c162831b06a501a601182b10bc21cb42ed840903f2182c20a82ff00d224fc46d81fa83f31024158928d082a0bfa0f7c7dd1bb907b6021842a81b3118461e840901b106d61ca81b50719037e06f82ef1e7e0c3c17c8fc483c313fc7a041df8dfa192a0eec01304a9076e37a8716836f179cabf41a1a57e2d120c0c68307a105f677282411e2d05de39482f3167505262a291bf034103fe12a8ada81ab039c45440c7807e082a04bc413075902460a487910551022e7599047229203fc7f1407d83ca07a44cd40579d962cea022c2191e3d004e00a80130b4e06dc32f8587008a4f2434d883f0f72048c8ee92ad139901161a780230026169c0db8413084a156c61e807d03023d648a84013836e109402b8045002a004c1c34045802a011402b81b7084a197c04580131879022e214841f084a161c28682ff0e263414032837b23ba49e423389cc80af01140db84250cbe161c26b80910a1a003438983870aea47746824045883e161c02b82b10852104c212855b00fe05dc022829302fa07142ec80d5056206dc21280c680af0ac40db8413084a156c90e85730122562402b808b062e025c0ecc0151879025e9e980970c26572c8ba8739067506de21280b883333b24055400b8b4a1094005831f0ab252c447e800b002a1b3c46680b8801715640cc852700163684141829b106a0ba40d6c0151a05066600a85592a9e07e42928527083a4c0414d83e50dd506562bc85a705e9063e90088dc82a7077c9a3414f83d606140d6413f85620a5a099c14f0f5d04862ca80aa82273c641208f4e815b257c4c184e9131102ae055800906da019c10f811316e602b4aa78198815b0024055836b17be0d3c60a80ad03ca0f343d9879f02262dcc5d48067043e063caa79079057e2ff2089c11300061cc4a4895b6822702b40738ba9182a0794055834f0012) (ReplayFast.packedGroup 6 0x2cbc00f80bb0211027660f80ab183a164460d814b158e163c9d081611889007e1178b2f00da306c60e87270b22052c484890d183e04bc6108135006a02ec05584e7017a007c04e4135983616440f58c1715d64c143418bd50ffa05643f584af08f2247460c83e1015504be60f806d0b22306c0a581e71212173409a803503d6305c57593050d0641d43788bd50ffa1ffc2fb85f902b21fac41384b1095e49dc028858d015611f41ed4123983a17f42c880e718361c9c09181e712122434a0e80671caa49cc9ab80bd0ff24d042a2922b0f4e4954426856f0187013c2d8809f005a01dc39a87450e921e1440380c302f604ba0adc123071503e607c815a82c31644a4287ff104e2b1c3608909121a30742c784cf02d64e842fb85f90cce19843b791e70f8a09e40018179006a0ed427380bb236220ec778415b8b222e5c1b086691836079c60b9545029736dc00e82da8293306c60b859103ce2e5c484890d183e19a40a48c13003a307409193052a8a1fec04c876702be49e401a83d717de127c0808b6c829316442328443182e079c5cb8669290a55143fe87fb01321f8c3b3815f24f200d41eb814309ce2fbc254847b087655d460c413985be007425e40d385a22d12023c0d3008d04b630d8176823b002414d411b80120baa005c55b0015045600c81c8822700247e5410f801218e2086c0092691042e0049106820339540ad40f79a5e07ca065c0cb0451039617682c880b7016c11440d18466081a05fc54f01a1024e1208482811715448f2820f25c101ae001831f091a0db41b48053069e02ac0458c1b012601ac22a409395b62ac413594db159d022e02980ab0116024c18f848d06da0d3c677806b08aa2b6c577821b15e901ae035805308320152049c0ab063e123426b81b1014e1652045c31f057a0da41a7808b19de135c0a781ce8117089c11c810f03f22e4c3ce93a480d70db4176805303260c7c246806b04f2024c01b86bf1d922b4c9648453094e044a035c08b00060c7c246836d00a600dc0358ec915a60394744408b80062e72029c08b00a6004c20f905b084a02e400e82e080a7022c1b682ed0006004c0c9872f017e014c0b88425083e02e475d905b055e15f43ec40bf81160da41b680be818b06a405c40bf884a02e48ca81d88117004c04586cf084a02e405f82d28117004c20f808a80a70db41b481eb00a6180c16b81cb129502fe014805481230f0c194832b012102f62349609021502d62cb8467036a0922050caeb1609019e234810c806f087c01b80670006087c1da80a1016a0c2c05584e7254a3be405d8590816b0284001821f076a0024489806705620b4477c84e10d62509409c92110522070a050c00902c1019e001821f00120ac42e48b471416019c12f81e305be02e49398425084e103c12682c306a20b145424067800602842e4821f00122d1c23493050ffe209c31180b9081e109c20c8a0b0562058405a84e700cd02d674e9095216e430c02882430a920092050c21f168902760cf81bb0995025e41a9216803b11bc00e40938562029c14d408988c233fa00ec0550112007403f408b891a0662044c5a70a19007608e801d00aa104c0e2401d8112040417f805500124c3c305801d082658149e984131a4a03dc00985a10b36002404584fb098243f406980b50525022e0e587390232024c9c6802713f2022a049c1cb1d56052c14791e880570a0c980400f884a025a003c0a7083e001c77d80d9014e107c2048563282a001c0158ed1001e024c9508e411c6a03c46eb40939dba187c360884f0097090469d9355029100ae65e8ed11dca3b647888f171c8e3c3408a830f1b0620ca003c563282a029c06c804b000e4a8474880931cb5001e04e804b08120364081802b048206342a582872a024dd400380bd1f010276025841f014e03648548f931a9a024e0cb809c8097158ca0a841f014e03641f4865f0156012c8548d4d012600d43578197033a391408d84ab020608f43f281630401012e230800f0d82107c06c861f0096040c16a81ab1f620a7c1468591050a03141d481ec8097187c2a2800f0d82158ca0a80a701b24a8474880930a2e00d440f81970efa3924a2e81c105da4f14726402b881203647fe81030faa00aca258fb1025a309c80180a1009602fa096c461081203647d8812d184e027601a8093801e1024049935305be349425e40598026003417686730ce20c5ca25836d06d205c40018283035a0ed41ee82f500b208943c08d59013a09f415084610352110c1da827905623fd427e84cd03ae045c046870f08a50bd600181ad07ba0db4a2583170026003434f82a715a6133427a81d683874a4463941b583ca070a022d545078a2f6201fc131007e011203dc07b217501f67258f2f07f63d3a011c0230369005600a807c8297008c0a54123802a048a179c0151bb90bae00a82ea815b005405642f180461602124c015049101ae00a806a85df00541a042c3802a0b0a0b0c01502c107ce00a81f285d3008c2bb42e7802a0e1a172c01507c90b8600a8afc85bf00543ac42dd802a2d4a16dc01516c5073e00a81ce85b3005433b42d3802a2332168c01524890b3600a83048597005432b42c780462f6a15fc01512150ae600a8ee6856f00544c742b5802a32e2157c01523a90a9e00a9110852f0054679428f8046)))) (q (q (ReplayFast.packedGroup 6 0x1dd405c87330e961cdc6bf81d2803b3f040068f51062a07341c890ee801b3d4400c8ea121323f04184801d21d6017c04990c7081200640068ea0803b0064750801321de4ffc0288413218d00667a8842102e210a484c90eb00321f1c7e0877d00bd006685d8f51007a4764877801321d63e341f7400d8ef61f1466590ba80130c3c85540018002002403f8009069e0154230800d0032316400e821100022d14004834f1876007c089801718b607941d78c4f028a02aa00fc2110d3e083402a846116ee03ac3c8922b0eb61ebc00f803501a6054a00fc009168a0d3c0018c5b096e005a00cc02115ae01542308009069e00361f180168003000408e4009801a008c0148279084a007c0008009004a18343038033003209ca014c00d084a008c000802100120b1414d8a84804b008c00684610042043c16281c68047109c006c0550852007405c802105ce007c08f801d01724a34170842b00264572000c001084e0154214800180021094015800100a6008c05280010026007405c800d09f60b8418f848d0b29008e0158029000100167e08fb10d8e3f0a000c02b00460da40068021000200146e284fb0bbe01ac2118dd90d3d00160068005256e0002002c4d70232053c4934001803a00e4015802306d20bb400680210012186c15a80b9081e000401280311cea39b472485451a2e205c053892b1cd639c467680048063008400e82b50172103c006861b0a9600c401d804d0fee1dd439b892b1a2e164c7618e810ace0b9411540318a96002430d8e531cb6345c144935513810096000803900123b3c7398289014e380a000c021003a0ad405c840f007200ac0118009000200c47fd80510086029c0128ff280630bb40068021001200c402491f30e8e1dd42db820304120c5c13c8d11298e0a5cadc833880933dfc8b782890aa20694a79806f0326066c27d916a8003008400e82b50172103c015802315b600e41b482ed069e002430d80630062152c04987f7009a1dec3ba87630e961cdc03b80790b2601242b3856b045641447998289000201bc02585970762353c565406380c6029c01f40638042007415a80b9081e00ac0118369001a002430d80631ffa15143468f9d00f6148c2b38593102a1f14b0a91911fd501ee11582e512563fe2031c0090c3647cc3a688171a2e010e0538ff480730084004861b1d2242a47a08141005e00747ff82b50172103c01c82e31fb900e67ff80210046007415a80b9081e3a4485482ed0126427a011c023076a09e4010805500720034207811909f6087495b866a8047029c01581690072008c2ef8655030a08dc0904023801a00ac0b4801d00aa010c053803903961ce426b8063243e14d429685d908c2003407b933f0045018e0158055001a1ce427884d7039605a400e80210086064c053846102de00e4085813b1b6a12340c780ef0e3234f41cc827b073e142c40287b900c62e5cad98a9e80c719a417d90868047002414985652af6008c0d04043929610e439c957509e100e6006867880670084043402b804200e49458043014e0bfc01580210072029c17f8fa72516010c006861b09f604640409095113e00ca021c02102a207ac301823a8073003401c86790c1a00845f48cbb172e018c98982c717ee50cc5ad804280c700e40068679004232ec5cb822301b6018c5ad8955207e010e22f8802807300345f492d900e60c82010cb8f00420034117803902320ed417784fb04f24b4201cc0430042003401c92850e72064c117836d06d607ac33c82690832062a01cc16906d60db401085a701c6093c1728043003a00241a7810b08c2195416582ab013a4f5cabd80e504b10086010801d01c6534c1a7804308c2002401c85d90b56382201cc009109e169c06080170042007407194d3069e026401c80091fea043438c811300861184117861b167e049c5a2807b169603a437091f9018a0edc7db4021803a038c04c80390182183411780090c3609e4010829504ca10f403d80c51f6614fc7db40c58b8e3bc463390b08183010c20c80c1171e0d3c0218461001245a400e85d9027e3822060c043081e2e3c2d380c101fa005c0be81810156135c0018035069e0a1481183a90ba1030630d85a701c608bc060861b0b4e038c085822f21fa00cc97f8926818313ec08c803280af2cf4332805681772d2c4638b7c813f0a64748409d80120a4a04cc4190085022e84584211d1d013e36283150946022a022c255058a065200fc11f05fd005e60b8c1f008a1ff441c8c1b002e007460985910e464ca4055801f158e079c34180f9184231146a782430d2d01162c88c1b0296521460f401f845e005c00e8c130b22306c0a58909121a02ac60f8c170e46521434193290ffa1fe43ff87eb245617cc9bb802d003e2db490580eb013e013c23f8734803f307c60b86830b22306c0a594850156005c05c840f0832026c2d3822f003a304c074861b03ce183408580fd027630841228d2b1a9e00cc5ea809909e2370c06083c0802f164460d814b018a306c2c8814b183a1c9c0f385130ffa20e40558c1f013a007c00b834f06d60db40228669172d007e60f8c170d06306c2c8814b183a1c9c0f385130ff2048c5b68c21188a09145f681db0c3a4a7c0b28b2f27322fba00bc09d183e02ac0ad812316da30742c88c1b029604d40a48035002e) (ReplayFast.packedGroup 6 0x97412f825b114607ba02bc07b00ae0eac04e4057983611a402b409da5c6234c5a2405798362cec0f38056811b024404d800f1416023404f8299013a005c017801f0bfa003c69187af245600dc00485cb014a21340df8fb0814b00dc12f928923f2427420f9198813b007c0078261167a1ca45058b5f08d202ea046c00f0122007c017836d011a2cf413087290ed22d7c23492511002009a046c017001e282c017801f012202ac1b68d230f5e48ac1d8809b0bfa4a8c12f8b5d109a4e4c0464091801e2a12045c469119e009a025c0e70bfa494492f80d50ff215142c4922b0f4e012c92a402f802e022c017408d8e52348c1d886630f661ec441c88210d2e1bcc0a3402f96f60064017835f16ee0b04125408b811a022cb0d8a98811b022c54c809b01162a641b681dc805b07a401b868506b2355c0168cee811708bc01780170496079454c8b7708d22dec2c78363248e2dd2042c0d1012501ee3d0807b055a30c203ccadb002e05fc1f18edb0cd2025203ac07500a501de24680628087005c0bf80430031002e1b4900f05260454131826501664c2c3d6800b08820fd40db4043800e0d3c00786b5058e1e3a005c00b008501d68c3806680e306bc982406d8cd2355a033c31901be0062031c31d060e0062030c31f0031017e11a8c2303c1014e65d80418642006201ac35f0581006600c80aa805b135c19e40278bfa1e44415884d02ba189a00cc00f16162ebc0138b97006a00643d1834f0057001c1634027804e2e5c5d780350056077c0168a17003207a497588050f7206241a7801917662d6c1ac89f300a6287a01ac027006a000c559402d975e017c2728027005600645cb804101ce07a42fe933900ce493493980bd0ff200b42a2922b02564952020c04103bd017e015802700322ebc5cb81e90f464bb40f68011a5d61fe491588010bfa39e430287270f9603549a09255109a00b43c5837506ee06f4008869306ca1e9469c402797662ebc5cb92e906c22e5c02f8baf03c600ac00c84e725d620143dc819300c2018c01392f280c70d3c5cb8063134614ca031c02b00322ebc01b81fd072e014caa78b7e80c3003c8f74027804e07b446888d502022d9202fcbaf00be4ba45cb405f86b22e5a029c21719f602e2022c7290bfa055c42682430d4901060018276802317f407383c30122004200fc00f010d001e1c58037000e0a6c0078138800f109c05c817100c2110c0038041016e1084214806d0092059c04d808502da0b6402a82e9002e014c07083630cb2482407a810501ba022a007c01f001e02e401b8009029a187c02680452af6213c13c80a905e501360b88004801f107c00982bb003e02e401b957b04f2003c02f905b05c1007e01b884f04f209fc01b884f04f2002403884d7084e109400f8063009a49f403a8079294e01da038c037109e09e4abd829708c21094213807100e619e4652816f02d2068c176873d1c1a4e9c46583dd123e0232038c2bb234a01c45e18c75185a08fc19040999b5a110c006405193b2136a027c13325f1012e06182a88073114c25092b6804b001412a4007843e046a002c2b1001202e400380250072398c7d98fbf0262187c0d98f97000a012c1179235011d012e7df804f1f65001601c80b9056200240038fb31f7e187c098924f0f7e1cdc025844719ce14542b5856900a2197c00240518e36341c1588009069e1a6441b80cd0d863ec2025c025007202e41588009000e3ecc7318fbf0c3e06cc7cb85830262493c3de8795045e113491a8fa706460444a7c8fbb251a360480292370886171406e81031dba51347de81071f8605bc17b4039800e0ac4004803f0072014402582890821012e15880090172187c7fa834f04161dec3ba87c50e6e493c7498d7508a6012c28a8d5b0e3615ac2b4909d0d861b1c09e40518072009400380510132171c117869f048248d422540999e860c3c84e40518562002405c8039000e00fc14481ff213a013e17682b10012187c22386c10cf20aea01cc007007e0ac400490b91e9e493c3e3877d0e0a42a2012c42b000f02e400380b908120ac400480a7004a3a7c71c92a11d2a3a8c055826d009e392c74b849d09763a6a012c2b1081217a405380b900723b7477d8ef301e23bfc76980251292542201cc0b9020601447df80250071014605c81030bd2002414582d5218a46ac0288e5e809f392c74e8e63009e38e204acacb15de4f7c0fd408980c202e2000c0010111024e0008ad8810f00045a3408180020e2203fc001076501ee000818280f300042174077800203b2037c00105b90196000844480c7000494f40618002076202fc001174d015600082a680a70004617404d80020492024c0010501010e0008e3c807b0004539403b800206e201cc001035500ce0008c768063000453c402f80022de2015c001176100a61588ff50d3e503474981bf2051009606c80238c3e0022010c2c501fd007e000827904fe025200ec0131975006600082d2801b00040d44009801243ac7e0801d002643bc85d8f51268a213c00080191d420074006800921d6004c87790bb1ea20d3c7e08d0b046640dc032934504f208bc0678a45210a256449e818700c24f6c32a80ae80133d447e08009003a42ec7e080191d0e2a3a00ec0191f82107c74481f721d63d44750802f003a1fdc20c87730ef6)) (q (ReplayFast.packedGroup 6 0x8bc2098425002a02e402884bc800b002c03b80048017001420f821f00261adc030848d003e011ca39804a800b0014005800d069e385a005c00b000a087c02a8017008600441b1869f041a001c149889904ae0f2c00d85fd054a1e444008021042a075444b8238804300441b180490089006e01880ab007600cc44b80e705461fe2005c005069e002c70b800c8017087c00280550086001c0178293069e0b14010829b007a0104016800b00e5001601580050033006c0264005805601340158005084e106401f821f1fea103c00181eb0326012c02380190eae1a7c055801f094a00e401482930622014c17b8057009d001602680050037026c117840f083200fc00cc001006a009c8f987450e660262002c04d000a006c0234005805608c417780ab003200140eb81ad07b9006682a8060800b001400c402faa9e00ba008c29d0021005614e801480170064005802e80b30bb40414057853a016c00c4055a9fe0062029c2ed0cf101469e9802e800300047df404f855600ba025c0011f65011e0008f18807b00047d840358002398a015c0011f5d00a60008fc2804f00047da4025842e00ba00fc0011f75006e00b80b500ca11841f180790156050c01e86a114e900360bf8016801301bc377400580b213ea000c037000a000403340058036009401480090aa2003c00d801f0002001c00c831f00261a7c0888fff000a009c20c812908a6031c05f877b256e1f142078311001a1bdc31080f1057e08a2014c0090036007c0008007004a006414d82932a620c7c053805900261a7c0888fff004e114c09480bf256e0b9427d8423008e069c0654027800e03ca00dc01b003e006400b8adb069e000418f865f012a01541f140258576004c0008007004a04441208190803f007c003800103ba018a00fc36d003d009600086cf002639da00fc0190037023c000c001083e035c0008007083e10640024001800e003c0008019003e0ac40138013003608bc34f8fff246a0c3c08b401b803e0ac401380131fea19440008019003600a40c3867a8037006c00f82b10002009c009800726d6480c00c8007001e0094015830f081e045a015c00f03ea47b2013c0010576006200fc0530002003c02740018002006c209842527a60222000c00700020bb400781f108a5000600d801f004e10942098000804f0bb4007802b062e0ac435b82050ef61f143b9877f0036007c1238007007e0a742098035004d00ae02b801fa9fe006c003801f05620da418b816f00d6012c03f82932a9e00ac15582830739012e18b804a8057007c18b800706d20ac400782ed01f61dcc3bf801b053a553ca22805d062e0bb4028401fa9fe0bb40078007006e00ac00f848d0f1e04da00fc00f04ea024c00b82cf12aa2a045468a0b072e007a015c01b29fe0c84328805f00d200ac14d954f035a01d2034c321044200dc14d829304ca0bc4039405f800e2fa40078b2d06960acc2af957f0e1a01cc55a829b117a01a2000c001017100b600b8aaf10fa00b44ff405d9e6212641098e50803701c400c807700e2006402e82b10012154400d805f0053003c0038029061e01f2014c00f000e3a440df9026803701c400c8077001e01b4038801900ba001c15d802928ca006c25f406d80e2006402e800700da017c127807780260aea02fc019148e0cdc06493c500bd01b6007822f00e20064a06806d061e3d0a038c071000e017415883170d6e0bb400780c70ef61f1401f8077012e109420980b9006a1f6474990af010a40a203bc05d062e0bb482a8051801e001c3b692c900a23d0c0b990b880e30db402e406d801e419202ec00f00ba013c029c01300a5017602e800700a6004c162801080bb001c12a805780260c82027c00700320c0c79f830f1105012e007848d016100d69278008804f42bc2b89028803f07f400b40118126005c008804304e20b0456b4011802a087c008802f15ae005c049801f03fa02b4355401f81260ae4149825700e1004656d80170126005410f802f000602d400f846100962b5c1f180352ab62ae40088003002e0ea4149801904ae009a025cadb002e07ec13782192b8254ac79a82cd0032074412840278126005c39480712786495455b922b03a21ebc4ff92e2803f015405c4015801e2a1400f800f025a026c00a80370012000c50580b5005e17f4025836b02be015c013808b04ba096c133835f09723cd400c87f904a648ac02e8a35041a0552013c02f001e007c0018a0b06d6015c05a85fd04be2cdc5ae80e706be00640368077004e1a043798349141e399c0278b26804f003c5ae8b3704be007c0968037000600bc34b8023004e1d6c0698d3e80ef02d441b883f24561ee44268081041a1c2c733406d96a20dac32f869500da107c1b580771d9101b606b817480af04b402b825f166e2d745a88b590d064f7c116865f0b0e035c8ae40578116015c12e404b80f6039c046834f06da00640368469058202f405188b511622cc4273804a80db2cdc5ae8b1b16a21a14036408d81ce04b40458b3716ba25fc58d85090d0a4e4c116407b84ba097c15b8057a5d2099a00ac01f001e00bc048809b011a07ac575805706da005412e825f04c20adc47d8266802b01ec0458c1b12fe00541608b5f16ba2c6c5a886632281015e04d81eb0032028402b8b3d04c20b045af405780ae) (q (ReplayFast.packedGroup 2 0x5a002c2c50006003c0134003801601dc00c800b001e08bc00e9543000a00940068f3f0012006c65d800300a50026007800b0286007c0044005800a0052013c005150900860028086803f001402c401b800a282a00bc0050145002600280088027001498b4011800a04e2006c0052351002e0028055001e) (ReplayFast.packedGroup 1 0x2003c21280110171000600380370006003c0108001004600141a780130b1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33512 : (runProg 6 (evenMask 217) (s33512,get4 s33512 0) p33512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h74 h76 h82 h88 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7265 u82 82),(R u1 Z3 1)⟩,⟨Z877,(R Z5071 u124 124),Z877,Z877⟩,⟨(R u100 Z1797 100),(R (R (R Z5676 u38 38) u102 102) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2823 63),Z6598,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u100 Z174 100),Z4170,(R (R Z7497 u24 24) u88 88),(R u100 Z174 100)⟩,⟨Z1084,Z5196,Z1084,Z1084⟩,⟨Z2095,Z5954,Z2095,Z2095⟩,⟨Z3018,Z6770,Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4506 u124 124),Z7596,Z353⟩,⟨Z1298,(R Z5323 u112 112),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6972,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4777 u106 106),Z7829,(R u79 Z646 79)⟩,⟨Z1471,(R Z5510 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2635 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3501,(R Z7143 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z7299,(R u65 Z28 65)⟩,⟨Z961,Z5103,Z961,Z961⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2880,Z6668,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z201 1),(R Z4227 u106 106),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z201 1)⟩,⟨Z1142,(R Z5224 u96 96),Z1142,Z1142⟩,⟨Z2154,Z5994,Z2154,Z2154⟩,⟨Z3124,(R (R Z6804 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4593 u38 38) u102 102) u106 106),Z7669,(R Z403 u88 88)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R Z5354 u38 38) u102 102),(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2524 49),(R Z6204 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),(R (R Z7044 u74 74) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z694,(R (R Z4804 u38 38) u102 102),Z694,Z694⟩,⟨Z1508,(R (R Z5538 u96 96) u112 112),Z1508,Z1508⟩,⟨(R u100 Z2685 100),Z6410,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3577,(R Z7182 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7340,(R u65 Z62 65)⟩,⟨Z986,(R Z5131 u106 106),Z986,Z986⟩,⟨Z1923,(R (R Z5795 u38 38) u102 102),Z1923,Z1923⟩,⟨(R Z2911 u88 88),Z6722,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4300 u112 112),(R (R Z7533 u24 24) u88 88),(R Z270 u38 38)⟩,⟨Z1238,(R Z5251 u106 106),Z1238,Z1238⟩,⟨Z2329,Z6050,Z2329,Z2329⟩,⟨Z3177,Z6847,Z3177,Z3177⟩⟩,⟨⟨Z477,(R Z4628 u107 107),(R Z7719 u94 94),Z477⟩,⟨Z1381,(R (R (R Z5383 u38 38) u102 102) u106 106),Z1381,Z1381⟩,⟨(R u113 Z2540 113),Z6256,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4855 u96 96) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5569 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z6460,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4016 u38 38) u102 102),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u65 Z126 65)⟩,⟨Z1051,(R (R Z5162 u38 38) u102 102),Z1051,Z1051⟩,⟨Z2030,(R (R (R Z5816 u38 38) u102 102) u124 124),Z2030,Z2030⟩,⟨Z2968,(R Z6749 u82 82),Z2968,Z2968⟩⟩,⟨⟨Z300,(R Z4426 u96 96),(R (R Z7555 u24 24) u88 88),Z300⟩,⟨Z1280,(R Z5288 u112 112),Z1280,Z1280⟩,⟨Z2355,(R Z6120 u74 74),Z2355,Z2355⟩,⟨Z3217,(R Z6913 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z550 79),Z4754,Z7766,(R u79 Z550 79)⟩,⟨Z1409,(R Z5417 u124 124),Z1409,Z1409⟩,⟨(R u113 Z2573 113),Z6334,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R (R Z7107 u74 74) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4887 u106 106) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2790,Z6544,Z2790,Z2790⟩,⟨Z3703,(R (R Z7242 u82 82) u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,(R Z7277 u82 82),(R u1 Z9 1)⟩,⟨Z888,(R Z5077 u96 96),Z888,Z888⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z5689 u106 106) u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u127 Z2837 127),Z6618,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z178 76),(R Z4182 u124 124),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u76 Z178 76)⟩,⟨Z1094,(R Z5201 u106 106),Z1094,Z1094⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z5962 u82 82),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u63 Z3036 63),Z6777,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z376 u24 24),(R (R (R Z4517 u38 38) u96 96) u102 102),(R Z7633 u94 94),(R Z376 u24 24)⟩,⟨Z1302,(R Z5329 u96 96),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6985 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4783,Z7850,(R u79 Z657 79)⟩,⟨(R Z1494 u94 94),(R Z5521 u96 96),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2652,(R (R Z6380 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3522,(R Z7159 u74 74),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R (R Z7310 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z966,(R Z5108 u106 106),Z966,Z966⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z5735 u96 96) u106 106),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2885 u24 24),Z6700,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4248 u124 124),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z5231 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2159 u44 44),Z6008,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3139 63),Z6819,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4598 u38 38) u102 102) u107 107),Z7676,(R u1 Z414 1)⟩,⟨Z1350,Z5360,Z1350,Z1350⟩,⟨(R u113 Z2528 113),(R Z6212 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R (R Z7050 u74 74) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4819 u106 106),(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1512,(R (R (R Z5552 u38 38) u102 102) u106 106),Z1512,Z1512⟩,⟨(R Z2695 u124 124),Z6422,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3598,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7350 u94 94),Z88⟩,⟨Z1006,Z5137,Z1006,Z1006⟩,⟨Z2006,(R (R (R Z5799 u38 38) u102 102) u106 106),Z2006,Z2006⟩,⟨(R u49 Z2932 49),(R (R Z6731 u74 74) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z276,(R (R Z4336 u38 38) u102 102),(R (R Z7539 u24 24) u88 88),Z276⟩,⟨Z1254,(R (R Z5261 u96 96) u106 106),Z1254,Z1254⟩,⟨Z2340,Z6070,Z2340,Z2340⟩,⟨Z3196,Z6873,Z3196,Z3196⟩⟩,⟨⟨(R Z482 u12 12),Z4638,(R Z7728 u94 94),(R Z482 u12 12)⟩,⟨Z1390,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1390,Z1390⟩,⟨(R u49 Z2544 49),Z6272,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R (R (R Z7088 u24 24) u74 74) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5580,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2753,(R Z6496 u94 94),Z2753,Z2753⟩,⟨Z3642,(R Z7217 u82 82),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4122,(R (R Z7405 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1058,Z5169,Z1058,Z1058⟩,⟨Z2050,(R Z5820 u106 106),Z2050,Z2050⟩,⟨Z2981,(R (R Z6753 u82 82) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z309 15),(R Z4454 u112 112),(R (R Z7563 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1286,(R Z5295 u106 106),Z1286,Z1286⟩,⟨Z2364,(R Z6130 u74 74),Z2364,Z2364⟩,⟨(R Z3227 u94 94),Z6929,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4760,Z7783,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u76 Z1423 76),(R Z5443 u96 96),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2595 49),Z6348,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3456,(R Z7114 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z768 15),Z4897,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1712,(R (R Z5636 u106 106) u124 124),Z1712,Z1712⟩,⟨(R Z2800 u102 102),Z6556,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3718,(R (R Z7247 u82 82) u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R Z7287 u82 82),(R u65 Z20 65)⟩,⟨Z934,Z5085,Z934,Z934⟩,⟨(R u100 Z1850 100),(R Z5707 u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u127 Z2847 127),Z6632,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z4190,(R (R Z7505 u24 24) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5206 u124 124),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2135 u107 107),(R (R Z5974 u24 24) u88 88),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R (R Z6795 u24 24) u88 88) u94 94),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z380,(R Z4522 u96 96),(R Z7640 u94 94),Z380⟩,⟨Z1306,(R Z5336 u112 112),Z1306,Z1306⟩,⟨Z2478,(R Z6188 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3259 127),Z7007,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z669,Z4787,Z669,Z669⟩,⟨Z1499,(R Z5528 u112 112),Z1499,Z1499⟩,⟨(R Z2668 u36 36),(R (R Z6392 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3542,(R Z7169 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R (R Z7314 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z972,Z5114,Z972,Z972⟩,⟨Z1891,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1891,Z1891⟩,⟨Z2897,Z6712,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z237 65),(R Z4269 u96 96),(R (R Z7523 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1174,(R Z5236 u96 96),Z1174,Z1174⟩,⟨(R Z2214 u44 44),Z6022,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R Z6833 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z7691 u94 94),(R u65 Z447 65)⟩,⟨Z1363,(R (R Z5366 u96 96) u106 106),Z1363,Z1363⟩,⟨(R u113 Z2532 113),(R Z6228 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R Z7058 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4827 u96 96),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1516,(R (R Z5556 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2707 49),Z6436,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,Z7368,(R u1 Z92 1)⟩,⟨(R Z1020 u82 82),(R Z5145 u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,(R (R (R (R Z5805 u38 38) u102 102) u107 107) u124 124),Z2015,Z2015⟩,⟨(R u113 Z2947 113),(R Z6738 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z287,(R (R Z4385 u38 38) u102 102),(R (R Z7544 u24 24) u88 88),Z287⟩,⟨Z1264,(R (R Z5277 u38 38) u102 102),Z1264,Z1264⟩,⟨Z2344,Z6100,Z2344,Z2344⟩,⟨Z3200,(R (R Z6884 u74 74) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z512,(R Z4684 u107 107),Z7744,Z512⟩,⟨Z1395,(R (R Z5399 u106 106) u112 112),Z1395,Z1395⟩,⟨(R u49 Z2548 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R (R (R Z7093 u24 24) u74 74) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,(R Z5591 u106 106),Z1629,Z1629⟩,⟨Z2775,(R Z6510 u94 94),Z2775,Z2775⟩,⟨Z3661,(R Z7226 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4138,Z7416,(R Z162 u12 12)⟩,⟨Z1071,(R Z5177 u106 106),Z1071,Z1071⟩,⟨(R u100 Z2063 100),(R (R Z5847 u106 106) u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2998,(R Z6760 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4478 u38 38) u102 102),(R Z7567 u94 94),(R u79 Z334 79)⟩,⟨Z1290,(R Z5307 u112 112),Z1290,Z1290⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6138 u74 74),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4766 u124 124),Z7799,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1447,(R (R Z5462 u96 96) u124 124),Z1447,Z1447⟩,⟨(R u49 Z2610 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R (R Z7124 u74 74) u94 94),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5057,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5656 u96 96) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2804 u102 102),Z6566,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3735,(R Z7253 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7291 u82 82),(R u65 Z24 65)⟩,⟨Z949,(R Z5091 u96 96),Z949,Z949⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2855,Z6652,Z2855,Z2855⟩⟩,⟨⟨(R u100 Z186 100),(R Z4210 u96 96),(R (R Z7510 u24 24) u88 88),(R u100 Z186 100)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5213 u38 38) u102 102),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2144,(R Z5986 u94 94),Z2144,Z2144⟩,⟨(R Z3094 u44 44),(R (R Z6799 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z394,(R (R Z4546 u96 96) u124 124),Z7648,Z394⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5343 u38 38) u102 102),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2511 49),(R Z6196 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3264,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z689,(R Z4793 u107 107),Z689,Z689⟩,⟨Z1504,(R Z5534 u96 96),Z1504,Z1504⟩,⟨(R Z2673 u36 36),Z6402,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3559,(R Z7176 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R (R Z7319 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z979,(R Z5120 u106 106),Z979,Z979⟩,⟨(R Z1918 u102 102),(R (R (R Z5790 u38 38) u102 102) u107 107),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2907 u88 88),(R (R Z6717 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z249,(R (R Z4278 u38 38) u102 102),(R (R Z7528 u24 24) u88 88),Z249⟩,⟨(R Z1180 u88 88),(R Z5245 u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,(R Z6034 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3164 127),Z6841,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4616 u38 38) u102 102) u124 124),(R Z7703 u94 94),(R Z455 u74 74)⟩,⟨Z1370,(R Z5370 u96 96),Z1370,Z1370⟩,⟨(R u113 Z2536 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3321,(R Z7067 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4840 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1520,(R Z5562 u112 112),Z1520,Z1520⟩,⟨(R u113 Z2732 113),Z6446,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,Z7387,(R u65 Z115 65)⟩,⟨Z1025,(R (R (R Z5158 u38 38) u102 102) u106 106),Z1025,Z1025⟩,⟨Z2025,(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),Z2025,Z2025⟩,⟨(R u113 Z2956 113),(R Z6745 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4400 u107 107),(R (R Z7550 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1271,(R (R Z5282 u38 38) u102 102),Z1271,Z1271⟩,⟨Z2349,(R Z6110 u74 74),Z2349,Z2349⟩,⟨Z3209,(R Z6899 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),Z4708,Z7755,(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5404 u107 107) u112 112),Z1401,Z1401⟩,⟨(R u113 Z2568 113),Z6314,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R Z7098 u74 74),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z755 79),Z4878,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5602 u96 96) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2779 u38 38),(R Z6532 u94 94),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3690,(R Z7235 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4154 u38 38) u102 102),(R (R (R Z7490 u24 24) u88 88) u94 94),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,(R Z5190 u124 124),Z1076,Z1076⟩,⟨Z2083,(R Z5872 u124 124),Z2083,Z2083⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6765 u24 24) u88 88),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4484,(R Z7581 u94 94),(R u79 Z343 79)⟩,⟨Z1294,(R Z5312 u124 124),Z1294,Z1294⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6158 u74 74),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4772,Z7819,(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5478 u38 38) u102 102),Z1464,Z1464⟩,⟨(R u113 Z2624 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3493,(R Z7133 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5062 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R (R Z5661 u96 96) u124 124),Z1765,Z1765⟩,⟨(R u63 Z2811 63),Z6578,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3758,(R Z7261 u82 82),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7270 u82 82),(R u1 Z4 1)⟩,⟨Z885,Z5072,Z885,Z885⟩,⟨(R u100 Z1798 100),(R (R Z5677 u38 38) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2824 63),Z6600,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u76 Z175 76),Z4172,(R (R Z7498 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1085,(R Z5197 u96 96),Z1085,Z1085⟩,⟨Z2107,Z5956,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6771,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,(R Z4508 u124 124),Z7604,Z366⟩,⟨Z1299,Z5326,Z1299,Z1299⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6174 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6975,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4780 u112 112),Z7839,(R u79 Z647 79)⟩,⟨Z1490,(R (R Z5512 u38 38) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2636 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3506,(R Z7144 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3826,(R (R Z7307 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z962,(R Z5104 u96 96),Z962,Z962⟩,⟨(R u100 Z1860 100),(R (R Z5725 u96 96) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2882 u24 24),Z6670,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z4234,(R (R (R Z7515 u24 24) u88 88) u94 94),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R (R Z5226 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2155,Z5996,Z2155,Z2155⟩,⟨(R u63 Z3127 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4594 u38 38) u102 102) u106 106),Z7670,(R Z404 u88 88)⟩,⟨Z1341,(R Z5356 u106 106),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6206 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),(R (R Z7046 u74 74) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z695,Z4813,Z695,Z695⟩,⟨Z1509,(R Z5539 u96 96),Z1509,Z1509⟩,⟨Z2686,Z6414,Z2686,Z2686⟩,⟨Z3578,(R Z7184 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7344 u94 94),(R u65 Z65 65)⟩,⟨Z990,(R Z5134 u112 112),Z990,Z990⟩,⟨Z1977,(R (R (R (R Z5796 u38 38) u102 102) u106 106) u107 107),Z1977,Z1977⟩,⟨Z2912,Z6727,Z2912,Z2912⟩⟩,⟨⟨(R Z272 u38 38),Z4302,(R (R Z7535 u24 24) u88 88),(R Z272 u38 38)⟩,⟨Z1239,(R Z5254 u112 112),Z1239,Z1239⟩,⟨Z2330,Z6062,Z2330,Z2330⟩,⟨Z3186,Z6852,Z3186,Z3186⟩⟩,⟨⟨Z478,Z4632,(R Z7720 u94 94),Z478⟩,⟨Z1382,(R (R (R Z5384 u38 38) u102 102) u107 107),Z1382,Z1382⟩,⟨Z2541,Z6260,Z2541,Z2541⟩,⟨Z3328,(R (R (R Z7085 u24 24) u74 74) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4857 u96 96) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5571 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),Z6472,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R (R Z7401 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1052,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1052,Z1052⟩,⟨Z2038,(R (R Z5817 u106 106) u107 107),Z2038,Z2038⟩,⟨Z2977,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4434 u38 38) u102 102),(R (R Z7556 u24 24) u88 88),(R u15 Z302 15)⟩,⟨Z1282,Z5289,Z1282,Z1282⟩,⟨Z2358,(R Z6124 u74 74),Z2358,Z2358⟩,⟨Z3220,(R Z6914 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z555 79),Z4756,Z7767,(R u79 Z555 79)⟩,⟨Z1412,(R Z5420 u96 96),Z1412,Z1412⟩,⟨(R u113 Z2575 113),Z6338,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3418,(R Z7108 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),(R Z4888 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5622 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2792,Z6546,Z2792,Z2792⟩,⟨Z3710,(R (R Z7244 u82 82) u94 94),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3769,(R Z7279 u82 82),(R u1 Z12 1)⟩,⟨Z889,(R (R Z5079 u38 38) u102 102),Z889,Z889⟩,⟨(R u100 Z1847 100),(R (R Z5691 u106 106) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2840 127),Z6622,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z179,(R Z4184 u124 124),(R (R Z7502 u24 24) u88 88),Z179⟩,⟨Z1095,(R Z5202 u107 107),Z1095,Z1095⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5964 u82 82),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3037 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z377 u24 24),(R (R (R Z4518 u38 38) u96 96) u102 102),(R Z7636 u94 94),(R Z377 u24 24)⟩,⟨Z1303,(R (R Z5331 u38 38) u102 102),Z1303,Z1303⟩,⟨(R Z2475 u44 44),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3256 127),(R Z6988 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4784,Z7852,(R u79 Z658 79)⟩,⟨(R Z1495 u94 94),(R (R Z5523 u38 38) u102 102),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2656,(R (R Z6386 u24 24) u88 88),Z2656,Z2656⟩,⟨Z3524,(R Z7160 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z35,Z3831,(R (R Z7311 u24 24) u88 88),Z35⟩,⟨Z967,(R Z5109 u107 107),Z967,Z967⟩,⟨(R u100 Z1867 100),(R (R (R Z5736 u96 96) u106 106) u124 124),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2886,Z6702,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),Z4258,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z227 65)⟩,⟨Z1167,Z5232,Z1167,Z1167⟩,⟨(R Z2162 u44 44),Z6014,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3140 63),Z6822,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4600 u38 38) u102 102) u107 107),Z7677,(R u1 Z415 1)⟩,⟨Z1351,(R Z5361 u124 124),Z1351,Z1351⟩,⟨(R u113 Z2529 113),(R Z6220 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3274 63),(R (R Z7051 u74 74) u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4822 u112 112),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1513,(R (R (R Z5553 u38 38) u102 102) u107 107),Z1513,Z1513⟩,⟨Z2700,Z6424,Z2700,Z2700⟩,⟨Z3602,(R Z7195 u82 82),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,Z7356,(R u1 Z89 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5139 u38 38) u96 96) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2007,(R (R (R (R Z5800 u38 38) u102 102) u106 106) u124 124),Z2007,Z2007⟩,⟨(R u113 Z2940 113),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z281,Z4370,(R (R Z7540 u24 24) u88 88),Z281⟩,⟨Z1259,(R (R Z5264 u96 96) u112 112),Z1259,Z1259⟩,⟨Z2341,Z6076,Z2341,Z2341⟩,⟨Z3197,Z6878,Z3197,Z3197⟩⟩,⟨⟨(R Z483 u12 12),Z4648,(R Z7729 u94 94),(R Z483 u12 12)⟩,⟨Z1392,(R (R Z5389 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u49 Z2545 49),Z6280,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R (R Z7089 u24 24) u74 74) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4871 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1619,(R Z5581 u112 112),Z1619,Z1619⟩,⟨Z2764,(R Z6500 u94 94),Z2764,Z2764⟩,⟨Z3644,(R Z7218 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,Z4124,(R (R Z7407 u24 24) u88 88),Z139⟩,⟨Z1063,(R Z5173 u106 106),Z1063,Z1063⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5821 u106 106) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2984,(R Z6754 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z320 15),Z4458,(R (R Z7564 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5296 u106 106) u124 124),Z1287,Z1287⟩,⟨Z2367,(R Z6132 u74 74),Z2367,Z2367⟩,⟨(R Z3228 u94 94),(R (R Z6932 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4761 u106 106),Z7791,(R u76 Z608 76)⟩,⟨(R u76 Z1428 76),(R Z5447 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2596 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3458,(R Z7117 u74 74),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4899 u112 112) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5639 u107 107) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2801,Z6558,Z2801,Z2801⟩,⟨Z3719,(R Z7248 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7288 u82 82),(R u65 Z21 65)⟩,⟨Z940,(R Z5086 u124 124),Z940,Z940⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2849 127),Z6640,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 Z183 100),Z4198,(R (R Z7506 u24 24) u88 88),(R u100 Z183 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5207,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2141,(R (R Z5976 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3080,(R (R Z6796 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z383,(R Z4534 u96 96),(R Z7642 u94 94),Z383⟩,⟨Z1307,Z5337,Z1307,Z1307⟩,⟨(R Z2479 u44 44),(R (R Z6190 u82 82) u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3260 127),Z7018,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z671,(R Z4788 u96 96),Z671,Z671⟩,⟨Z1501,Z5529,Z1501,Z1501⟩,⟨(R Z2670 u36 36),(R (R Z6394 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3543,(R Z7170 u74 74),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R (R Z7316 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z973,Z5115,Z973,Z973⟩,⟨(R Z1893 u38 38),(R (R Z5749 u96 96) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2899,(R Z6713 u74 74),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z238 65),(R Z4270 u96 96),(R (R Z7524 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2295,Z6026,Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z6835 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z7693 u94 94),(R u65 Z449 65)⟩,⟨Z1364,(R (R Z5367 u96 96) u107 107),Z1364,Z1364⟩,⟨(R u113 Z2533 113),(R Z6230 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R Z7059 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R Z4829 u38 38) u102 102),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1517,(R (R (R Z5557 u38 38) u102 102) u124 124),Z1517,Z1517⟩,⟨(R u49 Z2719 49),Z6438,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,Z7371,(R u1 Z101 1)⟩,⟨(R Z1021 u88 88),(R (R Z5146 u96 96) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2016,(R (R (R Z5807 u38 38) u102 102) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6739 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z290,(R (R Z4386 u38 38) u102 102),(R (R Z7546 u24 24) u88 88),Z290⟩,⟨Z1265,(R (R (R Z5278 u38 38) u102 102) u106 106),Z1265,Z1265⟩,⟨Z2345,(R (R Z6102 u74 74) u82 82),Z2345,Z2345⟩,⟨Z3201,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z524 15),(R Z4692 u107 107),Z7747,(R u15 Z524 15)⟩,⟨Z1396,(R Z5400 u106 106),Z1396,Z1396⟩,⟨(R u49 Z2549 49),Z6298,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R (R Z7094 u24 24) u74 74) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4875 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R Z5592 u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2776 u38 38),(R Z6512 u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3663,(R (R Z7227 u82 82) u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4142,Z7446,(R (R Z163 u12 12) u36 36)⟩,⟨Z1072,(R Z5187 u112 112),Z1072,Z1072⟩,⟨Z2066,(R (R (R Z5848 u106 106) u112 112) u124 124),Z2066,Z2066⟩,⟨Z3009,(R Z6761 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4479 u38 38) u102 102),Z7571,(R u79 Z335 79)⟩,⟨Z1291,(R (R Z5308 u112 112) u124 124),Z1291,Z1291⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6142 u74 74),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4768,Z7804,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1452,(R (R (R Z5474 u38 38) u102 102) u106 106),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,(R (R Z7127 u74 74) u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5059,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),(R Z5658 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2805 u102 102),Z6568,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3739,(R Z7254 u82 82),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7292 u82 82),(R u65 Z25 65)⟩,⟨Z950,(R (R Z5093 u38 38) u102 102),Z950,Z950⟩,⟨(R u100 Z1856 100),(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z4212 u96 96),(R (R Z7511 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5214,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2145,(R Z5988 u94 94),Z2145,Z2145⟩,⟨(R Z3095 u44 44),(R (R Z6800 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4548 u96 96) u124 124),Z7651,(R Z400 u88 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5348 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R (R Z7040 u74 74) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z690,(R Z4795 u112 112),Z690,Z690⟩,⟨Z1505,(R (R Z5535 u96 96) u106 106),Z1505,Z1505⟩,⟨(R u100 Z2679 100),Z6404,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3560,(R (R Z7177 u82 82) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R Z7321 u94 94),(R u1 Z43 1)⟩,⟨Z980,(R Z5125 u124 124),Z980,Z980⟩,⟨(R Z1919 u102 102),(R (R (R Z5792 u38 38) u102 102) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2908 u88 88),Z6719,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z261,(R (R Z4280 u38 38) u102 102),(R (R Z7529 u24 24) u88 88),Z261⟩,⟨Z1181,Z5246,Z1181,Z1181⟩,⟨Z2326,(R Z6036 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3165 127),Z6842,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z466,(R (R Z4618 u38 38) u102 102),(R Z7712 u94 94),Z466⟩,⟨Z1371,(R (R Z5371 u96 96) u124 124),Z1371,Z1371⟩,⟨(R u113 Z2537 113),Z6244,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R (R (R Z7068 u24 24) u74 74) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4842 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1525,Z5563,Z1525,Z1525⟩,⟨(R u113 Z2733 113),Z6448,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,Z7392,(R u65 Z116 65)⟩,⟨Z1037,(R (R (R Z5159 u38 38) u102 102) u107 107),Z1037,Z1037⟩,⟨Z2027,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2027,Z2027⟩,⟨(R u113 Z2958 113),(R Z6746 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4406 u112 112),(R (R Z7551 u24 24) u88 88),(R Z297 u102 102)⟩,⟨Z1273,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1273,Z1273⟩,⟨Z2351,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2351,Z2351⟩,⟨Z3211,(R Z6901 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4710 u112 112),Z7756,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1403,(R Z5407 u107 107),Z1403,Z1403⟩,⟨(R u113 Z2569 113),Z6318,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3397,(R Z7103 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),(R Z4884 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5604 u96 96) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2781,Z6534,Z2781,Z2781⟩,⟨Z3691,(R Z7237 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4155 u38 38) u102 102),(R (R Z7491 u24 24) u88 88),(R (R Z167 u12 12) u36 36)⟩,⟨Z1081,(R Z5192 u124 124),Z1081,Z1081⟩,⟨Z2084,(R Z5886 u82 82),Z2084,Z2084⟩,⟨(R (R Z3015 u106 106) u124 124),Z6767,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4492 u107 107),(R Z7587 u94 94),(R u79 Z344 79)⟩,⟨Z1295,Z5313,Z1295,Z1295⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6162 u74 74),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4773 u96 96),Z7822,(R u15 Z630 15)⟩,⟨Z1465,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2632 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3495,(R Z7134 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5064 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1782,(R Z5662 u96 96),Z1782,Z1782⟩,⟨(R u63 Z2814 63),Z6580,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3759,(R Z7262 u82 82),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7272 u82 82),(R u1 Z5 1)⟩,⟨Z886,Z5074,Z886,Z886⟩,⟨(R u100 Z1801 100),(R (R (R Z5678 u38 38) u102 102) u124 124),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4174 u112 112),(R (R Z7499 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1086,(R (R Z5199 u38 38) u102 102),Z1086,Z1086⟩,⟨Z2108,(R Z5958 u74 74),Z2108,Z2108⟩,⟨(R u63 Z3025 63),Z6775,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4510,Z7614,(R Z374 u24 24)⟩,⟨Z1300,Z5327,Z1300,Z1300⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6176 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6979,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4781,Z7840,(R u79 Z648 79)⟩,⟨Z1491,(R Z5514 u106 106),Z1491,Z1491⟩,⟨Z2645,(R (R Z6376 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3517,(R Z7154 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3828,(R (R Z7308 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z964,(R (R Z5106 u38 38) u102 102),Z964,Z964⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R (R Z5732 u96 96) u106 106) u107 107),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2883 u24 24),Z6672,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4238 u112 112),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R Z5228 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2156,Z5998,Z2156,Z2156⟩,⟨(R u63 Z3128 63),Z6817,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R (R Z4595 u38 38) u102 102) u106 106),Z7672,(R Z405 u88 88)⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨(R u113 Z2526 113),(R Z6208 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R (R Z7047 u74 74) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z706,(R Z4815 u96 96),Z706,Z706⟩,⟨Z1510,(R Z5541 u96 96),Z1510,Z1510⟩,⟨(R u100 Z2689 100),Z6416,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3581,(R Z7185 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R Z7346 u94 94),(R u65 Z68 65)⟩,⟨Z1004,Z5135,Z1004,Z1004⟩,⟨Z1978,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1978,Z1978⟩,⟨(R u49 Z2920 49),Z6728,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z273 u38 38),Z4310,(R (R Z7536 u24 24) u88 88),(R Z273 u38 38)⟩,⟨Z1242,Z5257,Z1242,Z1242⟩,⟨Z2331,Z6064,Z2331,Z2331⟩,⟨Z3194,Z6865,Z3194,Z3194⟩⟩,⟨⟨(R Z480 u12 12),(R Z4634 u112 112),(R Z7722 u94 94),(R Z480 u12 12)⟩,⟨Z1388,(R (R (R Z5386 u38 38) u102 102) u112 112),Z1388,Z1388⟩,⟨(R u49 Z2542 49),Z6264,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R (R (R Z7086 u24 24) u74 74) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4868 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5573 u107 107) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),Z6486,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7215 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4034 u112 112),(R (R Z7402 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1053,(R (R Z5164 u38 38) u102 102),Z1053,Z1053⟩,⟨Z2039,(R Z5818 u106 106),Z2039,Z2039⟩,⟨Z2978,(R Z6751 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4436 u38 38) u102 102),(R (R Z7561 u24 24) u88 88),(R u15 Z305 15)⟩,⟨Z1283,(R (R Z5292 u106 106) u107 107),Z1283,Z1283⟩,⟨Z2360,(R (R Z6126 u74 74) u94 94),Z2360,Z2360⟩,⟨(R Z3225 u94 94),(R Z6915 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4757 u96 96),Z7768,(R u76 Z599 76)⟩,⟨(R Z1418 u12 12),(R (R Z5422 u38 38) u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R Z2593 u82 82),Z6342,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3420,(R Z7111 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4890 u107 107) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2794,Z6548,Z2794,Z2794⟩,⟨Z3713,(R (R Z7245 u82 82) u94 94),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7280 u82 82),(R u1 Z18 1)⟩,⟨Z917,(R Z5082 u107 107),Z917,Z917⟩,⟨(R u100 Z1848 100),(R Z5692 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),Z6628,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u100 Z180 100),Z4186,(R (R Z7503 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1096,(R Z5204 u112 112),Z1096,Z1096⟩,⟨(R (R Z2133 u106 106) u107 107),Z5968,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u127 Z3057 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4519 u38 38) u96 96) u102 102),(R Z7637 u94 94),(R Z378 u24 24)⟩,⟨Z1304,(R Z5333 u106 106),Z1304,Z1304⟩,⟨(R Z2476 u44 44),(R Z6182 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3257 127),(R Z6990 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4785,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1496 u94 94),(R Z5525 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2658,(R (R Z6388 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3536,(R Z7162 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3832,(R (R Z7312 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z969,(R Z5111 u112 112),Z969,Z969⟩,⟨Z1871,(R (R Z5737 u96 96) u106 106),Z1871,Z1871⟩,⟨Z2888,Z6706,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z232 65),Z4262,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z232 65)⟩,⟨Z1168,Z5234,Z1168,Z1168⟩,⟨(R Z2210 u44 44),Z6016,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3151 127),Z6826,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4602 u38 38) u102 102),Z7684,(R u1 Z426 1)⟩,⟨Z1355,Z5362,Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R Z6222 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R Z7052 u74 74) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4823,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1514,(R (R Z5554 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 Z2701 49),Z6426,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3613,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,Z7361,(R u1 Z90 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5141 u96 96) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,(R (R (R Z5801 u38 38) u102 102) u106 106),Z2009,Z2009⟩,⟨(R u113 Z2943 113),(R Z6735 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z284,Z4374,(R (R Z7542 u24 24) u88 88),Z284⟩,⟨Z1260,(R (R Z5266 u96 96) u124 124),Z1260,Z1260⟩,⟨Z2342,Z6090,Z2342,Z2342⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩,⟨⟨Z484,(R (R Z4660 u106 106) u112 112),Z7737,Z484⟩,⟨Z1393,(R Z5393 u112 112),Z1393,Z1393⟩,⟨(R u49 Z2546 49),Z6288,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R (R Z7091 u24 24) u74 74) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),(R Z5583 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2768,(R Z6504 u94 94),Z2768,Z2768⟩,⟨Z3649,(R Z7220 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z4126,(R (R Z7408 u24 24) u88 88),Z141⟩,⟨Z1064,(R (R Z5174 u106 106) u112 112),Z1064,Z1064⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5844 u106 106),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2989,(R Z6755 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z328 79),(R Z4470 u96 96),(R (R Z7565 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1288,(R Z5297 u106 106),Z1288,Z1288⟩,⟨(R Z2373 u38 38),(R Z6134 u74 74),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R Z3229 u94 94),(R (R Z6947 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4764 u112 112),Z7793,(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1434 76),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u76 Z1434 76),(R u76 Z1434 76)⟩,⟨(R u49 Z2597 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R (R Z7118 u74 74) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z786 79),(R Z4900 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5648 u112 112) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R Z2802 u102 102),Z6562,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3722,(R Z7250 u82 82),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7289 u82 82),(R u65 Z22 65)⟩,⟨Z941,Z5087,Z941,Z941⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R (R Z5718 u38 38) u96 96) u102 102) u106 106),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2850 127),Z6642,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z184 76),Z4204,(R (R Z7508 u24 24) u88 88),(R u76 Z184 76)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5208,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2142,Z5978,Z2142,Z2142⟩,⟨Z3086,(R (R Z6797 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z390,(R (R Z4538 u96 96) u112 112),Z7645,Z390⟩,⟨Z1308,Z5339,Z1308,Z1308⟩,⟨(R u49 Z2509 49),(R (R Z6192 u82 82) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),Z7023,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R (R Z4790 u38 38) u102 102),Z683,Z683⟩,⟨Z1502,Z5531,Z1502,Z1502⟩,⟨(R Z2671 u36 36),(R (R Z6398 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,(R Z7171 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R (R Z7317 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z974,(R Z5116 u96 96),Z974,Z974⟩,⟨(R Z1894 u38 38),(R (R Z5752 u96 96) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2902,(R Z6714 u82 82),Z2902,Z2902⟩⟩,⟨⟨(R u65 Z239 65),(R Z4271 u96 96),(R (R Z7525 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),(R Z5240 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2300,Z6028,Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6836 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4612 u38 38) u102 102),(R Z7696 u94 94),(R u65 Z450 65)⟩,⟨Z1366,(R Z5368 u96 96),Z1366,Z1366⟩,⟨(R u113 Z2534 113),(R Z6232 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R Z7062 u74 74),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z727 15),(R Z4834 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1518,(R (R Z5558 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2727 113),Z6442,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z3938 u38 38) u102 102),Z7375,(R u1 Z103 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5147 u96 96),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2019,(R (R Z5810 u38 38) u102 102),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z6742 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z294,(R (R Z4387 u38 38) u102 102),(R (R Z7548 u24 24) u88 88),Z294⟩,⟨Z1267,(R (R Z5280 u38 38) u102 102),Z1267,Z1267⟩,⟨Z2347,(R (R Z6104 u74 74) u82 82),Z2347,Z2347⟩,⟨Z3203,(R Z6891 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z525 15),(R Z4696 u112 112),Z7748,(R u15 Z525 15)⟩,⟨Z1398,(R (R Z5401 u106 106) u124 124),Z1398,Z1398⟩,⟨(R u49 Z2550 49),Z6302,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3380,(R (R Z7096 u74 74) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R Z4876 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2777 u38 38),(R Z6518 u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3668,(R Z7231 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4146 u96 96),Z7470,(R Z164 u36 36)⟩,⟨Z1074,(R (R Z5188 u112 112) u124 124),Z1074,Z1074⟩,⟨(R u100 Z2075 100),(R (R Z5849 u106 106) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6762 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4480 u38 38) u102 102),Z7574,(R u79 Z340 79)⟩,⟨Z1292,(R Z5309 u112 112),Z1292,Z1292⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6144 u74 74),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,Z4770,Z7807,Z618⟩,⟨Z1455,(R (R (R Z5475 u38 38) u102 102) u107 107),Z1455,Z1455⟩,⟨(R u113 Z2622 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7130 u74 74),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5060,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1754 100),(R (R Z5659 u96 96) u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2806,Z6570,Z2806,Z2806⟩,⟨Z3745,(R Z7255 u82 82),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R (R Z7293 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z952,(R Z5095 u106 106),Z952,Z952⟩,⟨(R u100 Z1857 100),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2860,Z6662,Z2860,Z2860⟩⟩,⟨⟨Z194,(R (R Z4218 u38 38) u102 102),(R (R (R Z7512 u24 24) u88 88) u94 94),Z194⟩,⟨Z1129,Z5222,Z1129,Z1129⟩,⟨Z2146,Z5990,Z2146,Z2146⟩,⟨(R Z3096 u44 44),(R (R Z6802 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z401,(R Z4550 u96 96),Z7660,Z401⟩,⟨(R (R Z1338 u74 74) u82 82),(R Z5350 u124 124),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R u49 Z2515 49),(R Z6200 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3267 63),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z691,(R Z4797 u124 124),Z691,Z691⟩,⟨Z1506,(R (R Z5536 u96 96) u107 107),Z1506,Z1506⟩,⟨Z2680,(R Z6406 u94 94),Z2680,Z2680⟩,⟨Z3572,(R Z7179 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,Z7324,(R u1 Z44 1)⟩,⟨Z984,(R Z5127 u96 96),Z984,Z984⟩,⟨(R Z1920 u102 102),(R (R Z5793 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2909 u88 88),(R Z6720 u94 94),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z268,Z4294,(R (R Z7530 u24 24) u88 88),Z268⟩,⟨Z1235,(R Z5247 u96 96),Z1235,Z1235⟩,⟨Z2327,Z6042,Z2327,Z2327⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z469,(R (R Z4620 u38 38) u102 102),(R Z7714 u94 94),Z469⟩,⟨Z1375,(R Z5372 u96 96),Z1375,Z1375⟩,⟨(R u113 Z2538 113),Z6248,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,(R (R (R Z7082 u24 24) u74 74) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),Z6454,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u96 96),Z7395,(R u65 Z117 65)⟩,⟨Z1046,(R (R Z5160 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2028,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2028,Z2028⟩,⟨Z2961,(R Z6747 u74 74),Z2961,Z2961⟩⟩,⟨⟨(R Z298 u102 102),Z4410,(R (R Z7553 u24 24) u88 88),(R Z298 u102 102)⟩,⟨Z1274,(R (R Z5284 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2352,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2352,Z2352⟩,⟨Z3214,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4720 u112 112),Z7758,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1405,(R (R Z5413 u112 112) u124 124),Z1405,Z1405⟩,⟨(R u113 Z2570 113),Z6322,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3399,(R Z7104 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z758,(R (R Z4885 u106 106) u112 112),Z758,Z758⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5606 u96 96) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2783,Z6536,Z2783,Z2783⟩,⟨Z3696,(R (R Z7239 u82 82) u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4156 u38 38) u102 102),(R (R Z7494 u24 24) u88 88),(R u76 Z172 76)⟩,⟨Z1082,Z5194,Z1082,Z1082⟩,⟨Z2086,Z5890,Z2086,Z2086⟩,⟨(R Z3016 u106 106),(R Z6768 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4498 u112 112),Z7590,(R u79 Z346 79)⟩,⟨Z1296,(R Z5316 u96 96),Z1296,Z1296⟩,⟨Z2401,(R Z6166 u74 74),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4775 u38 38) u102 102),Z7827,(R u15 Z634 15)⟩,⟨Z1468,(R (R Z5480 u38 38) u102 102),Z1468,Z1468⟩,⟨(R u113 Z2633 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3496,(R Z7136 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5066 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),(R (R (R Z5673 u38 38) u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2815 63),Z6590,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3760,(R Z7263 u82 82),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R Z7274 u82 82),(R u1 Z8 1)⟩,⟨Z887,Z5076,Z887,Z887⟩,⟨(R Z1817 u107 107),(R (R Z5679 u38 38) u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u127 Z2834 127),Z6616,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u100 Z177 100),(R Z4176 u112 112),(R (R Z7500 u24 24) u88 88),(R u100 Z177 100)⟩,⟨Z1093,Z5200,Z1093,Z1093⟩,⟨Z2128,(R Z5960 u74 74),Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z6776,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z375,Z4512,Z7631,Z375⟩,⟨Z1301,Z5328,Z1301,Z1301⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6982 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4782 u124 124),Z7841,(R u79 Z656 79)⟩,⟨Z1492,(R Z5517 u112 112),Z1492,Z1492⟩,⟨Z2647,(R (R Z6378 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3521,(R Z7157 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z31 65)⟩,⟨Z965,Z5107,Z965,Z965⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R (R Z5734 u96 96) u106 106) u112 112),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2884 u24 24),Z6690,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4240 u112 112),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5229 u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2157 u44 44),Z6000,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3137 63),(R Z6818 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z406,(R (R (R Z4596 u38 38) u102 102) u106 106),Z7674,Z406⟩,⟨Z1349,(R Z5359 u112 112),Z1349,Z1349⟩,⟨(R u113 Z2527 113),(R Z6210 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),(R (R Z7049 u74 74) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z712,(R (R Z4817 u38 38) u102 102),Z712,Z712⟩,⟨Z1511,(R (R Z5551 u38 38) u102 102),Z1511,Z1511⟩,⟨(R u100 Z2692 100),Z6418,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3589,(R Z7186 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3875,(R Z7349 u94 94),(R (R Z87 u74 74) u82 82)⟩,⟨Z1005,(R Z5136 u124 124),Z1005,Z1005⟩,⟨Z2002,(R (R (R (R Z5798 u38 38) u102 102) u106 106) u112 112),Z2002,Z2002⟩,⟨(R u49 Z2921 49),Z6729,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z275,(R (R Z4334 u38 38) u102 102),(R (R Z7537 u24 24) u88 88),Z275⟩,⟨Z1251,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1251,Z1251⟩,⟨Z2339,Z6066,Z2339,Z2339⟩,⟨Z3195,Z6870,Z3195,Z3195⟩⟩,⟨⟨(R Z481 u12 12),(R Z4636 u112 112),(R Z7727 u94 94),(R Z481 u12 12)⟩,⟨Z1389,(R (R Z5387 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u49 Z2543 49),Z6268,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R (R Z7087 u24 24) u74 74) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4869 u38 38) u102 102) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5577 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2750,(R Z6494 u94 94),Z2750,Z2750⟩,⟨Z3641,(R (R Z7216 u82 82) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R (R Z7404 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1057,(R Z5168 u112 112),Z1057,Z1057⟩,⟨Z2040,(R (R Z5819 u106 106) u112 112),Z2040,Z2040⟩,⟨Z2979,(R Z6752 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z308 15),Z4450,(R (R Z7562 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1285,(R (R Z5294 u106 106) u112 112),Z1285,Z1285⟩,⟨Z2361,(R (R Z6128 u74 74) u94 94),Z2361,Z2361⟩,⟨(R Z3226 u94 94),Z6920,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4759 u38 38) u102 102),Z7778,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1422,(R Z5424 u106 106),Z1422,Z1422⟩,⟨Z2594,Z6346,Z2594,Z2594⟩,⟨Z3452,(R Z7112 u74 74),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),(R Z4894 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5625 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2797,Z6554,Z2797,Z2797⟩,⟨Z3716,(R (R Z7246 u82 82) u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R Z7282 u82 82),(R u65 Z19 65)⟩,⟨Z922,(R Z5084 u112 112),Z922,Z922⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5704 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u127 Z2846 127),Z6630,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u76 Z181 76),Z4188,(R (R Z7504 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1112,Z5205,Z1112,Z1112⟩,⟨(R Z2134 u106 106),Z5970,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4520 u38 38) u96 96) u102 102),(R Z7639 u94 94),(R Z379 u24 24)⟩,⟨Z1305,Z5335,Z1305,Z1305⟩,⟨(R Z2477 u44 44),(R Z6184 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3258 127),Z6997,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4786,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1497 u94 94),(R Z5526 u107 107),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2665,(R (R Z6390 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3540,(R Z7167 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3843,(R (R Z7313 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z970,Z5112,Z970,Z970⟩,⟨Z1887,(R (R Z5747 u96 96) u112 112),Z1887,Z1887⟩,⟨Z2896,Z6710,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z233 65),Z4266,(R (R Z7522 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1171,Z5235,Z1171,Z1171⟩,⟨(R Z2212 u44 44),Z6018,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R Z6832 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4604 u38 38) u102 102),(R Z7690 u94 94),(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z5364 u38 38) u96 96) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2531 113),(R Z6226 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R Z721 u94 94),Z4825,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1515,(R (R (R Z5555 u38 38) u102 102) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2706 49),Z6434,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,Z7363,(R u1 Z91 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5144 u96 96) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2013,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z2013,Z2013⟩,⟨(R u113 Z2946 113),(R (R Z6737 u74 74) u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z285,(R Z4378 u96 96),(R (R Z7543 u24 24) u88 88),Z285⟩,⟨Z1262,(R Z5267 u96 96),Z1262,Z1262⟩,⟨Z2343,Z6094,Z2343,Z2343⟩,⟨Z3199,Z6881,Z3199,Z3199⟩⟩,⟨⟨(R Z485 u12 12),(R Z4664 u106 106),Z7741,(R Z485 u12 12)⟩,⟨Z1394,(R (R Z5397 u106 106) u107 107),Z1394,Z1394⟩,⟨(R u49 Z2547 49),Z6292,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3372,(R (R (R Z7092 u24 24) u74 74) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4873 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R (R Z5589 u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2774 u38 38),(R Z6508 u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,(R Z7224 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z147,Z4134,(R (R Z7409 u24 24) u88 88),Z147⟩,⟨Z1070,(R (R Z5176 u106 106) u124 124),Z1070,Z1070⟩,⟨(R u100 Z2062 100),(R (R Z5845 u106 106) u124 124),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2990,(R Z6758 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4477 u38 38) u102 102),(R (R Z7566 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1289,(R (R Z5299 u107 107) u112 112),Z1289,Z1289⟩,⟨Z2384,(R Z6136 u74 74),Z2384,Z2384⟩,⟨(R u63 Z3233 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4765,Z7794,(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5457 u96 96) u106 106),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2598 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R (R Z7121 u74 74) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4901 u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5654 u38 38) u96 96) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2803 u102 102),Z6564,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3733,(R Z7251 u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R Z7290 u82 82),(R u65 Z23 65)⟩,⟨Z948,Z5088,Z948,Z948⟩,⟨(R u100 Z1854 100),(R (R (R (R Z5719 u38 38) u96 96) u102 102) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2852 127),Z6648,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4208,(R (R Z7509 u24 24) u88 88),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5211 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2143,Z5982,Z2143,Z2143⟩,⟨(R Z3092 u44 44),(R (R Z6798 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z392,(R Z4542 u96 96),Z7646,Z392⟩,⟨Z1318,(R Z5341 u96 96),Z1318,Z1318⟩,⟨(R u49 Z2510 49),(R Z6194 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3263 127),Z7034,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z688,(R Z4792 u106 106),Z688,Z688⟩,⟨Z1503,(R (R (R Z5533 u38 38) u96 96) u102 102),Z1503,Z1503⟩,⟨(R Z2672 u36 36),(R (R Z6400 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3557,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R (R Z7318 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z978,(R (R Z5118 u38 38) u102 102),Z978,Z978⟩,⟨Z1912,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1912,Z1912⟩,⟨Z2906,Z6716,Z2906,Z2906⟩⟩,⟨⟨Z247,(R Z4272 u96 96),(R (R Z7527 u24 24) u88 88),Z247⟩,⟨(R Z1179 u88 88),(R Z5243 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,(R Z6030 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3163 127),(R Z6837 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4614 u38 38) u102 102) u124 124),(R Z7699 u94 94),(R u65 Z452 65)⟩,⟨Z1369,(R (R Z5369 u96 96) u112 112),Z1369,Z1369⟩,⟨(R u113 Z2535 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R Z7065 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4836 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1519,(R Z5559 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2731 113),Z6444,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3986,Z7379,(R u1 Z104 1)⟩,⟨Z1023,(R (R Z5157 u38 38) u102 102),Z1023,Z1023⟩,⟨Z2024,(R (R (R Z5811 u38 38) u102 102) u112 112),Z2024,Z2024⟩,⟨(R u113 Z2955 113),(R Z6744 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4388 u38 38) u102 102),(R (R Z7549 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1268,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1268,Z1268⟩,⟨Z2348,(R Z6108 u74 74),Z2348,Z2348⟩,⟨Z3208,(R Z6894 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z530 15),Z4700,Z7750,(R u15 Z530 15)⟩,⟨Z1399,(R Z5402 u106 106),Z1399,Z1399⟩,⟨(R u49 Z2551 49),Z6310,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R Z7097 u74 74),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R Z4877 u107 107),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1659,(R (R Z5601 u96 96) u106 106),Z1659,Z1659⟩,⟨(R Z2778 u38 38),(R Z6522 u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3680,(R Z7234 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4153 u38 38) u102 102),(R (R Z7489 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1075,(R Z5189 u112 112),Z1075,Z1075⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5869 u112 112) u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3013 u124 124),(R Z6763 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4482,Z7577,(R u79 Z341 79)⟩,⟨Z1293,(R Z5310 u124 124),Z1293,Z1293⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6148 u74 74),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3241 63),(R (R Z6952 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4771,Z7814,(R u15 Z621 15)⟩,⟨Z1456,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1456,Z1456⟩,⟨(R u113 Z2623 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3491,(R Z7131 u74 74),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5061,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5660 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u63 Z2808 63),Z6574,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3756,(R Z7256 u82 82),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3817,(R Z7296 u94 94),(R u65 Z27 65)⟩,⟨Z960,Z5102,Z960,Z960⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2871,Z6666,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),(R Z4225 u106 106),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u1 Z200 1)⟩,⟨Z1141,Z5223,Z1141,Z1141⟩,⟨Z2153,Z5992,Z2153,Z2153⟩,⟨(R Z3097 u44 44),(R (R Z6803 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4590 u38 38) u102 102),Z7667,(R Z402 u88 88)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5352 u96 96),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u49 Z2518 49),(R Z6202 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3268 63),(R (R Z7043 u74 74) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z693,Z4798,Z693,Z693⟩,⟨Z1507,(R Z5537 u96 96),Z1507,Z1507⟩,⟨(R u100 Z2683 100),(R Z6408 u94 94),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3575,(R Z7180 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,Z7336,(R u1 Z45 1)⟩,⟨Z985,(R (R Z5129 u38 38) u102 102),Z985,Z985⟩,⟨(R Z1922 u102 102),(R (R (R Z5794 u38 38) u102 102) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2910 u88 88),Z6721,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4298 u112 112),(R (R Z7532 u24 24) u88 88),(R Z269 u38 38)⟩,⟨Z1236,(R (R Z5249 u38 38) u102 102),Z1236,Z1236⟩,⟨Z2328,(R (R Z6046 u24 24) u88 88),Z2328,Z2328⟩,⟨Z3175,Z6845,Z3175,Z3175⟩⟩,⟨⟨Z476,(R Z4621 u106 106),(R Z7717 u94 94),Z476⟩,⟨Z1376,(R (R Z5382 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2539 113),(R Z6252 u94 94),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3326,(R (R (R Z7083 u24 24) u74 74) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4852 u96 96) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5568 u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z6456,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4014 u38 38) u102 102),(R (R Z7399 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1048,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1048,Z1048⟩,⟨Z2029,(R (R Z5815 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2965,(R Z6748 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z299 u102 102),Z4418,(R (R Z7554 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1277,(R Z5285 u106 106),Z1277,Z1277⟩,⟨Z2354,(R Z6118 u74 74),Z2354,Z2354⟩,⟨Z3215,(R Z6907 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4751,Z7763,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1407,(R Z5414 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2572 113),Z6326,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3413,(R Z7106 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z760 15),(R Z4886 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2788,Z6542,Z2788,Z2788⟩,⟨Z3697,(R (R Z7241 u82 82) u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z173,(R Z4164 u106 106),(R (R Z7495 u24 24) u88 88),Z173⟩,⟨Z1083,Z5195,Z1083,Z1083⟩,⟨Z2087,Z5918,Z2087,Z2087⟩,⟨(R (R Z3017 u106 106) u124 124),Z6769,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨Z349,Z4502,Z7591,Z349⟩,⟨Z1297,(R (R Z5318 u38 38) u102 102),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6168 u74 74),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4776,Z7828,(R u79 Z645 79)⟩,⟨Z1470,Z5509,Z1470,Z1470⟩,⟨(R u113 Z2634 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3498,(R Z7142 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z875,(R Z5069 u112 112),Z875,Z875⟩,⟨(R Z1789 u36 36),(R (R (R Z5674 u38 38) u102 102) u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2820 63),Z6594,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3761,(R Z7264 u82 82),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33512 ok33512)
