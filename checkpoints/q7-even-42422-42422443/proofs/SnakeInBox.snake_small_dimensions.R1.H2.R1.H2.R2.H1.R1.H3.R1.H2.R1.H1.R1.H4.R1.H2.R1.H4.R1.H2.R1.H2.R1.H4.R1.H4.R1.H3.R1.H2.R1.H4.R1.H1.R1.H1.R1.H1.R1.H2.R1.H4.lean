import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s10687 : Store4 := (node (node (node (node (node (lf 1138823) (lf 7047274567) (lf 136347495268392) (lf 1138823)) (node (lf 6107389979) (lf 2105535) (lf 1116992771199598646) (lf 6107389979)) (node (lf 35737953558553) (lf 3440993) (lf 14966161512) (lf 35737953558553)) (node (lf 5436383245) (lf 136347495268376) (lf 93463857561642) (lf 5436383245))) (node (node (lf 9664798854) (lf 16040714415) (lf 123158724870184) (lf 9664798854)) (node (lf 2214830105) (lf 8658034753) (lf 1135043453861691456) (lf 2214830105)) (node (lf 35738222026781) (lf 3424633) (lf 74772159954952) (lf 35738222026781)) (node (lf 6510223377) (lf 117661166649368) (lf 7248412728) (lf 6510223377))) (node (node (lf 9664831626) (lf 66528306077753) (lf 1116988373152940076) (lf 9664831626)) (node (lf 12215181446) (lf 3490073) (lf 1004423672578670604) (lf 12215181446)) (node (lf 11806208975238779568160) (lf 1134986279256293392) (lf 76973062160396) (lf 11806208975238779568160)) (node (lf 6510321755) (lf 95660598984732) (lf 111056043720772) (lf 6510321755))) (node (node (lf 9731956873) (lf 68727329235005) (lf 131954818023468) (lf 9731956873)) (node (lf 11142328850567594819598) (lf 3473729) (lf 14966227004) (lf 11142328850567594819598)) (node (lf 1646728) (lf 4295295000) (lf 76972793987084) (lf 1646728)) (node (lf 778319) (lf 123151745286172) (lf 778319) (lf 778319)))) (node (node (node (lf 2617319431) (lf 1621361843598311464) (lf 109963377033256) (lf 2617319431)) (node (lf 10478164998020038606860) (lf 2023663) (lf 1116994970222854202) (lf 10478164998020038606860)) (node (lf 66524279136281) (lf 3539297) (lf 630578719991365640) (lf 66524279136281)) (node (lf 100949364644900102929465358) (lf 100059853537304) (lf 4563894328) (lf 100949364644900102929465358))) (node (node (lf 11476770955) (lf 13577380161132323209296) (lf 1117005965339246632) (lf 11476770955)) (node (lf 2214797329) (lf 17249050873) (lf 1135039060915486832) (lf 2214797329)) (node (lf 68723570860061) (lf 3416479) (lf 909801898767892488) (lf 68723570860061)) (node (lf 1810643) (lf 1117005965339246616) (lf 7785513016) (lf 1810643))) (node (node (lf 5301985295) (lf 113643749955258445145505848) (lf 1116992771199516716) (lf 5301985295)) (node (lf 57728185999369) (lf 3490079) (lf 1004423674323501094) (lf 57728185999369)) (node (lf 11806492703664705568800) (lf 1116971880478507024) (lf 76973062193164) (lf 11806492703664705568800)) (node (lf 68725718605853) (lf 113254932512796) (lf 6979977284) (lf 68725718605853))) (node (node (lf 1237015) (lf 140754468946140) (lf 1117005965339246636) (lf 1237015)) (node (lf 16174669969) (lf 3260741) (lf 14966161476) (lf 16174669969)) (node (lf 14631420107) (lf 119852807553048) (lf 91263492096038) (lf 14631420107)) (node (lf 1827023) (lf 1008926169741606940) (lf 1827023) (lf 1827023)))) (node (node (node (lf 11208417415) (lf 8389500973) (lf 13422297128) (lf 11208417415)) (node (lf 188431) (lf 9445859000902036996286) (lf 138551887888448) (lf 188431)) (node (lf 66524279021593) (lf 3375473) (lf 765686708812726280) (lf 66524279021593)) (node (lf 1071978770998018190) (lf 13422297112) (lf 7248248888) (lf 1071978770998018190))) (node (node (lf 13624369291) (lf 204517216788594) (lf 1080987063388209192) (lf 13624369291)) (node (lf 6509830161) (lf 17249018081) (lf 9298276025712291807322) (lf 6509830161)) (node (lf 68723570745373) (lf 3383707) (lf 765688906225369100) (lf 68723570745373)) (node (lf 1108007568553853078) (lf 1080987063388209176) (lf 108857020432444) (lf 1108007568553853078))) (node (node (lf 11745222795) (lf 17181909238) (lf 113254932676652) (lf 11745222795)) (node (lf 12483674283) (lf 3457327) (lf 14965768248) (lf 12483674283)) (node (lf 178125514752004) (lf 1134986279256588304) (lf 76972793823244) (lf 178125514752004)) (node (lf 8389369885) (lf 131948911886364) (lf 108858899759174) (lf 8389369885))) (node (node (lf 14429642887) (lf 16980590812) (lf 1135024762163740716) (lf 14429642887)) (node (lf 1966224) (lf 3490127) (lf 122609103339594) (lf 1966224)) (node (lf 5436432453) (lf 138546786926616) (lf 93462515351594) (lf 5436432453)) (node (lf 106390194929471084095471648) (lf 95660598984744) (lf 106390194929471084095471648) (lf 106390194929471084095471648)))) (node (node (node (lf 22541666164741) (lf 7584210991) (lf 123151745286184) (lf 22541666164741)) (node (lf 1269911) (lf 8658067553) (lf 1135026961187029056) (lf 1269911)) (node (lf 104466155389082) (lf 3506545) (lf 74771354583048) (lf 104466155389082)) (node (lf 62128917192783) (lf 123151745286168) (lf 7248314424) (lf 62128917192783))) (node (node (lf 24740957921293) (lf 16712130775) (lf 1135043453861691432) (lf 24740957921293)) (node (lf 1368103) (lf 3293449) (lf 9298276037806919712880) (lf 1368103)) (node (lf 516143) (lf 79167790219280) (lf 76970377805836) (lf 516143)) (node (lf 66526963769369) (lf 2953117724) (lf 7785349180) (lf 66526963769369))) (node (node (lf 13892968591) (lf 8255135803) (lf 138546787123244) (lf 13892968591)) (node (lf 59927477723179) (lf 3391803) (lf 14965833788) (lf 59927477723179)) (node (lf 113812943986823) (lf 136347495137304) (lf 76971720179724) (lf 113812943986823)) (node (lf 138553499295962) (lf 1008908577555300380) (lf 7248478288) (lf 138553499295962))) (node (node (lf 10330573028833030774806) (lf 2105595) (lf 1135030259721961516) (lf 10330573028833030774806)) (node (lf 135252682399910) (lf 3490139) (lf 115455969452114) (lf 135252682399910)) (node (lf 5033730061) (lf 13422133272) (lf 93465736577066) (lf 5033730061)) (node (lf 1153045214564941984) (lf 13422133288) (lf 1153045214564941984) (lf 1153045214564941984))))) (node (node (node (node (lf 1130630) (lf 7047274535) (lf 138546786959400) (lf 1130630)) (node (lf 12550627467) (lf 2056439) (lf 1117002670965456950) (lf 12550627467)) (node (lf 66524816023607) (lf 3473761) (lf 7785513055) (lf 66524816023607)) (node (lf 7315529741) (lf 138546786959384) (lf 93465468403754) (lf 7315529741))) (node (node (lf 13422895238) (lf 1974385) (lf 136352864600104) (lf 13422895238)) (node (lf 2214830097) (lf 8657969249) (lf 1008923977697722454) (lf 2214830097)) (node (lf 68723839311931) (lf 3449251) (lf 74774039003144) (lf 68723839311931)) (node (lf 7583965201) (lf 123158724870168) (lf 6980042808) (lf 7583965201))) (node (node (lf 1155210) (lf 66528305946681) (lf 1135002771930857516) (lf 1155210)) (node (lf 31338833174537) (lf 3391773) (lf 122604942589964) (lf 31338833174537)) (node (lf 11806492703664705601592) (lf 79169132494864) (lf 76973599031308) (lf 11806492703664705601592)) (node (lf 53332555816989) (lf 100059182366748) (lf 111057654333508) (lf 53332555816989))) (node (node (lf 9731940489) (lf 68726792364093) (lf 136352864600108) (lf 9731940489)) (node (lf 11745452199) (lf 3506497) (lf 111057050353732) (lf 11745452199)) (node (lf 1663051) (lf 13422100504) (lf 76973062422540) (lf 1663051)) (node (lf 1843423) (lf 136347495432220) (lf 1843423) (lf 1843423)))) (node (node (node (lf 4764803079) (lf 8389533805) (lf 1116992771199516712) (lf 4764803079)) (node (lf 10478164998020239958028) (lf 2023647) (lf 1135009369000771642) (lf 10478164998020239958028)) (node (lf 35737953443865) (lf 3260777) (lf 747672308961034248) (lf 35737953443865)) (node (lf 1071978770998051014) (lf 1116992771199516696) (lf 5369200696) (lf 1071978770998051014))) (node (node (lf 13624254603) (lf 17181843694) (lf 1008923970718318632) (lf 13624254603)) (node (lf 4362346521) (lf 17249050865) (lf 8855446079352376918102) (lf 4362346521)) (node (lf 35738221912093) (lf 3506557) (lf 74774039101448) (lf 35738221912093)) (node (lf 103367511432038939215052822) (lf 1080981565829988376) (lf 108856349327420) (lf 103367511432038939215052822))) (node (node (lf 9731956875) (lf 17181909238) (lf 1135007169977434156) (lf 9731956875)) (node (lf 1333122667058085896) (lf 3424553) (lf 122606955462698) (lf 1333122667058085896)) (node (lf 565315) (lf 837748699823554576) (lf 909804095509397516) (lf 565315)) (node (lf 8389402717) (lf 117653515894812) (lf 7248412740) (lf 8389402717))) (node (node (lf 3691192343) (lf 17181942010) (lf 1135020364117164076) (lf 3691192343)) (node (lf 1425552) (lf 3293509) (lf 7785406532) (lf 1425552)) (node (lf 119860593516682) (lf 123151745089560) (lf 91266713321510) (lf 119860593516682)) (node (lf 1843297) (lf 1135026961187029020) (lf 1843297) (lf 1843297)))) (node (node (node (lf 13355901063) (lf 1957999) (lf 113254932676648) (lf 13355901063)) (node (lf 86441664369572614215221262) (lf 2105473) (lf 1117005965339246656) (lf 86441664369572614215221262)) (node (lf 1531963) (lf 3441009) (lf 74770817679368) (lf 1531963)) (node (lf 8781650092016033906830) (lf 113254932676632) (lf 7785119800) (lf 8781650092016033906830))) (node (node (lf 13624500363) (lf 2023543) (lf 1117015860944044072) (lf 13624500363)) (node (lf 6510092321) (lf 17248952545) (lf 9150666047623862812768) (lf 6510092321)) (node (lf 532543) (lf 79167521751056) (lf 765688907835981836) (lf 532543)) (node (lf 66526963769431) (lf 1117015860944044056) (lf 108858899480636) (lf 66526963769431))) (node (node (lf 13892706443) (lf 2097401) (lf 117653516058668) (lf 13892706443)) (node (lf 11678343306) (lf 3424567) (lf 14965833784) (lf 11678343306)) (node (lf 1630279) (lf 2684583960) (lf 76973062258700) (lf 1630279)) (node (lf 15101305051) (lf 136347495268380) (lf 111057654382666) (lf 15101305051))) (node (node (lf 14429905047) (lf 17181941980) (lf 1135026961187029036) (lf 14429905047)) (node (lf 31339772796967) (lf 3195219) (lf 111057922941002) (lf 31339772796967)) (node (lf 7315529803) (lf 95660598984728) (lf 93463052222506) (lf 7315529803)) (node (lf 106390194929471083827036192) (lf 100059182366760) (lf 106390194929471083827036192) (lf 106390194929471083827036192)))) (node (node (node (lf 22541666230281) (lf 7449731119) (lf 131948912050216) (lf 22541666230281)) (node (lf 1237135) (lf 8658067521) (lf 1117015860944044096) (lf 1237135)) (node (lf 137451705688218) (lf 3539313) (lf 74772159889416) (lf 137451705688218)) (node (lf 53331750412305) (lf 131948912050200) (lf 108858899480632) (lf 53331750412305))) (node (node (lf 1946296333) (lf 16712130743) (lf 95661806960684) (lf 1946296333)) (node (lf 30239724216359) (lf 3457297) (lf 74774039224328) (lf 30239724216359)) (node (lf 1564859) (lf 837748699420655632) (lf 909804095509299212) (lf 1564859)) (node (lf 104576584825608357357895706) (lf 4295295004) (lf 120953527566396) (lf 104576584825608357357895706))) (node (node (lf 1187857) (lf 16980598971) (lf 113263120072748) (lf 1187857)) (node (lf 59926403964941) (lf 3375425) (lf 122609103093820) (lf 59926403964941)) (node (lf 117661570228358) (lf 2953117720) (lf 76972793921548) (lf 117661570228358)) (node (lf 794719) (lf 1116994970222805020) (lf 7248609360) (lf 794719))) (node (node (lf 84628054252200188107210760) (lf 2105591) (lf 1117024657037197356) (lf 84628054252200188107210760)) (node (lf 135252682399894) (lf 3318163) (lf 120953527591004) (lf 135252682399894)) (node (lf 7315480589) (lf 113254932512792) (lf 93466273447978) (lf 7315480589)) (node (lf 1153045214564941984) (lf 113254932512808) (lf 1153045214564941984) (lf 1153045214564941984))))) (node (node (node (node (lf 4630585349) (lf 66528037642281) (lf 1116988373152940072) (lf 4630585349)) (node (lf 14698111115) (lf 2056431) (lf 9298276005921082507318) (lf 14698111115)) (node (lf 31339772715033) (lf 3490145) (lf 14966227052) (lf 31339772715033)) (node (lf 7315431437) (lf 95661806960664) (lf 4026990642) (lf 7315431437))) (node (node (lf 13422952585) (lf 13577380161132323242088) (lf 138551887888424) (lf 13422952585)) (node (lf 4362346525) (lf 8657969217) (lf 1117010368754810966) (lf 4362346525)) (node (lf 33539064438813) (lf 3375485) (lf 891787500258377736) (lf 33539064438813)) (node (lf 62128917192721) (lf 131954818023448) (lf 7248478264) (lf 62128917192721))) (node (node (lf 1179789) (lf 66527500640313) (lf 100059853537324) (lf 1179789)) (node (lf 57728185999399) (lf 3490077) (lf 76973062479884) (lf 57728185999399)) (node (lf 96718788228421268288241696) (lf 1116971880478474256) (lf 76971183144972) (lf 96718788228421268288241696)) (node (lf 8389369947) (lf 4295327772) (lf 111057922768964) (lf 8389369947))) (node (node (lf 10805715081) (lf 114852675792889672658419772) (lf 138551887888428) (lf 10805715081)) (node (lf 16040452263) (lf 3522881) (lf 14966128708) (lf 16040452263)) (node (lf 6107553867) (lf 113254932480024) (lf 76973062553612) (lf 6107553867)) (node (lf 1827035) (lf 138546787123228) (lf 1827035) (lf 1827035)))) (node (node (node (lf 11208302727) (lf 68727060930605) (lf 102258876825640) (lf 11208302727)) (node (lf 270363) (lf 1958111) (lf 9298167921729048674362) (lf 270363)) (node (lf 66524816023593) (lf 3309929) (lf 765686707202113544) (lf 66524816023593)) (node (lf 999912930287337614) (lf 102258876825624) (lf 5906071608) (lf 999912930287337614))) (node (node (lf 11476787339) (lf 7852679251) (lf 1117010363385823272) (lf 11476787339)) (node (lf 6509830169) (lf 17249050849) (lf 9150666042126304673878) (lf 6509830169)) (node (lf 68723839311917) (lf 3539325) (lf 74774576168968) (lf 68723839311917)) (node (lf 999917328870719638) (lf 1117010363385823256) (lf 111055641018428) (lf 999917328870719638))) (node (node (lf 11745239183) (lf 17181909238) (lf 1116994970222805036) (lf 11745239183)) (node (lf 1400875) (lf 3457325) (lf 1004423674591936554) (lf 1400875)) (node (lf 581699) (lf 9297996761853464100880) (lf 76971183210508) (lf 581699)) (node (lf 6510321693) (lf 119852807585820) (lf 7248478276) (lf 6510321693))) (node (node (lf 5838675991) (lf 140754468946140) (lf 1008923970718318636) (lf 5838675991)) (node (lf 1966254) (lf 3211591) (lf 14966227012) (lf 1966254)) (node (lf 13826089098) (lf 131948911853592) (lf 91266444918822) (lf 13826089098)) (node (lf 106389051217826615441096736) (lf 1135030259721961500) (lf 106389051217826615441096736) (lf 106389051217826615441096736)))) (node (node (node (lf 13356032135) (lf 7584211047) (lf 117653516058664) (lf 13356032135)) (node (lf 1319063) (lf 8658067577) (lf 1117010363385823296) (lf 1319063)) (node (lf 94905178124558541550665754) (lf 3457393) (lf 74772696727560) (lf 94905178124558541550665754)) (node (lf 7583965263) (lf 117653516058648) (lf 5369266232) (lf 7583965263))) (node (node (lf 7453250302387237781643) (lf 8121147479) (lf 1135030259721961512) (lf 7453250302387237781643)) (node (lf 15100813457) (lf 3219847) (lf 9298240000213807661152) (lf 15100813457)) (node (lf 516155) (lf 79169132363792) (lf 76969572450316) (lf 516155)) (node (lf 53332287348761) (lf 1117024657037197336) (lf 6980042812) (lf 53332287348761))) (node (node (lf 11745222791) (lf 8389615707) (lf 123151745286188) (lf 11745222791)) (node (lf 102266259726474) (lf 3473719) (lf 122610311200824) (lf 102266259726474)) (node (lf 12027664488512300269574) (lf 2953019416) (lf 909804095912099852) (lf 12027664488512300269574)) (node (lf 139103322218715) (lf 138546786959388) (lf 111057922818122) (lf 139103322218715))) (node (node (lf 117659959222406) (lf 974959) (lf 1080987063388209196) (lf 117659959222406)) (node (lf 93696104730989123407757334) (lf 3277139) (lf 122609103372362) (lf 93696104730989123407757334)) (node (lf 5436432397) (lf 100059182366744) (lf 93463857528874) (lf 5436432397)) (node (lf 140752589668572) (lf 102258474057768) (lf 140752589668572) (lf 140752589668572)))) (node (node (node (lf 9740061023700435124228) (lf 16175194319) (lf 136347495432232) (lf 9740061023700435124228)) (node (lf 1826967) (lf 8658034801) (lf 1135030259721961536) (lf 1826967)) (node (lf 1126004372998013082) (lf 3277173) (lf 74773770502152) (lf 1126004372998013082)) (node (lf 62127843434513) (lf 136347495432216) (lf 111057922768952) (lf 62127843434513))) (node (node (lf 3020038157) (lf 16577650871) (lf 109962840096812) (lf 3020038157)) (node (lf 12215238823) (lf 3490065) (lf 122604942196748) (lf 12215238823)) (node (lf 1564855) (lf 79169132396560) (lf 76971183112204) (lf 1564855)) (node (lf 121510733439179) (lf 136347495235612) (lf 7248609340) (lf 121510733439179))) (node (node (lf 10035389081661512728588) (lf 68727329366109) (lf 119860189937708) (lf 10035389081661512728588)) (node (lf 59927477723149) (lf 3408193) (lf 122610311200828) (lf 59927477723149)) (node (lf 13490503816) (lf 100059182333976) (lf 76973062357004) (lf 13490503816)) (node (lf 778331) (lf 1135009369000722460) (lf 7248609368) (lf 778331))) (node (node (lf 3959660571) (lf 2105583) (lf 1135043453861691436) (lf 3959660571)) (node (lf 1107989974220062870) (lf 3375457) (lf 122610311331932) (lf 1107989974220062870)) (node (lf 6241787973) (lf 117653515894808) (lf 93463052255274) (lf 6241787973)) (node (lf 140752589668512) (lf 117653515894824) (lf 140752589668512) (lf 140752589668512))))) (node (node (node (node (lf 1105927) (lf 1621357445551800360) (lf 100059853537320) (lf 1105927)) (node (lf 85837127663781805736280076) (lf 2056415) (lf 1008908577555349562) (lf 85837127663781805736280076)) (node (lf 66524279136297) (lf 3514795) (lf 630578718380752904) (lf 66524279136297)) (node (lf 12249124504285802479628) (lf 1116988373152940056) (lf 7248216114) (lf 12249124504285802479628))) (node (node (lf 9597722763) (lf 13577380161132323242064) (lf 1008919572671741992) (lf 9597722763)) (node (lf 6509830173) (lf 8657838145) (lf 1117015866312949856) (lf 6509830173)) (node (lf 68723570860077) (lf 3391869) (lf 909801896888844296) (lf 68723570860077)) (node (lf 12470512453668972421186) (lf 136352864600088) (lf 7248609336) (lf 12470512453668972421186))) (node (node (lf 5301739535) (lf 113643749955258445950812216) (lf 1008906378532012076) (lf 5301739535)) (node (lf 57727112241161) (lf 3522845) (lf 122604942688268) (lf 57727112241161)) (node (lf 11806492703664705601568) (lf 109960826814480) (lf 990868890009960460) (lf 11806492703664705601568)) (node (lf 6241869853) (lf 13422133276) (lf 5906235460) (lf 6241869853))) (node (node (lf 720655664502898824) (lf 114852675792889672121417788) (lf 1008919572671741996) (lf 720655664502898824)) (node (lf 8781505959233624260750) (lf 3547567) (lf 7248535620) (lf 8781505959233624260750)) (node (lf 120410416439435) (lf 117653515862040) (lf 765703199876530214) (lf 120410416439435)) (node (lf 1827031) (lf 138551887888412) (lf 1827031) (lf 1827031)))) (node (node (node (lf 13355786375) (lf 7584194605) (lf 1116994970222805032) (lf 13355786375)) (node (lf 221199) (lf 1958079) (lf 136352864600128) (lf 221199)) (node (lf 66524816023577) (lf 3285391) (lf 7453250292487068925960) (lf 66524816023577)) (node (lf 1071978770998050958) (lf 1116994970222805016) (lf 6979813432) (lf 1071978770998050958))) (node (node (lf 11476885643) (lf 7852679219) (lf 1117012562409111592) (lf 11476885643)) (node (lf 4362346513) (lf 17249018097) (lf 9298167939321234718810) (lf 4362346513)) (node (lf 68723839311901) (lf 3359103) (lf 747674509326467084) (lf 68723839311901)) (node (lf 1108007568553951382) (lf 1117012562409111576) (lf 5369266236) (lf 1108007568553951382))) (node (node (lf 13892722831) (lf 2040054) (lf 13422297132) (lf 13892722831)) (node (lf 102816082649227) (lf 3359023) (lf 122610311200818) (lf 102816082649227)) (node (lf 680003) (lf 1116971880478670864) (lf 76971720081420) (lf 680003)) (node (lf 68725987057693) (lf 123151745122332) (lf 7248609348) (lf 68725987057693))) (node (node (lf 12282159239) (lf 140754468946140) (lf 1117010363385823276) (lf 12282159239)) (node (lf 16107552912) (lf 3391821) (lf 108858899685446) (lf 16107552912)) (node (lf 14631395466) (lf 136347495235608) (lf 93462246866986) (lf 14631395466)) (node (lf 106390194929471084095537184) (lf 1135043453861691420) (lf 106390194929471084095537184) (lf 106390194929471084095537184)))) (node (node (node (lf 1122313) (lf 7584211023) (lf 119852807749672) (lf 1122313)) (node (lf 1319055) (lf 8658067569) (lf 1117012562409111616) (lf 1319055)) (node (lf 94905178124558541550600218) (lf 3482023) (lf 74774038904840) (lf 94905178124558541550600218)) (node (lf 5436465169) (lf 119852807749656) (lf 5906137144) (lf 5436465169))) (node (node (lf 1155085) (lf 8121147447) (lf 1117024657037197352) (lf 1155085)) (node (lf 15033704592) (lf 3285391) (lf 9298276029010826690656) (lf 15033704592)) (node (lf 516151) (lf 1116971880478343184) (lf 76969840934924) (lf 516151)) (node (lf 66526426882073) (lf 1135043453861691416) (lf 7248478268) (lf 66526426882073))) (node (node (lf 13892706439) (lf 8389615675) (lf 136347495432236) (lf 13892706439)) (node (lf 33538124898317) (lf 3359035) (lf 14966161464) (lf 33538124898317)) (node (lf 118211393167559) (lf 4295196696) (lf 909804097791148044) (lf 118211393167559)) (node (lf 16980386013) (lf 102258876825628) (lf 111057923014730) (lf 16980386013))) (node (node (lf 48932092846089) (lf 115457138689183988937637950) (lf 1117015860944044076) (lf 48932092846089)) (node (lf 135801968320663) (lf 3424599) (lf 6980100176) (lf 135801968320663)) (node (lf 7315480645) (lf 4295327768) (lf 93465468141610) (lf 7315480645)) (node (lf 123709958095008) (lf 4295327784) (lf 123709958095008) (lf 123709958095008)))) (node (node (node (lf 110510650499207) (lf 16175194287) (lf 138546787123240) (lf 110510650499207)) (node (lf 8191210140627507527822) (lf 8658034785) (lf 1117024657037197376) (lf 8191210140627507527822)) (node (lf 35738222026797) (lf 3309941) (lf 74774038937608) (lf 35738222026797)) (node (lf 7584096337) (lf 138546787123224) (lf 5906235448) (lf 7584096337))) (node (node (lf 3020136461) (lf 66528306077785) (lf 1008901980485435436) (lf 3020136461)) (node (lf 11678310534) (lf 3424537) (lf 76972189843468) (lf 11678310534)) (node (lf 1564847) (lf 1116971880478375952) (lf 76972793724940) (lf 1564847)) (node (lf 1810525) (lf 138546786926620) (lf 7785480252) (lf 1810525))) (node (node (lf 10035389081661512728584) (lf 68727329366077) (lf 123158724870188) (lf 10035389081661512728584)) (node (lf 1351139265865949196) (lf 3440961) (lf 14966161468) (lf 1351139265865949196)) (node (lf 13490503816) (lf 102258474024984) (lf 76973599227916) (lf 13490503816)) (node (lf 778327) (lf 13422297116) (lf 7785513064) (lf 778327))) (node (node (lf 6107144219) (lf 2105567) (lf 109963377115190) (lf 6107144219)) (node (lf 35737953558569) (lf 3408225) (lf 122610311397468) (lf 35737953558569)) (node (lf 7315529797) (lf 123151745122328) (lf 891806189405831210) (lf 7315529797)) (node (lf 7986815079) (lf 123151745122344) (lf 7986815079) (lf 7986815079))))))
set_option maxRecDepth 524288 in
private def p10687 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6d425640c182220e6a008c011018105160558144802b005405f416b837205aa139c37f03660df2134c1b9036e11b20c4c38108ee06d4237417b82f6062200ec2b90039098e117805484bf00bc069425d809215320fcc12b064d0456094811483d3029419841e5809e07e20d8c23d036101e6055807883c70aa4125417986120b940c8416b853e0b0a0b4c195084d03ce01480d2813b0274143827f03c6079413581d8813b0a1c13f8269013a03cc28284ff04c61382079c0f304ba098426f40f389fa097c26e409d82d205ac13f828b049a05e426084fd09fe1354120847d013a09cc26680d909b9027626a809d051603f4264848501e6133a0bcc27f051609340b581e903ca05e417483eb09621264095830b09a10ba60bc82e909ae134406c84cb06bb00a402142e983c60ba40e1849d096e04ac185c24109c10ba61f283ef021a0efa0f4c1e303ca131c25e8241096e12c40e183ee82f3078c0f282e907a905a60bc81e503d205a2174c479038611ca0bcc2e902f206140b5828704fe0a2c27684d3049a090413585df09b10ba60bc80dd02f6136a0fec0b3054e04cc2cf81fc8337066c02380b10902017a0bcc4f502f213a213bc29f03de0d74124422980da02b40da829905d607ba0b5c16b09e214040bb84e482d707940f4822902d6130a114c501030a13920d1c2e90451028e13b830a811f07440d1803b01460a5c097808f0b8d09461578250894f02d425345eb851208aa2f4c28304f609aa2d2c031006604722aec0a50b8d04fe1478281027d081e00e82b9040d08061008206837b06f42d2413f827e15722efc25f08f9157611580ec896b04d412b8252859b0b34099411580fa095c08a44a78562179a252c029000511d6252855d08e90b0e053807f0386042616181ee81eb0424035823701e912962ae82110969128e25185a70486177a251c23f048a16a21d1c3a3094e128a186c20506190b4e05682d2874317a425281b9074117a60d981b5074d0b5e107820b08f907060e581cd03820faa163c22100b204ea08bc11704cf0b5c16e41bb84b206ea12ac25504cd06c603981b08123024402f4087858e021a195c25502aa0cac133444d889a04ca2f2c0b503cd175615981f48a9300fc2a445cb816a069a0fbc0b503ed171e0a38087058b0b14171454d82ca086c0c441a7855a069a198c12f06610c6e059831a865b0c5411342d383e60b4c03d408f811e0cb2240c5e503e505160a2844d858201ea205c5e301f90cb60a382cd00b90b1e163832c8103020412c8116837702040dd43db843e08aa198c29b028d0cbe03f81c904aa06ea195c2f906550ca60538136864f0294191c2a5028d0c7605a85e6859b0af417140df828e037c16682e085870b0c043431b854e051c2cf8136863300ac021431785ca0c6a0fdc0b503f50c5617481f285830b04171430d842e08a2183c13705d30c1418c42e78436038215bc2b705d109b611180f083f3087409d40418082000401041f1843a08aa0edc1570361069e0f181f8809707940254101861a04020aac1dd0bd905260b9854c82730aa413641338266052209bc1db03e103d609b80f481c304e40704145826605120a1c133028505060998140829b05340aa414f829e069a0ddc1dd037506260f0818885cb0b9c1724093860e024a162c30705890bc618382f085f30c1c17c42bd860e0af2160c30705810c3e18b831485a30c5c16842cd862e0b3217bc32305ed0bbe194832685b30ca417742d786520b62129c33104a50b2619882d684ef0c3c18e4253865e09da049c2c90125045609a8114822f04d408b41ab83be06aa0f7c1db03dd07b60ed81ec83fb02cc1ed41e783c607f20c8c2a704a5039e09f80e6831b07a40c6418b83d2062a09dc1e9032103e609e80f881fb04f407e4119827604620d8c1e7036106be0f381ae81f704f407d41ad83ce06b20fbc1e303ed07d60f181f483f7078c0fd440783ce17a218fc13d0bd50bae03c82d386020afe19182be85970c8c165415186460b4a02ac23102960bac18f405180aa0144001414b829605421edc1db054e07ba0fcc1d703f1012e042804b013d0b1e17382c6871302cc20541f383b607ca1aec30106430c8c190430d861a0e241b0810306b90e260878109080d0c360888107021a0e22080c10106190bee17d83e307b6047c1e9440b83b60a9c0f7859f028d0bee17d84570242113208dc13b02350e2e006802082030e2c085810108150e2e20e810509010c361c5836f01fe0e7217dc1250256122215cc30d05f60ae208ec13b023907f615981fc894f06dc0da84a685d70bec17545c1850a09e4115455d841e082c23c42538266094a2acc5c7030a15620b5c02b02d5155616d82cf86620b3a161c2ff06520b0a295c02b02d9149e29385cb0a9a1702293c52702f205dc2ae45278baa06142aa45218a4214ac0bb85268bdb01fc0dd454d82f605dc2a6418f83d201640c745a5805605ba2cfc2e3060b0c1c182425381660522077c05b01dd093e129827b049d165e2cb85a502fe167a2f5c23d00e603ea2f4c23d00e606ba2f3c1e303f90bd6019816c84e700a407180d2831f08840c7419383d208840c9427184e209e413942ed83d2063a15bc2b705e90ad615a82ec8bcb0c0c15dc317057501c603880028bc701bc00145e1802a03020a3c133028d) (ReplayFast.packedGroup 6 0x2411582890746035c12683d681a7034c00480ff858608aa06fc0e90745034e074800904560a241d183d701670bd417580b301b60f72059c1810a6100260f280e904460a4c13d82ab055e0acc069806307be002429285d1006e166c064815f0165002607f8008816710442108425016604b406f40ff80b602f60af817100de03fc05e859907c215aa0b8c5db0b9e05c429585d68013057c19e8516800b001400443df81d209ec15582af01a6018c1ef43e582e6143a1efc0f302be0f7c19e820302fe16221f0c0c700150f7e0af833d0aea03642c5433d80de03fa12fc51b02fe14620bbc5d302ee1722004c0c7001105261b28429021e104a069c0e904f60abc19e814901a60f5c06bc0d70a81034612f80d0867b03a4157827b0292034c19e83d70a620f7606c853687af01bc080433d81d2060c0a480d306790e8e069814886a30d4429143998222042c1f1426b8222042c2474131826209ac1eb812707c90cf619e80dd01b214ca19ec54501b6160217ac5990a72036c2b942eb8aea14f406d85a085230e8c1cc417582ea0cf206bc29101ba035c2bc42918b22036c2b8426b823e04b41ee4131825604c4092848a84930aac135423b853a0922114c1cf04510846108823b0b7e090c2da423b848209142dc400b800a002a100c2010a7908462c9858f047e1632103c2f50291080e103820307bd081e096812b07cd080e098849080130024101820680a30144073409d841e08442544075813a01d2118c09d0475082604e8290813f027404f40a38462028c1044277815a08d413b41fb82c20baa0eac1d503f505160db814487b3082c18b43b5812e179a194c2a3065104de0e581368647085c191430780ae000a176c12b0635095614b820b04a90ae605382b88583072c18341e781560b02057c0af0265001e00384f6809f013c1764155838605520ecc1e703b10c8e107832287570aac1154367855e08aa1a3c217062d017e085805e866302cc1914327833e073418d42b5852e08341324283814e073c1d842478506078a03cc1b500f108de07180ec82f30a9c0bc4103846e040c123407f80fe071c09582b485d302ac198417982f20ba216ac19905a90a6e15681fa80f301b403c41f5840a07d2133c12f05350456133811485ab085c16a419380b2064a183c19f04160c1a18cc111021a0e7a084c07d039a049401f810884d309a41d54185830a15940c283190ab50c2e0bf830a863306140bf8550861705cc2e142f383720db20a6c2af029a07c40ad42e7843a056a16bc04f03790ae6107819f039a0c1a058c0b105710b361fc834700360de20bec15702f9034e01980d2856f048419340878392021a15ac03f0ab90a6e14d807f0392157208bc121064e01f408b42738186031c124424b821a06420c2c24b030206142ed424b8b9e060c2e4407580ea027a116c559030605fc2a740c1821a03020f0c3b50216127a0eec10b076d076e16b847b042212e20d8c1b1002a023209bc19f026d04260538108810b021400141ab84fa09ec0d541d7855a075a0dec21d05d905f6027813a829f038c00a414d855e076a003c00709ce060c0b984bf0632138a0a5c15703c9001e003817d02fe13ea003c181049605340de814b029e001417982b502fe05c425d84f3000e00ac00141bd837e05fc0b881bc829b05fc262400783c2077c003800f029a13ba0a5c14b056e053a0dec4fb098a13cc0de84f8829f08b40ee81df029d009e013802b05d9092e275817f0a0504de1518136847704f411d829082df00cc0b7423d80920b9a0fac235036e09220ebc1d703e9076e11c824a8357055c0ed809b0275017e057801b059a017a0d1c06d036e06aa0c4c157058d035606a830a811b08f4046410784420874076401d8346007207fc36701fe041c086847e81ff120c07f848e82eb060c0b9853a8117062404582728293149c0ba817f02910efe1d983bf02fe060c29c43bf8a7a06142ca43b38b4216640c0854087630a7c0f741498292060c2a54175876205d40c085c48763154c0b88556875710cc21581b706d50b0603d82c1028105a60cf8168874704341d9430785460c1c11343678822108c081840886c71044211810f06c509a6134836f03660d9a134c1b904d10c5e18b833087430e24219439b87ee0d6c087840086470c5c191432d847e098a18bc31706590df6002826286a314840b8817f0a51039607280be80ab001402a434b884610840dc836283470a8c0d1433d8a8205d42ce433b8156043c198c2a502650cb6152822685ab0a8c196428f854a089418b8322812b025404d8066851b117c0dc837881ab0354091812f07b10356246812107d900be0948350805b0a3c14680d5005e00b404f412986620cf4094834a85a30b4416a4331824604bc19d42e9816607ca08dc2e9023500be01780d486170f842438129093909fe13f833106160ec2198c1b9036e12aa185c1b307550bae1d083a285d3026407d42c384fa0a24125425d84ba0bc4171406f81f603e403780be84bf097c08d411d81fa026408e41ed815a01ac0f6414580da051215cc29f03e507b617581ec85170a7c21b4269836a10b2100c55b0482157a0d5c2350355007615181f28017002c00e8200811b01cc07e408b84d20622043c07f010e0952044c089011a022a143c28504fa09aa13fc4b3076a)) (q (ReplayFast.packedGroup 6 0x166061805585660f6a004c24f00aa0164004806d02c2025c2d14059849e0154002800900da14540b082cc80ab093c004816101a5002612780090b2e0584059404584420164073402986660d1408783428013093c0b0834b00d60efc0048019800a0112004c009049e0062004c24f0202002200cc31f03f5004606180f1009a039a004c01900520d74127800901ae004402a816101b20e9c1d282050aed00a629f85430a0e14e429a823f06f9006600880dd00a9002600481b901ae093c008805501b2037404a80190052076c13885e901be038200cc5070a8614e429a801904c50026127805b001211d402a40958a1a15dc2b9857b0ade006419640118b12164c289821106fa1612004c24f04e20a1c2f481a900aa03840088009035e000404d80f10186039c252809480ab128c28b859900aa16a2070c20f04fd037e0d4800880ab0154117858681af093c06f80d701c20dbc10784a281c3037c12780d7037209a41a583bd033e083c0e682b9007e0ca410b821905fe10a420282d902ae064c0b1818681bf093c219836b01be090c12280770a59037e218836b049e09a41a580df041e03c4143841902fa02ac2138169068d037e218824f086610d410684a281af0bcc21b40d185c60c1409b4011880e178400881ac818f10cc0d28344818703ac00280ec818305bc0c7409787f2118c1028460805b06340c582c7012e026c01640bb81820db405d841a818303040f040bd83ba128205dc10f086d02ce0358362811706541914089838a095203dc2ad03a901e614e830c80eb04441a74071845a17342b181810bb101b606f839a80b701b402d406f821a042c1d4406d8522042c088849a80b71064219810f06d5002e1628088801301c40d74005801200141fb800b00b60ee409083f504b6092202dc00500120fdc0058403025e0ee2004c0050012113c2f28009000a003c06f814d00b6003c00480050165016e22f806f03f900262f280e9000a003c06f800908ae0ddc21d8455037202b41e2807508b201bc1d8806d05fa052c02d82cf047a1142036c00508a60ddc22a80ad08ae06e4074843b076201b4180845105ee07940a981a280eb06e4074800508760a0c114830108a6054418f805b01ea1112037c1bf00f101b61bb845300da115405684570372037c1d8806f06020bf415f82cf00f6031c11e405b817202ec04684448013001400780df00b601d40fe81bf001201e615583ab050a09ba004c00501be064416d82cf05be0c8415f81fd054e002c07480c300f203440a581b101ae022c221846b0012112a045c12f04c2040c1e14075800a037c0748477087e0dfc03a82a10156052c099846705b6086c02482cf01c202e405d808d088d016e00280df01d2022c0d8814b00b611dc21f837f088e119c05d80bd01e9016e0c882db059e035c0dc805b06e5035e22084490176035a068c3cb025e11c203ac07501d2001423b843f06fe11b406882a1015608d409982df05b60bdc19082cf034609cc0a9823d03ca119a068c47706fe11b415080ab00da1132061c383025e0d5202dc37b00120dd2005c0c3000a0d6c00280c307ee003c20082a10016088c02d80ab021e051c16d82cf01fa0342005c00501860d6c005800f0801002e00b800501860fdc08781410542050c0a2800b05b60ff41f982cf01fa0232061c12d01d2088c02d815b018504b60318005001e037c29b858b03021622061c0050446016c22780c306f2042c096415b818600540af40c381a2056c28e80c30ad9056e06480c50a1503462c780d10a25053600285e501a5050e1508142825b03a400280b9002a079422d8379089e04b421e40fd800a03a407e83f0828300140dc85e507fd04b6055823d0aaa050207ec0b9002a08f40f283fa81e7018c1df40b381be034c232845f039602ca06fc0df08ae042c1c040df821a04441bb40d7888208f423440d3851a118a05ec2d1047902ce22781fd08bd0266232844f078e099c22e4075800a1794045406f81161154229845704ee0dda035c26b072204341d34067816a019a015c099006a178a009c10f0741002e03581e6801302ec11e400580de094403a800b00c601bc0748009002a088c02d8013020202cc0024013811a03f4205801300560b5c0ad40b38166034c05e40058ad6169c28b80050b31034e06880d90ace00142b940d18ad200142c440bd8aee03642c740b38a1a03642894075801603a4079400b8016003e15780fe8017002c03780e9001200541d980f90201002e03782510016025403780e90012005407e800e80df09ec2f5400f81be02ca005c00900ca0184007800b05ce056c11582d7050201bc04f8031000501be004800f00160b9c115827b00c20194074806f01320024173822b050201d2005c009001e053400580e9002a0234059c1010165002e2e080e901a10026004822b01a6018c00580bd02be0a1c10185b2817b034c031800b001208ac07481e50446016c06b8289058602f206bc52b06a1002e004822b01d2034c031815f050e002c06b80d90b5605fc2d840d781e6080c2bf400b844603a40f280d300c6035c02d812d02e20364005852b02e605fc2d6400b8b5e002c064858a82e303a4004822b01a6018c143815f01e6080c2be817f0b0104b6079812d01b2097a096c5110a560f9206bc52b061605da069c0d301d2) (ReplayFast.packedGroup 6 0x11415b82e1061e0b8c17c82db0242029403e8013021a042c03b8101063e0eb40ef82a5022604d401883af009601a4049803501c6053c019802d070e012401b4035810a042c00280bb054a043401a8167064e00dc023805b042e089c03d806e80630b240ef81350202096404080cd006200ac0b18155065e016c0eb83b68063040403b809f01f600c4119801504a6085c01b4013800a093c05d8013003e001c02280c300da000c1a9836f053a0d84052804f06ca063c0b3807f06d1013e1b0811f0115004e127806d049e004c00f8007008a013c09283ba809f004c02780a10775013e1278013083a04040278073082a08d40db81df000e001411b80630056178c00f8065008a02ec1078055082e059c2098051042e01ec02f841e80ab083c20e829d077610740db803f0212021c02d81a7083d013e002824f0176004c20e829d003e01840328077013e021420b83bb041e00fc043816b083e172c02d4013803e093c00280bb021e0a940098085085e0ef403f806c8027093c00280bb0026083c0364013849e007c003806d020201940308077013e01cc07b85e30156001405d82a5021e018c022811f046e051c03382e302c60be4027843900aa043c0dd842f00f609a40094055800a02ec0df829b00b601ac02e81670851013e00280bb054a02ac08f814705ba0bbc16d810f020201940308077013e01cc21681df04ae0ad403a80910b790116022804f081e1034087835e808b0114027c003000a020c11b811880230e741cf8357072e0a74008401d821604441cc84a1092e0a5c008c20d03920caa003c24f0202007c001801d0022001c022c045021604442444045871e04341c640078022093c080801f000601540468005017604d4027829d040a04440868319000e0e5412b8235008a094c1888225041a01b2022c10d0222085c10c8037070a063c0b38044809f004402a824f017a004412780050176018c036820d024e013c085854906b1017610b81990661013e127806300da049c00280bb041a15241f14011849e040400f8003003a015402e84390022103a00ec01d018500461b7841d01560404046842d03be001405d829704ae048c0a382db05ba0bbc036820d056a01d4048828f0426085c008804f0851024614b80a3042a07fc25a4075845e01d41de405d849e007c001805500ba107c080808d082a08d40ef80050176030c036820d01220074206812700bd007600e80cf05120a1408e4091800a084c10b80110826013e019804e80bf095c14e84b506220c94112824104c90176002824f0176040400f800300aa043c1b880c300ba004400e80cd06be095c08b835280bb0a2407c4055850e00140088287003e000c019804f00c6081a028c41b0832104c05682d4808f001405d8195006e10a200ec0cf00a1006e1aa801d07a2011c1e7801b07aa0a6405683b9078a034402a401d803a0f4c04c8366803b011c1e78097078a043c02383cf037205e200dc05d01360f4c1dc8111008e0f3c14f805f015a07cc180832100360f44102823b04ea007200dc047079e026c1e9829f00be02b40f9830305760ee408880050672006c04882d28137091c04c82a900be0ee411883c3020a011c1e78139037e025c0f6405f808e0f3c04c81b9036a0f4c1e582a9048e08e409f820880bb011c04b83ce80ab042c09940478186011c136805507a1011e1e28047079600141e882a50772042c17482df0642129c0fa83d2808f02741e8805d07a60f1c25383390132026c1e4819d008e0f14152805e813b01741e98099056208aa02ec05d07a20acc04e405d80ba0f1204ec31d06720f1c1e282a10132026c1e48047032e017e02f83b880bb02641e3809b00ba0f2204dc15703560ed409d405d821e02ac10b809b00ba0f542e583388137085c0ca83d880bb011c054819500b9026604e83d101360d5404c80b1079209f4109831d0672065c0548047078a0176087833b062e0b8c15e82f102f6017204ec09b06aa026405883c9000a087c19c83c103ae17541ea81d3078a065c14a83cd021e097405740998132026e16183d281330f3c0dc809b07a2087404c83c88137026c19c81a50139026e056800501360f441e983b9037202d408383c8816b0a8c0cc831500f102c613e80b1063a0ce2058c21d044203ba04ec09d03720d5204ec0b106120b941e2824b0771026e00283d1015a084c14482c103c60f5204cc00506720a7c0cd801b0771025e0cf81a107a2001419c4095812a0a8c145409588620a742194077827a040203ac11503d101be10583b680d701ac1de405780ae07041f681c507d100be06a81a1005d015e0e680568027042c009406b885e070c219404d82b20132033c02b01f50116060804480af0744033402f805e04a41a68121068100560c7801500ad0136026813a80cf071c2574059887210cc0e783bc80af063402b80be809b014c183403780de124c088803680530134014402b813600aa026c04d021601d2026c335021a0cda01bc06f0725002602c816101e2030c0338009016a069c02681f7006e074c04c405980b20022033c00900d60ac4033831d01e1019e0358009056203fa026c04d00cd01ae004806b016a179c13c827b0b96001404a81010176046c10781310b6e16f428f80c900ed02560b08203013a164203bc24500ee0dba035c00901e2))) (q (q (ReplayFast.packedGroup 4 0x10a2011c2e503f21072010c005068a0ef420081a1039a007e176841c803b007421b8439077a107400f808f0689007e20e812f03d20b7417781f70112074c217401d886e10e420e83bd014a10cc00e840504320b0200ec437077a107421c843300b204bc1c4831b069609a40cc81890851006e003815702b9004e2dd81830a8d00460098022801b0e2c0068010802f00ec00b400b83a2002c0f44017807a006a00ac2af07b5004e00380208023008c003c0f3049e01b41278101063e093c01680130022044424a802d049e004c0088111003e019403080770056027c0428497000e011408982fb0732005401b80050176005c02d8165003900ae008824f00260e6400f8063000e0114089811105f6001411b80bb020200ac0b1801d002e016a00ec1d703ee074c00e401580260044088802d003e093c003804501ca05f400a849500da058c0888113000a02ec1cc82fb002e016c2e580310039005e15181b5021100460168013003e018c1278007008a001405d839d040a0d5c061806d046e049400b8189031e0e54008805b0366160c2b080db0bb900460b185cb002200c60b38002802f001c002824f002602ec016839d0172005c01b8195040a01e418982cb019500b6009824f021a042c1ac801f0006001412780bb003e01840328063000e) (ReplayFast.packedGroup 3 0x6c15582790016014c0de85a502ce001c02b81d90025006e10e80270085001e003802e8033001c0144017800e03c200ac007016d004601b8148800f002412780f3000e02ca006c063008100160028024801700640618185077e006c0058015000a005a005c201001614f42ad8011018a003429740118ab614f4064850880030004008400b849e002a00dc24500e1005e00b8349007e0cfa005c00b003610cc0eb801c80170ef4200841d001610e400d81d70865002e0028345007204ac005401b88020ef40e68021086e0ef40f5801b018e007a00dc1eb0042025421b83bd014e008c184832903de06641a582690036)) (q (ReplayFast.packedGroup 1 0x14001800b0002001c0ba800f0032065c0084001801a0004004400d82da000c002c0050011001e00680088007001c10e804d0005001e0f882b3002a) (ReplayFast.packedGroup 0 0x2e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10687 : (runProg 5 (evenMask 217) (s10687,get4 s10687 0) p10687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u90 := (R (R (R u82 (R (R Z911 u66 66) u81 81) 82) u84 84) u86 86)
  have u114 := (R (R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84) u86 86)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u122 := (R u90 (R u82 (R u74 Z1334 74) 82) 90)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u98 := (R u114 (R u113 (R u82 Z2577 82) 113) 114)
  have u73 := (R u106 (R u90 (R u74 Z495 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z501 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z504 74) 90) 106)
  have good : Claims4 f s10687 := ⟨⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2597 49),(R (R Z5206 u84 84) u86 86),(R u65 Z24 65)⟩,⟨(R u15 Z634 15),(R u127 Z3252 127),(R Z5606 u96 96),(R u15 Z634 15)⟩,⟨Z1400,Z3760,(R (R Z6704 u116 116) u118 118),Z1400⟩,⟨(R u38 Z1937 38),(R (R Z4950 u76 76) u86 86),(R (R Z7437 u94 94) u104 104),(R u38 Z1937 38)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R u127 Z2852 127),(R (R Z5273 u36 36) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u15 Z759 15),(R u63 Z3271 63),(R Z5752 u96 96),(R u15 Z759 15)⟩,⟨Z1503,Z3860,(R (R Z6841 u98 98) u104 104),Z1503⟩,⟨(R u38 Z2045 38),(R (R Z5015 u36 36) u76 76),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u38 Z2045 38)⟩⟩,⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),Z3086,(R Z5325 u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,⟨(R (R (R Z967 u81 81) u84 84) u115 115),Z3437,Z6088,(R (R (R Z967 u81 81) u84 84) u115 115)⟩,⟨(R Z1627 u24 24),(R Z4767 u78 78),(R (R Z6980 u92 92) u118 118),(R Z1627 u24 24)⟩,⟨(R u38 Z2350 38),(R (R Z5073 u78 78) u86 86),(R (R Z7741 u98 98) u104 104),(R u38 Z2350 38)⟩⟩,⟨⟨(R u88 Z385 88),Z3196,(R (R Z5379 u36 36) u86 86),(R u88 Z385 88)⟩,⟨(R Z1154 u24 24),Z3617,(R (R Z6532 u94 94) u122 122),(R Z1154 u24 24)⟩,⟨(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116),(R (R (R Z4926 u76 76) u84 84) u96 96),(R (R Z7028 u108 108) u116 116),(R (R (R (R Z1870 u98 98) u104 104) u108 108) u116 116)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5144 u78 78) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z2671 u36 36) u50 50),(R (R Z5237 u36 36) u84 84),(R u1 Z91 1)⟩,⟨(R Z696 u10 10),(R u127 Z3257 127),(R Z5661 u96 96),(R Z696 u10 10)⟩,⟨Z1404,Z3764,(R Z6724 u104 104),Z1404⟩,⟨Z2001,(R (R Z4980 u76 76) u96 96),(R (R (R Z7633 u92 92) u94 94) u98 98),Z2001⟩⟩,⟨⟨(R u65 Z226 65),(R Z2884 u24 24),(R Z5290 u84 84),(R u65 Z226 65)⟩,⟨(R u15 Z763 15),(R u127 Z3291 127),(R Z5787 u36 36),(R u15 Z763 15)⟩,⟨Z1510,Z3875,(R Z6861 u118 118),Z1510⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z5034 u76 76),(R (R (R Z7687 u92 92) u118 118) u122 122),(R u106 (R u74 Z2169 74) 106)⟩⟩,⟨⟨(R u15 Z320 15),Z3096,(R Z5350 u86 86),(R u15 Z320 15)⟩,⟨Z990,Z3465,Z6280,Z990⟩,⟨(R Z1631 u24 24),(R Z4797 u86 86),(R (R Z6990 u94 94) u118 118),(R Z1631 u24 24)⟩,⟨Z2358,(R (R Z5080 u78 78) u86 86),(R (R (R Z7751 u98 98) u104 104) u116 116),Z2358⟩⟩,⟨⟨Z512,(R (R Z3224 u118 118) u122 122),(R Z5395 u86 86),Z512⟩,⟨(R u88 Z1218 88),Z3637,(R (R Z6564 u98 98) u118 118),(R u88 Z1218 88)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z4932 u76 76) u84 84),(R (R Z7332 u92 92) u94 94),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5183 u78 78),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u38 Z2773 38),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u65 Z128 65)⟩,⟨(R u15 Z735 15),(R u127 Z3263 127),(R (R Z5716 u36 36) u96 96),(R u15 Z735 15)⟩,⟨Z1414,Z3826,(R Z6786 u104 104),Z1414⟩,⟨(R Z2028 u104 104),(R (R (R Z5002 u36 36) u76 76) u96 96),(R (R (R Z7641 u92 92) u94 94) u118 118),(R Z2028 u104 104)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2989 u26 26) u42 42) u50 50),(R Z5307 u84 84),(R u65 Z238 65)⟩,⟨(R u15 Z767 15),(R u127 Z3296 127),Z5868,(R u15 Z767 15)⟩,⟨Z1520,Z3881,(R Z6934 u92 92),Z1520⟩,⟨(R Z2240 u108 108),(R Z5051 u76 76),(R (R Z7698 u94 94) u104 104),(R Z2240 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R Z5365 u86 86) u96 96),(R u79 Z340 79)⟩,⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z3540,(R (R Z6452 u92 92) u94 94),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,⟨(R (R (R Z1736 u36 36) u42 42) u50 50),(R Z4858 u96 96),(R (R Z6998 u98 98) u116 116),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,⟨(R u38 Z2368 38),(R (R Z5085 u78 78) u86 86),(R (R Z7794 u116 116) u118 118),(R u38 Z2368 38)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z3228 u94 94) u118 118) u122 122),(R Z5407 u86 86),(R u79 Z556 79)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z3686,(R Z6620 u116 116),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u38 Z1925 38),(R (R Z4936 u76 76) u84 84),(R (R Z7423 u92 92) u94 94),(R u38 Z1925 38)⟩,⟨Z2478,(R (R Z5193 u84 84) u86 86),Z2478,Z2478⟩⟩⟩,⟨⟨⟨Z155,(R u63 Z2815 63),(R (R Z5264 u84 84) u96 96),Z155⟩,⟨(R u79 Z747 79),(R u63 Z3267 63),(R Z5746 u96 96),(R u79 Z747 79)⟩,⟨(R (R Z1494 u89 89) u94 94),Z3831,(R (R Z6829 u94 94) u98 98),(R (R Z1494 u89 89) u94 94)⟩,⟨Z2038,(R (R Z5008 u76 76) u96 96),(R (R (R Z7650 u92 92) u98 98) u118 118),Z2038⟩⟩,⟨⟨Z261,(R u127 Z3050 127),(R Z5312 u84 84),Z261⟩,⟨Z917,Z3357,Z5872,Z917⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4752 u78 78) u86 86),(R (R Z6972 u92 92) u98 98),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2261,(R (R (R Z5057 u78 78) u84 84) u86 86),(R (R (R Z7726 u94 94) u108 108) u122 122),Z2261⟩⟩,⟨⟨(R u79 Z346 79),(R u63 Z3140 63),(R (R Z5372 u86 86) u96 96),(R u79 Z346 79)⟩,⟨Z1085,Z3591,(R (R Z6496 u94 94) u98 98),Z1085⟩,⟨Z1798,(R (R Z4919 u76 76) u78 78),(R (R Z7017 u104 104) u108 108),Z1798⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5134 u78 78),(R (R (R Z7825 u104 104) u108 108) u118 118),(R (R Z2398 u78 78) u102 102)⟩⟩,⟨⟨(R Z588 u10 10),(R u127 Z3248 127),(R Z5414 u86 86),(R Z588 u10 10)⟩,⟨(R (R Z1389 u89 89) u92 92),Z3739,(R Z6667 u118 118),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u38 Z1931 38),(R (R (R Z4942 u36 36) u76 76) u86 86),(R (R Z7432 u92 92) u118 118),(R u38 Z1931 38)⟩,⟨(R Z2503 u108 108),(R (R (R Z5198 u36 36) u84 84) u86 86),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R u49 Z2598 49),(R (R Z5207 u84 84) u86 86),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u79 Z658 79),(R u127 Z3253 127),(R Z5615 u36 36),(R u79 Z658 79)⟩,⟨Z1401,Z3761,(R (R Z6711 u118 118) u122 122),Z1401⟩,⟨(R u38 Z1940 38),(R (R Z4951 u76 76) u86 86),(R (R Z7480 u108 108) u116 116),(R u38 Z1940 38)⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z2859,(R (R Z5275 u36 36) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u15 Z760 15),(R u63 Z3272 63),(R Z5775 u36 36),(R u15 Z760 15)⟩,⟨Z1504,Z3861,(R (R Z6846 u98 98) u118 118),Z1504⟩,⟨(R u38 Z2046 38),(R (R Z5017 u36 36) u76 76),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u38 Z2046 38)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102),Z3087,(R Z5326 u86 86),(R (R (R (R Z298 u66 66) u78 78) u86 86) u102 102)⟩,⟨Z978,Z3452,(R Z6092 u116 116),Z978⟩,⟨(R Z1628 u24 24),(R (R Z4773 u84 84) u96 96),(R (R Z6981 u92 92) u122 122),(R Z1628 u24 24)⟩,⟨Z2352,(R (R Z5075 u78 78) u86 86),(R (R Z7745 u98 98) u116 116),Z2352⟩⟩,⟨⟨(R u88 Z391 88),Z3197,(R (R Z5380 u36 36) u86 86),(R u88 Z391 88)⟩,⟨(R u88 Z1156 88),Z3618,(R Z6539 u98 98),(R u88 Z1156 88)⟩,⟨Z1871,(R (R (R Z4927 u36 36) u76 76) u84 84),(R (R Z7029 u108 108) u118 118),Z1871⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5146 u78 78) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u38 Z2767 38),(R Z5245 u84 84),(R u1 Z92 1)⟩,⟨(R Z697 u10 10),(R u127 Z3258 127),(R Z5662 u96 96),(R Z697 u10 10)⟩,⟨Z1411,Z3797,(R Z6768 u94 94),Z1411⟩,⟨(R Z2024 u104 104),(R Z4989 u76 76),(R (R (R Z7636 u92 92) u94 94) u104 104),(R Z2024 u104 104)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z5299 u84 84),(R u65 Z227 65)⟩,⟨(R u15 Z764 15),(R u127 Z3292 127),Z5857,(R u15 Z764 15)⟩,⟨Z1514,Z3878,(R (R Z6867 u104 104) u118 118),Z1514⟩,⟨Z2214,(R Z5044 u76 76),(R (R Z7688 u94 94) u98 98),Z2214⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z5351 u86 86),(R u79 Z328 79)⟩,⟨(R (R Z993 u18 18) u24 24),Z3510,(R Z6304 u92 92),(R (R Z993 u18 18) u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4838 u96 96),(R Z6993 u98 98),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2362 38),(R (R Z5082 u78 78) u86 86),(R (R (R Z7752 u98 98) u104 104) u118 118),(R u38 Z2362 38)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z3225 u94 94) u118 118) u122 122),(R Z5396 u86 86),(R u15 Z518 15)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z3639,(R (R Z6567 u98 98) u122 122),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z4933 u76 76) u84 84),(R (R Z7341 u92 92) u118 118),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2454,(R Z5186 u78 78),Z2454,Z2454⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2806,(R (R Z5260 u84 84) u96 96),(R u65 Z129 65)⟩,⟨(R u15 Z741 15),Z3264,(R Z5730 u96 96),(R u15 Z741 15)⟩,⟨Z1447,Z3828,(R (R Z6818 u92 92) u94 94),Z1447⟩,⟨Z2029,(R (R Z5004 u76 76) u96 96),(R (R (R Z7642 u92 92) u94 94) u122 122),Z2029⟩⟩,⟨⟨(R u65 Z239 65),Z3018,(R Z5308 u84 84),(R u65 Z239 65)⟩,⟨(R u15 Z768 15),(R u127 Z3298 127),Z5869,(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4734 u76 76) u84 84),(R Z6939 u104 104),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2248,(R Z5052 u76 76),(R (R Z7703 u94 94) u118 118),Z2248⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R Z5367 u86 86) u96 96),(R u79 Z341 79)⟩,⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z3575,(R (R Z6456 u92 92) u98 98),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,⟨Z1765,(R (R (R Z4904 u76 76) u78 78) u84 84),(R (R Z6999 u98 98) u118 118),Z1765⟩,⟨(R u106 Z2375 106),(R (R Z5086 u78 78) u86 86),(R (R Z7800 u104 104) u116 116),(R u106 Z2375 106)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z3229 u94 94) u118 118) u122 122),(R Z5411 u86 86),(R u79 Z557 79)⟩,⟨Z1343,Z3699,(R Z6623 u118 118),Z1343⟩,⟨(R u38 Z1927 38),(R (R Z4937 u76 76) u86 86),(R (R Z7424 u92 92) u98 98),(R u38 Z1927 38)⟩,⟨Z2479,(R (R Z5195 u84 84) u86 86),Z2479,Z2479⟩⟩⟩,⟨⟨⟨Z158,(R u63 Z2826 63),(R (R Z5265 u84 84) u96 96),Z158⟩,⟨(R u79 Z751 79),(R u63 Z3268 63),(R Z5748 u96 96),(R u79 Z751 79)⟩,⟨(R (R Z1496 u89 89) u94 94),Z3832,(R (R Z6832 u94 94) u104 104),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2039,(R (R Z5009 u76 76) u96 96),(R (R Z7658 u92 92) u118 118),Z2039⟩⟩,⟨⟨(R u38 Z262 38),(R u127 Z3051 127),(R (R Z5316 u86 86) u96 96),(R u38 Z262 38)⟩,⟨Z922,Z3395,(R Z6023 u118 118),Z922⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4756 u78 78),(R Z6974 u92 92),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2319,(R (R (R Z5062 u78 78) u84 84) u96 96),(R (R Z7728 u94 94) u118 118),Z2319⟩⟩,⟨⟨Z353,(R u127 Z3154 127),(R (R Z5374 u36 36) u86 86),Z353⟩,⟨Z1086,Z3614,(R Z6504 u94 94),Z1086⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R (R Z4921 u76 76) u84 84) u86 86),(R (R Z7019 u104 104) u116 116),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5136 u78 78),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z590,(R u127 Z3249 127),(R Z5415 u86 86),Z590⟩,⟨(R (R Z1390 u89 89) u92 92),Z3756,(R Z6695 u118 118),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u38 Z1934 38),(R (R Z4944 u76 76) u86 86),(R (R Z7433 u92 92) u122 122),(R u38 Z1934 38)⟩,⟨(R Z2504 u104 104),(R (R Z5200 u84 84) u86 86),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2665,(R Z5220 u84 84),(R u1 Z39 1)⟩,⟨(R u79 Z659 79),(R u127 Z3254 127),Z5652,(R u79 Z659 79)⟩,⟨Z1402,Z3762,(R (R Z6712 u118 118) u122 122),Z1402⟩,⟨(R u38 Z1943 38),(R (R Z4955 u76 76) u96 96),(R (R (R Z7567 u89 89) u92 92) u94 94),(R u38 Z1943 38)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z2881 u24 24),(R (R Z5276 u36 36) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨(R u15 Z761 15),(R u63 Z3273 63),(R Z5777 u36 36),(R u15 Z761 15)⟩,⟨Z1508,Z3873,(R Z6854 u118 118),Z1508⟩,⟨Z2050,(R (R Z5018 u36 36) u76 76),(R (R (R Z7680 u92 92) u108 108) u118 118),Z2050⟩⟩,⟨⟨(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102),Z3091,(R (R Z5341 u86 86) u96 96),(R (R (R (R Z299 u66 66) u78 78) u86 86) u102 102)⟩,⟨Z979,Z3456,(R Z6095 u118 118),Z979⟩,⟨Z1629,(R Z4782 u84 84),(R (R Z6985 u94 94) u104 104),Z1629⟩,⟨(R u38 Z2356 38),(R (R (R Z5077 u78 78) u86 86) u96 96),(R (R Z7746 u98 98) u118 118),(R u38 Z2356 38)⟩⟩,⟨⟨(R u88 Z396 88),Z3199,(R (R Z5381 u36 36) u86 86),(R u88 Z396 88)⟩,⟨(R u88 Z1162 88),Z3619,(R (R Z6560 u98 98) u116 116),(R u88 Z1162 88)⟩,⟨(R u38 Z1873 38),(R (R Z4929 u76 76) u84 84),(R (R Z7034 u116 116) u118 118),(R u38 Z1873 38)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5147 u78 78) u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2768,(R (R Z5247 u84 84) u96 96),(R u65 Z117 65)⟩,⟨(R u15 Z726 15),(R u127 Z3260 127),Z5704,(R u15 Z726 15)⟩,⟨Z1412,Z3799,(R Z6781 u92 92),Z1412⟩,⟨(R Z2025 u104 104),(R (R Z4991 u76 76) u96 96),(R (R (R Z7638 u92 92) u94 94) u108 108),(R Z2025 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R u49 Z2920 49),(R Z5301 u84 84),(R u65 Z232 65)⟩,⟨(R u15 Z765 15),(R u127 Z3293 127),Z5860,(R u15 Z765 15)⟩,⟨Z1515,Z3879,(R (R Z6882 u116 116) u122 122),Z1515⟩,⟨(R Z2237 u108 108),(R Z5045 u76 76),(R (R Z7689 u94 94) u98 98),(R Z2237 u108 108)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z5361 u86 86),(R u79 Z334 79)⟩,⟨Z1023,Z3531,Z6336,Z1023⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4848,(R (R Z6994 u98 98) u104 104),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2363 38),(R (R Z5083 u78 78) u86 86),(R (R (R Z7761 u98 98) u108 108) u118 118),(R u38 Z2363 38)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z3226 u94 94) u122 122),(R Z5404 u86 86),(R u15 Z519 15)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z3644,(R (R Z6568 u98 98) u122 122),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z4934 u76 76) u84 84),(R (R Z7350 u94 94) u116 116),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,⟨Z2476,(R Z5189 u78 78),Z2476,Z2476⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u63 Z2811 63),(R (R Z5262 u84 84) u96 96),(R u65 Z130 65)⟩,⟨(R u79 Z743 79),(R u63 Z3265 63),(R Z5741 u96 96),(R u79 Z743 79)⟩,⟨Z1470,Z3829,(R (R Z6824 u92 92) u108 108),Z1470⟩,⟨(R u38 Z2033 38),(R (R Z5006 u76 76) u96 96),(R (R (R Z7645 u92 92) u98 98) u104 104),(R u38 Z2033 38)⟩⟩,⟨⟨Z244,(R u63 Z3024 63),(R Z5309 u84 84),Z244⟩,⟨(R u79 Z793 79),Z3320,Z5870,(R u79 Z793 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4740 u76 76) u96 96),(R (R Z6959 u89 89) u92 92),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2249,(R Z5054 u76 76),(R (R (R Z7724 u94 94) u108 108) u116 116),Z2249⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z3127 63),(R (R Z5369 u86 86) u96 96),(R u79 Z343 79)⟩,⟨(R (R Z1075 u81 81) u117 117),Z3577,(R Z6480 u92 92),(R (R Z1075 u81 81) u117 117)⟩,⟨(R Z1787 u36 36),(R (R (R Z4905 u76 76) u78 78) u86 86),(R Z7009 u104 104),(R Z1787 u36 36)⟩,⟨Z2377,(R (R Z5087 u78 78) u86 86),(R (R Z7801 u104 104) u118 118),Z2377⟩⟩,⟨⟨(R (R Z562 u73 73) u76 76),(R u63 Z3241 63),(R Z5412 u86 86),(R (R Z562 u73 73) u76 76)⟩,⟨Z1366,Z3703,(R Z6624 u118 118),Z1366⟩,⟨(R u38 Z1928 38),(R (R Z4939 u76 76) u86 86),(R (R Z7427 u92 92) u104 104),(R u38 Z1928 38)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5196 u84 84) u86 86),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u127 Z2840 127),(R (R Z5266 u84 84) u96 96),(R Z164 u36 36)⟩,⟨(R u79 Z753 79),(R u63 Z3269 63),(R Z5749 u96 96),(R u79 Z753 79)⟩,⟨(R Z1497 u94 94),Z3847,(R (R Z6836 u94 94) u116 116),(R Z1497 u94 94)⟩,⟨Z2040,(R (R Z5010 u76 76) u96 96),(R (R Z7665 u92 92) u118 118),Z2040⟩⟩,⟨⟨(R u38 Z263 38),(R u127 Z3063 127),(R (R Z5317 u36 36) u86 86),(R u38 Z263 38)⟩,⟨(R (R (R Z965 u81 81) u84 84) u115 115),Z3397,(R Z6056 u92 92),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4757 u78 78) u96 96),(R (R Z6975 u92 92) u104 104),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2326,(R (R Z5071 u78 78) u84 84),(R (R (R Z7730 u94 94) u116 116) u118 118),Z2326⟩⟩,⟨⟨(R Z377 u24 24),Z3194,(R (R Z5377 u36 36) u86 86),(R Z377 u24 24)⟩,⟨Z1096,Z3615,(R Z6520 u94 94),Z1096⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z4924 u76 76) u84 84),(R (R Z7020 u104 104) u118 118),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5137 u78 78),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z3250 127),(R Z5417 u86 86),(R u15 Z621 15)⟩,⟨(R Z1393 u89 89),Z3758,(R Z6696 u118 118),(R Z1393 u89 89)⟩,⟨(R u38 Z1935 38),(R (R Z4946 u76 76) u86 86),(R (R Z7434 u94 94) u98 98),(R u38 Z1935 38)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z5202 u84 84) u86 86),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z2670 u36 36) u50 50),(R (R Z5236 u84 84) u96 96),Z88⟩,⟨Z695,(R u127 Z3255 127),(R Z5659 u96 96),Z695⟩,⟨Z1403,Z3763,(R Z6719 u92 92),Z1403⟩,⟨(R u38 Z1948 38),(R Z4964 u76 76),(R (R (R Z7576 u89 89) u92 92) u118 118),(R u38 Z1948 38)⟩⟩,⟨⟨(R u65 Z221 65),(R Z2883 u24 24),(R Z5288 u84 84),(R u65 Z221 65)⟩,⟨(R u15 Z762 15),(R u63 Z3274 63),(R Z5784 u36 36),(R u15 Z762 15)⟩,⟨Z1509,Z3874,(R Z6856 u104 104),Z1509⟩,⟨(R Z2104 u42 42),(R (R Z5019 u36 36) u76 76),(R (R (R Z7685 u92 92) u116 116) u118 118),(R Z2104 u42 42)⟩⟩,⟨⟨(R u15 Z309 15),Z3094,(R Z5348 u86 86),(R u15 Z309 15)⟩,⟨Z980,Z3458,(R Z6100 u122 122),Z980⟩,⟨(R Z1630 u24 24),(R (R Z4789 u36 36) u86 86),(R Z6988 u94 94),(R Z1630 u24 24)⟩,⟨(R u38 Z2357 38),(R (R (R Z5078 u36 36) u78 78) u86 86),(R (R (R Z7749 u98 98) u104 104) u108 108),(R u38 Z2357 38)⟩⟩,⟨⟨(R Z401 u104 104),Z3201,(R Z5393 u86 86),(R Z401 u104 104)⟩,⟨Z1181,Z3620,(R (R Z6563 u98 98) u118 118),Z1181⟩,⟨Z1912,(R (R Z4931 u76 76) u84 84),(R Z7295 u92 92),Z1912⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5156 u36 36) u78 78),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u38 Z2769 38),(R Z5256 u84 84),(R u65 Z118 65)⟩,⟨(R u15 Z732 15),(R u127 Z3261 127),(R (R Z5715 u36 36) u96 96),(R u15 Z732 15)⟩,⟨Z1413,Z3823,Z6785,Z1413⟩,⟨(R Z2027 u104 104),(R Z5000 u76 76),(R (R (R Z7640 u92 92) u94 94) u116 116),(R Z2027 u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R u49 Z2921 49),(R Z5305 u84 84),(R u65 Z237 65)⟩,⟨(R u15 Z766 15),(R u127 Z3295 127),Z5865,(R u15 Z766 15)⟩,⟨Z1516,Z3880,(R Z6925 u104 104),Z1516⟩,⟨(R Z2238 u108 108),(R Z5049 u76 76),(R (R (R Z7690 u94 94) u98 98) u104 104),(R Z2238 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u79 Z335 79)⟩,⟨Z1063,Z3536,(R Z6436 u89 89),Z1063⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4857 u96 96),(R (R Z6996 u98 98) u108 108),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2364,(R (R Z5084 u78 78) u86 86),(R (R (R Z7766 u98 98) u116 116) u118 118),Z2364⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z3227 u94 94) u118 118),(R Z5406 u86 86),(R u79 Z555 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z3672,(R Z6595 u118 118),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z4935 u76 76) u84 84),(R (R Z7411 u89 89) u92 92),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,⟨Z2477,(R Z5192 u78 78),Z2477,Z2477⟩⟩⟩,⟨⟨⟨Z141,(R u63 Z2814 63),(R (R Z5263 u84 84) u96 96),Z141⟩,⟨(R u79 Z744 79),(R u63 Z3266 63),(R Z5745 u96 96),(R u79 Z744 79)⟩,⟨Z1471,Z3830,(R (R Z6827 u92 92) u118 118),Z1471⟩,⟨(R u38 Z2034 38),(R (R Z5007 u76 76) u96 96),(R (R (R Z7647 u92 92) u98 98) u108 108),(R u38 Z2034 38)⟩⟩,⟨⟨Z247,(R u63 Z3025 63),(R Z5310 u84 84),Z247⟩,⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z3324,Z5871,(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4749 u76 76),(R (R Z6971 u92 92) u94 94),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2252,(R Z5056 u76 76),(R (R (R Z7725 u94 94) u108 108) u118 118),Z2252⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z3128 63),(R (R Z5371 u86 86) u96 96),(R u79 Z344 79)⟩,⟨Z1084,Z3589,(R (R Z6488 u92 92) u118 118),Z1084⟩,⟨Z1796,(R (R (R Z4910 u76 76) u78 78) u96 96),(R Z7014 u118 118),Z1796⟩,⟨(R u106 Z2386 106),(R (R Z5127 u78 78) u96 96),(R (R Z7815 u116 116) u118 118),(R u106 Z2386 106)⟩⟩,⟨⟨Z585,(R u63 Z3247 63),(R Z5413 u86 86),Z585⟩,⟨Z1387,Z3719,(R (R Z6643 u104 104) u116 116),Z1387⟩,⟨(R u38 Z1930 38),(R (R (R Z4941 u76 76) u86 86) u96 96),(R (R Z7431 u92 92) u116 116),(R u38 Z1930 38)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R (R Z5197 u84 84) u86 86) u96 96),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩⟩⟩,⟨⟨⟨Z174,(R u127 Z2841 127),(R (R Z5267 u84 84) u96 96),Z174⟩,⟨(R u79 Z757 79),(R u63 Z3270 63),(R Z5750 u96 96),(R u79 Z757 79)⟩,⟨Z1502,Z3848,(R (R Z6837 u94 94) u118 118),Z1502⟩,⟨(R u38 Z2044 38),(R (R Z5011 u76 76) u96 96),(R (R (R Z7668 u92 92) u104 104) u108 108),(R u38 Z2044 38)⟩⟩,⟨⟨(R u38 Z267 38),Z3085,(R Z5323 u86 86),(R u38 Z267 38)⟩,⟨(R (R (R Z966 u81 81) u84 84) u115 115),Z3434,(R Z6063 u98 98),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4766 u78 78),(R (R Z6979 u92 92) u116 116),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2348,(R (R Z5072 u78 78) u84 84),(R (R (R Z7731 u94 94) u116 116) u122 122),Z2348⟩⟩,⟨⟨(R Z378 u24 24),Z3195,(R (R Z5378 u36 36) u86 86),(R Z378 u24 24)⟩,⟨(R (R Z1102 u18 18) u24 24),Z3616,(R (R Z6528 u94 94) u118 118),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z4925 u76 76) u84 84),(R (R Z7021 u104 104) u122 122),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5138 u36 36) u78 78) u96 96),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨(R u15 Z622 15),(R u127 Z3251 127),(R (R Z5598 u36 36) u96 96),(R u15 Z622 15)⟩,⟨Z1399,Z3759,(R Z6700 u122 122),Z1399⟩,⟨(R u38 Z1936 38),(R (R Z4948 u76 76) u86 86),(R Z7435 u94 94),(R u38 Z1936 38)⟩,⟨(R u49 Z2596 49),(R (R Z5204 u84 84) u86 86),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10687 ok10687)
