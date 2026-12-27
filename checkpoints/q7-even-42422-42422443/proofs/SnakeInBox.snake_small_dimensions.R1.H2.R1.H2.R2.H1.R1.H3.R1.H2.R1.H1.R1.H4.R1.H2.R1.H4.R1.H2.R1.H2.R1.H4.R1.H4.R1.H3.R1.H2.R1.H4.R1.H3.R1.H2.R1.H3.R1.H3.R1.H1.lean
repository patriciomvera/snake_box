import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s26702 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 57349) (lf 57349)) (node (lf 10773348927599102173218) (lf 1080983768276009050) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1941725) (lf 8043681241621995257920) (lf 1941725) (lf 1941725)) (node (lf 1974511) (lf 1062957271447273492) (lf 1974511) (lf 1974511))) (node (node (lf 13490004101) (lf 3187075) (lf 13490004101) (lf 13490004101)) (node (lf 1974465) (lf 1008892084880736284) (lf 1974465) (lf 1974465)) (node (lf 103367511432038939215052822) (lf 9298276029010826690656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 1062977066549215270) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1187981) (lf 1116999920441557020) (lf 1187981) (lf 1187981)) (node (lf 66524279136297) (lf 1080963973643681832) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 945863680263340100) (lf 778319) (lf 778319)) (node (lf 1007727) (lf 129756465823826) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 1135007172595253302) (lf 51129237020685) (lf 51129237020685)) (node (lf 13490495621) (lf 8264961099116549947444) (lf 13490495621) (lf 13490495621)) (node (lf 136904835899593) (lf 8707754990291166740488) (lf 136904835899593) (lf 136904835899593)) (lf 3277077))) (node (node (node (lf 1204363) (lf 3211609) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 7084252365015470014480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8781650092016033906830) (lf 8265123235300205346880) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 801730899531415588) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206973497100812292) (lf 89620667195420) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929043885775664726162) (lf 7084369465202851627036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 120958225186866) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 945853788618670227) (lf 131952334995496) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1531963) (lf 1008916274136809512) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1062960569982378058) (lf 942187) (lf 942187)) (node (lf 1958079) (lf 127556502880324) (lf 1958079) (lf 1958079))) (node (node (lf 516129) (lf 927847087293972544) (lf 516129) (lf 516129)) (node (lf 8486466157489772093634) (lf 8265042163909842763828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846250155) (lf 93467883945996) (lf 16846250155) (lf 16846250155)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 6715425569931664982032) (lf 11745452171) (lf 11745452171)) (node (lf 63228026216531) (lf 8043744296414825070664) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114419) (lf 8707745998485074772004) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 864770297789153296) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740197) (lf 8265042150715703230492) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029675162) (lf 15570034708) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 129754720993336) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 1008901984982138926) (lf 14429642899) (lf 14429642899)) (node (lf 532543) (lf 1117012562409111592) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 74772696432648) (lf 7852630117) (lf 7852630117)) (lf 17249050817)) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 110514274869385) (lf 9298140896832749518900) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980517101) (lf 891789697939456012) (lf 16980517101) (lf 16980517101)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810447) (lf 9150449830861283524624) (lf 61026049810447) (lf 61026049810447)) (node (lf 16443482309) (lf 9298122896727891165262) (lf 16443482309) (lf 16443482309)) (node (lf 7986896951) (lf 97867675353126) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 810737553593761820) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 864786790262095912) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 882806688410271800) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245789) (lf 13154058308) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107144219) (lf 1080962877555081268) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 9297969756748374245422) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 828737104132898824) (lf 7449927751) (lf 7449927751)) (lf 3211529)) (node (node (lf 1319057) (lf 1008919579315667022) (lf 1319057) (lf 1319057)) (node (lf 12175328519691862294538) (lf 9150548930943806783542) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 891810587452260372) (lf 16175194343) (lf 16175194343)) (lf 3522881)))) (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 12148056197) (lf 1080987068958376032) (lf 12148056197) (lf 12148056197)) (node (lf 1695823) (lf 9298059838636526469184) (lf 1695823) (lf 1695823)) (node (lf 17248952553) (lf 129749620555796) (lf 17248952553) (lf 17248952553))) (node (node (lf 2885787659) (lf 3416479) (lf 2885787659) (lf 2885787659)) (node (lf 32439284441139) (lf 6641611578635998052380) (lf 32439284441139) (lf 32439284441139)) (node (lf 1108007568553951382) (lf 747672311309844488) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872496543863466033208) (lf 107763548586026) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1543675923) (lf 100066497314856) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023593) (lf 1116994970222805032) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 127556502937668) (lf 1827023) (lf 1827023)) (node (lf 909375) (lf 16375513176) (lf 909375) (lf 909375))) (node (node (lf 10478164982626875817996) (lf 900827140340645946) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 47834058006599) (lf 8264979113515059462196) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117020816129425608) (lf 127552476348424) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391773))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 31338833174537) (lf 9297861653864642740240) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695889) (lf 8855446067257749012544) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 7748461263454904713252) (lf 16846315699) (lf 16846315699))) (node (node (lf 86321394720907) (lf 109964249595939) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339638579221) (lf 7379535384781250838556) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 990868890211549196) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 882803389405626418) (lf 2056315) (lf 2056315))) (node (node (lf 1243022086335799314) (lf 138549404860456) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 11584834533905444192282) (lf 963883575726948392) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1990885) (lf 15570034776) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 9003074065242245660740) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 963877535526600768) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 8265069185507607035956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930667) (lf 101164465455116) (lf 68727060930667) (lf 68727060930667)) (lf 3162407))) (node (node (node (lf 882795696314450053) (lf 3539297) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 129205167022219) (lf 8043591143241168617488) (lf 129205167022219) (lf 129205167022219)) (node (lf 12470512451469747699730) (lf 8265123239698251857992) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16980582645) (lf 909817290588504100) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140973579) (lf 927848735286345744) (lf 1140973579) (lf 1140973579)) (node (lf 101167217918116) (lf 7896134290838605381660) (lf 101167217918116) (lf 101167217918116)) (node (lf 68725987057755) (lf 891802892548751396) (lf 68725987057755) (lf 68725987057755)) (node (lf 9298289549712696230074) (lf 1044943977549709368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416376969) (lf 1116999921649516590) (lf 12416376969) (lf 12416376969)) (node (lf 1581247) (lf 1135030259721961512) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 90169080578056) (lf 7852564517) (lf 7852564517)) (lf 17248952545)) (node (node (lf 8191210140627507527822) (lf 963880284506996808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012101) (lf 9150666023434607001652) (lf 15638012101) (lf 15638012101)) (node (lf 1941733) (lf 1098955282677694476) (lf 1941733) (lf 1941733)) (lf 3473719))) (node (node (node (lf 22541129293831) (lf 3506545) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745452199) (lf 8265042144118633463824) (lf 11745452199) (lf 11745452199)) (node (lf 16376283332) (lf 9150566962934502342742) (lf 16376283332) (lf 16376283332)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 878307490923020316) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 819754091852234792) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843421) (lf 13556768842) (lf 1843421) (lf 1843421)) (node (lf 139104664527069) (lf 134153572876356) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 8265006131814288850990) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375)) (lf 3244301)) (node (node (lf 15101075617) (lf 1117005970372755534) (lf 15101075617) (lf 15101075617)) (node (lf 15772377291) (lf 7896071256936496496698) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 12348489748) (lf 16040911055) (lf 16040911055)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 1135030264486920288) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920488879339945998) (lf 8855365002464456196160) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255348851) (lf 134155988795412) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403029131) (lf 3359103) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 7379508363183486566428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 66526963769431) (lf 891787499385962504) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554745) (lf 882798991359115306) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570224147) (lf 107215269134376) (lf 5570224147) (lf 5570224147)) (node (lf 12953526455) (lf 981890277923356712) (lf 12953526455) (lf 12953526455)) (node (lf 106390194929471084095537184) (lf 990900776048754758) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 15839592556) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 1008908582051905594) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98530627489893313900199942) (lf 7896071253637961613364) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742763) (lf 738667307118788620) (lf 7315742763) (lf 7315742763)) (lf 3522845))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 1333096278779002888) (lf 963849490866176016) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 1974473) (lf 9298239982621621616704) (lf 1974473) (lf 1974473)) (node (lf 68727329415221) (lf 108862657576996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537246859) (lf 878287698908119056) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412501) (lf 8043645193033766928412) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357895706) (lf 1564692) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 1098976173398622258) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 864786796906020910) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1117005965339246632) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 1062970465587028060) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 1062958370959065158) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 981891934036115520) (lf 1319067) (lf 1319067)) (node (lf 48933166964745) (lf 8043744285419708792884) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441600868458) (lf 108861046964236) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3244331))) (node (node (node (lf 4765048839) (lf 3539303) (lf 4765048839) (lf 4765048839)) (node (lf 1941675) (lf 9297969740255699828752) (lf 1941675) (lf 1941675)) (node (lf 14430134419) (lf 8855446071655795523656) (lf 14430134419) (lf 14430134419)) (node (lf 16712114357) (lf 1098968476817227812) (lf 16712114357) (lf 16712114357))) (node (node (lf 3154239499) (lf 1008913528579162128) (lf 3154239499) (lf 3154239499)) (node (lf 134152768102564) (lf 8855419025868775440412) (lf 134152768102564) (lf 134152768102564)) (node (lf 1567320846489067610) (lf 882796792805621798) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 70926889492573) (lf 127555697573944) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 12349341846) (lf 864790088797028387) (lf 12349341846) (lf 12349341846)) (node (lf 1581121) (lf 6715425586424339398702) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 91268592222216) (lf 15638241477) (lf 15638241477)) (lf 3162371)) (node (node (lf 6509830173) (lf 1080973869248479299) (lf 6509830173) (lf 6509830173)) (node (lf 1044945627757707400) (lf 8265006136212335362102) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211047) (lf 891802890870751252) (lf 7584211047) (lf 7584211047)) (lf 3506491))) (node (node (node (lf 40134925950981) (lf 3342709) (lf 40134925950981) (lf 40134925950981)) (node (lf 16040452263) (lf 8265123208911926280208) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254355) (lf 9298276023513268551766) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880247) (lf 120957419880486) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 963859940924637212) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 963869282075574312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 1900735) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606910172) (lf 15570878534) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 927848737836482614) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 7896107279136445759534) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 120955406614536) (lf 16040911015) (lf 16040911015)) (lf 3375377)) (node (node (lf 352291) (lf 1008923975214694486) (lf 352291) (lf 352291)) (node (lf 1810635) (lf 9150449853951027707962) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 13556596756) (lf 1974385) (lf 1974385)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1135039060579942512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 8265105220901695832128) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 1044928583044513828) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 3473791) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 8264952078723155656732) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977352) (lf 127552476405768) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905641238713) (lf 1062942977796276266) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161207443) (lf 119857706909736) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 1135012667535654952) (lf 136902151184565) (lf 136902151184565)) (node (lf 843877) (lf 945866978798223434) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 8707755023276515573828) (lf 2056383) (lf 2056383))) (node (node (lf 120957017759884) (lf 900825483422728227) (lf 120957017759884) (lf 120957017759884)) (node (lf 118211393167559) (lf 9150449850652492824628) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 1062926485121302540) (lf 16846266603) (lf 16846266603)) (lf 3490079))) (node (node (node (lf 4630683653) (lf 3342685) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 1116971880478474256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1974417) (lf 8265069196502723313736) (lf 1974417) (lf 1974417)) (node (lf 13724918087124272316468) (lf 129753378816036) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10537279629) (lf 878301992559493136) (lf 10537279629) (lf 10537279629)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410684874907) (lf 111057050353684) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 111063023042616) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237127) (lf 927837191689322542) (lf 1237127) (lf 1237127)) (node (lf 1126004372998078634) (lf 1117010363385823272) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990851) (lf 9002641686692668473352) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 127558113525848) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 1080969474624847936) (lf 1826977) (lf 1826977)) (node (lf 1477229061188665352) (lf 9298122882434240004148) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16980484331) (lf 129751768203276) (lf 16980484331) (lf 16980484331)) (lf 3440943))) (node (node (node (lf 13355786375) (lf 3309933) (lf 13355786375) (lf 13355786375)) (node (lf 129753781928076) (lf 7896071233846752313360) (lf 129753781928076) (lf 129753781928076)) (node (lf 8929206034056095482002) (lf 9298239987019668127816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 9003074047650059616292) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 1134996725959720976) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 9150666010240467468316) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218715) (lf 990883183862710310) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619420) (lf 1099005864776204344) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269787) (lf 927848737702264884) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320480) (lf 7896017207143898185774) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16443547813) (lf 97865662087176) (lf 16443547813) (lf 16443547813)) (lf 3285391)) (node (node (lf 1319069) (lf 1135017070347386952) (lf 1319069) (lf 1319069)) (node (lf 58829174300683) (lf 8265042165009354391606) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449960495) (lf 1062940778772611092) (lf 7449960495) (lf 7449960495)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 3424633) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433745) (lf 900805692213231644) (lf 1433745) (lf 1433745)) (node (lf 65426915254295) (lf 9298239996915272777818) (lf 65426915254295) (lf 65426915254295)) (node (lf 9150697582724241866934) (lf 882796792335859750) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971768328) (lf 1008913529384468508) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813353) (lf 1116991671687872552) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 16376127604) (lf 16980353181) (lf 16980353181)) (node (lf 1056887) (lf 15570911306) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 9150485876150976970798) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 882780299661443080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490065)) (node (node (lf 1400995) (lf 1135024764781297750) (lf 1400995) (lf 1400995)) (node (lf 15906611403) (lf 9298059835337991585850) (lf 15906611403) (lf 15906611403)) (node (lf 202318730371180) (lf 1900564) (lf 202318730371180) (lf 202318730371180)) (lf 3424585))))) (node (node (node (node (node (lf 90117) (lf 3260747) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 1080983770423492698) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1810573) (lf 8265042170506912530496) (lf 1810573) (lf 1810573)) (node (lf 16175177961) (lf 1098986069003108372) (lf 16175177961) (lf 16175177961))) (node (node (lf 13490069641) (lf 3219847) (lf 13490069641) (lf 13490069641)) (node (lf 1974417) (lf 1080949679992406044) (lf 1974417) (lf 1974417)) (node (lf 135804116164807) (lf 9298276037806919712880) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515480) (lf 97867943788586) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 10805715081) (lf 1134996726765027356) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 1116992771199516712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 107758045659199) (lf 1843423) (lf 1843423)) (node (lf 1007679) (lf 14764703832) (lf 1007679) (lf 1007679))) (node (node (lf 10477894764999764770828) (lf 864793393975787578) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1876165) (lf 8855256909476329340980) (lf 1876165) (lf 1876165)) (node (lf 9150666052579048063176) (lf 909801897425715208) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293461))) (node (node (node (lf 1597587) (lf 3277145) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 7379400270195359711248) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695945) (lf 8855419045659984740416) (lf 1695945) (lf 1695945)) (node (lf 16577880275) (lf 1044932981091090468) (lf 16577880275) (lf 16577880275))) (node (node (lf 1206980094371930122) (lf 10939293736) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929061900174174208146) (lf 7379517370382741323804) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626206978123) (lf 909804096918732812) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 15570714674) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 29139004465171) (lf 131948912074792) (lf 29139004465171) (lf 29139004465171)) (node (lf 32439015923739) (lf 1080973869248479272) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 990907373118521426) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445859000902036996286) (lf 1062957271447437380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 927847081589628992) (lf 778273) (lf 778273)) (node (lf 7896134315035445444742) (lf 8855337974269622157364) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15772246187) (lf 97865930522636) (lf 15772246187) (lf 15772246187)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 7084360451406527102992) (lf 15772016811) (lf 15772016811)) (node (lf 50033618214931) (lf 8265105225299742343240) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549875) (lf 9002893903664964468772) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155205) (lf 878307490117713936) (lf 1155205) (lf 1155205)) (node (lf 134702591025331) (lf 8855337961075482624028) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 129749620350996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 134152767569976) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 12282159239) (lf 12282159239)) (node (lf 516155) (lf 1135026961187029032) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 1062924286098046984) (lf 7315693637) (lf 7315693637)) (lf 17249018097)) (node (node (lf 1237135) (lf 1135012670153392192) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 8855446060660679245876) (lf 15638012103) (lf 15638012103)) (node (lf 1974509) (lf 945832893468000268) (lf 1974509) (lf 1974509)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 11142112669538808283150) (lf 9298023783451228373008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 134155184259268) (lf 8265123242996786741326) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986798647) (lf 801731999043043366) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 900815587817930792) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980353243) (lf 891813887665029176) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 120959433146436) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 1080962874132160564) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 7379562416274619760686) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1044936277746974728) (lf 6912794663) (lf 6912794663)) (lf 3293449)) (node (node (lf 1581217) (lf 1080977171206242382) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 9150593966940080570422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 97862440861716) (lf 16175194319) (lf 16175194319)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3408207) (lf 155659) (lf 155659)) (node (lf 15369412773) (lf 1117015863829921888) (lf 15369412773) (lf 15369412773)) (node (lf 61028197556295) (lf 7896134310629814681664) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974505) (lf 134148203937812) (lf 1974505) (lf 1974505))) (node (node (lf 5033271307) (lf 3441021) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 7379481341585722294300) (lf 32439284424723) (lf 32439284424723)) (node (lf 1108007568553853078) (lf 828737104602660872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13872528070710259286072) (lf 111062083518506) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3422724115) (lf 102265520603176) (lf 3422724115) (lf 3422724115)) (node (lf 106115288719541) (lf 900825483422728232) (lf 106115288719541) (lf 106115288719541)) (node (lf 1843297) (lf 1062957271447494724) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 15571058780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10478164980977407000588) (lf 927843788759089210) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 56630687948871) (lf 8855274923874838855732) (lf 56630687948871) (lf 56630687948871)) (node (lf 1117024664621465800) (lf 1062924286098604040) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3440925))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 810727101253877776) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893181585) (lf 9150593972437638709312) (lf 13893181585) (lf 13893181585)) (node (lf 16309182643) (lf 8117396144929766834212) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731940491) (lf 123158389325859) (lf 9731940491) (lf 9731940491)) (node (lf 64325255864371) (lf 7379562406379015110684) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072629275) (lf 1062926485121916940) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615731) (lf 9002893911361545863218) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243022085866012676) (lf 810743601377476654) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11585104751532957909018) (lf 981897974504865832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 129749620555839) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 909835982286176326) (lf 8658067553) (lf 8658067553))) (node (node (lf 516111) (lf 981890277923356707) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 68727060930661) (lf 1044936278015410188) (lf 68727060930661) (lf 68727060930661)) (lf 3424553))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 8633913991695749628042) (lf 8264952072126085890064) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12470512453668770955282) (lf 8855419050058031251528) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028021) (lf 945846087607533604) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140973575) (lf 963877532305375248) (lf 1140973575) (lf 1140973575)) (node (lf 1098979476296319140) (lf 8265069172313467502620) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332555816989) (lf 909817291058266148) (lf 53332555816989) (lf 53332555816989)) (node (lf 2072701) (lf 1044946176572997688) (lf 2072701) (lf 2072701))) (node (node (lf 12416458889) (lf 1135002774548742190) (lf 12416458889) (lf 12416458889)) (node (lf 1564859) (lf 1117024657037197352) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 738665111585325064) (lf 6778560549) (lf 6778560549)) (lf 17248952513)) (node (node (lf 1318945) (lf 981894683016511560) (lf 1318945) (lf 1318945)) (node (lf 13490495625) (lf 9298239976024551850036) (lf 13490495625) (lf 13490495625)) (node (lf 2072813) (lf 9003074034455920082956) (lf 2072813) (lf 2072813)) (lf 3359035))) (node (node (node (lf 40133315338247) (lf 3539313) (lf 40133315338247) (lf 40133315338247)) (node (lf 11745452175) (lf 8855337954478412857360) (lf 11745452175) (lf 11745452175)) (node (lf 16376365252) (lf 8855446079352376918102) (lf 16376365252) (lf 16376365252)) (node (lf 16712130775) (lf 108862791794726) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 900827138327379996) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 864790088797028392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1564760) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 111063962566726) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 878307492667850806) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 8855301942174068244526) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863)) (lf 3260685)) (node (node (lf 1335331) (lf 1135020366734786638) (lf 1335331) (lf 1335331)) (node (lf 14698504331) (lf 8043645209526441345082) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 127555697311764) (lf 16040911023) (lf 16040911023)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 25841275035655) (lf 1117024659922944112) (lf 25841275035655) (lf 25841275035655)) (node (lf 12322920488879339913230) (lf 9150512907644345892928) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679251) (lf 91270471270436) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 7600869292068403839004) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882121) (lf 909801897895477256) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456441) (lf 1044942877098541098) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422773267) (lf 109964249595944) (lf 3422773267) (lf 3422773267)) (node (lf 136902151184567) (lf 1008911876090232872) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 127556637941830) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 16376463476) (lf 2105535) (lf 2105535))) (node (node (lf 120957017759898) (lf 1080966176089964602) (lf 120957017759898) (lf 120957017759898)) (node (lf 98531217785703672605851654) (lf 8043645206227906461748) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255266859) (lf 9395404812) (lf 8255266859) (lf 8255266859)) (lf 3359007))) (node (node (node (lf 2483134469) (lf 3178845) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 981863889644093456) (lf 1400875) (lf 1400875)) (node (lf 1646737) (lf 9298276011418640646208) (lf 1646737) (lf 1646737)) (node (lf 68727597867061) (lf 11006574628) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1155211) (lf 89619861667856) (lf 1155211) (lf 1155211)) (node (lf 31339638464533) (lf 8265006121918684200988) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139091) (lf 778260) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 1044956071775141938) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838659603) (lf 878307492130979886) (lf 5838659603) (lf 5838659603)) (node (lf 138001260109979) (lf 1135020364117164072) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 129757942218847) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 1044956073117319238) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 1008911880586788928) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 8265105214304626065460) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441399517284) (lf 115458116829196) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3260715))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 1351821) (lf 7084387473004291375120) (lf 1351821) (lf 1351821)) (node (lf 16309248211) (lf 9150593976835685220424) (lf 16309248211) (lf 16309248211)) (node (lf 16980549861) (lf 1044956070835617828) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796951) (lf 9150566931048665137180) (lf 31339772796951) (lf 31339772796951)) (node (lf 1567305453124927516) (lf 891803992060379174) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329366109) (lf 1044956072177795128) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12349259912) (lf 864790095440904244) (lf 12349259912) (lf 12349259912)) (node (lf 1441187619047669792) (lf 7084360467899201519662) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15638241445) (lf 747672310840082440) (lf 15638241445) (lf 15638241445)) (lf 3187075)) (node (node (lf 4362346513) (lf 1080973874818842696) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 8855301946572114755638) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 90165859352596) (lf 7584211023) (lf 7584211023)) (lf 3522875))) (node (node (node (lf 40134926016521) (lf 3252619) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 810733698323644444) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587159) (lf 8855446081551400173658) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 15570616358) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224988445433233416) (lf 963877533110681628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653868811560468630) (lf 981883680853491752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2072797) (lf 1900767) (lf 2072797) (lf 2072797)) (node (lf 1139548161054703836) (lf 115462277578826) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 963877534855512118) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 8043681231726390607918) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 15570370568) (lf 16577781959) (lf 16577781959)) (lf 3408145)) (node (node (lf 417827) (lf 1008923977362178134) (lf 417827) (lf 417827)) (node (lf 1941707) (lf 9298023806540972556346) (lf 1941707) (lf 1941707)) (node (lf 202317723713644) (lf 14093533204) (lf 202317723713644) (lf 202317723713644)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 1135043458626453624) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893165199) (lf 8855401031261475225664) (lf 13893165199) (lf 13893165199)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 3506559) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 8855247889082935050268) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549304248956297302) (lf 1062924286098661384) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 141303956185273) (lf 101167015591986) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013756563) (lf 123156241842216) (lf 12013756563) (lf 12013756563)) (node (lf 16711622837) (lf 927851479636181032) (lf 16711622837) (lf 16711622837)) (node (lf 876645) (lf 111057050468426) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 909834882774548548) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 900825483422752832) (lf 270363) (lf 270363)) (node (lf 127007486189767) (lf 9298023803242437673012) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 90169349013516) (lf 16040943819) (lf 16040943819)) (lf 3522847))) (node (node (node (lf 4630814725) (lf 3318163) (lf 4630814725) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1134986279256391696) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16175079625) (lf 8855365006862502707272) (lf 16175079625) (lf 16175079625)) (node (lf 13724936101522781798452) (lf 134151425392676) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10537279629) (lf 837759150552727568) (lf 10537279629) (lf 10537279629)) (node (lf 11363446580124630417428) (lf 7600959364060951412764) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 138003407855771) (lf 115455096930324) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599003) (lf 12348751928) (lf 16980599003) (lf 16980599003))) (node (node (lf 1499287) (lf 927848737299611694) (lf 1499287) (lf 1499287)) (node (lf 1126004372998078618) (lf 1135024762163740712) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990819) (lf 738665108095533064) (lf 1990819) (lf 1990819)) (node (lf 17249050873) (lf 129757942218840) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 1080969471201927232) (lf 1269911) (lf 1269911)) (node (lf 1477229061188648968) (lf 8265123228703135580212) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16980484331) (lf 134149814779916) (lf 16980484331) (lf 16980484331)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3342701) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 8043645186436697161744) (lf 1433647) (lf 1433647)) (node (lf 14832787653) (lf 9298276015816687157320) (lf 14832787653) (lf 14832787653)) (node (lf 8121147479) (lf 93469628776486) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258007) (lf 9298239962830412316700) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709890977949) (lf 882798991828877354) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227553884) (lf 108864805060676) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946378259) (lf 963877534721294388) (lf 1946378259) (lf 1946378259)) (node (lf 12953526433) (lf 8264952088618760306734) (lf 12953526433) (lf 12953526433)) (node (lf 15369543845) (lf 801715506368626696) (lf 15369543845) (lf 15369543845)) (lf 3293443)) (node (node (lf 10805813393) (lf 963883580894396494) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519692063694914) (lf 8855337975369133785142) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449927727) (lf 11408850964) (lf 7449927727) (lf 7449927727)) (lf 3440961))) (node (node (node (lf 9731907719) (lf 3449251) (lf 9731907719) (lf 9731907719)) (node (lf 1974447) (lf 927827290380107804) (lf 1974447) (lf 1974447)) (node (lf 65426781003847) (lf 9298276025712291807322) (lf 65426781003847) (lf 65426781003847)) (node (lf 2039929) (lf 1044942876830105638) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 1135006070465789992) (lf 66524279136309) (lf 66524279136309)) (node (lf 794719) (lf 16375513183) (lf 794719) (lf 794719)) (node (lf 1056879) (lf 134153975529546) (lf 1056879) (lf 1056879))) (node (node (lf 15944730714125) (lf 1080963977066709046) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 9298059828740921819182) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 1044942874816839688) (lf 136905372803303) (lf 136905372803303)) (lf 3522833)) (node (node (lf 1466531) (lf 1135024766928781398) (lf 1466531) (lf 1466531)) (node (lf 1810629) (lf 9298239979323086733370) (lf 1810629) (lf 1810629)) (node (lf 132507192107241) (lf 15838576660) (lf 132507192107241) (lf 132507192107241)) (lf 3457353))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1135026963804553306) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1941645) (lf 8855337980866691924032) (lf 1941645) (lf 1941645)) (node (lf 16175177961) (lf 1062958370958917652) (lf 16175177961) (lf 16175177961))) (node (node (lf 900799099506311300) (lf 3375485) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131954281660560) (lf 1116978477548240924) (lf 131954281660560) (lf 131954281660560)) (node (lf 1108007568553951430) (lf 74773166194696) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259515448) (lf 101166478721066) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187977) (lf 95668450738216) (lf 1187977) (lf 1187977)) (node (lf 66524816023605) (lf 864793387331960872) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 107758515585092) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 1900632) (lf 974959) (lf 974959))) (node (node (lf 85837127537679366701088780) (lf 878307492936286266) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613957) (lf 9150404814656219037748) (lf 1613957) (lf 1613957)) (node (lf 1117024664621465828) (lf 945830694444744712) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 8264843985735028801552) (lf 31338833174565) (lf 31338833174565)) (node (lf 1843407) (lf 9150566950839874437184) (lf 1843407) (lf 1843407)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 1206980094170578948) (lf 102265520676922) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061901273685835922) (lf 9150404801462079504412) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 945832893937762316) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 129754318340146) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 29139004465157) (lf 136350381572136) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949035) (lf 1117002666804314152) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1062964968028889170) (lf 1892581) (lf 1892581)) (node (lf 2105473) (lf 1044956072983101508) (lf 2105473) (lf 2105473))) (node (node (lf 221207) (lf 927848738507571264) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 9150485879449511854132) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 801717705391882252) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 7379508356586416799760) (lf 12550758539) (lf 12550758539)) (node (lf 12470512453668972421186) (lf 8855401035659521736776) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662517) (lf 1044943976207532068) (lf 16443662517) (lf 16443662517))) (node (node (lf 1286285) (lf 900827137522073616) (lf 1286285) (lf 1286285)) (node (lf 134702322573477) (lf 9150485866255372320796) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956382669815962) (lf 129749620613140) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250171) (lf 882806687940509752) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 14429642887) (lf 14429642887)) (node (lf 516151) (lf 1080987063388209192) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 1098953083653881864) (lf 7315693605) (lf 7315693605)) (lf 17249018081)) (node (node (lf 1564823) (lf 1135014321366990912) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 9150593965840568942644) (lf 13490512009) (lf 13490512009)) (node (lf 16980484325) (lf 127552744783884) (lf 16980484325) (lf 16980484325)) (lf 3359031))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328850567594852366) (lf 7896107262643771342864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14765670596) (lf 8855419053356566134862) (lf 14765670596) (lf 14765670596)) (node (lf 7986667575) (lf 101166210285606) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 1080959575597105192) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832853149) (lf 13154902084) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 15570862148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 1135006073083625524) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 7600923345159537033262) (lf 581699) (lf 581699)) (node (lf 13208400242012120989734) (lf 9002839845076273135624) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3326217)) (node (node (lf 1843361) (lf 1080977173353726030) (lf 1843361) (lf 1843361)) (node (lf 14698537163) (lf 7379562422871689527354) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 127555294609428) (lf 16040943823) (lf 16040943823)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1117015865977405536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435743043599) (lf 8043708263219759530048) (lf 43435743043599) (lf 43435743043599)) (node (lf 2105585) (lf 127558113525780) (lf 2105585) (lf 2105585))) (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 63225878470707) (lf 6715425576528734748700) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798001593970114710) (lf 9127321608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710125068344) (lf 15570649130) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5570207763) (lf 105557411561507) (lf 5570207763) (lf 5570207763)) (node (lf 12416639157) (lf 927847081589604392) (lf 12416639157) (lf 12416639157)) (node (lf 12987084341976450695256) (lf 909835982755938374) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 129757136912476) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 963877535123947578) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 47834057990151) (lf 7379562419573154644020) (lf 47834057990151) (lf 47834057990151)) (node (lf 1117024664621449416) (lf 1044956068956569608) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3473693))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 864770297587630096) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16175079631) (lf 9298167925027583557696) (lf 16175079631) (lf 16175079631)) (node (lf 2007157) (lf 1044936279626022948) (lf 2007157) (lf 2007157))) (node (node (lf 9731940491) (lf 123156241842243) (lf 9731940491) (lf 9731940491)) (node (lf 29140480991253) (lf 7600923335263932383260) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 90166329114644) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615723) (lf 9002902918560800620594) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182836931262867980292) (lf 819750800632234030) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11585104751532957843482) (lf 1008919572671741992) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 129749620613208) (lf 1876131) (lf 1876131)) (node (lf 8658067521) (lf 990900775847395398) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 981890282822516800) (lf 778255) (lf 778255)) (node (lf 48933166964805) (lf 9150512901047276126260) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408036) (lf 8707691942095406694412) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3522857))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 1400997) (lf 8855247882485865283600) (lf 1400997) (lf 1400997)) (node (lf 14698602707) (lf 9150566955237920948296) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 990882084149723172) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154255887) (lf 981891930814890000) (lf 3154255887) (lf 3154255887)) (node (lf 134152768102578) (lf 8265105201110486532124) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718605853) (lf 990882084351082532) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 8707773031077955321912) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 101165808402568) (lf 819754099167117364) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564855) (lf 1135039055815114792) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 1044925282630533128) (lf 15906709733) (lf 15906709733)) (lf 17248821441)) (node (node (lf 2214830097) (lf 1008916280780783688) (lf 2214830097) (lf 2214830097)) (node (lf 128106595131529) (lf 9298276004821570879540) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 11006148628) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 22541129293829) (lf 3277173) (lf 22541129293829) (lf 22541129293829)) (node (lf 16040452267) (lf 9150485859658302554128) (lf 16040452267) (lf 16040452267)) (node (lf 1761367) (lf 9298167937122211463254) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 111061815083046) (lf 16712130743) (lf 16712130743))) (node (node (lf 9346855575561) (lf 927831143905607708) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 900818886352863272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 14764728412) (lf 15101304989) (lf 15101304989)) (node (lf 1153060609606975724) (lf 115462009143366) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 900827140072210486) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 115457848393736) (lf 15638257831) (lf 15638257831)) (lf 3293453)) (node (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 8634058124478159274122) (lf 8265006138411358617658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 13153894420) (lf 16040714415) (lf 16040714415)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 1117024662070427760) (lf 56628003282983) (lf 56628003282983)) (node (lf 13893198023) (lf 9298086860234290741312) (lf 13893198023) (lf 13893198023)) (node (lf 7852679219) (lf 1044926384021225508) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 100617462112403) (lf 7896017197248293535772) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526963769417) (lf 74773166751752) (lf 66526963769417) (lf 66526963769417)) (node (lf 141303956283625) (lf 990885382684606506) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570453523) (lf 113260637044776) (lf 5570453523) (lf 5570453523)) (node (lf 16711622839) (lf 1080969471201902632) (lf 16711622839) (lf 16711622839)) (node (lf 12987084341976450662432) (lf 127556637155398) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 134156257230956) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 1116994973108994106) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821732469624815622) (lf 8265006135112823734324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7181262891) (lf 882782497342128140) (lf 7181262891) (lf 7181262891)) (lf 3408159))) (node (node (node (lf 4630618117) (lf 3244381) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488267) (lf 1008885487810969616) (lf 32438747488267) (lf 32438747488267)) (node (lf 1974497) (lf 7896134315027861192776) (lf 1974497) (lf 1974497)) (node (lf 66528306044981) (lf 120957285662756) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 86321394720901) (lf 783715955024183312) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 8855301932278463594524) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439131) (lf 107758515421204) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 1099005864373551154) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838921751) (lf 900815593925050414) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 1008923970718318632) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 76974940848136) (lf 1892515) (lf 1892515)) (node (lf 8657969249) (lf 127556905533514) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 1008913531800387648) (lf 1319055) (lf 1319055)) (node (lf 1477229061188665412) (lf 8855401024664405458996) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1639378441600868452) (lf 9395961868) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3309867))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 1941669) (lf 7379562399781945344016) (lf 1941669) (lf 1941669)) (node (lf 14698569875) (lf 9298167929425630068808) (lf 14698569875) (lf 14698569875)) (node (lf 16980549813) (lf 1062977066414997540) (lf 16980549813) (lf 16980549813))) (node (node (lf 3154239495) (lf 1080971122617221136) (lf 3154239495) (lf 3154239495)) (node (lf 31339772698647) (lf 9150593952646429409308) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 909818390569893926) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 8707854095871248138296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101165808402568) (lf 878307492533633076) (lf 101165808402568) (lf 101165808402568)) (node (lf 1441222253865320504) (lf 7379508373079091216430) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16443613413) (lf 1044926382142177288) (lf 16443613413) (lf 16443613413)) (lf 3219847)) (node (node (lf 6509830161) (lf 1117002671837872200) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 9150449851752004452406) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 127554354970644) (lf 7584210991) (lf 7584210991)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3375481) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 819740897712603164) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 9150593986731289870426) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784716) (lf 981874339434151964) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1515577) (lf 1008905279020367912) (lf 1515577) (lf 1515577)) (node (lf 1810589) (lf 15838576703) (lf 1810589) (lf 1810589)) (node (lf 1153060609204256988) (lf 13556711498) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 981884785264377910) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259681833026) (lf 8265042160611307880494) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (lf 3440913)) (node (node (lf 1351843) (lf 1080981569252753494) (lf 1351843) (lf 1351843)) (node (lf 1663117) (lf 8043681238323460374586) (lf 1663117) (lf 1663117)) (node (lf 1657395039200723052) (lf 720916) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 702640709391581200) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 131405532717255) (lf 9150548936441364922432) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 7231925407792333471780) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559947) (lf 3539327) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 9150395794262824747036) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1549304248956297288) (lf 76972189450252) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 1153058410315284712) (lf 107764085456946) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 123158389325864) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 963880277192015912) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 990902975072010314) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1044946177378304068) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 900827140743299136) (lf 270359) (lf 270359)) (node (lf 127008023060679) (lf 7896107282434980642868) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 738667310608580620) (lf 16040943787) (lf 16040943787)) (lf 3178789))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380117200906) (lf 6641611572038928285712) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069697294480) (lf 9150512912042392404040) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724936103172250566708) (lf 882795692824231972) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187981) (lf 864770297587589136) (lf 1187981) (lf 1187981)) (node (lf 11363716797751741530132) (lf 7896107269240841109532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675210) (lf 6376062996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 120958627840056) (lf 16980598971) (lf 16980598971))) (node (node (lf 1761431) (lf 963865988708352046) (lf 1761431) (lf 1761431)) (node (lf 1126004372998013082) (lf 1008926169741606952) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1597603) (lf 801715503818244104) (lf 1597603) (lf 1597603)) (node (lf 17249050865) (lf 1099008059235991640) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1269903) (lf 1269903)) (node (lf 13490512069) (lf 8855419039062914973748) (lf 13490512069) (lf 13490512069)) (node (lf 1941739) (lf 882782498684698636) (lf 1941739) (lf 1941739)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 8265006115321614434320) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443482323) (lf 8265105228598277226574) (lf 16443482323) (lf 16443482323)) (node (lf 8121147447) (lf 7453250308979743342630) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 89620666974236) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 9298275991627431346204) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810651) (lf 990885382885965866) (lf 1810651) (lf 1810651)) (node (lf 14020102025498824900700) (lf 111063828348996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1946378251) (lf 1008905283517022260) (lf 1946378251) (lf 1946378251)) (node (lf 17248559289) (lf 8855247898978539700270) (lf 17248559289) (lf 17248559289)) (node (lf 9003074085041038983332) (lf 9002812823478508863496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163)) (node (node (lf 12953329821) (lf 981897981551394894) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 9150485880549023481910) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 11945787412) (lf 7449731119) (lf 7449731119)) (lf 3473729))) (node (node (node (lf 13490004103) (lf 3473785) (lf 13490004103) (lf 13490004103)) (node (lf 12953444497) (lf 963856087935942684) (lf 12953444497) (lf 12953444497)) (node (lf 47834326425623) (lf 9150666047623862812768) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393817) (lf 127554489614374) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558569) (lf 864791188308672552) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 891820484734795844) (lf 778331) (lf 778331)) (node (lf 1056863) (lf 14093582418) (lf 1056863) (lf 1056863))) (node (node (lf 51129237069837) (lf 1080971125167358006) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259480481796) (lf 7084369478396991160372) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136904835915977) (lf 8707745983091911983112) (lf 136904835915977) (lf 136904835915977)) (lf 3178773)) (node (node (lf 1351717) (lf 1008926174237950042) (lf 1351717) (lf 1351717)) (node (lf 1941701) (lf 7600959383852160712768) (lf 1941701) (lf 1941701)) (node (lf 16175194345) (lf 16375513108) (lf 16175194345) (lf 16175194345)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 548869) (lf 548869)) (node (lf 10773348927598900822020) (lf 1080987066810892384) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1062970471896088716) (lf 9150485886046581620800) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1974509) (lf 1098987168514752532) (lf 1974509) (lf 1974509))) (node (node (lf 1138699) (lf 3391869) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 1134992876326158364) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 738665112055087112) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950812216) (lf 7453313361573549899818) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 98966985670696) (lf 1319057) (lf 1319057)) (node (lf 66524279119913) (lf 1080966172666970152) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827031) (lf 990899676537126980) (lf 1827031) (lf 1827031)) (node (lf 909407) (lf 15838576728) (lf 909407) (lf 909407))) (node (node (lf 10478164982626875818004) (lf 900822190994817082) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 9297978767246163886132) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 1044950571398348808) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375389))) (node (node (node (lf 1089541) (lf 3342681) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 8855139796094808195088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1974479) (lf 9298140903429819285568) (lf 1974479) (lf 1974479)) (node (lf 16846315731) (lf 7453313358275015016484) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930116) (lf 105564055560256) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1482805) (lf 9297978754052024352796) (lf 1482805) (lf 1482805)) (node (lf 67626072694859) (lf 76971720040460) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410180968632) (lf 134152364916786) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1243008891726479364) (lf 136352529055784) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67623924883483) (lf 1135017065582231592) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925349) (lf 120952655151192) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 1062977068562481220) (lf 8658067577) (lf 8658067577))) (node (node (lf 221199) (lf 963875884313002048) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 9298059832039456702516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941613) (lf 8707664920497642422284) (lf 1941613) (lf 1941613)) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3514795) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 7896017190651223769104) (lf 15772115115) (lf 15772115115)) (node (lf 12470404365078690807826) (lf 9298122893429356281928) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 139104933028069) (lf 9002902910864219226148) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171471) (lf 927831143100301328) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9298059818845317169180) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 882795693293994020) (lf 1810525) (lf 1810525)) (node (lf 16846119099) (lf 1044942878038065208) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1116988376039227438) (lf 14429905047) (lf 14429905047)) (node (lf 516143) (lf 1117015860944044072) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 6567779555349635563528) (lf 7852564549) (lf 7852564549)) (lf 17249018049)) (node (node (lf 1826967) (lf 927851487487967304) (lf 1826967) (lf 1826967)) (node (lf 128106595147913) (lf 9298167918430513791028) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980484325) (lf 1062926485121859596) (lf 16980484325) (lf 16980484325)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 11142328850567594819598) (lf 8043681215233716191248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16376365266) (lf 8265123247394833252438) (lf 16376365266) (lf 16376365266)) (node (lf 16712130803) (lf 1044936279760240678) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 864780749122306076) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 1116988373152940072) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053766813) (lf 13154115652) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224653533) (lf 129755526299716) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 837769597188259894) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 8043645202929371578414) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 107761266884616) (lf 16040927463) (lf 16040927463)) (lf 3178765)) (node (node (lf 15100813457) (lf 1117005968225271886) (lf 15100813457) (lf 15100813457)) (node (lf 15772278987) (lf 7600923351756606799930) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 1062947375842476052) (lf 16040943791) (lf 16040943791)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 12322848423038629232654) (lf 8265069192104676802624) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7986913395) (lf 129757942218772) (lf 7986913395) (lf 7986913395))) (node (node (lf 9597722763) (lf 3539325) (lf 9597722763) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 7084360458003596869660) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348809) (lf 882780300131205128) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775554793) (lf 129753781469226) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422740499) (lf 105564055535656) (lf 3422740499) (lf 3422740499)) (node (lf 136901614297269) (lf 963875879145439272) (lf 136901614297269) (lf 136901614297269)) (node (lf 12986944728738600517664) (lf 108858027212870) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 134155183489116) (lf 2105591) (lf 2105591))) (node (node (lf 87971467575436) (lf 981886984287633466) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768226848834) (lf 7600923348458071916596) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742795) (lf 9003001974662858768392) (lf 7315742795) (lf 7315742795)) (lf 3490077))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 1333096278779019272) (lf 900799095143464976) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1843401) (lf 9150666030031676768320) (lf 1843401) (lf 1843401)) (node (lf 66528306159669) (lf 107763145932836) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10537246859) (lf 734172510832263184) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 7896071240443822080028) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608357357961242) (lf 516116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1062947375842787378) (lf 8389615707) (lf 8389615707))) (node (node (lf 1243022086335799300) (lf 837765199141748782) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 102816351084699) (lf 1080977167783411752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 127558113550428) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 127556637098054) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 981890277923381312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 40136939708425) (lf 9298086853637220974644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329750628) (lf 107761535320076) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3162411))) (node (node (node (lf 4764803079) (lf 3309923) (lf 4764803079) (lf 4764803079)) (node (lf 1400973) (lf 9150395787665754980368) (lf 1400973) (lf 1400973)) (node (lf 16309215443) (lf 9298140907827865796680) (lf 16309215443) (lf 16309215443)) (node (lf 136905641205941) (lf 127554355396644) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 5301739535) (lf 5301739535)) (node (lf 134152566751396) (lf 9150548916650155622428) (lf 134152566751396) (lf 134152566751396)) (node (lf 68725987057693) (lf 12819152934) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 8707809059874974351416) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10738647176) (lf 837768497676632116) (lf 10738647176) (lf 10738647176)) (node (lf 1564847) (lf 1135043453861691432) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 9002749773083725561864) (lf 16443580645) (lf 16443580645)) (lf 9482761497348356702400)) (node (node (lf 4362346525) (lf 1080973869248479267) (lf 4362346525) (lf 4362346525)) (node (lf 15638012041) (lf 7379562420672666271798) (lf 15638012041) (lf 15638012041)) (node (lf 7584211051) (lf 882795691481792532) (lf 7584211051) (lf 7584211051)) (lf 3473723))) (node (node (node (lf 40133315338245) (lf 3309941) (lf 40133315338245) (lf 40133315338245)) (node (lf 11745419407) (lf 9298059812248247402512) (lf 11745419407) (lf 11745419407)) (node (lf 48934106587207) (lf 9150666042126304673878) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 11140792358) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143082815497) (lf 927848736091652124) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 927840484519739432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 1900607) (lf 16980386013) (lf 16980386013)) (node (lf 1153060609606975708) (lf 13288276038) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 927841589735833654) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 9127526408) (lf 16040911047) (lf 16040911047)) (lf 3326221)) (node (node (lf 319523) (lf 981902379597906006) (lf 319523) (lf 319523)) (node (lf 1663173) (lf 8855301948771138011194) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 13288128532) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 1135039058432458864) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714443) (lf 8043744292016778559552) (lf 16040714443) (lf 16040714443)) (node (lf 7986896947) (lf 93469494558756) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 8043591149838238384156) (lf 133602945179827) (lf 133602945179827)) (node (lf 12691900407449987498056) (lf 990866691188293640) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 141303956283577) (lf 127554758049834) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 113262784528424) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 1116998268757737512) (lf 12953526453) (lf 12953526453)) (node (lf 1153045214564941984) (lf 1062958370959122502) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056431) (lf 891820484265033796) (lf 2056431) (lf 2056431))) (node (node (lf 120956816408716) (lf 1135009371618508858) (lf 120956816408716) (lf 120956816408716)) (node (lf 98531217821735768159698950) (lf 8855301945472603127860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 76971719688204) (lf 16040960235) (lf 16040960235)) (lf 3473695))) (node (node (node (lf 2483200005) (lf 3277149) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 1080943082922639376) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843345) (lf 8043708267617806041160) (lf 1843345) (lf 1843345)) (node (lf 68727329300533) (lf 15570599972) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 9731940485) (lf 810737552788455440) (lf 9731940485) (lf 9731940485)) (node (lf 64325255864341) (lf 9150449837458353291292) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855819) (lf 108858027065364) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 107764488110136) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 900827139535339566) (lf 1237139) (lf 1237139)) (node (lf 855786745484361882) (lf 1080981565829988392) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 8707493781512778776584) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1062964968028831826) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 1080969471201902627) (lf 1564833) (lf 1564833)) (node (lf 1477220814650114056) (lf 9150548929844295155764) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 139104396091627) (lf 15570403340) (lf 139104396091627) (lf 139104396091627)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 3260781) (lf 11208302727) (lf 11208302727)) (node (lf 1941645) (lf 7600923328666862616592) (lf 1941645) (lf 1941645)) (node (lf 133605361377491) (lf 9150666034429723279432) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513076) (lf 1099005863434027044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301723143) (lf 1116999919636250640) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 9298167905236374257692) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101305051) (lf 91265841168422) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619436) (lf 1062977067757174840) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12349341832) (lf 900827139937992756) (lf 12349341832) (lf 12349341832)) (node (lf 11806492703664705568800) (lf 7600869301964008489006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 93467615510536) (lf 16443547845) (lf 16443547845)) (lf 3227907)) (node (node (lf 6510092321) (lf 1135017068199903304) (lf 6510092321) (lf 6510092321)) (node (lf 50033081278475) (lf 8043681236124437119030) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449960527) (lf 11140382740) (lf 7449960527) (lf 7449960527)) (lf 3375425))) (node (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1581231) (lf 864776894657396764) (lf 1581231) (lf 1581231)) (node (lf 48934106488855) (lf 9298167939321234718810) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971784712) (lf 1008895937198424092) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 35737953558581) (lf 1080962874132037672) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 15838576735) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 120959835799626) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 1008906383028650038) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459205866317692932) (lf 8855337970971087274030) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (lf 3457297)) (node (node (lf 1368227) (lf 1117010368419266646) (lf 1368227) (lf 1368227)) (node (lf 13624713357) (lf 8855337977568157040698) (lf 13624713357) (lf 13624713357)) (node (lf 202318730371182) (lf 14764703764) (lf 202318730371182) (lf 202318730371182)) (lf 3260743)))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 1597575) (lf 1597575)) (node (lf 1035927981531652258) (lf 6641530507245635469328) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 9298122889031309770816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 7305712384087305895972) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 89619861889040) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929061901273753084066) (lf 9297969746852769595420) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 9396019212) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 11946098738) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161436819) (lf 131948911853603) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 981894675969933352) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 827427) (lf 127556905590858) (lf 827427) (lf 827427)) (node (lf 1958111) (lf 990899676335767620) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 927847081589604387) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 8043681235024925491252) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 91268860657676) (lf 16846250187) (lf 16846250187)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 12550791339) (lf 7084333429808762830864) (lf 12550791339) (lf 12550791339)) (node (lf 1728595) (lf 9298086864632337252424) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 1044942876695887908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 10537246853) (lf 10537246853)) (node (lf 11363716797751741415444) (lf 8043681221830785957916) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 8191345281055680184474) (lf 120952655151124) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 15570763832) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 981880387217866798) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 1080983764853276712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 9126969352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17249050849)) (node (node (lf 1564827) (lf 1116998271643877440) (lf 1564827) (lf 1564827)) (node (lf 128106595147973) (lf 9150566944242804670516) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 8707745985290935238668) (lf 16980517101) (lf 16980517101)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 8855301925681393827856) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400389) (lf 8855401038958056620110) (lf 16443400389) (lf 16443400389)) (node (lf 7986896983) (lf 1044928583178731558) (lf 7986896983) (lf 7986896983))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 810743593928343592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 12819251250) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 115461874925636) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959660571) (lf 1080962874132037667) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 9150395804158429397038) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 101164197019656) (lf 1892455) (lf 1892455)) (lf 3326211)) (node (node (lf 15100813469) (lf 1008919577168183374) (lf 15100813469) (lf 15100813469)) (node (lf 12175328513094792527882) (lf 9298059833138968330294) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 882803388063301652) (lf 16175194347) (lf 16175194347)) (lf 3506497))) (node (node (node (lf 9731907717) (lf 3539321) (lf 9731907717) (lf 9731907717)) (node (lf 1581201) (lf 981870486713860124) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215151126) (lf 9298240000213807661152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122649) (lf 1044956070969835558) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 9731940489) (lf 1116982328255512604) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 900819985864507432) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 909834883244310596) (lf 778327) (lf 778327)) (node (lf 1007735) (lf 15570976850) (lf 1007735) (lf 1007735))) (node (node (lf 18143888187405) (lf 1116999922186387510) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 7379517383576880857140) (lf 1646789) (lf 1646789)) (node (lf 136905372803301) (lf 891787498916200456) (lf 136905372803301) (lf 136905372803301)) (lf 3227925)) (node (node (lf 29139809902597) (lf 1008926176385433690) (lf 29139809902597) (lf 29139809902597)) (node (lf 1613965) (lf 7896107289032050409536) (lf 1613965) (lf 1613965)) (node (lf 16175194345) (lf 107758045659156) (lf 16175194345) (lf 16175194345)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p26702 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fe27f847e890313fc240440f8a02103a209c50108250f761b383dc87c30d9c1f043db86ce0f6a225c3690895144627d85108a1b13ec286450f89f6143a2f0c34b0bc13d9e2828f6686bf0d241af50138a06404a7f7c5071fdd40261a59008a08b0c5c8024fc78aee3f1a819c1d51f993cfe39c8f3e9fd316547f44fcb8c563f2a7bcc3631ef13e362a28f8c9f37077c7cd4f7783f63dda7cbc3651f2d3eae2828faa9ec70d2c7b14275869e09d2106c1f5041910862848420897b141425e43ed86de0fb2176c34d05d90bc61a682f085e70d34179433f86960cfa19cc34b06710cde1a58336844707dc111421f83ee087a14ec1fb05390a860fd82a088b30dc422c421d83ee08721d3c36d074d1236283848c8917141c24544898a0e1222175c34d05d50bbe1a682ee854b07ec152429f83f60a7a151c1fb0545092e0fc824a874b0db41d243a186da0e821d1c36d074512162838484890f141c24345178a06145a262c5050989130628284c0897f141425f44c38a0a130a071c36d01c5405618a90328a7b14f480a4fe383ea3f8a7b9c5071ee506660fd81989f030d347c045b583ee16d2821c677176d41065ea82230ada0f423cac795035d40fe2a78585207b14c432b47ab90f61eaa3e3c87b0f8d40ee11f8336a07305a40c7486f8c720dec3f6886ea043042c81050378f0621ba1d4c05700c60f42071c0630aee0ea206fc0e301be00921bdc36306f540d6299801f044140ce1a6866d02760bba275c4eb0a2d3d0e0b88f42a06304f480d502f839e40b60af818681b705cc06d81c8a05715342c4479183a221240c387e30f21405e0eb90168bc31af419c451589f614522efc5e10bbe14fa814c34d02760baa813c84110f321ec43c50258ada1612811c70f0e2a1baa810c363007204ac7f0837aa03f0dc41b58468a03b059c057818ea037141c339839d091540362838bd5201a19cc245501983ca05427cec73d1f3a402c29f501789f61ce42888fa706b14056299801f04450cee1a5833aa027079428b414d829a40460ec81bb0325403e0b8833ca01b015c111500b8aea15c4391428f83e60a3a0a6c1d90299402635e833a9f3b1cf47ce435f8e820d7a3b1c83b0ec5401e0fb856d043d40161a481e306bd400e06683450baa1cd47d68f5f8bee1ede7af87b6a0030334133433d86960cf27ffc34b0d7a0cf27fec7270c661b627fdc5eb0bce14fa7fcc1f1011208f27fbcf21075e3cba7facf5b0ecd3fce38a870d0d493fc639486d89fdf04f42444f5986ce16547ac8fe89fdb00d41be4feb836206ec0a74fe983e2023411e4fe78c3e11921bec54306f91d4e2a1859106c607c404480350ea51fb641d87ec9fcb06c40dd81549fc7156c023820c8f0720ec3c146098c1217fc3914fe18fde1e163ea87849fbf14bc29886c897ab15dc5ea4fdd86921d340f4835e9fb71d043784fd98e6a3f5e2ea8fd590863f4e43388650bed3f462ea8347019a09927e7c72d06ad3f3627d87350a251df63e0877c9e531a4c34d87229c83023411d47c191021f020abc1570a92151479441579c821504721415382a606cc0ab4fcb823e116216ec34505b90de6017837900ea1d843f34f3f86823cfa7e4c02f06f13f1e1708bd49f8b0d0439a8fa51f5a3f0e3eb8fc191261eda0c2c4fb0a2606147dfc83f1f7b22243c44fbb827a05527d1c65d1f453ee639a84fb0ba6104c7dbc5f71ebe20227dac6b90d6e14fa110c1f704412f560fb8bd49f670d241af4fb18a9e1a642c24faf8baa17da7d6c5d50422099a7d5c6bf08a613027d4c4fb03ae3cfc2898fa78fbe211642388449f4b0d1417e8f3e9f470d1410885d504ce06a416f4fa18276078c18881549f3f0d2c3628f9d8bbe1c8a7cdc50309da145a0ccc62b023e0a820cbc197036206627c7c5231f1e16ca7ccc2b1021604b27cbc56300a20e523b0c8830ec13e5607f83cf01091a9e35e87228d471a9c38786a29f2721543d04f918da616ca1bac36306e93e3e4298881109508060f682009f1b07b401982069f17163c2d74f8986c60df27c3c5910b5d3e160ec81509f070de42d98f7d8fd2215643988548f5f3df43d747598eb221b431d4753847a1ebc3a987e506f93e0633b814705dd3dfe08280848ffb1ff47bec8810fc93dee3fe88810f393de62a3803906f93dde31486c705453dd62a482b9040d3dce33b814709113dc60e881af0a221e4c449883c9edf0da4309810d08951e8e09687a30f0321743c04f6d835e20ac44487949ed71ff444087669ed31a3c34a87229ecf1aec26045b58ada0b9c02f82228b6316d428d85b09ecb163c2d94f638d8a0ce237ac5090bda1082379c6f30e1a1bd27b0c70b0bee22447afc89310bd3d7644087fc8fe31d4c3f84f5b91021eba40cc13d03911fce3ac88188eab1d543f94f5987be1d763ae87b49eaf1ff444088529eab09546dc4f538e5217da7a8c60b0d32162a402c60b0b0d1d763ae88048f5322043d447b190e61ec27a7c0f91e9b210c3bbc8670eed050e0a08145004904fe0a1813f00493d2e09c813700492f56031822286b30d041ac4b0397aa0c1417b830316052f567a58bd505f22c5a7a5c2fb060e2bf27a4c1b3037606527a3c1d902760552101c1ed04053d166d18d9b055e36ea7a1c7130e1a091419e4f4180b6017c0e4437786c60dda79fc1d706ad) (q (ReplayFast.packedGroup 6 0x440e2ee8410a2031b0419d86258c4a1c8a87fc5dd04c943f68238406a0d741ac81d50fb8fbe211428a50f9806a029287bc6c5067941ae0ec9000a0d3113426087150911400626384c920020652820c6bb09b21bc27d1c13b02a12efe0f4873f09d52a765278a9d15f22efc21a842f20d22f245d28b9900e61d340f4906b0e5213ac5e64bbf953a2be452781cd178a43dc5e68fa30862109c306860721822e945d68bbf0ee21ddc06788091086144c28786fb0e72123c2098b99176e0e1c279813d09161c547ed4fa3949e2be45e290f7179a3e8c8208b989f472f245278af921ee2f343a08fa30b962efa7d1c735039a144c7eb8fa2a1ef073439590e310861ddc8608bc9217e3f5c7d18b98a1c7133c3958512a15721947d75069886a2f240e6873720d2423a5dfc4c709961bc435d8bbea083293c5e48bc50e72073481d908f098e132c3ef87dd177e211440888650d76145485590e3174a026c2119040a1eb1ac419648198a0e2062879c72d06b21b6c878c86d0fb143be3fd8842a083410486550ed903a1202834c7dd10ca41a2875c6bb21d305ac84e50e783ae40ea838d0710be9438e5278bc9178a1cd48718ba506fe108c5d685d3019e10442fa83d321cb169c20350e3978a42ac2478715176e43862268fee818303040c850a98d7642a286fc7a70fdd43767a68514a1b73f043b850d9827e0bc286bc0d9082542ae5e283ab091e42ac21e50bf839e42fa86ac6c7098902de0ad8186815702dc0558024a1a70e24868c665026a1202147c6b102be0d0c267872b03a213ec41e883f0f963ef4436832d0656061c0c486db0db23dc404485910c2a042c2d788531eb61f043cd823b051e198c2ed884aa19f04ec17750798ba641e2834c42520d1433606690cb86b2421c07a50c98baa4244863d0750be943167de8794a187190c37550c18862109c5d28bad00e63e4285fc4cf207542f61bf8462a177058c25850b9836a070c0a750b7845a08c410782f505fa2e1485ac13b05e142ce02b8220a09f413c28950b18ada0882857c72d06b142b60b584c2a1572edc1f290a9889a12f2853c5d3082142962bb83a6a14709e45af50a182c2133484fc6af096142761f284c29f273e4c2d9507f83a241fa84dc16b018a42660ec8190a12f02ec0ed8190a0d70734212906b175a1de42e9909590d217da849c3e50bf305d436384c28be717e437d85f2a123073c847c73706b142362149068a117033c1ac908981ee421e3bc87dea10b1ce41ac5083807e0832840c5c50ca61baa83fd03320fb3efc0c4503b8e7240ea83dc15302760c7a83cc0cf082141de2e98389082541d63f0886aa0e700fc80641e783ce13aa838d0630a2941be0ef8516a0db3f3c042506b81ee033c2128baca0d32eb4833c5d30bed41962899063908a21a2830c8090ee1417e2ee8266a0bb03dc7d2cfa50bed416e3f987eaa0b31abc2575057819e1d7a82ac12d20a7002c052415583860552828c511209f1b6c826c86d107d412e81990499e9a03da820c0cf175940ee1ac87df108a144a3ccc7ed0f3140362a9820ca00305ac5df4fcf80a601540e44fc98eb61e627a7cf4f20653ea60d7884e9f4b1dec4354fa384ee2d7a437c54710dd3e762a690249f3307640a740b1816200927c8c0cf01ed3e0e39584cf0a211f4e3e988489eeb047c31582a29ee31b642a086da9eb307dc7ce4e4189f63dc244ec3631f05226e0fb9040830b07440c2437986c60de244cc3011f45225e0fb900c912b15047c8489386823ea2444c34b207513ae28184ea81b7141406d4887811a3d62441c347200122061a08fce86fb0d8c1be487b86c63f22439c5951c81219e01b8f74908f1ce47d2483b80723e62417c03d1f2909961a38264847b07c411e423b83e208ea1f1c36707c5144e27d8512871f0d941c7439586ca0e5216fc34505bd08660f7821884cf0d1c1334263868e098a1efc36707bd08160f68204847307c411c420783da081a148c1f305210d5e1a0835686ab0d041aa435386820d4a3f1c03906ed11261b4844887230d941c8439386ca0e4a1cbc365072d11161b48444888f0da422344b189fa12c2208c501082112b627e84ac8f271f8c3c947e18fc61f823e9c7e30fa51efe3f187be8f5b1f8c3d6477b8fc61dea0d7c847035d1e3e423878e9023211c40847d5908e20ba3bcc8470ef100363ea800c8f4f1f543d3476f8faa1dba3b2c7d50ec91d6e41d875a904b20ec412476d90761db2432c86710c9203e433880e8ff7219c3fd47bb90ce1eea3e1c87b0f85207643d881c8ff321ec3fc486d9112221a415c88910551f3644487cc9097224c425475f91261d7a414c8931051206e449881a9013224c40447cb91261f2a3e2c8930f89217642e886c906f217441b482390ba208a41ac8731069200643988008ed321cc3b44821910620823cdc8810f351d464408750902b220440a470b91321c2a448c89d0e15214644a870a909f226c385484d912e1c2a425c8910e15159642885648a472134291479b9096148a3ccc84f0a4506be3cc81ae8f2f1e5c0d747938f3606ba3afc793035d00363af800c8eb71d6c00647578eae00323a8c75100191e260e884fb0a2620fc444878902be061c44386b10db220f444987cb05620caa823c41507d90ca61a1832886570d0c195432d86860cb2257c4fd095d) (ReplayFast.packedGroup 6 0xb84134821ca40f12942518fa8a40b041421e52038fde1dbc0525201a31e42dc1be51ff80a2158c1c951fd8eae20048e951fba04e1a2a3acc7590fd547368e687ee88f7025c2d183ec8817188415140d788fa11ec206840b1f51034e06980d70ea147e687886d6a32b00ec8ca5037a06e18ea87fc0d921fd47de0e891f59faa144a410c4990fcf20843f341c7821a184c7e441b9838e06e40a751f38e6e174c0e991f1a3d60d5a5e4c5cb179147be39a8fd5206547b639b8354a3d73f4c3ee51e983ae1ce435784c91102479e87886d8a3cb124c24a8b349f970dc47e551e380b20e8a36ec72b0db9478636381750679477e2c791b98a8646e2852c063214947763a186a48d4f1cf4353477d82161854158812b0efa0a428d8c56d23a1351e13482209a7b022c8d84d3b9a7a0abc1588d3a9a7b34f415c8d46a3b7148422547818ad60e923b5c7810ed5476635d84bca3af14c411151d5811602828e9c08b0b1e0f7a8e8c2e10445473e17082a0a39b1e1409551cb875a0dea246c677091947261228171066d471e02c882ea38b1ce428951c38a9600ec1034ba5839e2e928cfc54b0076467a43fc7e110fd470642e8856a37f21fc3f08356a37b1ccc1ab5107819a074c88347a98786160a10cc7a9043146ee29885290b1146e67c48f7d0b5d46de1418586a36b03fc0425195840646543d251b38b2222528d8c4a107c146be05e8284a35b022c1ef4f5f8baa1ca47af8882a357187c29f5179805e45e28d4c5370cad1dd601d8774a34f0d2c1a6834f234e08723bac7750409469e00d82a50a62087a8d2c089014145e68bc837aa34700b43b051a18b46025c12551798fde1d9403c4ccf8b2a0f7a3cfcccf22f206da224c10d0c2611223b0c0790ec21e7c101519f9f1246043f7519d81161e943b680a4a33701641d35199811a16541f05197811602928cac7ed1f11464e08f862b054946368c680a08c7304ac81b8638a323188414f518f811202927fcc5911ff146363b487a0a3170ecc1bd5151807645428c4c56b074d461e30c8115089146163c1812aa307185431c48718a92185431c887123031e9c103517f8c160a128bec03f0ab208320dbc1c5036e053a8bdc31b02a145e61a6834f22ef015c10e51758baa17d28b9c3430d62212a896c1b5037a44b28b8c1350cca0a2417b82dd11021f143eb516f8e6e432e0e990caa2db00ec1ba90df040518963148624a2d71ac436d51698c86194c7fd516783ca04f428b870f0915440e06c9102a24704f40a750e389921abc39581d12246438a898c1d5019e44c428a516582ea1b1c26051258e761924350506f8e5644920b3c4ed0e8a41ba03fc16702ca01ee03f807b0049458e8438356a2c3057c8afc6b10655457633a82f2a2b71cac2648512a2b31d148abc4e90a2d2d7e0ea8b5ea2ab075428a42df8cca04d416f5153899e06228a8c54b06f5413682686dc852b04fc012829505dd453e2e985f4a29b21943c6507da0fa1442638cc71229a124462684c918b5453655e84cf188d31c624a848f18d21324638448d828e12328a5c6af209d452632d8686a28f05940c74119823a04640e45145879e162a88ec1352239450e19687cd0fb142160eb9084a1d71ad485d500989c643aa2c6c1692011162e2c585250b1942ae855878ca283033c0e690e3227f3d3407a513d847e0cf254eca9d01e944ee2268488a26744cc0b7829ca273155432b513788aa1192899c19922660a7a89ac1d121c544ce31484c0a2631044897c80f108544b6062818ea2570a241955129828e122a893c13d091544962889123a09a1b62827c72b209d446e88d844d0e2a1302890c37106de12fa88fc169032502c627a81bb027204dc84c80c10161447633282dca237113425f848907d6050a876c3eb02e6130a406d0ed101944663c98812a22f05bc0e45115a0c203da880c4dd2125431686281868f13133c3c450f5889a3dca860c0a1216f1dbc3f750a38eb61ed205bc123016d42761a59100a11b413428850438c5a10fc23450018d7642727e2c7d502c21abc0d78473095d3ee66ba8bcd9cea089c71c41e78e7e079a5e4c4f31fb52f16415883e976f07640c74bada10e3cfa5d2c359173306245c2c78f0fbd2d7e06780f48eeb437c1bd41a18eea0a0c3ba843703412be611f8ffe90d7057c87a427d82ca059c01241a1978a2f24435819f0342075c5cc877508522eb42e98433174a1cd413e8b5f15f242347dc885f07123f045db8fad04ce04f45c2820f06224002435cbc50eea10a45d6886b01b2428a435cbc90eea2f345cc8429175a174c2198ba50e6a09e457c8b5f1f8a42345c28fb910be21ac1c48fc10fc22edc1338357028e19dc10782f505e12f363ba81050e6a09f457c8b5f211a0d1c42f8fc11f5a3e845c24a9d8eee1e5a3a6c74d0a2d293e039905c8eeb1dd454e84f189e241aa423c1691ffd1dd65278bcd04f62d7c0668af905022e645e281d50862109c8608ba5175a1dd43b8877700e617743d58fc110121f7444184131e7e211c1128389170a410c85b511383b23fac0c750018cee0bc25e6d001179a2a74888c0c5221f13e40cb510d8e1e1c54378510b8b6644263b7885aa0d703140cb5001978a293c0ea8a9d018a400413b906b173140065e48a4f16be0a1439a81dd20023f5c81951078e5a432a882c66f0e45))) (q (q (ReplayFast.packedGroup 6 0x1cd48fa4b1d964a2c842488b1c9673479459c4e199c32089c72f52eb8a863c82974c5451c9d4b9e01c886e840b1514102510b8b22022488580a0a5cb150c0ab52e38e6a3f528f5c73723d64242970c15f17494b7e7ea9270a5bb05842659230a5b723ec2658a00a5b31cdc1ab52d78a9645b296ac7370be9418e83185f2a0e31cd483852d383ae3e9e39c85151f4e4212968d075211d4b3e08f8468a59b1abc0b084cd095d1f4e89a87d310d54b2e2aa9220a50b113c94250278e621244813922aa59306ec0e180991e95490e92181a5834a0caa963c16b21314526319872703a60c14440887f2291455e0f29156a58b13245584e9b9bd23a6c1568e24a587075c28a52c18b963f6a95fc5c70a7d47ee398865b092247ea26cc4d90dd54a8614992a106750e5e0288396a57b0754932521989ba4862861cf7508c9423638b871121851a36019868c9d67133c84647cf90ca1f3a706ce0d1ca60ab475952bb88163dd4234487d90fa0ee295cc62105414ade398873318514ad62658c2488a311442444b9f974e2e842648b9ea5672a5c54c84c9153d4ac677283b31ae54abe2b783a0a55b3b0c6f482b11d354aae38b87110c861bb2954cab90996309a940c621250127564ea92a5a54a4aa424889c893ab275450652a9892a4a92953c7330e6e315a567c48f159d27564fb848f13a94a964f9849313994a2e24a849117fd445e3299116970b073c9458b8503052e660e78b992515023e048808f039149be32d838924de1202951c28922392ce65a3848f167137868318de098df4a8c637848f18ad4a8e24a849118894a860dd82ee8c3f1194235861f0cad4a7e1b8836b08c54a069408468a53b137425e529982ea4a6294dc4cb02c23902711c4cf1c46454a94cc4dd1f554a5e26e84c0a52b084416f529187124a4428a52938ace161a948d12f21ad4a3e00e83a4a517073c1ab4f598e421c5c38f871b0bbe3d640fc81fb25160bca343c72703a21a1a946c37f08d54a2e0dd833ea51313d40cb528783ee07ec1764687899e18cc34385108bd3159c2c245e58bd21792942d2830a7d05162448485028a0e92941c37106da1212940c1fb06e218ac29f4e218562388237cc6b502c612ba346c5450405113e2278fee8d131a3437c8688a4a7113c7b940e981d20722856c1d11441353e27184c2814f1974053828924a621d40ce87c524851a1e420883f10f221b434386ff1ff9143e6a7850e901b036409a880ca11b42348b5480d8712199440647a3821a1e8a273c4e7215949fe39885149f030a4c7c0527d828e0bca93dc13508fd4136267904d226949e6388871b0d391e463c885129c473efc2884de58e622d2a6eacde51baa388c72b4d4f9f7e48b269dcd3b1a9d49de43686dc9c470ac415c8e22a4eb06c4260480d901a104a939c1bb05e521de4368876a4e31cd428a4de18e6a14326eacde51ba937466f08dd0a4df06a42094ff79fee3622936c03b1f111fee3fd83ba872f158c1cb4f7b828e0bc278cc03b0409086610c879c9b17073c4404d8190561f626bec3ef07f6130a6aecd5d1b1636041d68d7c9abb357478c83b11e4535761d783b31e6135161d98ee69a7707f469d8d45055a35720c6cf7b07c1062e0c5819b031949ae15c919ea4d313a40f447898e561e22723c05f0445387e18e858a9ba3391c6e882b11c3d499e7ba82f2a4cb1cc4929526382ea0cfa930c0630441353e69d8d4ea4bf13742268462a4bb1c9c3198686a4ab075c92a50ef8ede475243ed0ef0a291fee3fd887ca4b70e24240525983ae125492a52579eb621ca92ac73921f743ec79f5253892a47ee8fd8514814f197434540a3814e000c0514781878e01643c05027a04e1452928c059074922762a1889c9c0f074c70351cb806a472a8a5c4c92295454e0e89152a49f0c347d140b1836602c2864c737219143360e990cca49b150c1ba5233899648ca925c0330405476e01b91da8d4f0d2c3535249806a3e22874c5431ec9030627a80c0a10313cc840503b83aa40ea7d6c3471f5942be0e790aea003138c80044e589ca43a27f6c3631fd921ce0f8887290cf07b443350458e824112923c0890b2208ea8c5c547231544a633b9128a48b159c2b487229a8f15b46a352438cba0b72920c23f23c148fe289912f082548f603083a29d6b15bc1d24ead80ba0722708c0cf081d381e1a98fc3110537866f082af055a381a6f0cde105723ab26f2ce111d6a0ae46f24e11855e0ab47084f41a0163d04111522b892248aa41ac835102d48ee2e991ea8bcb179429f48938e72224a3a6c0cf0ba6104a0f4c1e90e99445e38887170dd5141639d869c81b7078406d807b0a0a445a91cc1dd1f6548de32886a2a46b174c8f7523382c248b2918c1d1030d48be0ea915aa45b07440c4522b8e624522914c1010879489e16182a08e0712bc381875ea44b0c440a852238c3e1162910c6210cad1e8e01b87a30409476e15982049a7b12848ed8d3c959b1334566521f80020dea90ec2e1063d486e163917ca36b00f48da521988b211a290bc2e10542006c8e85083858e3f8a2acc559058a420a3b0c04d0ec13d3e0ea8f4ea423484456d5215854e0832909c09b04b1484663c84cb18fd480e9018f88a41f3d748e950b7a16e0dea906cac50996314a88cd1190821482e06781d521bb437407b520980ae) (ReplayFast.packedGroup 6 0x3d9a971c14127bd114633584509e4f1c6c38886a48c8f3c9c9718e3e8c7f18fc323853ea7c719b417953e186da0e74929853ea7bf19ac24453dd847e09d29edc6af27b305845e253d7819e123c83b912f26854f561a380d721ad4f4e0e884cb0a251ad635a8bc496fb0c045be53d1a4e221043fc83b8a4ff075493f527d8276391a721c67724f9380e7018e4280f3013403c53cf849a09d203cc22900f14f361c383d0802300640088084a797105491e536ba6d61fda9e4c60b0b154f1e2b68804a78b00640088f7ea78710541d253c18f0604a29dfc2af057237729decdfd055a3a9a9ddc1c3036a02040a753b98cda4d229dbcf5726b14ed684380f2a767057c0c452158e8e4e325e2c1d109963f345e284ae9fcf3f9c32b4195818a0652882c553242918e67bc82b10216141e01c91cc88ab141c882416f8c26043431c40f982de115425f40f381e6067c07c40a7892a1cd405353b18e5a05842668ba4a2df033c8b75115819e44543a653af8a262f142585143a122057c8a153ad8dfe0caa9d5c2290d154ea635e8fdaa0c7418c81952398e8e48e29d3c3091e7d4e9610880cd0baa220c86d80f68e3f1c5c38f8711248a3ec27eac7351faa4d0a755c1f903ea0962701c1fd1b9e3aac1568e02a74714bc2938584a74314cc2958584a73f14d42968584a65707e4995539d882a1e02406c5dd1019115e3258456a73716442d941f183e202243a84e1583de3852860d0c110f54e663058fb0a2db152c1d9916c84330864101524385f60a2432e86b10e4e18cc92188750d09490e3e287cb248541be26781d120dd4e5e30586a4a72b1934320853ea0fb074483e53938ad60e829c2c17327094e4609e8f98a71f1fc41c750f18db243c48de5239862648e29c6c31d20094e2e44787e106b14e262b5919a90ff21fc3425387863a0a129c2c16f00494e0e18d815288af1cec18d86a0828b115c3378144a53b0fa494e53818bc64a4a86ac17521a91afe35f86c30a7d4dfe2a39248a0b7151c82d537d8ad219bc29f537b84d2481a001c50109fa000a9bcd3690302200c41b84d2904f1e9c41343e38a0213f4046859507c54dde28084fd09fe13ec633839918c54d869b7936109a14d1e3a19346a6eb01041e093189ecb214c7b240038fea1fc440087e507ba000c1bd53698a0213f49b4537384ae34ca82dc37b20b64dc630984fd09fe111241ac4fd09fe184c26888350889134627e84fb0da613429b7c50109fa163c1ed536d80820f34042536b904612629b4c08b07b94d9e0c08447106a134a9b2c18109a5111e27e84ff021a111a9b1c3dd26c33d74419535f8cd63fba9aec2a71aa94d6e27c9316a6b3163c1f04077805201da9abc74520254d5601f80570109377e1a6866d0e4515de03185769b9f373c15c82af1bbd15de2bb83a49c3b19cc2454dd1876237426e7cdcf056238729a9c6270c461c8a43bc8771ff9187630e861b0e45417e06c905ea6a317741088882a1f71cdc0eb90fa8ccf19a4333853ea57f16ec95f516383a6458a9a7c13b03ca0c540a8534d8ba641729a5c31b0b154d2618a90b4a68f19ac34e5345a3aa3dac8e95163a2c603da9a0c57d26814d0e39a9154a37f1cc418291bf24554d062c08fb4a67f1cec37547b78e5e03347d787b71f594cf609e8150a6770f1498c46838e5e4554420884310f2219434187050bed4ce6335848aa66f17540668a4ea66b0e8495793338ae61c8a998d2450b054cbe292820ca65b3fac0c8526f892649ba995c1f704e9488e235922308c94ca621b828480bb01741d153278baa4c82992c1d306b14c8e0e9923b8e6e48ec1ac53218e5e17da937c5d30e5e17dc4318869103a49ba98fd16301e949be408926ea51f14d4947531d85ea47ca92dc65b0926496a98dc62105494c6602c8084a62f172c37941a58fb61f5c3e387cb034a0b7298ac70d0e2a1a8296fc4f70de5499e39792de828f051c8948f73240e499a1afc1e306bd4c4e32a86f2a18f1924282412f8e6e431c1aa4129825e001409453118ad60f1c2c351f78e6a47da978c7350e5630c2972cab3185a133461051cb8a86472a807c245201d4b8e2a592f0a56f169c97252618e5e4ada275c1e509d5435e2ee90d6a31700bc8c544e78d76139a227c66f089d3dee33b8f7aa40f15dc930511b89fa481a06bc50101ad3f1627e8fc4a233140488c4bdda242446a5e7d2e324e12bfe57f8bdd06020c245e7530f89e619542354b1d96722c725eecbdd05fa301a75ac4191d6947d62fd91f4a61b314462584cb15854c2e72782251cf94c267be8374a60f08fc0bb45678ace15442c3422f845e1eac3ed530582920722981c5670bdd10762b7841d24a14c060dd84c08eeb152c3ba4be385fa0c245f152ff9832124c61552fd9b1a39fe72982271cfd4bee609910316d915c62b8821e9cdf39bc6b782271c65419639a90650be92bfe5858b2505fe2bfa437c03510dd4be62b385530b0d4bde585889316414bd62a985e8a5e715bc20c85eea5634ac47824e579cae423a733c1d703a229da72bd07525a9333e0468cce9c2b01447e44d638a8e395a6aad1c321be45423d9c85d0f65353670a8d4d1ac608946aa4e159cce08a41158e149ccf38b41138e66a5e3150c72a4f278a8a152c79352ef805e21ba976cd731c6e089c73951f58ace47962a685869cbf)) (q (ReplayFast.packedGroup 6 0xdac299831b0b123c82011c42b06d613e42878e3d00460dac4618f2080470dac4ab853900460a8475482ad1bfd143e28784f91c65143e21584f90a1e22a478288c38a5614cc2c3858904f64d22454c53900460a844548913044e14f473148a992ae0ab46fa450f8856255c29c80231a96143c15088e88a1f352c4618d610a96143c2158957115223a66ad82ad1a8122a6215836d06e212344e4836f1b0636146bf88a90a72008c1b082e10546354c19080511312110c1bd87e50fe21d441eb91fe918710ac4ab82b31a81143e017803b1a9513e629580170419115e15a8774885710bc1b6836b07a2182c27c836d06d60f44305842b25a62822215c36d06d60f4430584570a1e10ac13f827913c202ec9d09035123a250c06c87371f5e217c7e08fad277225e2287c36d06d60f44305850f0e6e4fd43e6d2150175143e22b88d10a1e0d44468836d06d60f44305828527da27848f985bf85ea054a287c4a10176250c2ea80cd123a17dc42f8fc11f5a3e844bc445786da0dac1e8860b0e6a115c96184f9817648549d044578e6a0db41b583d1108621942fb85d30baa21243f0860b0866108c464893b03aa128496c93a1122e0bd418182fd12b225c43368f4708ae066e47790af13d902ee250836d06e224cc1a3819b138a143c2df89b50f9a48bc05d88e903a25014a04842927ee13e421c89a5136226f42658735252239044d48131090d02ee0cd89c50a1e172c05d47cd8a1e10cc4ce44f9833627149fb89b10a1e05640b088e909f2425a2dfc50f0336079c4e2450f89420a140cd89c50b7e230c27993f3280210d44d8809b136a10c40ea899d245e031447481610996143a36ac1bd036a064a23ec0cd033b075407a419b833611f44da819d11d2131c264928289df026c07a419b833a23a427a819b0b4e11f44da872b094224cca00809b09de224446144ef833a02e4474419b88fa26d4395819d11d24fbc2508933068e50243e69121136213244b5929f138213bc4d489550daa223442287d50a2614340cd8d8788e212ba4aac7cd06d60dc44aa496b8e5613ec1b583711096221436a89558c5a118a448c0cd109b075489f85128f9b0674933447d9b0e0676a0389b5033a073421b88c2833b06744aa89c10e4e4fbca0484a112660d1c94f9407136a213442887cd22c20a1c448815f280a0dbc1b8879302624fec4d4813512d611f44d884d7097a1c5481a82f288fb1284499834712aa270494f872727de5024a0389b5109a22440ce815f280a1e4c9fd89a9109e1f541b684cd095e3f1423e84e91e5926163889156909b1404a05419d9eda4f540ce940d12aa27043939409094224cc1a393ef253e0dc41b7898521aa26c427e884d103a501c4da925b20c94f56a0693ef06e20dbc4c290d5136213340b0895513821c9c94f84a112660d1ca0484fd109e1f54257909f10222244a02879327f64f544d453fb82624feaa06d407136a502e21289a4a7df0dbc1b886b127dd501ea04895513821c9c94f84a112660d1c1b7837109f6074426794070a2220f4422884f22e64fbaa04c4a1126617542ee89bd084e2692a03c4911edb3e6c4d44955a80a12844998347280626d427d872b03a2133c27789a912aa26c40b086af280e48bc7e2899d084626942ee884f08e211e47b684aea80f13bc4d484a112660d1c94d813512d64d263369035269150162508933019a0364461842913492556a0189b506d60dbc1b890d509ba2554328846292ab26143c48954a8071d148ab44a184f2128205dc36b06de02ec27c8406a8030dac1b78406a7ff4efc9de53fd8e5e4d36067934ca7f70db41b8848693130dbc1b8898921aa272a9fcc1b11f654fd69fa8a0d0e6a28529fac72f0e622822250c27709414fce1b7837123b141c62e99070a7e344d43c4828ea53f0db49f944a184f61282941d1211361499e27a88e8a45f0dc424a848f13824d7c4d450e5892a499a7cdc36d06e2244609e84868943128448844ef8cd64a0a250d3ed134a26f42e988c3019e12844e2872909de48bc4da8f9b149e4196217899c9f3707346c3c4f111d113be4618073133a10bc46184a1138a26f49f689a5136a13bc4d884c9246913be0ea85d306d60dbc277912111d24504267809b21ca4192277c4c7246912861b7837109424fd44d844a1a7e226f446193ed134a0dac1b684a100e6267427589b507a24e8491a84c7253d13ae39f84ea894326f49f689a50ba6033c82e89b50e7e128485388130ef603dc0e68f9b11d11286295853306e213bc21785871b1a12846c353f1937a230c9f689a50ba6033c00f801700ce02149f8905d83aa1cd482e529f8c924a7a9fbc36f06e24fd635d84e309794fce32c865b224e26a29f6c5ed27d94fc621789b4a7df261435790d5136148be06781d501ee1ddc4219033245e44d426389b1224223a29f6c36d06de039c210512182d6448286dcb5f21b643fa37ac0e70de93e8e18a8fa2a7d71f4c5f253e99bf638e415c8f148d6b057c35a53df892a0c1492a519b8ae619dc8cd5277862240a28d5c49510f9413e26781d1209d380e2b9866b2335373e6e78e0297bb13745ee4e0b899e220493b87d88b330db41ce91ab27bd165e2cb85990e4503a604780e89bc7382c6e982af1bc54f9e2e485bd0a7d4f9637186e708d544963369124a353149c8d44f6789c6) (ReplayFast.packedGroup 6 0x13744b689d911d6272c1a28665226a0744357883d0a720d84425452b89d2077427f80d3050e2824248848f142a274c27984f509ba405450c88fd140625f40b08345026a07442198423226a23544f284aba0ae20f21b7c4e903ba1c241b78943080212ac434885f10223f04299852b11a114ce2198429139a27841c490d68a573f44262c23304b112ae45485f70e520dc62798a1086df13a438481dd0a5614cc1b788d10866161a1b7c4a10e6e0d049f689e1115213fc1b7837101d6074c8f980cf087a17dc17a83cf10d2217c408874d214e3f9423a84771ec21d7c35484ab098a27fa454c5d30baa27849f689428e1307740698287098e22a445581d5206620f48f785d5246a123c384847327da13d44774709891e131c8fb85d506c211cc9f684dd13b911ce49d8423126d0d862ea85cd0e121c0427f84c706da0dbc0b08bc508e61d7c063842109e627b449d8361094122ae247849109fe231446b901509e613d426e88b911b622c446683450cca1abc29c8423119114e639a85d30a7122a621988a883bb3e6c0ee458989ea23e229cc8ab109d147e26e89f3098e2522276c3170591077627689f703ba255447944ed83ba23cc06984c7242a02ec27684f313f513b6143840d12b613b480a897289db1cb41b7837105120bdc4c68d8b21aa1f7c3ec89ef0f1e21b4357858905621b620eec0d3098e13dc27684e113f627cc4f786af089610344ad90e7017648e44b98289131a05a40ee818e889727ec4f9872b0a7214ac46540d3898e14e42958f9b01a6112c47984f713f613b427089f313de1cac357851f119727dc4ea81d9031e407c0dd8feb0c5a195c0a8808305ea0c5c46580bb03aa43c228fc4f706d60dc423489fb0c5a10344ad84e113de076490a8fa30176147c4b9444b81a613a426384f511f21244480921521ce02ea206c651203d034e27480d312d612442068161092619ec26384f314221c9c3ca82ed006a04ae1bb87ef0f0a1abc29c852b203e112c31686570db20a9c446812b0faa0434257496b81a63e6c4aac4c709d227cc27984dd129327bc398836b06e211a44fd86af0c5a1b6444688ab908a4f4a454c52b0a6646da069c4e901a5147e17b851e88970db41b88def08de37ca069cf9b098e0dbc1b880d3089627cc4f790d509be26344fd86b122c21cac3e58885203e18b436c444b81a610343ca848f06da0dc4454808b05da00d41bb87e51eba20541f093590a42112c2008f00889711bc225810d1bdd0bb61b5836d06e20bb2206c4dd13fd0bb676f846f1db5034e7cd84c701a6103450689f313c2485405d84271412073c9f68943068e058439b835905da033421488d0881b3e6c069840d0f9b131c873479586da0dc46d8846f1b650bb627e836d06e21f7c3eb81af05da11cc776440d817648544ea842313d1034e7cd84c709e6034c87384a10176103490a89f6881b0a0413f840d019e48540e88161129228549fa8a1b068e1774357879508e62f12206d21511ad0d8639c81d10a2620fc80f886d0c5a143a069c16106c20dac1b68a0d13e622ac50886af0f9a0d040e788a912aa1e3c3ea8fc5030e0624257840d006204347188edb01a61f944c449558fbe42ba3cac4fd035e1e54427882b1b0d22a61b6836f06e23bac2378ef29117128405d921512911c0e1888351094240d48144589839e05840c3451f898e47a4287888b111e1f1c3f0911d1b1627cc27688f28a1f1abc39686d885db20a427f846f08ee1c0a0e0cfe106ed04560e087228047152c78c401f8cda0bb200bc50f06de3bd445482550b12022c01a88a900460d841b68371002e146c28f85470a863cf47988f371e7641cc1628eaf12d6045200bc01712aa163c2c4808b006a008c033837b113a1f943f787e91eba1dbc42a83df014202947c58729039a4d3200bc589011600d44b5837b0fde1dbc05080eb0046007c00b8085079e3cea30ccf5d0fca49222c4c8a904a61622309c169066d1626454852b002e08346e286130ca2008c29585330b11184e6e280230a5614cc4b886130cf616261e785888c270dac6de8dc906e222a42958017041a370c30982a725ce365a309c6130c3237241628da49313152c92449718756008c00f852b0a66005c8db808492d70eac2958533100a3cea4acc54b232922a645489558756008c0828023003e005c0424933863a02ea454ce33115214e4295836b1dc245443f787e90f4e21548e1893312aa195c6fa82b31d761a6478249579eee12f24aac36f1dea0dac77086cb21d2172c78349339e12219c6fa491d8e564a6a48bc36b06e21192489c4f520d523a62f884090879045608a83770fca3d7440a875107be0e348c348a9915223a46ce837106d6100c23248e991520dc4725850f054e00d46e9810d118747341bb48a9a6ba143a29ec3cf0b0d143e1b58ee088571cac7114023885614ac1b5853306da008c4028ff68047008c215852b0a66143c29e88a9100a244c73e8229044e23a4727450f8a1e22a66c4842b0a5614cc402450f8856143c01188a9061a10ac461852b0a66201476848c3922614ac299822b100a393a454c91304aa093446188a911d30dac1b88ed1058e11a2454c36b06de08a474b8f351e7639f4975887b206a1f9412d92568a1f008c215801f06d614cc6bc89130a1e3b141148f211cf2230c111450f8a56)))) (q (q (ReplayFast.packedGroup 6 0x42e413a4593861210322a4c1c304e90af607385ed2655066e2e992d482cf0ab40c140838106059c21a894082cf0af446f8083033624c40fa81f90e72059c4a588510e7a1704497825901364b8426384cb0de21aec49f4167833624c439c82bd11be073c0fd81f9099e059c49784a1067224fc35493b121e6026c194c5a71d55059e0cd8931057a237c0e7816701364b8215ec083057703142e18eaa82cf020c0cd89311d56169c2e0894b0d6243ca041c08302ce0aec9ad88de8577020c0fd81f5059e059c0cd8931039e251439b892b0c260d5c3ef884509d625047e6816712560aec27589410c26066c4988083128a131c0c084cb127e172c35d86eb0e76251c15e88b522de24e492c842312690af64a2819b0fce24c215dc19b126224ac0e789450e6e184c1ab87dd10ca1f5c3e587db0f86059c428892f02be1b2c4458b8506560aec15e83290e02164c2a4808904763d6c429939b25a9222e0cd89311256073c4a287370c260d5c3ef878f205e0a2449681fb03ee131c0b380830b9604ec81182f282cf020c4a2819b1262252c0b388df039e232449588d10fbe1f5c3ee878f0f962194465893f094224bc8b088cd111623144a048cd856222c2465c19b1262073c46887d910da1f7c3ea878f0fb61f1c30981f702c2133435788d71ffa061c2578947056210fc9dc935f125a447449e48c5833624c40e7873702be060c04d8eab084a169c8a7893882cf020c0fd81f502ce0bd430982cb1255184e0cd88cb1261059e4a58945119224ac0cd893123da2314309892f0d62066c49887370fb221b436b86db0c66131c4a3816711aa2502464c083111f07ec0fa82ce8107251446488cd129618b40cd89310e6e020c46f8613125e231435886d7111e1f848f681fb03ea0bd416440839192252c316819b1262020c49f88eb11ad020e0cd8931128a2324466894b0c5a1cdc250892f0d62236c04148eb911e1f8485748db894224bc358819b1262073c39b8341099e250421286511272251c28085d311b624b432e82ff10961f5c44048db833624c41a081fb03ee390c49e865b10961f5c6c582f5205123364a5862d033624c429d81fb0a5a07dc4958657119a25043a2816711be073c46887d70fb21f2c43688d7127e128426a892f0a2e458414481b327c624b246bc4cd0a1d23360cd8931129624ac31681d7119a237c309892f0d6223443ec886d1fe2131c46ac4c9213624fa468c19b126207ec0fb888105ea0bdc814892c8c2707ec0fc8612919b066c49890bf1295232e1818904919307d40fc88c9017a172c12c48c983360a12462c1f503f2169c0628258833707ec0fb819b24ee24b20cdd215033624144a3830105024e7c75f419b862e24ac0cd82811289066e0cd892f051207ec2f8939f1d4522e635d92c091534eb416e419b83f607e4454833703620ce4386819a915307ec0fc853b0a5a24ac2f083370672252c0d8870d1f6622a4458831d0cad22c60fd81f5277a38ea455ce771c76089c6bb48a9925618cc18e8946894305d4250488b899e074481692dd246224bc49f8159094121460fd81f90bc11f9e3ca842912710cee38a870f27f20cea282c0170c921c549a085048f2b075c3b8c5d308191c2662a8ac1099a3122381d0a5233642d22c4c6690af114e602080848a671cb48f383548a57133c449451f921622ec039898689f3158c70a44ef9252236403989d6898b07440e781cd14b912ae35d8d4e894307ec0fc86c7067d11ce226935e8897073c0e688be8873133c36d440d8e6e47c21b8cee5075e35ca1b5c54706f50d8606790dc85f30c0495e42ed89de101a162c1d7237d04ae0ea90488107479c85740178106005a069c2f92529020e041891681770c5489240838806034c095850b1f36020c24880bb11e60b144fd84f90caa407a162c6cb0a3d02ee0958083092219ec7cd850b098e13dc270844b13f61abc4f740839f3604ac28580d305da0d844ea8927203e0b1416381530106235c1b580ba86df07640c7836d8376054205dc1d500ce02ec44582810e0628549d2897e86d71f340954361881a0bb627c80d2825713a427a88f909ba27fc2798f9b13e6034c26382ed0f2a00d40958a0d081a0bb41b68361075a0ecc77890731ad10d8624e81dd8fce0dda095c2ed006a0584508867b09261c9c095419b862e3eca069c19b086207741b0848f033613a427f846d01a60a1c4ea901509e613d426e896d13b223ac4e58345026a1cac0b081d1084e10e49e989c7095623121b0c19b09d2077423680d3050e0dac4e689d5202a13d426e897911f227fc09a816106c213fc213843913c223441c481cd019e1e5c40790d704f6250a1b5c431033713a40ee80d30a560dbc0cd836b06c222a427f846d050e131c4ea92a5202a13cc27a84dd12f2284447c89ff0cca1ca40b086af109e21443c787d510da12bc7f883710c5a073c49986a286e31ca47b88189030e3fc401882b102dd0dae274852b06de066c1b5836d07a210cc211840100ce23444f0837109d2162406781cd08e6128484490ae88e7073406788a9128603dc3b88fc1098a09921b0c341068e12844a1419b89d207740698287098e0dac1b6848f06c20f44219842300ce22ac0ea9033108621243bb87e101ee033c066847309e613d40cd84a086c31cd424784ff08da275480a84f309ea) (q (ReplayFast.packedGroup 6 0xaf40b482eb096214cc3ef888d215e26cc21c8fbd107e44d2299c2bd02d20bac258878f0a661f2c3eb8885215e10e60fa81f9130626cc358872b22a61bac21c4533908a0af40b482eb096214cc89a89b28a671e3c0fd81f503f242bc3ec886d0a66264426791532462026c12c85a70dba18b436bc2cf129e4efc4668e1a8a6742bc3ec886d22c2020c358872d03ea07e421684cf0a661b5c2d38259013602f43c5d107119d14ce21684cf03ee14cc4ae82890c6625dc9dc8a0a8a6718b444744b1857a10d4041825b26511286041825b03ea07e48d78258885b42bc3ec886d0e5a057c0fa81f922d61bac5d242eb857a05a44e1899705d6439c5078435057a270c8738a0f0106285c212909113d61f7c408910286c30af487389c285d7057c15e89c3039e07ec0fb842d1302390c4fc82eb141e42143ef881101063e9c881848f13d6108c4eb42eb857a270c175842513d50bae0e7808301b217741a381fb03ee440c88c881302621f841b082ea885b0af44e181cf1252020c0fb821105fa39b41a987d71f82417c4f5842d07ca2812216c4cb084a283a0b4c2bd010607ec0fc84a106720cdc45b86a902b205a429989c312522604502890305fa073c108878b085a23e4258442d810620b441887bb0fc2417c79f92d913d6283c2168a168f17020c2998929116e260410883210f16236a47cc08304b6132c50788e1886e10d414248db83ea07dc0fc8e5b1c2639d47f485451eb63d923c5c3210a6624a445b898103f20f4c0418211057a07d40fb82571cb6384c6cf8fe91fea00cc041825b03ee07e42e1828501d64694050808b1cb914ce15e80830f1614cc10888da8f1707ec0fc833702d20ce435488b7094207d44b489750f16238a299c1f703ea384c0fd8e61057a236c29982ad1bad236e0fd81f9066e05a419c86a9094207d4487891911ba1e2e0e784cd27621bac8794533857a12840fd81f906721aa419b816903ea06c4386878b11ce238447a82fd11b614cc31682ce91b7131c264851711ed1e2e0fb878b11b639d2479c1cf21e5236e0fb81f51c26467c1fe8e688f1707ec0fc833703620ce438684a10f16131c26784cd0a2e27f23c5c1f5057a12840fd81f9066e169c12c809b02b21e2c4d6872d17491e2e0fb81f5057a07ec0fc83371c26169c12c801d002a236c3c5822b1aa23e5473948db813605640c4844b01fa3faa3c5c09b276207e40fd83370376056419c86a90e2a1e2c3c387c710520b7c25789a7087e122215ec27f057922de0fd81f703f20ce419b871524e522c60d98fb2832b131c264891902d60652375c5a724250af6140853b0a5a48544798475273e195c15e8929124a241c31988b0857b14b429d865703f607d46ea88b70106258415e81a088eb07ec0fb927685b307d40fb81f91cb6089c70b42bd8f6e2532041c0830dd60b6415e827713650d8617a835286530bf48148976857b1bac04182bd05b2277c13c88cf03a609ec91d8a0685b3020c13c83611166075416c83291f4e243a1b0c08304ee0d8416c84750e724b0c42487e103f607d40fb8f3f05ea0c0c00f82c911b511d604182d9057a22fc4d084751372235639a934310862194833436191aa0ca416c81fb03ee0d84487892524aa0bd417f90291211235629685350c1616121b0c32905b2020c15e81f503ee0d846a682f524aa22fc4d089bf0e6249fc421886520ce23521b0c32905b21bac04182bd03ea07dc033930b24aa22fc4d089bf03aa11d4930836091e707ec0fa84ec91df13cc98942cb83f607d418c82ca91d70c3446fc1fb03ee40a246dc90705fa253246ac27b1371234e2e5809b1d55232e0fa81f9018a096419fc401032d0b663758083057a0b6419f81d50652268423a843d13721cd446988cb00ce4d32469c9b90ba61cd406781d509f607dc9cf83c3118e48d42fb93b90136131c42f8969068a23444d381350ebe05640be909911cd234609e933891970b64194890f03ea07dc97648c9863626fa463c7350ba63e945af433f85b222fc194c27701050b6604182bd0e7242143ee886508ea0b64194809b067e419c463433f8106432c063932b0b9a17da194c47505b2020c0eb833f018e4cac2e683291cad0cfe23a82d901060af4375843d210a1f7443287df1022439c263833f118e429c0cd83d30b4e21461bf8406867f42143ee88650fbe1de43ed887921ce1ce40eb8083057a07d429681f70a6a07e486580f710a2419c19f858513ce3864184840d0be61c142e792470d0a3d6c4298894867f019c84287dd10ca439c3ef873903ae0d0404182bd03ee07e42fb85cd04ea0cfc0fb93b912de131c27d81bd03864ce44ed8135035e42640be88ec90a3020c15e9067122911d613d808285b342143ef877921ce1f5c39c81d70682020c15e81f703f2278c46980cf1f22019c16c85cd0c250cfe0fa81f707864bb216cc083057a278c40884fb0dd607dc0fc841308220e1c1e988c904ea06f416c87150d52449c425847513e90b6626381fb03f20cfc261899314020b6442848c987a60e1c263871b0e2e449c4fa847708ea06bc88d815909862802462c09b16bd0b6603384fb02c606bc0988f9885af0c9416b82d91f5122d632c82f285971944165488b819e458a428d2db140d1bae21b86ea8fcf074c96c46eb810610bc00a801d010a07dc0fc89850c27) (ReplayFast.packedGroup 6 0x237449088b302be03c416a85cb04b241149c683ff120e249474e80a725ad062e0418211121d0626041821104ba097c27d834706460a2416b873902c60a04487416983ae07540e888e704fe22ba0b1c7390e621cd44dc8a1305962582098c01f12ee005404181fb03f204942f08991046a04c40b18237115a1b2c0fa81eb03ee095c48d82111cc2384c73a828d05160a242a2895d02d2354407e88cf208a26cc7c782fd0bb6381a0b4c545010608440f5802d040e1e743d087510f36215406a804f0bb6198c2d68fad0f7e15920b1c08303ee367c108891a8263234c09240bd8cda431a00fc16308ea26cc47b81fb03ee390c4f884ff039e07e409285e11322057c04181f50b96096404d80bd119e033409887df264a0d4c39982f5003e282a098c12501060d1c0fd81f70f1e06bc0c4813102d1058e23a81fb03f204942f081f5031605640ca85cb04b2026c05e90850fbe1de40cf88e5115e058c5af88f5200223b20cfc15903f607e409285e102be058445d898f16be40044c541959306057c473418b88ea020c0c580cd033e065445f419f8106062c0668475033e0654457419f810600540c590850fbe1e3c12e80d101aa03340cf818383ee07d470981fb1cc2049436581eb03f2172c12c8e75013602f42c885450306227c2d9810b006e21543ab418b88ea07ec0fc81250bc207d40c588e513061ce42e5825901360aec5d2418b89f611d40fd81f7024a020c1a3825b03ea07e40c58201050a170412c809b057607fc15e81d10ebe04c417984f322190af60fd81f71c86239c478901709224ee447f41ff8f0e1f5c91681fe857704940fd81f7098e4434109c13b05e5080609285cb050607d429681f70a6a07e412c80fd25da4ee42c241ffa10a239a0c5c1250316243c39c8e6711ba13ec0928083068e096c0fd81f503ee07e414290850b821f7c12c81af013604c4970816985e6131c88640f18e6a13ec3af81af107a217c3e890330bea0cac26385a70d521bc200ac0150502005490a939f03f23a3200ac01513660074092808303ea07e414185c1117e096404d90db084e268200ac0f1010607d40fb81f91cb6385c0b488f71236057c0e7822506a61f7c3eb87dd0f1e1f2c4328015065a281c37b8fae82d3075c84287df0f1e005400e4167855e21c200ec169024900560fc81f51c2e07ec74181250d9617c414185c104b23a3c04d85450b62216442d87ed0f4e005446e820102be059a00ac1f903ea385c00e801505b2355c746808526da0eac8a88e8881e307ec0fc81250bc226440fd81f9024a17840ca89830106096c14281fb03f204942f0890b010622ec06688e503a207d42e08259013607fc131821112ce084c3ef877905b203c2109c1fb03ee3cfc9d382f5003e26520ffc083117603343de877901e210c428f4195824a062e14181698b9612820aed085264a233a092c169057a020c092815d121e24a4485828309421ac449085a7219224a415e890f0962246c0ca81d721e50576092852d0a6a057421991b682bb07d40fb810525d9049615e808304b607d40fc82850576170c12c809b024a239c0c58902824b05a4041825b057a0a1415d821303ea07e42e18259013617c4092844b02ba236406682bf05d603c416c81ff23323d5c2d842eb857a270c0fd81f50eee1f741a982f506060b244b242bf8106057446c80cd057a270c225825b050a07d40fc85c304b2026c15f80f10ee61ddc7de87dd24660d64507872522ad0afe0ae808304b60af414284ef0876283c265836082bb0af40b4808304b60a1415d821303ea07dc15f82eb00ce0572175c083117e03344c1815f089607d412d81f9050a170c12c809b01e21dcc7de886d11c210e215fc2bd089605a4041825b050a0aec10981f503f2170c12c809b024a42bc9d887df0ef20afc45d80cd01e20b642ca808d23321d7411e42bfa15e1f5c3e587df0ef21e3c9d882bd08960d9c04181eb085a057c21a916110d6133c0c1808d2332233c0858801019a03c403680690ead084e15e890f1252242c46e842d086a133c48d41db82d6138484c4125896204920aec60b25d9056e05c9288824b04940b482bd02ba270c47389831366076c041825b098e13244d6816b0576056a0edc2bd13861cac358808304b607d40fc81db04b2169c8b5888d0faa42ec4d6816b09c2425c14286051e15076e041809b0172224445f415d824a05a40ae89971206283c87390850fae24a426381db0136065a0edc73909f6020c1a381fb03ee07e40ed8f491b3e36846d1821104be0c944c088b51095076e39c80830172433446c415d824a057406281da83ff07d40fb8bcc83b7026c04180bd0317441c457415d824a1cb40c587dd10ca020c0fa81f904b2169c0ae85c322ea23ea0aec72d03161f64436815d098e065a0cac08304b6237448d819503b60aec142418b83f607dc1aa908505ea0ca448d415d8e5a04940b4808303ea07e40ae86db0b4e096404d90e711ee02e43c5415d8d62439c4c8415ba12e0a12092c169057a020c0f582eb096214cc0d3815f02ba056c4c1890b114a264485784cf0fb61f7c3eb87d90f861e3c7e0886d03161c0435686ab04ce09941088215042608f44b387b50f62237c475875b0a460bd44a781ff0c6e049415f418b8e5a07ec0fa81f911e61b642d3862d04b2026c36b818a8a67))) (q (q (ReplayFast.packedGroup 6 0x1a2a0aac1b502a922be1a6813b0391112e39881d500e646aa06ec1e101ba0722177d3ff08963732149c29305dd22b6226929c9153113426e91648c07180c2a69310914f135489d870f0a2d22960f2933c9147152c93648a181be09d202fc05f00b6072244fc2790439224602b8d4704b1223e08f862b239d20ee41d8fe106d52236358906e910b033c2e98a4e90e30ae46aa485b90ca14d20dccb0315d2068417f8aea80c306e4030432783720c9a2d9c1b90b65081e0dc820681d306e407445978372165a42cc1b92661023e0dc808e905b06e49a9461d83721872406c1b926691fb60dc906c8fa306e46ef47c383723d023dfc1b9248918260dc86088d4f06e435346258372189208cc1b902311eee0dc909c8f6306e47e747af83723ca23d0c1b91ed11e560dc8f9e8e4706e439141c9837207223c8c2d50d410016005800501411e3e29886230a0742cc17941b9837233cc30585028f17182c9a5478784b6491c3d791ca8ee7015c85847619f1a00cc8c647598a6214a42c34757974212445ce45638ac61e6a390c26904b11c7e29485848df70eac6aa46bf8a8e1afa0e0c10b03811bae858827b20491b767e58468805b00b411387608db700d41bd42238752088a36bcb93172a13245cd46bf85624082359cf5d102a34f22b7c56f099e132454b46ab8216141a337c0391185199e2b685868cc71a649e44661899229fa31fc2750509070601c81c1025918de2378f968c4f12542488c468a1319ec9e445078a0e3de2011c0230a96437c93645038a0614241e792048beb21140d784770a29069633282f7051206941ab45e58ade2f1a2f0c4f30c92408a2efc2f105e60c34151433b8cca49ea177c30b06764a84177870d1161176e2dc85c505a916ce04a814b260905be15b816e8b5b151c369875906f916568f082a486c30d840a084868afb153c34c92208adf2a642668bba8acb19ac350453f818a2eda29ec1d906da426229ac7350bed14ce03381528a5b03341fb442d899a10b2291c7350baa3eda28fc44d090d13be7f490fe8967097c0a7406180c23ab2258c5810afa0972250d07b1f3108d60d381a9046911d6805856d19e5112e71d82b11c3510ee0728024816b13cc37940a983b206ec0c780a9016a097a21cc4e1213510b60b090591b02362a215c16103a24eba1fbc1d520950d8624291290cde0a82196c4d50a2e06cc89d43298ada14f2193c56f2665005e00b863e864b005c9f342f9802e4afa175c01727290b6e00b86be85b3005c9be42d7802e4e1213ec01704f90b5600b866685a7005c86c42cb802e4b2215fc0170bc90af600b8f5881b7005c06d42bb802e45a203dc01700f501fe00b807e852b005c14a428d802e3fea058c017016102ae00b80aa8517005c2ef4261802e3ed209fc017027d097e00b8f4a8287005c0a14025802e009212ec0170a7d08de27a911e846b1f6c3eb87c70f9622a210bc62709661162103c0171ed216849ca42018da616c20b3c03702cd07fe082814e83d7133c8f741bf8a860de208ac1bf022903c60e880f081ab14a406a41e783a210aa0cfc72d2649065618487948317197417c41898e421c7a0a2c5310289060e247880c82d31ce496141638a96358a0aec73925e1037e00b825b0106037a098d21908d504960e8879081e31cac75940d58a624a02068c72b2099029e264909e800f232c003401d8cd6431a003c08304b6001c053801d0509001e09281e7000d029e21a8006803f1cfc820401d824a2efc003401585fa224a003c1fb03f204942f081f5003e04c4003896711c600544b48739003a1cf42e0825901364b8426384cb0de21aec4ba4015824a238c0b48083050225ec39a8fd70a264f4c26388b912e9001e0988169002a07ec0fc81250bc2020c00388e5014e03444c1827f050222ec4c99003121503460fd81f9024a178404180d10422242a068c083210a03c43ef81a7019a0354068878f0305029e0fd81f9024a17844728131002a020c0fa81f70df617542ee825f1326262c14085c10506260c12c815d01361f7c3c78887246639b41f2898e800f04c40b484fb002a04943658083068e07ec0fa81eb03ee08dc0538e611c260c8c146828902c617542ed8261031242143ef81af05a639940c585c11cea15142d98f8f10b6001c8c0418b83ee258418d939f1ce506260928189137241144b0418983ee07d470981250d9607ac14085c1114e065473a416383f607dc0538e61051200541928323010608dc098816909f60d1c0c4818b04ce1ef40cf81af0e62058c16982811cca23244a9419f8f7a1eec0d782db0e15062e09285cb03ee020c00a80d903ea384c09286cb03f2096473a85450b66214c42d8f5d0f4e333c8e18e6d07ee39a20c4c1fb03ee029c730828d002a0c941918083046a08dc09884fb068e1ce484280f10fbe1f5c06680d50f1e212c33181891cea07dc0fa8e130a8a04c40b48015024a1b2c0f58f8f030622820c4c5cb024903c68428fc304cd029e00a8083046e04c40b484fb024a1b2c1a381fb03ea07ac12f825d042e062470d80a703161ce484287d701e2057c19385cb1142212c7528661032b15147c740f1a10a1f5c3e58083042e0844092832b0d66172c0fd81f51c36049436581eb1d4a15144518f8e814f07ec0fa8e1b010608440b48125068e07e43a0827f0502) (ReplayFast.packedGroup 6 0x91c12e481b90363b82169c06305a5010e021900c93eb300c1848c5293e727ac5858aed060a2c924f8c3fb03d127be23081e88d93168436449e58aee27923a5d2d71d6d081e0f1874b1f6507e60fc820693db2bc40d0849115e924662b5891893d702a4603830717190a3e14788ac93d3069c09249e78f7e09724f2cf7b074248f42b982f093c717b4073827493c343dc12e49df89ea11aa4eec723064e19e2337c10b0cdd16762ce85a10f41276e08b82a493b313248ad83f7107a069c414905893af038c1e849d5a14a15d67b98bd5090a121c2ba8e4693a719b48ee48fb91f638924e6c1170545272e150819925c527260cc8466938f4b641ab926118f927163bc8f9085e709c417949c39e4a467c72949c19e42467c72749bf853605da3b0cdc50ec23cea4dec953026126e62168b3c8d3b1a7441684b0936b2a645dd8b95085a2f1a4d9c9311c6d07066cd8e1b1b9a38bc0e08e348edb3b746f68ee31d1236bc43981810eda1ed24d8c6e30dbe245225ac46b096a11a2477c5cb11dd26b6328846a92531c6c49449818a4a40f208bc117130119ce339826093532bac92a8af4934f1d64098469f8d3e3b420e0c1810381269625b8406934317e47ba495ba572188408dc11b022e256c14f44b5896a11624bfc21b0649167e3a0897e8b37166c2cf469f9d8e0eb476445c78b8e1a7a01bc03b006d1bbe39d86ee922b0d3448a45278a5e149c2c34909806a242201bc033006e36523c1c7150e1a1a7238fc5310e3d114e2298782842f085c3d748dd8e7623724cec1f9023e464c1228024932f3c7c6aa8e4c932b100494649938b1e25ba498cea3055a37e23aec8730eba4662493c50b126118f6217863c8857132c21545df8276177a0e2c1c5124d20ee01c883a8f1f18ac3c749918a8a4e6a2cac6210b29263e27091368d8300d490040d58a6e035214dc6c1053524d63978934915b07447c146c38d8622b243ac875079922fe310922682e705cc45f457d858615f24b2c62912c911461e39388828305042284475841e11d22ccc5992671263601790c093171cc48d549898e5e419a4c3c1d11c15051e33b8146930b07649964295a50e0a52475c1d9203a23aa4c1d1e11f950a2e003828a8b67464c2344093812616ca169d28705a522ee45d8b38802f005c35049818236072249ec96725ed0a6e14d833889f3185427c4301956e0c0455048818e5a47e444044558e4e18cc342428b851624f2110c4650232488a10bc21708d5037622a872280bf49f40f0805f01ba0882496c73d0de1237616a892d0dbe1c8a07ec8dd04b902a61818309034101fe05480fd00fe2eda054c0a91f311bb635e86ec92ff1aec391497d8cb64eac82f497b8e2e1bc24bcc979045608a470949799a9208946a849779d7e38dc1158d7292eb38dc75f82251ce525ce69f8dd7044e37324b8c73306a925be2a193090b5d25b688b896c88eb1e7c23a496da11a0a2a4b5cee51bf23c4c4b4c6bf1d451c2638488b7158e132c6274967964e2c842678a78827f06ec04c813e92cb0ccc08d82a482db0cf40b688db067125861a6813f004a072408d82f292bb1cac82848bb917612542478be105fa3072484c0391b2119ce339890892b70d2c0e441b9960606e24aac649267d0bfe5428a7505fe29da4a9c11908d106fe02781be82df00ac0b7494f96360c2461e494d809e013473544f986ca13e24a5cb0b25a62c824a4cb0b24aa2c82406c7430d3a1c74406418395e22ba456f8af503062bba406c7430d3a4d1c40649479e2a3b9c6fd86bf1d49203638a880c928b390c2bb9128837306e40d0830916f9085e10b8468928715a433c46ed8e7a1bb24a0c671219d24fe0e181b502a124f62d2825c92771b1436084b092730dfc23449378f7e3ec249ac7310e4e31fa499c5470a964adc72c4931a422133c2648ad0921f1c6c38886a08f2b0d2c3918795121d24be38e81c5091524a638a8928925b0b5434e492b899e4b12494c5a50ce1249e08b88da92431b1c931491b8c3a44e248cc061074d245e02f821c922b19c4391436183320d82487c6c104b9115622a867304b9242e4858e4e9187378c4618e211ca1242e71f83ad1c8924261ce85788ceb13cc20346718cea19c412e45eb85ae130a2f3c25b010617ac2f382eb24f1167e2cf8722920f3afc78986811e09241677283ad1de104b681b812c8d3f0b5434f437186e23bc2481c73b0dd9240638a870d0d3d23fe58b8491161d0a6614c802491fb076440c48fb9d860ae46f448f98c8a0b4247bc6e30c3923d60a58149039123ce15b8e3a91e309f40e448ed837a070c09048eb84be3e12473c2470b491e0e16d84bc8edb00c43c1876d20a923960a1848691c71d5c0d048df85d61e420c6c58f031923767d583ec91b7189415045ff8bfe4a4a25dc4bb02292366062853c845f08bc1ab43cd879a0fec082860b0c7a10f23b5c08b030200c4052876b0251234e19a824a919f1aec0bb463d886a4d5c2c542018a821b4c10091c10c7923367ba85f91f951d5e3ab849509262eca465c2d707d60262464c31d0e8e1a82461cde305720ab475848bf87d612fa45dcbe325fd22e61f782ca916f133c2648abe916b05c4459c16d004922c62478b9090eb15441e6938100820fbc214842101ca021240dcd6f075e3bba345c65b0e66434c17f881b10ea)) (q (ReplayFast.packedGroup 6 0xdfc0a9861f02a202041fc82ca8447095400382eb132a17242de85c30b960eac81f92cb13020dfc4a08223037225d43a542eb8b7a095400386e708020dfc32082eb08ca12c481883ab07e62334050c9b3014123b613a88ed11411b9e35185c7879e054a2ddc5bb0dce171a485c71d250909ce39a8fae80b7016c13944838a16120a2cfc3490b3d1a2e249868a90b7174c42d45f589f617d2482c5cf0ba21e6a338cb4109962d1a189c31315aa2b742648ad28a930a5c33882f1051a1522281c1bb0386140a47dc37f00450c4e18984cf099631ea479cde91d7a06046d4489b8186012215ac8fb056a23cc6e648978102223e03e80248e3b1c3c38e488183aa290a14cc29905491e7e0ea90ac8e971d2c71242b585660ad46fe42ab85564ab208bc11705391c4e1fe80228dc715bc5dc469d9a763744461469780ae14e2339cdd31c921dac6ce427384e60872071c0e3063d19864828f048c8b004c311d1cf0a62474230dcded05723ba2309c34b053917be71785e79d3a0ab46f64599875a344a25dc57706e112d63c2812885b30b64893446389222ed221dc6df0dc62162032c06500490ea60c08df8825f04bc78443138cc23202171c1d10a2906965a78b47099e2a12097cdf505623a7a083c4bb01b902be05780bf004903ee05780bf03b212ca071c671042501fe0cc846880470944011807f04aa095c1f98007009207943ae40d185c60b9419981150391028671b8d551dc901fe08380a100fe008c958407f820e4854083807f01431a642cc407f81c6041c20083f3062610a418d8279000e041c2e485bd05aa172c011825104aa095c2d382f50ce6083c3cf920701d6169c050862d0d2e10ec354800705ea01fc18a9127096a261c8f080d1180631445ba90c9158103460ae80fb1812034455540fb83ae22045ef8bf9034a311a050c2f508c6223c0508b8d16aa04bc5d140a19e8a373c01a8f451b9e03ec3f7876f01424694506431387e6001c128843d050a0aec4f186f504364294929832481c710cc083921501c6041c011825108020a14189869925190c4e2f3861281c7041c189843301c50c4e13b8313064f087480383a881c7083c3cf81070046001c14282710b9216f4200842305aa038c1e886990d361a7423140e397aa4f840714107864e041c12b83f30046001c128825500921d72193c5ef062e186c1938a088c370c342f7c4010b92172c30f44b58e123c2a193c4330b96008c128825504ae0c9c2a68f9d0bd210041f9846b207e15f4024800709da0b2c25a814e890724d43958735190510ee2f7872281c3038421d432788020c9c38b864506ba0d242e5846b062e246a193c64500460f44200834906ba09dc389871b000e0c9c23184830c460c444ee432786920c9c389861b06491c4e2cb92f30e45191620082850b961d3c1d5825104aa095c235864522720a9c16189be8c8b0a141a7861b0c8a1884389861c86330c64142478f93063dd23b6c7110af11d76165814e8e270a14138821384260c7a36dcb7f0f6e2bb2339d2ed15c62c8c585812f8baa04ba2f7c4750bdd140e04c81428433096c10c433383920ccc4e644bb8e2e19ca25ac1b50c7d0be64f1828485e7228414242bb94020a12081c10325b107061d4889a82e31c3c0b8407ba34e01ea0b8c7150e3603720b1c2a1026e053a03dc21f122e259423a402380f613a403d84eb029605240b1855505ea4d5c7f382a7061a0b0c322842f03d20414142825b04a2145c8a287130e221c3c392825700ce001c12a85a7084a0fcc1928023112e2f541378221093e05c4485919f1e3a1d747494171832e05c455d8a2311162aaa0b8c8cf233e1db2011c25b0af207041c381710eda008c71b4171832e05c415d87db10c617cc56c897115690aee3fc87ab076e467c11841719dca467c467416380f613a42354103a0ea17ca07dc1630db501ee25d82bb061a0d340038279020603ec0a4831501b601ec2aa81710dd246a491089810ce2140a0b8c555069a3f9c11093e505f244a203dc8af069a254c234807b0f1e05c40a384b4857712ec186834d000e16642aa8149062a0c4414282bb235248843a7891b0ce20bca15dc5550b760aec4d844bb820a283c1d584bb062e28261288a088977041425d4a0994120a1217cc6430dbe0c9c17c4a0f820a283a4c3cb8d17422a444c38ba6941f12ec15383170b320b0c142825104aa095c20089bf87e6070612d81c11aaa1db22ccc40108d516264df84588977052c0a4800704a2172c2e485bd08020fcc235861f08ca0c7416a86990d2e0bac14285e7069e280421e8599078a162413781c909760882506c08b1d15282e234819905dd1c7638a871b0e3a037208dc11b0541282621e83f31403278c5ea86f4919f38d46e681811b3516be50085ae8603087c23a86bd041e1e7c10f821d122e11d400c801b119d0bfe17f830106120bf45524a0794c6133c51049e18b22163c74542ab93c20adc1558ddc93c327846fe49f7803646224f0c2a91d4d1eee3dd89f713c1019612f8064940b4344587415582aa09d24f0c7bb13c11b2619886c8940700d48dc4a019efa0dea09fc1c3027d27fe312861d05991e562bc87948cc3133463a4339899e198214cd00f05320ce24fec27b240d27ee321865304b9220e441822901ed27e65908b0b14f22c7c265889293ef) (ReplayFast.packedGroup 6 0x9b62aa85b7087503ee00380fa832701149c3416583b2407406281d9000e2edc8a388971fd502460ec80070326065c7f5809102ca00f4447423783b208da0fcc60b0b3a07e420c826d2605034631280d091bb3c9c46e48fb856a068247bc40b056922d645a8ffe88eb1b9c97242e98e2a1c3c23a82e891a71c3c17285bc91971cc424a807321b905c60b88484917329b4532849114d104fe09f892905e119be154866e91670adc28343bf8ad60efc2c348b1820a0f1c98c48af844a476a03cc3b300f101de02783af00ed227e02b91b490eb088c8f24847879614e23e1c2ef1aa91e0e1e486728ed700fc7bf475da6ea21d237fc6b1209d1ba69da87e68dc7011411146d7849e211a31fc24f0c7d0bce12682f28d931b94370861d13cd1a262e092de8ce71544333447b884a11ea019c033233a492a2fdd18f22124e6a157ce771c260abc730411ba2b210f2068c0d1023514962948525242d16de39e854f0dbe16dc2fd88f713cd19c6082803f2631195e0cc9165226504b630a810b025917ae248927e8bcb179439a8de48bcb2d143978b468bc336fc1d98d36847b164411e45bb921e17a22d0c035216e43e201bc0371211005e39d85db0b72005a29dc71112f50ce619c8a8116922cd4226876a86730ce426784cb167611345a1433994fa2a1c226833888b315ac1e193c2865b1354226832d0a2e1c5493a40dd905a037422c44f9879e4d2a042c013003602121cfc39f12150ba6174821e8983170c3894381940a2bf2024c3810091118e6a28d74886f37d46da81811e0510ce382926487bf186c717434d8c4a1b243914337826e054214dc6ff0d0909e62a28f930d1909460268378848b19c4542421d8dd216ea08ac6bd1205025604a81150b42234a10bc3a30742003c99741ff81164d620abc93302ad07de0fb806300490036006880707bd07861588f12822f0cbc08b40879ec6021a022c1010089071632480b4837f118c0d04045820a054c08280448307141448141738bc2431a0add0a504ea278c9574045886609fc0e2815b008a0a0c0b982c705824d2c0df417382b607840a781b702760a0c0228023038a04dc89180eb063e060c97c8172838b07840a79123085248f20dfc37112d5060e1b88f111dca35cc0df8ef082e71a6410b415b83c2053c09d8feb036e448c022804905ea0a0c2198429086e48f40c183172696001c259815b012e008c13c8407122e131c0b9418383c2053c2199123085248f421b813b026e3fac0db804500920bd4141802304f209fc18f8917000e12cc0ad8097080e131c0b98699134d05ce1b892ed25ed056e259814f027204dc85c91230eba232c1f8922281733b4c6f581811b5501160828153020a011405c91130089036e3d7858a815722c45c6408785360972022c1e1050604140db90b922463fac0a788af026e04e400380ab04fe05cc18f867b048a15441e4869b2526246406d8045217207840a781391fc63fac45781c505de09e410e912304a207fc8d08421086e02d41fd80870306056c737418383062bb20ffc1e103fd091608290b903c23fac457814f026e001c09c80ab04fe05cc18f8fe304f2087489181b705ea01143c1837f086e0e141fe80b507de0fec06d81ff08ce17ac08b843f25da27e417789b515e2123c4d441ff800e053c122838504bd05ce08281e1029e04dc0038139015605cc12680da82e70ff402282cf217207840a78137000e04e40558feb115e09641c283fb133a119a0b3c8931811056e4558fb90da62f1c5dc848f174d036e1c288b8815b15042c7810b09f1021e7878e351bee059c7504045808a04140a9404582b60414022405f9ae60ec4778404583c201143208651062a058c841846126ae117c9af8699063a07fc1bf83851366078417a8283000e12cc0b98f0b0bca1c2437186d7124e123c87d4045886e04140ff828300be0c5c3a7837f26960b1c18682c308c2117c2ab81e1036e448c7f5814f0272011458e808706264bf493e87c3043a3f7c1348336810f0a0c3a78007097e13049e587150e2e227c14c404585060dfc02f934b08c23ce41bf805f000e0114141934b058e0a9c1c283ef010e19ca02fc1ff0aae195c227837f08c210dc84182830aae26042c186570a7646a491082f50c5a0dcc0f0827f063e038c1a6813b00be053c0de806701b602b44718e0d06271c241898c71092631b45668c66815b1fec3848689062501160f08045015a12ca3fdc58b1e7107fe32481e10caa09fc18f813b03fd1d866288c6b092631f2043c1e101d612cc1fe8087015a1d823b6c76d11651a263fd86888edb1254248876c91b7132c59f48b3916648342658ace916731342478c6891034ad455b476d957a132c620476b899a133c59e474b9dd23a741588dec8dcf24ac95446bf99f2337c35f8cb08c3f0fa412e461393c225ba1b0d12906c117263578c208b7b184c46d459589e611aa165c2cb0341152627d84ff0a023172200c07d09650fe6387876c864b22045ca42eb866e472445942cb9496124452342998e4615e416d42238446170c47d42979b761dac787422384aa094400382230b860b440a982c911f2020403e8297050a078c7d98151249e1c3409b8298852f0c94818837f052e1004232811f0b2a116214bc5c90b7a152414b897e8447095c12880070b96172411182eb03c6))))) (q (q (q (ReplayFast.packedGroup 6 0x86203bc3fd1bda09546e6854b04ae00dc6c98605004637a42a68d3f0456080c3d2876300f215b43338875078603ac03b8dee80f334fc6f68dd700f237d20fac367011647f20dbc3cd033f0fbc210418999e20d241a7860b0b3905fe3df86a482f70d843c74109810e3f8a071c37f0879029605280871fc63b9a052c0a5010e41cc6ba40a5814a05ec0439073036e40340098fe30aa607d408486990c164bd40918fb1207e4e8c886856b01c6167c16c92228213021c0528fe3052d02960bd808720e606dc05281091e2902961268dfb0a8e05fc05281891d32022421d41898a8e0ecc493417f810e010c7aa4109810e403400986710aa60934084840b0afa011429d93a91ffe1a9c0de80ac82f737ec0528087201a003c0218fe30aa641cc8d8817b1b8e17846d3883b1b961a64375417b810e40348398dfb014a009c7f1855302f61f8c3f787850ede414c093417b9aba27f416040a5814a37ea091c553010e07d434c8122814b021c7f190731e0e0294143817b0c5a0a2c6ba417b9e2a021c021819f20e606dc2a981f50d32182c091d03f03124e8c36440a5814a3a940439073036e403400980430aa6067c78a81098ce218842be88bf08161b943708723057a24da052cf07010e40340138013001e010c7f1907305ea3a946ba8cf719ea3b9c6dc8463014a188c1b1918b02fe05ec73a87e503de0134128809d01da1d443058109024604340d78f010fbe21a40cc83530be63e845cb42c18756161c2b58d5c852f3c1c145cee70766251a0cfcdb903023c32043c19f010e3b94163819f1e260a9c19186ab033e0b047514087833e0c8c1ff83fb0462021a096d247230a1ed2043c3fb010e067c7854087854e0b1c160832304aa021c0cf8d731e223c4c751802b0a821b4c09642319e1606046db420b8a06122c70e87150515067e305831b010e0c5c0228553204a4bd485c80ada79e0a12052c5410a8e3b9a043c317015a137405282c708d2244c0a5814906360114105803f058207d4126819f1efe4c640088085010e1ec46728ceb125e1afc09891bb0b31021e0bb85291c3a021a0cfc24d014a0b1c234843f015a1374274891304aa02d4263831b008a00fc03382c103fa07d417a843100fa0bac0cf84c5052e0de41aa8841107a1eac4148231259a1be45f9423184622c421bccc2d1626308496682310f5a20c21aac4830a250a5e0cf84c509c21f6c3ef87ab108a1f5414b835517f61be463c4355885a08c459f4297852e08c451992cd14750a5e819823113722d220cfc379033e28745418a8714fe2a040e989d8833f0de41aa8adb144e0a5c0cf435586f21cdc14b835486f32acc5108ab515622ae42c489d8852f1f6c3d582308523073c8de40ad858e11ac052c253007e0a443ae825506460b0416382a706fe0fec022935507de029414b8efa814b3bc46db8031015a04a43bf8769014a022c77c40ad8062060477b8f0d1d4239c404580ac86cb04141d593190cc10c8e089800504aa383a089c255022507ce1d6886e82270c6c9e484310636001408984f91a85044e0028553204a37642c2856b1c0a01441b2855f07560b1c6fe82c11bce18540f98cc51986382415383c91c02151c8c5802f25de1f943f5867d0cfe1fc43cd885d07260e5431d85d708ee1ab41bc884f019e2044208825307b236643a880ef02263ea2002c253058e37f41608ddd0c2a07cc2a082a71b26001401f83231bda00d42d68df707823dfc02c80571bde375c6fa91cb0fca13642c783f11be10f0600283cf1bf10c8e00283198eba37e2148c05907823dfa002cd93058e37f41268ddb000a37b414880eb06463d6c923825b1bf20f24305831927910a460028ded1b2609346ed8d3f058e0a446fe44d986ca158a191c59110a622540054291805215041fd910b0da637da002cd93049a376c69f8029058e37f41608ddd0c2a0a9c2d68005064602242a0810f131a03bc04485410b2200a443d889d0b4213643f286cf030e3d6c8559246821f0ecc6fa400b87f637da002cd931a7e00a41638dfd0582377430a8caf19660a9c2d68fed0fca1fbc3e0876f0522002c0878005022643e407680ef21890b9e1738916830719240c145979f821f1444c429b8dee0a6a0f8c25d04c2165c378404b8112150c1b1859102fe05ec014889d09b221ec4c687290fca03b47ad92470baa17dc43481af0212012c0f8471986c22332346c007116906362a2818c8a63150c7c54079805e01e2229c53108a50cce38c833289131cfc24446718e36234a314c105108d17161e2868c806f0dcc01b45af878e19c22c4c1d7008a1e7a294c11d0b1113961538a0a89c33cfc4e344d98a8616ba1a5c0070f7505b61a5816c88a714a422943338c520cca256c6af099212b2060c16b09c2001c27283e50e3203e406081d9000e02c40e440c1836a030407044898d761362243c1e509aa145a00bc5c510b21efc00b43a58912121c2b983a492672794894492b8c9a1604351492992521cc43998c029253314c39c8c06924f00c41bd87ef0f0a168448dc00b024d24662a986668d1b1054928418d81161a340c6858f0066133413c4909807a4cea481c1d92679223e01e93188ebb04143ae462587e21bd20adc6af0992257202ed0a513c601740ad45b78e861a822cec045050915567618ebd0da63b0221dc0352405) (q (ReplayFast.packedGroup 6 0x126428c938f103d025e04b85990ada32ac1b58cfb0b46329422d8ca926c20fbc65145a399f613f404b8599193a3dbc40b8801012e15b42cc8cab06d60fbc9b78ca28b330ffc1b5c36b08d500be0178039190913461298c868913140427f84fb075a126440f88230fe21fac2d843bda6de1ff41be436b812e15b467d840307e232ac6508ca326de3d743f28f791939025e04b8cfb06d615042cc83bd09120fc465c4489806a15047c487eb106e134465f43bd99f60dac1de8097006a15047c487ef0f4e219c3f5883709a2208c3f287f109120fc427f84fb199a349c697857d192e0ecc24c457d8b5e04149aa8d11072e3362244c5410b3233a204bc36b19f6178404b83ef07f6347426888390f0a15f40c08489008e347c88281288afb178404b83ef197112266658d1d197213442be8866812f178467d836b19fe180c2f08cff06d615b467d850109fe181468386d309a220dc42b91b319b6025c23d848907ca11346304097812e0f942a44097812e168c2b684fd09fe13ec8238c6718ee408c89346058bc20fc467f46039a0220d41f88d068bc333ec1b58ce707f614048e98803106e134467643978a0213fc1cb45bd8116140427e93630b59013e28084ff09f60ec4027936b07210dae2b6836b1a160fbc690808b0ada0dac6858cfb0a0213f41ee88030fe620dc9b88d25198a16b422d8d3086d70ef42b68cfb0a8e00d469685991a6634841b58d17273a0e8464d8d250766416a1b5ccfb09fe13ec1d6882106d50e8628084fd273a15ac20a8c9b07420ecc2b1c44d186d0ef61d58563077a0f241e5850109fe345464c804f07221fdc4118d2909fe13ec24c45638a0213f427d842f0846158c6314549889a15221f1c3e319fd16c690f83908b5b13f427d93648b3713f427d8c9326f2325a2ccc61926d115b612b856d19f515f63d388388adb0fcc1fe8c9f19ce4dfc3f28f5d26d233a22b1d25f0a91153602c83c50ed514c601a854306f50ebe28084ff009e0ebc1c840778c1601da1b7c8091052104c38084ae83ef079409e88a6817f0dbc05f81f684e3487413883228803003c00c84008a53074c98f40df800e037c120852881f703ec4c2452984be07220c7cfeb03b203ec0c745039b024b32136c00704d90e8e1d183a10036102c8ae44f9a21a15e40f844e182be0caa241d3b70b610b9e72a82251d0106260c482e682ff06240bf40178312005a0f8c18903e1048e0c4812288c7062447a44598312276a0fcc18903f110ce0c489bc885b062446e426d831209b220fc1890d9105c60c4817081bb062406e40d18312034208bc189022d0d360c4834c8533062414c41078312041a20ec189126d0f660c489fe878306244e643bf8312166a110c18904410de60c488fc80c3062403040938312024a074c18901d1023e0c4808e86cf06244164355831218721a9c1890fd90d3e0c48818869306243df411983120462199c1890f610c8e0c487ae863306243d042eb83121c8a0e4c18903910b3e1118258859b0f9437a42c7a276113498042c180b246d215ec4cf03a244d47df93b2852f10cc872428b850e18b4089425183120764478421f82763e1210cc7b323050856335913a84070f9421041f7800e23aa0c3c3fb08cd050604385250419044e16780870599043e40d810f07620eb46b3410f9db60ecc6b44037a14a05040fb4005806e37b41ff8df9006e37b46c980050eba34fa005c60b0f0500160338df9000a00dc6f683c9001625cc06dc60b0ce5002e01b8ded004637ec0028dcd07de37c40c6800a80f301149ba4005806e37b400283191a7d00160118dfb006e37b40028532806f37e40878d3f00f20114011803707564d5444f8890806f043c69f80790ee6096c02b8045004637ec1e7882f26aa364c6e691510fca3d6c923803680f3043c69f80231bf6150c6eb80791bf2094c2d78d931bde00d408980db06f5044e0878d3f00f237e42d781131bdd01e66fc8dd700f237bc0c38dcd021e34fc8a880db8fca1fc48ff8409008a0f3c30593c9280610f203cc1871b9a00ec0118dfb0a8637e41bd87ef0f4e1f947ae81871b9a375c0878d3f008a008c6fd84510ad60f1c3c08085263204f4204803d1b264b5c8e98f8d044a37c41538de9083a107c0a580db1ea201e206dc189066619c430480da830f0eac6fc81131bde043c69f8045263200f46c987810812008c6fd939d1be2474c7ae87e51fd9044e1d68df4821f043c0118dfb0a8608646c9887b0fd221543f7876f0fca3d7401781131be2163c04591d323aa14c487483e10b42174c0778729099a05840c38fd30f19044e0118dfb0a8608646c9887b0fd221543f7876f0fca3d6c1018dcd005e044c1268ddb248e3e1c8d28f5f2735044e0118dfb0a8608646c9887b0fd221543f287f11eb6080c6e68363195e32cc0f78df9043e08a46f48113049a40346ed800f0b22491c7c38ff92736116410a85d50d621ca46f7879b1ec2197c7cb421f809a008c6fd854322f1086610182531b99080e6fc81fd00ce37d41d9916d045625cc6f4856d273215b403c8d5505c246c4153821f0036149413d82710b7a1a6c812407983fa1f0a03bc551077d00160028fe2806f09a46ed40239bf2153430283fd1bda008c12b82551bd200dc6e6854b00ee04143018329228a21d490a8def1bae157c1428051044a) (ReplayFast.packedGroup 6 0xdde5538a8715ba28a456b818b158d0ca66f483fd0062026c1fd83ef1b5a3b347678ed5021a0ca21b6c031065306040ee42b18a6635943ae8ed88493041401f85530c160f3c1949293228a021490a82f28387185415892e6828714dc0dd81c302861164124833c86d706c41b642d9800e242c2b582d885e3078c09d922485a70f0c2c542c78c4a10f214acde10a69089600c82d2840b194418d86a283f7093c30583f507fe07ec12b86610be23c443098ee483f710c421381fb02a61e0411241fb88620b041028431084e07ea102c2950862109c21a82050c920a0417a8577018a094c976893c852b10c4213840307fe0a0c2358205111e4ac2146c60105d508968ee8e0302a5081634c878102a507ee305880c83f3014c21041df830e11a206ec24701b907763598767232d05367be8990811f153c1a48586805f13dc017819680973d349a1402f8dae1b5431081fb00960a8c14f8013003600ba025c6210586012a041c25b01060a32025c1d9221a404436a911f029a023c22c803d052a015c17840018002012a0d7c0011f5106b60008f60834700048b9419180022a720a2c0010f2d04e600081ae820300043af40ff80021e4a068c0010e15025e000884e809f0004425402f82760942011c9010ddd0026361871c8007034417740018002000c1e1856b012e153c2c3860b0007000c6944001800600046874003805e000c01c800907660402004c009027213440114009827203fc001802f012e13fc27d854b001232641e1854f028a322c3058667009e322433d88af104e126a0a2c145001300bc1d98008828b04e407f809719320f0c331413980460fd409c8023000600bc01c8d1f077a4dca09cc0ff238e008a07fc0010322338c0a283ab01fe32440118d15113e334c27f84fb04a620bc9e48cc902722344112815103ca2cd20c8c1450756000468a8663012d0516001802f0072040627f84fb03ba126207fc001005e008c1d9800904a63322017c001004600bc1ff8cfc805f06b4011802f191e03fc484402f835a000c0118097005634242b583a1198e040434c8ce1056608ac12b81f9000e342c66d82050f3a00bc7ae83bf07c5040604b860b009d00ee0f19122805f13fc27d87a5104a1262001c0230346008c080802f085e00bc0008cb726ee000c2118548805f00bc64283b3028a13f427f84fb188600ec6244145805e32141d9850109fe077c0178c850766000c28084fd084a158a01dc44d000500be0008cb71212008a001c0031982000465b83c50ad616bc9ce8451195a32e49af803b077a40ac66240039976000465b84ff09f600bc64283b31982000c1e18509092d013e2a7856b0f51002627f84fb10424542001c4fd09fe207c41188150fd6111428e837a8003000469480030a0213fc27d836a800706b46848001835a008c0008d05058e1ffc3aa839719a2013c0a28c8e8003008c1fa837700021fd44008003075a34b49b78d1a80071fc43f280090fea200428084fd0006146c1ed4009a49a3482000c02307ea140427e84ff075e0e5c0c883ad07220e3c00480010a320dec3f28f5d07ba324c0a28cd484db09b436f83188743094c011437784ae008a163c023080a0fd4685936f19fd06b61ff802283470ffc65a41918046325466b8d29028b0f3c44f402383460fc40d185b1032232f401183ad0766330465b939d1909008e0a283770046140427e85a2828b064465e81a30b620fcc6628543028a122465b4145812e0644660854f06ee068c20a928f272615ac0a2861e8323008c0d682c7004606b40c88435084a07a4383850109fe2b2460591eb18bd06b60118435084a0ddc0d681e903461c1c28084fd08f6303463291eb0b62327c7f687eb106e13f427d84d30d8233721bbc42f004506b60d181ad07e634ca0d6c1a30b6213f427d83f31a6234b430184d3106620dc40a87eb088e1f8c69283ad0742345a0d1cc9f034614849b48f5d0fca1ffc3aa8803106e06b42d8803509b60ddc45183ab075a0ecc2b68cad196e16bc642456d8b7a160c2be859a8a4306b40d185b1193e13f427d8d1d1972060426988370fd61f8c45183ad0766347c6658d0d0b5e166a0d6cd1b0346327c9b48803106e06b226dcc9f1a5e16b466041ad993e349c2d68cbc834713a4011c4fd09f6008c26d8c490a02318c38381a3035a1bf421484270bc1136e27e84fb004614042118c6280471374011433f808a2892011c0230be20cfc2d88c9f0a0213f427f84fb084e2b2c2e1860309b63fb450187e50a4220542228cbb0302348a26dc023084e1522011c04509b616c41b9856d087a0f942038c9f19d2008c2de8cec8adb0cfc1d5856d0446180a26dc5b10b4e0dcc26d84068c07180c64f44db87ca136a301ccc5030234c226dc5b106e61524232433f867e13d426d8429084e108c2d883730e0e13f40d181ad0dfa13ec20383e5189217866398a71149e2cf2196c04508790b1e196870f058d16c664f8ce7012e11841f7845f0b6213f427d8d1d19724d9c68c45b1a6d2200c3f980050b7a111c6914583999a16f466543bf8c16025c2a783ab0b061a6434a868f077e237a163c70d058d136e28084fd09f6076c63141df884a30d20c8c4db02d6077c0c845a3884a30da2cccf6b232d15b628084fb0ada10bc2118aca8adb140427d8abb084a2b021b5c3ad0912))) (q (q (ReplayFast.packedGroup 6 0xebe8da81418c160c4a030c17700c1003e0438141001e19121d6c4f304464ea21d2cf7512890e5e184859306ae1c1443f438384461bca1bcc09b221d0dde02284c726ae13ac0f4901300121d242498367098e404c3a484f103ca07a40228377099a287453b8a8314fa4cf421282f523e629ea1bbc1e5008a28ec58c8b4d1676109499e931d16650d9e1b38b11167e28cc212932316550d9e0fb8b0f14622cdc991842516510d3e8578d8121410cd636e81128667001c200416b82d604a2191cb8714a22d843db8bca83c3078475143138576162a17fc1d703aa2982173c1d511950b6636288e685770f3c0b84189837606220bfc66902fd0aa60f784d8844b003c1124105820a4cea14cc5532049045e0de81168497142c3b6424583aa2762106c2e71dad081e2a7841e834b31bc3b041178362045a071c2850dea038a004c009168e49a40048b4709d606940048b4709e2081a0d2c24b0013244c2858009034a08348738b16841b083457389130a1600240d2827f147206cc1408b4a841b0024489827704f6081a004c50b05322c5c10689130012490412290e680130a64004859c8533011451c820d0d7a00245a5827715ce3f6481984c7258109e68308b5e841b2c244898a8502be142c00485e516961b2c1068b1704fe28e447785cb179213cc35486bb16820914215907f1e1a0f4c2c7809b04f219d47f188ce841b08340228a38841b142c004891320764b4c84284c7048a1f7435d820d07ca108c14c84bc841b2d2c42d8b308013244c285892505061cf451c85c105022c5c39c84f312da421410687df048a211435d908105d600248aa843116390a662268b1c849710d45a3420da1ce2d1a103c207008a2d2c58b8a39264610945984207962e2d1c0d290e6805f163401786ec839718b432c868483673f6481941718c160414033875d010a1d640b887250e221d1439d87470d2a1a6c21e81b320e6081c23584690262497c263843f267a072c15a820d0487290c5cb8b93173627645ca420da1ce0d645e38a990a062eea105c23f04b1081e1b5893f0a7a0de41f88451084106ce08281710d36182c34a8759010a1d7409888d10b5e0b420b8d1570c161d640828011010a1d7421e817103660c5418e813108d6234492f84f507e2016420d8eb508c60c8c0bb8335057506ce2b2813082e3182c082843d0a4e02143ae864d0d324a4c98882d9127e081c21041438c16149a09fc73b0bb60baa070c00701c210f206ec72d2716143a02bc6b1225500660af912a8007006402083cb1efe0ff41bb800307fe01140a5833300a6117c03c891100221a5c042855708c2065c1e683ef00ae27bc28b88e10e1a1c4413a84bd260d015e003843d0c0218341aa84f900ae1c5434884bd0625015e3ca829902ed000e02283770796015c1ff928903be10f4300860d06ce006431480530212052c00183fb07fa0e0c2f883ef0666021400883cd000e09ec12c80950e2a037422685f9049614bc09f831b061a19e209fcf111e263c1478587570401037606e817680af006431483cb02960ccc04280110d2e01e41bb83cd0082001c2788383086a0fbc1fd915713e20a1438883f91142090c12e823f08a605da00cc10506ee0f3400c86a308c20fbc1e583ff246e0ff434b917d12ea0e5a00cc07907fe01041fe8377027e0f341a7855708be11841bf80191efe015402b89750286406458e4143800a3c1c7198ebb1dfa10dc97483ae8033001c4728019000e12341d2848502e206cc38a910d2352050c164413f80f2156c1bb83fd0082001c1e582a900620ffc1f783fb25123dfc082820d00aa067c80c843d049a1834300813f07b20bfc57f820b117610da1bbc3cb00820ddc1f783ac875f0acc3d1437787fa001c1c182bf2556105c1fd8453084a10a41ff85ed0bc610641fd871b25120dda1cbcf111b6e3be4785818d1c6d0dde3ae8285224e4854189cf0b06263c121a7c2d1120e1a8c47d42a9808a4d52152c0051d360acc1548e1a833f0ddc7ee9215127e078c1b5834f033e0a9458e437786d6078c7ee819f127e0d3c90a839711c60ad41bb8004875b3dfc0fcc05903f10e5e1c8804502a60dac1a94391807e054a103c3f107ca488a0cfd215040e0e42070c0e1033d0e462c58f04854b4854103858b03c6011419b815306d60bc41a9803f12ea13b447c917704d20a940f18fb30e1a0dac19e40f981f2255a031c063236108ae2929024801707f44bc822b05ea25dc0058391072e0e861598004872f182c6b3854f0df6199a1c8c22b03fa25e417a8977001635dc6b3838fa4d600121bbc2a706ee0e4474d81e3071d0e46153837703c60acc1548e1b071f0bc449f895a86ef45f40a94251800e44b412843298b12131455940238c92008a166c2cd08790ac61f783d083bb07948914129827a41a205ccfdf0691000e1538003056900ce043900c806300c43ae83ff1b5500c66f4803108be0ac401982b908b6026c3ae88670f4a02e49e040338062116c1e5803108be026c0828697000e1d741fe804107de38942ad876b049a015409f86a3016a23cc0cb855520320dda018cde901361d7419481df08c204a405c83ef0796118408286970eba00c40198e291c56389c08681dc806715147658975006504a61f784611bd200c404d824d22fa23cc15381290efe1da48cb918f1d0d) (ReplayFast.packedGroup 6 0x1c5358c5103aa04fc5d18017158608dc17d81d917ee316487384c91f46312c5ed847322e2311200bcc5102f2439c26384cf261a316435d873b12aa420426080170b7210b209fc007063607245618c5121ce131c2678c590c9604fa0e4c1d900820f8a0c4c4eb18b102560c48095039105ae511816b14cd03962df8aff05ea019c072821f008a08a41998c0714aa30145fe814f27f90cce022822906664a9c0e983590fbe1de47c8894e81cb2bfc09d82f520322bfc07290f505ea039448183a715fe0bd47c082291ee610fc1e58c051556300435a8be487970e9c87388ef0e110e9e4fa8b2086a72b1455e8ac1092205a2114caff05ea08a4163c677224e109c4f24229850608a419982c7125216fc033835306122c8458e920b084e2c6a1a9c9f315fe04ec17a82c70452181c629815103b206dc62d86552626137c1fd8334858f2bfc09d82f5203108a657f813b05ea40646018929180e2bfc585842705ea27945fe822922524a2a114c28314aa075428a920b107a08a47e08225a0be09ec5b140e5884e0bd457f80e50b3a011421282c70dea0fbc16685bf010a488a072c04513ca1c0c8528353044a039438d84270b1610941d380ad1a990e9e58e894a86a742941d3857321690cce517830914d906de85f8ac4829f07340e98aaa826f421c7c840e18542272c4fb40df9e1638dc7888ef91b6e4bb40c640558ace49e2020c37f00aa0fec9ab80450326037c03c8041010a10f42f680e081bf0154022819306fe06dc80a83fb26ae3fac0a78137087a0fbc500838501bd015602a8153066618a202ac04502a2054c02a8538837b01547bf41b787f606f47d18353036e0c6c4e441b782a2054c351890f027a11440db43539f4619444ad41bd808a06f485c83cb00820d4a202c75d02a5100626e846687f301148e988e91f150fce96885f287c719444ef434d869a044a120c10b048101ee170835b06ba01ea120c0892146491a110d079225e40ca108c5c50a5e411a0bbc23f124104fe39d813e802302141a9801102ed081e5ae8211170503a613b835b01d104860da811a80cb0114024854f00ca04840a9893f06d600f444f83530bfe078c305863e824748a4201935682430194024814102a501962e380498a9e1a6402281230c1640940908663040e0b0c18b85850bd211742b58285009223b41358241079e3fac0324049808a02049dd863f0091081e30586990a9e17a434c860b207e048434c860b000e4e8c10341218d32182c2c5860b0d32048481f837f0a9e161481885690bd240941e7804508ca3fac85c83e303c608821f1c28515f20f62090c37f085e1a642a7860b0b0a17a4812804509820b0c18b865508ca0a143a7841d079e3fac85c88890c7e269405c4065800e019412f812087bb1d2480941238c16021c8be90b90d32048c2a78045204a4bd40564123810e45f485c90830d3200ec1408fa103c6048c97a871f207e250c110c59f04410f6e06785d31f6e429a1b6c10d06d90f667ba8212827f243c3509315027e408a1e6c77d0d090eb624791548707123c92a437787a60e1c7084367857600f44588222860b1bdc38085f684db2d8c92a8b74843b2f443328c1880471cec01191e523ea19a413686a08047001c10e802285f702fc18282fb0e250c1627b86490de50bee3248688858b08fc4f142938e8e1e42147c0cf0ba64172145c3cf0625088e1fa842082eb1ccc1828b9880330d9c5a282c50012088c0ba8491166e078c99e8367168a0b14004817509222cdc1118019169a0ddc188831716022bdc9218633160e22a48718b3e82eb088c00c8b4d06ce2d141bb84cf058a0024456883d107e3f0443681e305160a3c57b86331ffa0bec44687010d5e2c045838b3f027605d40e480c723c208cc135826515c90a3e14582f50446078c1b38b4500322d341bb88ad10822074267872b008a28dc491891f054e0a3c99e8b07166e0a4c5808fb3068a04d419d870d087e09dc57280cd1c8224740ac9297167d0a2e11181e306ce2d1400c8b4d06ee22b442088790f8e0b140048923123e1a1c57b828f062e2c1c99e8293166e2c04915828b2239088e1bb8019169a088c58a42c5858a485458a42c5858a0dde4898a8285ef031427a82f50a790b1600c8b4d04470d9c85f8b44803313cc00c8649262d060e371818280330d9c5a28223208a2c543e682230caa006402283828447011400c837715060d9c5a28af7058a13cc1d68b0715ee01141af822306223f6c3798b0123221aec14488db1d410b161b38b45162a0bdc16284c711250b1658a8367168a00641bb82f71e7e1f7c00483cd06fe4a34232862d089a0b1459b437789ee024200cc913008a0d9c0048b45164612544778af7146e17948aa883d0f962a0c9ef8b1509e6172c5e4835f27521aa41888b0700322c021b3c4eb07b2131c1b381e916290d9e0228a3707b21094597842f16462d34263835109e22a0c266836703ca4d5c1bb800922922bdc345924f16010f661ec84f115050f669348b15008a28dc0e684e903ca4d5c275842f001210945a68b23165e42bc3ed87df0fb221e43bc886d1f22019c1ec8af7249e448c580868b166d0f66182863305370a6c7fe42f785ea0c1417b8009224a2c021e6c84515062cfc1df84eb16890efe0e784cb23890ef62e98735226106be0af86b1035d)) (q (ReplayFast.packedGroup 6 0x33c4458529013a09ec0468b1d0142013c6298b791126435c0be85f481431f7c40888450c0e17c46218b71077e440c2418f10809f033c303800709e625b43eb8fc10fbe204439e84910cb62dd42ee910304ca4d4402783d304662f6435485a521022452046c3510452495417d826d18a625f4621407584f6051a026c04d03f6109c21a8c3f18aa01d404683331126019c26389850e1102360468b2680eb2c9c2138c3f086a315402681fb08e601d4046c2f506060bf45d38bdf0cda19442db4075988e033c0e9834106ae0ccc44985290fbe019c2638811258e4e0c563817d027217d409a8e1117be0f4c80a88cd01f101360e983510452316c1ab87df108a20440268427086a30fc62a91551126189c263813d21c2113428f871506ee12f202fc4dd025101361a88229086a3154449843506a208a4384804d2722019c213888b187d013621a8c5506a208a462d862724a9007e0ea814f09e2300a00bc62104fe0c4495c808502c500360268017003e244c986800d242a162c785404d809a007c62880171896316426490e71809013600f8c51180a005c026910f261a439a026c01f18a2301439c801701360314561930d009a4b8462b8bf70c92172c08a404d803e301400b8c4b15864c340b0817500e90036022801f18a229ac0ea8017189613cc62c86af0e56273c4e8843d22b613d4204883d108621245618fc110521ddc3f0816108564fc496690af110e301413b8b77068e033413180ff01ea03dc132804d0222027404f85d90019007e0c49269180a13c456181cf002e312c26690af01ba1f7c31687d5259a10fc0ef4017802e07dc62284d500be109461d80cf011a2b0c0e6801f18b2028460283410e5a42bc3ef87d7090e1de4408870d21963e4404e809f00ce03041e98feb098503063e589cf13a2440c207841116ee0e342eb924117ee057c4358101047604cc851401f802e172c00f40a1a4d2005a046c4f1002f017c075843d09ba005c62c8c51139e2744060909315864fc45fb4017802e3014044c6bb09be4b0203ac8ef1745005e62892d321ce131c03a808918b20f948ec844d002e0692044c07500be31440ea873906b21f7c422913501822b0a03ac05f01d610f202fc04514d500fe001803f1c7213040a9403f807e01dc000403f80020dfc71980031a9238c41d880651c7600141ff8d9b007e0fec71a403f8b4e131c36981810de6065c5634039831a35aa000c0a101b200ac6b980011c6e07b401c80751d7e1304788808d1e16017c772803506c600fc04480691fda467c07787e50fde1fa47ae876f10aa0fc477c808b23be474c8cb90e90ea2174c20b80b6814300ac000805f01423b9206cc02b0002017c77292ed01434ac420d40898072017c77280350112028477c90ef100d02860158d73007201d475f84c11e22017c772854301123be404591d3131a102425d4089811a0fc4785403f80ea3afc02f8ee5000238dc1d592d700564bb41e88fc7014100ae01c809b00ea3afc2608f11000238dc0468f0b00be3b940158f131e0a3fb48cf87e513661fc401f83ab078a3bc422e8eff0c6e39cc9048258807f01d475f84c11e2200e402f8ee500563c4c0008e37233e26cc3108fed0fd221543f28f5d054e02347858543008a021420582a106420c441f887531df23a341fc803f04d62382000c0751d7e000490d80d88003017c95880391ae6017c77280751d7e13047888cef000a106404485430002168206cc02b1e25023600284c700ea3afc2608f110072017c77280350a86026c1188fed0fde1e1448d843a80bf00e404d80751d7e130478880031ae600a41fd83ef1e16065c1d4808d1e261bcc2a086d30bf63a341bf8ac71e0a042402f937b01bd023601c83fb1e160fbc77c800506da117c77f40399b6e0fd401c83ff1dc900e612782531c6e01d475f84c11e22001406c80391df23a34046926b1e260df48cf814d23be1f9422e82ad0e523d6c7ae8eff047a21cc8cc84a9094e0cac3e78fae81b33c2c74680751d7e13047888ef919de00e41be87e50fd23d7442a8ccf233212942518f5b011a150c2c791df21d208f443985d30da203647a981ad10d2217c4088fc10f96435c133915f0c2e0aa203ac12700ea3b9400282f502a600ac2a68f130cc215643378ea2824f001471b82b300ea467c772410d83a60fca03ac0030b7d00fe0a58463065e0f02015c00500063b9408680751d7e00140018ee5007e00ac0438eff020a0d94126817b12d101d600280031dca3de43f782b7024e01d478583e3030212d203ac075024f00140018ee5021b49ac71b4075800a095478880031dca3de43f488550fd6208c3f7876f0fca3d7431c8ea300563bfc1f1803505ea18b41f88ef90b1e022c8ef919721d20f84366849f27b23f2c782890708da126a015c075005635cc001904280eb151c2a08ee507fa3c42015c16f021a3b944598ebf010e3de43f28815089211b43f787650f0a00ac03383690c5a141c09381e1001e39cc0f7804d0ea2107403a83ab06e2085c1f1808b082a3be220ec09d07c505be31681091d7e241c0b7441ba5ae38da20cc24d1d190d960018364882f45347a943e384a636da0a6c14d06f90f2e5908b0b12ce439a1d3c8f705490cce0ea8bad1f210bee1148948836f301c0db8c528393026c426413fa2aa44bc7084017808a) (ReplayFast.packedGroup 6 0x295a060c04514a902f60228a6e8177011451740b9808a297a058c045149902860228a34812b011450f408d808a28ea03ac0451441016e0228a5880b3011452e4057808a2982028c04514c5013e0228a488087011452d4035870a226a017c0650d490076124800080270f1c02c83ae801f0ffc958400b8002002c01783c91ace0eac0078d49009235dc4388004801700bc1e483c3001e35246af800b00260072017c00f1a9201149e492150c1600d46b38551005e0ffc1fe83fb07de002c69a8d751ae235ac2c38d5f0b1e022c12c80490d3645fc11f8d770de602e444a849f276d00d60328d77001e0e3c6a440139ace043c22b400f8c16013c90a8045001e246497c8057024202b2007cd6f009e19ec01a80431a6a00147f18d67201a004c1d583c30dc635a46ba91cb0fca1fc40328d77038635641b080511aa2003c1c84051875635bc31b8d6d0c5604c2027c035008634d47f18d67201a004c2a982d3204a162c2c2871f1ad235441d586e30abe35bc0288d7523961f943f8839508da01940984035991a0a9c0438d5f009e17c46b7806504a609541268d771a6a35d46ab86810b22016c16993c91ad20eac1e48d67006a472c0f9889d0fca183c30887291eb606b42ea924680b7016c126808700ca154c02785f10b76011490a81550509016e1268d5704aa35d41298d351ade013c2f88553008a199c14c83c9078648546b38d690f0e0a1202bc24d05f1013e0438d5f00ca09546ba82531a6a35dc1538d6f0d0209346ab85911406359c1fd82011ae101361b187990a6100e613482e9050a0c2c1ad835d00b615c404a402f87fe0ff41fd83ef1a6a35d401c8d70803b01946bb40118806004430386f2802301942188011113e0b0439e80070c0e14ec1aa865309f100460a9801107fe0072008c0c508621cf43038283007a052c01780110d761bc2017c6070d7a24b200ec6530caa182c0fd8427086200bc2bb8281063e0dc400e402f8caa182c0fd873d0c0e14ec1aa892d0d7a44342138431000e13e40038281018602cc18f83d904be3fbc1d1401d886a007417a828100ad007600e802f050201348888c08809b00bc140801d017e0c345c68315180e011452a801f180618cc8138bff017e0c3418a81d90502128489482c1207201d2017c281003a300c555802f0eee210c0268929009d013600e913501763022017c08d009a109c046801d008a300c5fe8329005e24a4499801d1556013c41e8fc1108221e46038b0b25162ffc32d93ab0449023600e8aab008a300c2138bfd06520c544948c0704f62d8c027883d1012435c1c391fb22522ffa027cc0705c64f4c94590f5180100be0228a551f22109c5fe401d886a0234186831501620bd400e8ac118a62e8414887db0fb221b40278c550c66235c62490f51886196c017404f811a0c5400e83511252011453484271872028400e804514d2023418a83511252109c365860b009d02c62138045003a13c45348351011a0c54494813b05ea30e444580671f3102361a880bd0cf608a4046801d008a42d4058820f03a646f43eb8fc1086a109c61c905f018102f6046801d01ba02f2046c01d008a19b4058808d017b10d462940b1886a29a2046c42706a219b41148733003a10d461c8533111500be43c845518a9007600e80bf0161007600e802f0c1602f2017c08d24aa224c263801d0c0e011400380d9005e0c344b6873d0d4e0bac35d824b1ee6109c1d2402f8e7a181c017860105d61adc09d8f99010a177c44f819681b3023444984c7003a181c88640b1811a495444984c7003a181c886804d098e1cf4303853b05d61aec163824a811b0d4417a80578452013630589d2803b02c417b813b0162011439c81d70a160d5c92a80570fbe21147cc8067003a22e4445842701190076058813b1f32011439c804d1126132426380570a1644a400e82c1258e109c61b40b18162011439c804d217e142c1a88229036e224c92a8491116e43d455e40b1808a1ce402680b1116e439a058c05705ea011439c804d217e142c00382f701b219b405840d986a20f2c17e8aa281631d0c35285b70afe15ec2fe82db0631015e0fd8743008a1ce402681d70a160d441ab88930a561f6c26387c700ae4b1c23983cb14462af42138abb1116019c9c180b10cda0c549cb40b195222a8c32b917101a62aa40bb8a8a80af224c2858007116e0764058917b1f46015c5cf404d809a29ba02bc1d70e720d5c3eb87cb1126132445b8bd7046e2edc5fa815900ad00760228409087a1ce41a8822901b209ec00e40d99126131c0228a6f0a5613240b5401d81d6102421e80df003a0d441148893098e181c06c8387221a449a06fc0eb081210f40e98351009a04f406f822906ae222c449852b0fae019c2648fc11f322afc1e58a8b21ea4d4455140df827a074c468838701be0bd41ab888b0a561f7c03388111f32435c54540df8cd603760fd87430d4a0aec0a9401d8c16007206cc13d019e074c1a8822906ae222c44987df00ce131c42288111f32435c2078a8b07a60efc8548b7281430d4411481d306ae2c8405080c184f62dd2050c7d71f821f7c40890d726a20e1c8948bd8809f074c1a8822906ae1f7c422804d09d60234067804f0a520de41a9408d987a30e42f58c34809f01340e9835104520d5c3eb8fc10fbe20443ed88790682)))) (q (q (q (ReplayFast.packedGroup 6 0x6e170801a8023030c27981ef008a00ac37986430ca64c4c29d8011049e008c010831f004a04dc1fa80ea804b07bc85c82168043011401586f300ca190c329910d0a76004413b87412752167c1ad8fa1122607c41808579004a00840d24025922602cc0308024808b054c008c24f0056094c0b188ef09e60dfc8868045004601f41af868d2186433c0dc8010808b07bc01584f3221a02d403286430ca6058c1bf88ef0166093c011807d02b2001c0a5868d08ca430c08e8119008a16741378212808b44343a0813901d207c41cd804482c707bc01580231efe227c160858b00a607bc05a84f30ca6190c29d80450e82085a075c1630b4a03aa0c3c1871e65032e06580f683df182c000419d92262aca0c3cd8d07623ce2082c105000611a2082c2ef056a041417282a7030e3dd47e586c7033a02fa0c3c2ef023e0a9c7ba862b056a0414170802b06c2004c03c855d030e167411f808304b200f44504187856a0a9c177836100f200ac08290f51eea0b942f88431278a05d4013842724a214bc1f6819d06624fa41ef89e1237104161538199020a061c9674105854e0664150818701a902fe920859c8023091c0188153007a04140f785f10c0e10d405f801108620fd444f828106e61a7c1e5820d13263b2a0f7c3f503de054c01e810504ae46d419681f90dea1c44802859c84af0fd4123824f1d7200c41b9802b0c8e02cc0a9800707560cdc01883750fca3d6c0f1859d04b621cc74241ef82a610bc44f91b500a649a40f79156848f054c1e78257086a091c189425782a6095c4178053079e019430593c9065a243c1b342578282054a018c0311d6d091e201863c83df1c4410b40318062054a0e2c60b1231065e39381970e0a1c0443b8684832f1c9c2fb886310c221e4436829a82730c4413b8326815718d405540d7a6ae0f743fd40ab8c5e3e3a026c197009a13a4123404d87560dfc0e2819709d22e544898a8f03de2e5c09c80ab09ba2e4c2798b9b0d5e4f6421f84c70ba607340678735247e0e1c11083d502c200ac4a8891117220e2c220846f01ae34ac6538d030b5601320e2c403032f00ac0e2824704ae244c54781c5172a097c2658b93015600ac123825d1736065c0d0837f03de2e5c09c83d307d20ef42488b91206208d212fc1c5048e07bc5cb8b950e6a02ac0158139019e072611083d30392214212ec1c5048e2e544898a8f015600ac09c81ef172e133c11083d304af09744284247972a04e44898a8f03de2e5c0558247173608f62679234838b095c21780ab03de2e5c09c8913151e07343948b8d110a2baa0cbc19712a902ae5c7823d084607bc5cb8b8d00462e6c4898a8f084a2e5405581c5226a2d4c41e86f5105208c41e990a1172508f65c7823d0272244c54781cd171a097c0d081ef172e10945ca90e50e02244c54780e70bda07bc5cb8b8d0e5e10945ca80ab046210845c983d30855097e0d081ef172e04e45a985d512262a3c0e690e5084a2e5212bc4eb173507be21a825f173604e45ca81ef12262a3c2188b8d226a210c3bb8427171e095c7c8425f89d6097c5ca8139004606842138b8f019e0b9c575425f88622e3212ec09b172a04e40628a8f04ba2e5c0088427173645045c7425d87ea026c2f8825d04be2e3419680ab0de9097e04d8423171e04e44638b9484bb2e5439a813916a617547d2847c84af01cc575424789e62e345ca81390046068424a8b970d0618b498b423d88462e3a11ac1d724bd082613c874c815702ac5ca8139004606841c3844b15d502ae1c38b95027207bc5758073131602ac0d041c5972a04e439a81ef266e2baa055cb9502722e5c1d583870e6a07bc575807310fa02ac9af843f089a08d20bdc32d07de1bd2011c183038a1304303802282db1f44175816d048e05ea01ac2090069007e0e9801e82830f3c0a0423b8502387a052c4c1014908d60f7823c844b0a2411a419d8c1a0a32025c04b033906160c68589044a08ea015c4c10056054a09bc21b0b3900ae12b8607051600aa095c12b268504560c281a7109900fe01f8e2e805f1d1c01740f9934203e200dc29d053e006c8eb40a18ba614d2045c08b099216649ac408d8032023408a8a8114f629dc0ae908a811b028458c808d166604dc84840a1814204045868b13019e133c1fb40a1a12242fc3ef8b2d138a028207fc347019a03fa12ac30726421c1422a422583a60cfa022c53b044900e60228038800f001c44b40e9808a03a2125c0070525060e00381828493011417f4243808a0c8a11ec0450485046e022811a81c70114071423b808a0ca2118c045059902be00380ae845301141674225800e13e20f8c00703e102b602280ac842f011431f4201808a0bca042c045010907ee003839e83e7011416541ef808a0c920f6c0070e39041e003810683c3011450341d7800e27ea07ec00701f9073e00389608387001c49d41b7800e12c20d2c0070965065e0038504831b01142624189800e0b5a0bec00704f905ee00382d482eb011498c416f800e0afa0b5c00717b9058e003826082b3001c12f4155808a23020a6c0451179051e0228a50827301145214133808a2912098c045148104a60228a46824f01145254025800e0092090c045145504560228a1c8203011451640ef808a294a075c00704b9037e0228a3c81bb011451f40d9808a) (ReplayFast.packedGroup 6 0x244c0d08045009a03fc07a81d50e6a04440548195072e040c92c86d3005e108c5d7411181ea0a0c57d410b9fe6019498a40ff81ea09dc81d804c81d740cc41f886d1f7a20f43e581d50e6a4ecc8b5902d0fa6458404f810b0259032e03480ca8163011407a812916b206cc5d8404581ea06e40d08169009a02c400c827704ba033417380eb02720d7c1888263008a4d4412b84230019011607a8169009a02c40dc81a104ee0064075813906be0c44103826305ea244c132873103aa00ac3dc87bd0f8e211416f851327a6084c2638293008903ae07a81b9034200640588169009a09dc12e80cd05ce003448982650e62075408c80eb099e44d49f8884d107a210c4248261013e02747e088290eee03dc03481bf23c201140b090a1259a03fc088875b08461ed42778256837f097411990ff0846095a0dcc169242a01320b4c0f502d204e484287df108a06e20b4c1c9034203d40b488490fc24e9c00c416983421ce405881d502d2144c0df8495098e04f4006901b039a024413241cda7a60114361837f0469072607a90850fbe21140dc8023027106e605881d522b644d4022843904c9049e06787350391043604a826520f22a4a07ac1cd009a049c0e981b90e6e0d643ee88650bee073409381b9009a174c5d48423021a03d40e6804d15ea02a409381b905fa2e049dc820f03d61c042e98ba90f9607b454c9015050e08545d0807300462f1c85787db0fbe1eac3bc822d01e63e343ce8f5d23a60d3c8808bba842b2a642708b8883db03d40e6804d05fa2e0417a821e83d7049c0dc804d03a61f5c84741cda42a06e40938af5039a03d40d0827716b61754066932710d2217c3bc8fc11105073609381cd12262a6207acaf501ea086410a40f5824e06e402681d301ea1dc40f540f5842a06e409381ed15ea088400e8219009a09a4489873703a61ba4445840d153208bc04d8ba90e02083c07a82c50466450c5c442198372049c13b831d062208645ad4221801607b65d081ed024d08665c087b7034108560a9801d0062091c8cf8e2c83db01cc57a41eb88462ea20ddc1bd02a505162268215037612fa07ac4c104b103460688c3303f208946158439156e44d439a80f51fae2db207ac0d1186607e41128c2b08722adc89a883f10da20f43e584cf0e6a096c26e80f517e21e243e986ff0d620af427092470b56086436c40f581a230cc1128c2b08722adc267805703f2424c2fc8c1307a60882068c2251856092402b81f909c6034455b900909ce304c1e980cf20f2204c3bd80f51f22026c033898481a3034435d8145183a4384361870f210207b20a2c2251856015c0fc8b6d0a460334271802b028a304c97d907707a6090a0a2c05716da03340fc85d5044a30ac39a8249084607aa068c0d109c600ac0a28c1d052744348704145844a30ac124805703f20514149927110861ddc14c8c0727ae304c37a828100010a662718225185600ac02b842310a22314609429389c60894615802b091e090e603801110a1051627182251856015c0fc83e50972304c9eb8c0706fe1192068c1f9044a30ac39a824900ae12ac7b3900107a6304c06785d3077a41e4404880f0a46217c5b68af9089a2fc460e834302be051423c830501a108960fc84251826174c02b84f1156e07342758c330e52033c21781eb980e293c00441e98baa07aa0dec3cf0001059e1218afa823707a421280d881f7051c0398afa817b109408d402f802a31540178c09017a03ec9a7829317bd03ee0178c09017a316c1848b26817b00bc60480bd001a47cc61f8015084a3152017c01524d2315200ac0bd01f6019c00681670a5a2dec017801482cf03ec144850b0056131c0b382250e1206f4146875d06d63fcc6be41bd81f6019c0178bdf017a026c07987770fba06f40f18c0905263cfa0dec0fb02ce00f40de8150844b059c26388d882cf03ec033802f17be0a240068735017a0bd418e831b053230245d382371e7e458c1128bf881f700bc5ef8167098e054c07d829985120c6c5d384c70a161c242398299188d0a36146840685330a2405e800d05ea0c746048f3f23e61f6c61f87c721264a8c5fc41678512054c17a831d02cd0a4e17e8b26805f0a2418a802f02a50a361f28266805f0a249dc889f00560a2400e802f27720a2e3908268805f0c54336802f11910a269e48000802b00545ef41b3899606ca00ac277164e0054604428588462c32141caeb217e29ca0f7c43f122102fe0f780be811b07bc046417b83de05ea01cc1ef007100360f7800c80ab07bc02a404183de0102103c1ef040d048e0f78122803307bc00c424383de090a08dc1ef0235038e0f780e2846307bc118428183de0b4a047c1ef011d09fe0f78298815b07bc056421783de085a100c1ef040106fe0f781be84fb07bc3ac427b83de1c7a0aec1ef02b909e60f792f884df07bc97a426d83de4982134c1ef0b39099e0f7832c84cb07bc54d426383de2e0a130c1ef1715097e0f78b6a84bb07bc5ae425783de2eaa129c1ef182102e60f780b8816307bc058422b83de2ad2109c1ef176908360f78bd283f307bc61741b983de2f0a0c9c1ef1851058e0f78bee82b307bc611413983de2f2a09bc1ef136d04760f789ba823307bc4af40eb83de258a074c1ef183501860f78c30808b07bc5de402583de08aa010c1ef0325)) (q (ReplayFast.packedGroup 6 0x63c11580d700260c1c03c806127e21a1c31981630922438c04480e880f302ac03381530022035c14480ab00ce063c115801f03f209b40c980b900560c7c2798851084604041e982b104a60e1c09f849101d2026403c410183f201ac06b8013060e007c0c980b903aa0a048fd912901d1035e0558067031e08ac0fc815305ea0c34043820d01ae23bc03040d7803e09b408e8137032602e4015806b099e4fc489a816310821f1c43c80d70136096411f826881af19740368115109a06a41e682dc815707e400f8193017202ac074849124fe210443c865b051206ec17a922b0c5a035c009925d00c20dfc2ca40d78172124493f884110f20bd4915862d103a0c34106833b087e24e2055c28903760a2400f81f904da064c05c81d502ca08ac211837f0132094c7c880790eee0c7c421930f226a0182053c17d0a7d02660af816102c60226454815880f302e406790f522523dcc0ac8387087e4f4c265836f107901be2f983070bee095438285cf0ba202ac3424039a63602a201ac01d113e0a2a00fc4f100de10bc2758035098e4d5c8098725003e03040178aab180e1334600842503ee2ff45ff85d307b6262432d83d310be17e40d18be4803f00d4263935709e2007c03784eb00d601cc080805703ee016c937811a806b500c00f806b006a01cc02b842f2792079403384e901ae061c2128493076615dc02d8f2525fa04247dd4035803e01bc21784eb00d600bca0193c9180e00d400989eb008900d60f28067054e054c04390b91fd613a401a8e7f1386069401c83ef07fe026200fd403085e01bc03c8425003d01e6005807906e610bc9e28103114a022426081f709d2029c108840682070dcc21793c9084a478c330401f8182007c60393fd17f904060288043099a01d207fd3dd04d101e6a01807881fb4d5c201817080f3000c217807881130b040534079a7923b92037c42f00de056426b9357279207e42128253017201ac006807303ee03a424983891b12478c797406f885e500c9e481f909d60184278822b099a079424f80b900d6003403984e901ae36342128493278a03a4053933d00f2494416084c10a5e43f2035c06b162610bc037406b80d6131c0448b19099e132453b909b1621022603584c7011241ac53b40fb866a004a05ec0c501f501ae00c810100d640cc421886500de108c4c48b0c811300ac037806b0cf6040400c84cb16220dfc00884230cea2c341e983bd011223fa053c4e922cd01be035867b051101ae004890d0202006407e8b0f017a1cd40ea80ff1616029c01183ad27ae019c035806f163220f441f8b0d10523ef44898a77099e4e0c0098789016e2c148808b11214248cc0fa914a81ff03fc0b28a7681ff0a1400480bd0032040411e8183163102f6589842f00122c4c0f280bc81fb0024468935f01fa2c4c0f2934f26ae4cf418d80130332077400e84250f0211746ea40fd801223441c3935f027a11b408080190a161cd40ea80fd07322c3406785d3222a48fc0338f9900460ce207ec01900124d7c21f813d0cd6029c011806716323e6489d8a7727b62c42053c1010012008c58c8019014e4d7c21f8245089a2c42053cb0b020200240118b1900321cd42858b0f091e0eb49eb812b108220f458681a7019a20744148ae1014e0e1c85293b90701029e37a823107a6029c58840fb89ea214207ccd8f030234e207ac7fd2359037e3288012816b0aac04a40b193c6099a054c2c9054a004a04ac1130025022e90a93c8809f17b40738222809b0ad41688012808b18cc0cb4013808a10bc00940458026500c1444013802601144898094808b022c0269215008a004c045804d04ee037c2ea812101ea07440d0932710be2f3c72f859703e6132c09890f5009d022e07a8013015202c404588928163004c07a80a9034242fc0a384c70996013c96981f3092a113409e851f0d8604cc85e839d03ad02a600980f5217e008c0a3408b81520482044c4df0525004e0098269008a02d490a81a10baa03d40ea90e501160d7c18886db122603e4058808881f329cc3db8a8c816313cc0454089811602240f187410026244c1af831106020bd407a81d5242a068401592c10de614ec35c862d0ca6019481381070161022e90a81a10116004c1788166816b004c0458b61242a06843a080f503aa0114015835f05ea0a5c8fd8b5516b2113c81884f3016a443432981f08117004c07a804501162b7c90a81a112262a24267923516ae03e41788b5081f3004c07a818b08462d52045c91301f201142ea80f503aa1cd453993370116425207cc0f503d20112045c04501ea21143bc8811206644d423e84c70ade026c045401384ee004a045c02b01162144548408b87a60f940864013809a03fc07a8103011605e485f84cb004604445e080f9002a03ec118800b0026000207cc0ff01ea132c02290bf1782131c2118baf23e6108c17a82fd12562e1c09d9015277203e410d83e907d605440d880fc8117040c01180ff0116244c959408b809a040c02280ff098e03d439a843902222a7c2398a9501160bf4546901501f20f4c1f283db1525022e02280ff01ea07543f383830fbe1f745488779102221942118a93021a3e445af819b00da022a081c0f503aa03fc02680450342040c88884c70e6a00ac379910d0c5a0e5c53984cb15e643844f692d28207) (ReplayFast.packedGroup 6 0x1c6014891302b201b402b86e7246a3032036c91300ea015c0ae801f030a00a43738511107a20a4021805121420f4c05c884310ca20fc7de806b00da102421180c104e617cc06e86f5070e4f440389345246501b6489807500ae00a43738087017101a603980f28097015c0ae850d10861ddc42087f900d6012c05c806100e61abc7c880f704a6031c0d380cd275e097c1e985ed08420e1c1dc404b80ae0574286884310ca20f4414806b04e617cc5e785d3009605540a680510146037406c80450ece3d7448291d3095a43ac21f844101de016c2ba82c480972f3c2e785d30a1a210c432830510821fe4039812b0776069c06493af21f23dac8d640458b5617ca014c05700d60114014804b087201cc0ea815d001a14547eb8b63107e3ef441e87cb002a266c4cc806900da2aac03c924117c901e626780f1205a1f4c8b082410579012e00f802900ae057405c80510182244c0c2807503c214545e78841107a20fc2ea85d30ff21f2c7de80dd01b208c4880838701de0ed4446902d0c724582014c04500ce01e4014818f00e900a6022805700f200a4033818f0456012c067810280f300a402b807900c2014402580cf01ad01e602b802900f2133c0ae884d034e41f203cc179012100a6014826880b30574030805116de3f5c9a1402980ae057403c8045012200a424f8423013208ac02c8aac8133015c04c8137023a01849f8924102c5026603c8091013a108c022802900ae026446a8c148133108c02b815d003e061428a884310ca20fc4368fbd008a01ac04880690022019c2678fd5060a48d42e8899f134641bc9c185cf1ee2004c05b86311f91024602b80b900ea0784211808781b2174c8fb4079808a019c0c7405983aa174c89890710b3207fa022c05702ba01e49058059008a108c129404580ae01e49a188430eee03cc04d804500b2076c0ae920b0205016602b815d00f2075402285151082210c3fc877701e6026c0438aab00b20eea043c07900ae05740ea851510861ddc079809b03b501e6022843900e9011602b815d003e063402280b900a222b4421886500f2030443e8273070e08c406e407980ae011402888ad1086219405c842301420362022c05702ba482c00f818d0a2a210c3bb80f7019a011460a8b6f07ca108c37a802f070e21f2022c01f031a015c035807902ba482c02284cf0a2a210c3bb80f3013e03dc06481a9034e032c4328841103a108c129899f024a2f3c83183050e0a173c2e885ab20de071c23f8c0b010e18b41b9925e810f133c1bf84dd1e3d01e602b84cf0022057400f818d0a2a210c3bb80f7019a482c02f8267031a1454421877701ee06a40638841103a0f94101838710fa00345e7870509022ffc26e814480bf17348f782530bda097a02cc01f06e600ac26e828c80af007c008805900be300c0118c2d00ae01ac0c681930e522214607933716d217b4073807906ce000203cc01f00b2017c601806b00e6002a037c65106364e0c1b386a280bf007c008806f002201e402f801280f301e402b801f0846303c0c985d3031a01647a988690ef214cc7c84079803e064c2118c0f00ae0164008806b05ea0c5403c866b26be234421f83870e9a202c41592cd21c2308203ccbd1068a01640c98729181e033c2e9818d1832087409a81af17da01e47e987c880f30d140c98729181e174c069911d16d20a1c0d681770b9101be0c18c2c80bf08141e7938280af007c0ce40458846268a008c0790512007c0088c2b008a30cc0688c250992015c91a84231825011600880d100f2007c6158057051200ac888888109e6108c0938c128023011400f826d00f201ac144802b06fe4c3c2798013060e00442118091030a01bc8fd805f06fe40c4361823480bf016c02f8c0a80df007c0c2802b0512108c03c806b04da00441bf806f0ba6017c72f80750996010a037cc0d155a267c4d193d31082210c43c886500dd017e1ed88c707a6026c33a401189e60a2403c801f00560164008885108460f4c1ed8c0e808b01e4144801f008a019c043842300bd021e03c8289008a019c0438051051e035a043c06b00f2007c0438289008a020403e80a708ea09b40c285131086219441e8829108221e41bf801d04aa26241e789c109220f142118c0d18162ab40f792cc810f0a24022807d01020074033807900d6007c0c483ab06fe108c26e816b00be021c0ed898f015d021e0c28099051e30546058aad099e021a04cc1e100b6021e24891fb060e265a02fc0591226303c0c293fc808b007c1368079051200ac02f80591226061402284c708460dfc60780cf13120f6c43483d30ef20bb2022c01f00be30b403c806b05120dfc02282a702a6021c04c84dd08d601244e1404580260c1c0224099803e017c6168c210d5e09b403c828902a60c345e883450cba02640d64045808a004a04cc5d30846303a02fc0790512007c04c818f030a01d40a98feb05ea47ec557805f08ea48d4081c4231559026600f807905120264028818d02f2054c7f582f523f6307c02f8475020348d406bc4231829026600f818d04da01e414481531fd60bd48fd9135107a20a442088790132133c02d92350846302a04cc4cf00be0264966843f1fde072c49c40ab8d5e4b347f8843f0c5a24e204cc043011348d42118c0c80f3007c0358193026e04740fc80ab00ce))) (q (q (ReplayFast.packedGroup 6 0x1040fe8104808301040dd8047000607f4188800100ca1392023c013000f0c5c003404580660002021c0031dc901060458000807b0054072403980020f3c9e4803d116203f4133804f007100fe13b803a800f0bc4003403b800201940198269007e0c5c009831100760074272403b807e008413d8065006609a40f190b9007610ca01fc03f04d2054c003c01d03c63ecc19b819f000e3d0c00f403f84d204ec0f181508073485413440338792019401c8033009900e601f80330eba00e4009804100ee1a72020c3fb00724f2434d8551100a01dc1a4846706c21c6425b8fca80734f24349869b007200cc1ff8023061e0154020403fa7921d749c1803e80831304089825904d208fc1a69193080100fe20284c10066036c3ae8373002601dc0058005007e4fa44a682b90a8a22ac8d140398aa2019401c403380ca011c0ef80db0aa200cc01c80b504f2047c100403984764f240a1824a805309e412681c504e9007e01c804c802b0eac1444011809601140148057002200ac02d801f00821934328864102de004c00a8c2700c2244c46881fb15620f9c16c878917d50056008801f008218b4035805700520114021804b00b6005424789130dce016421f935f00a2438c5574015803e0104316805b00ae011400a90e312262aaa00fc01f00b6099a020c05b0096010c0228057002201ac02f83fb070a010402a846707fe06d40ec806f07de10fc37380131fc6108402c817518022ac40348073119e0ae407c40698dce05746008159156201cc4f483f680bf102402d804b00ae010c0ea804502ba00a4008806b08d611a426384f5087e144c420883d107e210c3fc88291f7a1ddc43280cb00da23441c38059180205644d589af156201cc0348fd70be60fdc04e809f00be0edc063806f06fa004c3f280b70ea101660ea815d0a26210c4328777107a20a402c8015259a2aaa02cc07301ee069c02c406d80a201849668aab091e2aba030cc01091e305a02dc04b00ae010c022801f00c2016c044815880b7007c022804b00b601860b2847480b7015c021804500b60404030405b80ae010c0ea804502ba144c4218777107a20a4015842300b6094c7c88067031e08ac96690e3087e18b40ef405b83aa144c41f886d107a20a491a805b07a602f40558aac80b742848758aad046e2f9a02cd059095e0c14030404b887200442398057008601140ae80290056012c1158aaf091e2aac2118aad00b20f4c1ed40598456108c55684dd10a2026c463404b802211cc02180450052015c035804b0846440402884cf00b6123c03980e917d214b402c405ba26a133c0ae800d17ca3f5c02cc78901d5014660f848f005d012e26e847303aa0574015804b00c2307c60a848f019e005402883d310a217e404d8bf304120d0c0af847703210146030815d07b5012e26e847303aa44d441e884310121ddc0258137023a4fc4074825302c6123c7c885f92532003403383d307d20dfc70881b72799012e89a84cf09ba11cc7eb923518162d942478bfd06fe26b4009878917ce1b1c0bb85f922ca4a648768657023e0fa400393b9036e275a021c0450052015c008801f0172012c0218051018210e4211818503c203642e98e5e80a3123c02c844d00b5012e025891300e9012e02280510d5e02e4014805700224f6421f80590096030202cc48f00b1012e02b804500a2007c0c6915b107a2024357815d01724f6421f88450052004421180d90ba6012c02cd35f00b5012e2378471082606ac04b404580460042014c01f00520044324802b0b2a05cc1f7807701c500a6036806b003e004402b8029122606140258059181a01c4064815d0dce14440ac8fd716ce17b4073884310ca309c02289af13562ac43bb80cb107e3ef441e87cb010e3d3c04f806f00f2004c5f5823f016e1d443ad87e50f6a3e2411c8e9107f63a52043c1a701da079a038c159025601cc2118c0080b3012c20480708097015c0ae801f1226061401486e70a22210c3bb806b002201b4065883f10da20f4414804b026e0474030822b0d5e4284966843f00b2094c5af83d7013e4d7c07484430ea2056c7b888531f150166025806100ae057400f8913030a00a43738511107a20a411592cd087e42841e98137023a01b49f8816310861ddc211806b001a01cc07b80cd04be1bd44ea82c4809701b402b891300521b9c91a808700b201b402b815d003e244c0c280290dce144442188650eee20f441488410ff201ac04880690be601cc1dd8fed00961f9490790a081230e1c02b815d003e244c0c280290dce1444421877700d601b406580910fea1fc440087e500ae057400f8913030a00a4373851110862194022809904d20dd478f837f02f5026601583fb08060fc41ba8f1b1e46474c9268dbc81230e4c2b08294810f016400f8913030a015c0ae806b00521b9c288806d107a2024015874d010e02447968f3107f6100c2d483f11e2e370479580f5249902460358057003e244c0c2806d010e057401486e70a2220f4404874d00b23f5c414809117fa2aac5b192cd087e27544f182c504664faa048c3c31e090166036805702ba007c489818500521b9c288883d101201ac02c874d010e3054211801480b3015c02c89131572057400f818500521b9c288884300da219491a838702ba305437a83d3060a10aa043c07327a1) (ReplayFast.packedGroup 5 0x93c1448023242a00440078a79005e003485f84251641003e0108003001e00cc00c810e8037002400d803186360a2200dc031000a000c0fe801300360004024823b1b9e34ec14592d7044e0aba018c015063607f400280030026006c01880491b9e34ec1d988c28063000c958401b8066005a00cc05d000a000c80a81dd17aa02c2006c00d002202ec8f98b1a802f004c003c931000b0114018800100ca07f40038017000a009402640058002001c0188004802f00c40008019242a005c00d8008802f00c400080058026019400181fd000a0ae445540078062000400b8065002a001a00bc0310002006490a8035002e006e292801b04e2070c9e3401780020194001800b03fa00ac0ab80390756005a01cc001006200d418a8065000609f4070810f000d00d6009806503fa0ad2018c00100ca006400181fd0012130418b830d1fd642e42d99241047e44f412c87150e2e085c7e385b509160cd2016c02d044e39ea016c0031af50066004826900f60064009800303fa000403280210c36005400292d710e222aa00fc00303fa002c9768017a5ae005a00cc009062e09a200bc02d1cd100260a98003808e000a003c01325ae186a001c003000e004c01c8067002e026c1d08009003e005405d803f00321ba4008401f913e093c01089e30245005e0048085029607f4003802b002600e400f801525ae00c412c8035002e17ba01ac01304d208fc20585ee8063001c30d8012803f002404281fd000e004c18a801f00ca22fc4d9401f80120504003801303fa012c6ea4009800e004c1d080390069001e0048007029200e40338317084610bc040807d04a2007a004c007062e0c6c0208913002200e4004801905ea019c00a8a790176053c14887df0ef23e4458d86e9084a0ea497b40078376001a00fc8ef030a0232003c1fd0082001c00f8fdd00722564018401f83ca0b443a2934f0c9e0dac19b810b1e4e007c0bf834a806300f4018403592b200c2003c267000e00fc0428039054e07f413482c500a2005401e87750061001e003802b006901060fe83cf0f164f240a0804101fa099a020d1b500a60b0411187110e2e023c1684039807205040158043008209a401c81fd0e4225d2028d3b9003d011e0dd8043898200e40fe8259008e0c6c00a82a700a2044c0328d55008501460208269047e011c1868003058616ca023c04104d2052c01c81fd008e0144040807d00aa0c7c90e82e500ae09ac04981ce80af07f401c822900a101561348315045209ac08b846280a3004c02081fd020a0104023808504d200e40fe84c10416102a025c085062a4ae403f40478026011c0328930808f)) (q (ReplayFast.packedGroup 4 0x13406f8001000a067c0028001009a019401280028003000403280050476003c003801d0209001e0008005000e42e40144007800200149e48065001e00cc0044005837a054c01f8001079e00040038013000a441401380a500921a6c33d801100660eac235800b098e04bc3a5854306f61fac41190e70939004e0008049000e1a6c00282ef001700042c0803301aa4b3c01080190386006a004c31509c9001e002800121723fac003827f04de02b2003c04905de007c13d80490066001c9678008800b42e47f58001009202540058033000a02fc006800701f61c540319126800b00140094029805200ea012c03d0025008e15383a680430a9c95d401f854e009200dc2a702d90066041803a802f0a9c4f9400f8f16004a006d13d0075002e18680128007000c7164009854e0a8a003c269047e0cf438b80fe800b16cc089400380560024001800f009200140894003800e0eac00782a71aaa0034005802d00060c340e0400f800a07f4009801700920bba006c00b000e0eac00292d7001e0034003800b07564b5c007830d000607040fe8647003d003e00285e700250036024811280170dfc003c00503fa02a4018801b000e0c74009800d018602cc002800303fa09a4000800b0092089c1578037009e048a003c0132792001a006c2f5018a) (ReplayFast.packedGroup 1 0x400e800880030024002800700060214000810b06d600340114003802a00149e480070002067c00b8002801300040a940078002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26702 : (runProg 6 (evenMask 217) (s26702,get4 s26702 0) p26702).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h30 h52 h74 h76 h84 h86 h88 h94 h102 h104 h106 h108
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26702 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u22 22),Z4698,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5712,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7135 u74 74),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u76 Z182 76),Z3866,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5069 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2214,Z5871,Z2214,Z2214⟩,⟨Z3087,(R Z7395 u52 52),Z3087,Z3087⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4184,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1403,(R Z5244 u84 84),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6547,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3238 63),(R (R Z7721 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨(R u106 Z1753 106),Z5517,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2687,Z6854,Z2687,Z2687⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3726,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z4757,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2029,Z5743,Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R Z7222 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3903,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1285,Z5116,Z1285,Z1285⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R (R Z7584 u30 30) u94 94),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4242 u84 84),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1447,(R Z5273 u84 84),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6623,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3261 127),(R (R Z7760 u52 52) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z729 15),Z4522,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1812,Z5547,Z1812,Z1812⟩,⟨(R u113 Z2744 113),(R (R Z6935 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1052 86),Z4813,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2095,Z5774,Z2095,Z2095⟩,⟨(R u106 Z2994 106),Z7255,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u102 Z291 102),Z4007,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1316,Z5153,Z1316,Z1316⟩,⟨Z2344,(R (R Z6159 u52 52) u74 74),Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R (R Z7641 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4354,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5305 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R (R Z6743 u74 74) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1848,Z5580,Z1848,Z1848⟩,⟨(R u86 Z2794 86),(R Z7004 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1145,Z4857,Z1145,Z1145⟩,⟨(R u106 Z2179 106),Z5827,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3031 63),(R (R Z7321 u30 30) u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4134,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R Z5211 u84 84),Z1369,Z1369⟩,⟨(R u106 Z2381 106),Z6455,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3209,(R (R (R Z7692 u30 30) u94 94) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z622 15),Z4410,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z5430,Z1659,Z1659⟩,⟨(R u49 Z2606 49),(R Z6824 u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3352⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4636,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1896 u38 38),Z5641,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7098 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z907 86),Z4712,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1977,Z5716,Z1977,Z1977⟩,⟨(R u88 Z2903 88),(R (R Z7165 u74 74) u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z200 1),Z3875,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1236,Z5088,Z1236,Z1236⟩,⟨(R Z2238 u108 108),Z5967,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3095 u52 52),(R (R Z7434 u30 30) u94 94),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4202 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R Z5256 u84 84),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6559 u52 52),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3245 63),(R (R (R Z7726 u30 30) u94 94) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4476,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1770,Z5528,Z1770,Z1770⟩,⟨(R Z2697 u84 84),(R (R Z6875 u52 52) u108 108),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z978,Z4767,Z978,Z978⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5747,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2956 113),Z7232,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z275,Z3934,Z275,Z275⟩,⟨Z1291,Z5128,Z1291,Z1291⟩,⟨Z2313,Z6087,Z2313,Z2313⟩,⟨Z3124,(R Z7592 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4250 u84 84),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1468 u30 30),(R Z5286 u84 84),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z6679 u52 52) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z7768,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4532,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5562,Z1817,Z1817⟩,⟨Z2755,(R (R Z6971 u30 30) u94 94),Z2755,Z2755⟩,Z3498⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3764,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1069,Z4821,Z1069,Z1069⟩,⟨(R Z2107 u42 42),Z5779,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u106 Z3003 106),(R Z7267 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4020,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1335 u74 74) u94 94),Z5166,(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2351,Z6199,Z2351,Z2351⟩,⟨Z3175,(R Z7657 u52 52),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z599 76),Z4364,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5309 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R (R Z6753 u30 30) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z757 79),Z4568,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1856 104),Z5584,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7030 u108 108),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3577⟩⟩,⟨⟨⟨Z147,Z3831,Z147,Z147⟩,⟨(R u88 Z1156 88),Z4864,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5855,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3049 127),(R (R Z7343 u30 30) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z4148,Z349,Z349⟩,⟨Z1376,(R Z5222 u84 84),Z1376,Z1376⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6503 u30 30) u94 94),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3220,(R (R Z7696 u30 30) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5460,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6830 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3375⟩,⟨⟨(R u79 Z794 79),Z4644,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1905 102),Z5657,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z7107 u30 30) u74 74) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z4720,Z922,Z922⟩,⟨(R Z2001 u40 40),Z5729,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2917 49),(R (R Z7171 u52 52) u74 74),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1260,Z5105,Z1260,Z1260⟩,⟨Z2248,Z5995,Z2248,Z2248⟩,⟨Z3101,(R Z7448 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z421 1),(R Z4212 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1426 76),(R Z5263 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2477,Z6587,Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R (R (R Z7730 u30 30) u52 52) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4498,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1787,Z5536,Z1787,Z1787⟩,⟨(R u49 Z2707 49),(R Z6884 u74 74),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4778 u84 84),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5751,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2972,(R (R Z7239 u30 30) u94 94),Z2972,Z2972⟩⟩,⟨⟨(R u102 Z282 102),Z3980,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1298,Z5143,Z1298,Z1298⟩,⟨Z2319,(R (R (R Z6126 u30 30) u74 74) u94 94),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R Z7626 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,Z4326,Z512,Z512⟩,⟨Z1491,(R Z5290 u84 84),Z1491,Z1491⟩,⟨(R u113 Z2531 113),Z6695,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),(R Z7789 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4536,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1827,Z5572,Z1827,Z1827⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6983 u30 30) u94 94),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3792,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4825,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2113 106),Z5783,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3007 106),(R Z7286 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z314 15),Z4036,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5184,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6255,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3191,(R (R Z7679 u52 52) u108 108),Z3191,Z3191⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4377,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1606,Z5418,Z1606,Z1606⟩,⟨(R u113 Z2570 113),(R (R Z6768 u30 30) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3317⟩,⟨⟨(R u15 Z762 15),Z4579,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1868 u108 108),Z5604,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2811 63),(R Z7044 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3595⟩⟩,⟨⟨⟨Z157,Z3849,Z157,Z157⟩,⟨(R u88 Z1162 88),Z4894,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2192,Z5862,Z2192,Z2192⟩,⟨(R u127 Z3057 127),(R (R Z7349 u30 30) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4166,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R Z5229 u84 84),Z1392,Z1392⟩,⟨(R u102 Z2389 102),(R (R (R Z6522 u30 30) u52 52) u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3227 u94 94),(R (R (R Z7702 u30 30) u52 52) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4440,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5467,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6835 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3392⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4678,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5661,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,(R (R (R Z7120 u30 30) u74 74) u94 94),Z2859,Z2859⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,Z4728,Z940,Z940⟩,⟨(R u104 Z2009 104),Z5739,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),(R Z7199 u52 52),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z3884,Z244,Z244⟩,⟨Z1267,Z5111,Z1267,Z1267⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z6019 u52 52),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3112,(R Z7481 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z447 65),(R Z4234 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1433,(R Z5267 u84 84),Z1433,Z1433⟩,⟨(R u49 Z2509 49),Z6607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),Z7739,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4513,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨(R u113 Z2731 113),(R Z6899 u74 74),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),(R Z4782 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5764,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R Z2989 u42 42),(R (R Z7246 u30 30) u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u86 Z287 86),Z4000,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1308,Z5147,Z1308,Z1308⟩,⟨Z2339,(R Z6139 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R (R Z7635 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4338,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1495 u94 94),(R Z5301 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2537 113),Z6730,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),(R (R Z7843 u52 52) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4542,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5576,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u102 Z2787 102),(R (R Z6990 u30 30) u94 94),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u86 Z1127 86) u94 94),Z4853,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨Z2135,Z5787,Z2135,Z2135⟩,⟨Z3018,Z7292,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),Z4046,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,Z5190,Z1356,Z1356⟩,⟨Z2377,Z6279,Z2377,Z2377⟩,⟨(R Z3200 u30 30),(R Z7686 u52 52),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z618,Z4392,Z618,Z618⟩,⟨(R (R Z1630 u24 24) u30 30),Z5425,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2576 113),(R (R Z6807 u30 30) u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3324⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4588,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1887,Z5613,Z1887,Z1887⟩,⟨(R u63 Z2821 63),(R Z7066 u74 74),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3615⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3860,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5063 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2199,Z5867,Z2199,Z2199⟩,⟨Z3068,(R Z7357 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4176,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1396,(R Z5233 u84 84),Z1396,Z1396⟩,⟨(R u102 Z2394 102),(R (R Z6530 u30 30) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3233 63),(R (R (R Z7709 u30 30) u52 52) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,Z4456,Z671,Z671⟩,⟨(R Z1735 u38 38),Z5471,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,(R Z6843 u108 108),Z2645,Z2645⟩,Z3397⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4690,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1958 102),Z5671,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R (R Z7125 u30 30) u52 52) u74 74) u94 94),(R (R (R Z2885 u24 24) u40 40) u52 52),(R (R (R Z2885 u24 24) u40 40) u52 52)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3666,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),Z4700,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5713,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2897 104),(R Z7136 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u76 Z185 76),Z3868,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5070 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2229,Z5872,Z2229,Z2229⟩,⟨(R Z3092 u52 52),(R (R Z7412 u30 30) u94 94),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u88 Z396 88),Z4186,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1405,(R Z5245 u84 84),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6549 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3240 63),(R (R (R Z7723 u30 30) u94 94) u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4470,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5518,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2694,(R Z6858 u108 108),Z2694,Z2694⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),Z4758,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5744,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2952 113),(R Z7224 u52 52),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z3907 u84 84),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1286,Z5117,Z1286,Z1286⟩,⟨Z2303,Z6071,Z2303,Z2303⟩,⟨(R Z3121 u108 108),(R (R (R Z7585 u30 30) u52 52) u94 94),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z465,(R Z4243 u84 84),Z465,Z465⟩,⟨Z1464,(R Z5274 u84 84),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6659,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3263 127),(R Z7761 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4523,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1813,Z5548,Z1813,Z1813⟩,⟨(R u113 Z2745 113),(R (R Z6960 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1053 86),Z4815,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2096,Z5775,Z2096,Z2096⟩,⟨(R u106 Z2997 106),Z7256,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4008,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1318,Z5154,Z1318,Z1318⟩,⟨Z2345,(R Z6161 u74 74),Z2345,Z2345⟩,⟨(R u127 Z3164 127),(R (R Z7642 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4356,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5306 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6746 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z751 79),Z4550,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1850 104),Z5581,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R Z7022 u108 108),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1150 u24 24),Z4858,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5828,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z7327 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R Z5212 u84 84),Z1370,Z1370⟩,⟨(R u102 Z2382 102),Z6459,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,(R (R Z7693 u30 30) u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),Z4411,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5454,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6826 u52 52),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3357⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4638,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1897,Z5648,Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R (R Z7102 u74 74) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3682,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z908 86),Z4714,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1989,Z5726,Z1989,Z1989⟩,⟨(R u104 (R u88 Z2904 88) 104),(R (R Z7166 u74 74) u108 108),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z201 1),Z3876,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,Z5092,Z1247,Z1247⟩,⟨(R Z2240 u108 108),Z5983,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3096 u52 52),(R (R Z7436 u30 30) u94 94),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4206 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1421,(R Z5258 u84 84),Z1421,Z1421⟩,⟨Z2454,Z6563,Z2454,Z2454⟩,⟨(R u63 Z3247 63),(R (R (R Z7727 u30 30) u52 52) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4482,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1782,Z5529,Z1782,Z1782⟩,⟨(R Z2698 u84 84),(R Z6876 u108 108),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z984,(R Z4770 u84 84),Z984,Z984⟩,⟨(R u104 Z2063 104),Z5748,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2958 113),Z7234,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3958,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1292,Z5138,Z1292,Z1292⟩,⟨Z2315,Z6095,Z2315,Z2315⟩,⟨(R u63 Z3125 63),Z7596,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4314,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1470 u30 30),(R Z5287 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),(R Z6681 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z7771 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4533,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,Z5563,Z1818,Z1818⟩,⟨Z2764,(R Z6979 u52 52),Z2764,Z2764⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1075,Z4822,Z1075,Z1075⟩,⟨(R Z2108 u42 42),Z5780,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3004,(R Z7278 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z305 15),Z4028,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1336 u94 94),Z5168,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2352,Z6203,Z2352,Z2352⟩,⟨Z3177,(R Z7664 u52 52),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z608 76),Z4366,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6759 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨(R u104 Z1857 104),Z5585,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7036,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3589⟩⟩,⟨⟨⟨Z148,Z3832,Z148,Z148⟩,⟨(R u88 Z1158 88),Z4865,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5857,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7344 u30 30) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,⟨Z1388,(R Z5224 u84 84),Z1388,Z1388⟩,⟨(R u106 Z2386 106),(R (R (R Z6514 u30 30) u94 94) u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3224,(R (R Z7697 u30 30) u94 94),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z4428,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5461,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z6831 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3376⟩,⟨⟨Z811,Z4646,Z811,Z811⟩,⟨(R u102 Z1906 102),Z5658,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R (R Z7115 u52 52) u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z4722,Z923,Z923⟩,⟨(R Z2002 u40 40),Z5730,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7177 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,Z5107,Z1262,Z1262⟩,⟨Z2250,Z5999,Z2250,Z2250⟩,⟨Z3106,(R Z7450 u52 52),Z3106,Z3106⟩⟩,⟨⟨(R u1 Z423 1),(R Z4216 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1427,(R Z5264 u84 84),Z1427,Z1427⟩,⟨(R Z2478 u40 40),(R Z6590 u52 52),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R (R (R Z7731 u30 30) u52 52) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4502,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1788,Z5537,Z1788,Z1788⟩,⟨(R u49 Z2718 49),(R (R (R Z6890 u30 30) u74 74) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3742,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4779 u84 84),Z1023,Z1023⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5752,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2978,(R (R (R Z7243 u30 30) u94 94) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z3982 u84 84),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1302,Z5144,Z1302,Z1302⟩,⟨Z2327,(R (R (R Z6127 u30 30) u74 74) u94 94),Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R Z7627 u52 52),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4328,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1492,(R Z5291 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6703 u52 52),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),(R Z7791 u52 52),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4538,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,Z5573,Z1833,Z1833⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6986 u30 30) u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4838,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u106 Z2115 106),Z5784,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u106 Z3008 106),(R Z7287 u52 52),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4038,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1344,Z5185,Z1344,Z1344⟩,⟨(R (R Z2370 u38 38) u42 42),Z6259,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3194,(R Z7682 u52 52),Z3194,Z3194⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4378,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5420,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2571 113),(R Z6774 u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3318⟩,⟨⟨(R u15 Z766 15),Z4580,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5605,Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R (R Z7048 u74 74) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3596⟩⟩,⟨⟨⟨Z160,Z3854,Z160,Z160⟩,⟨Z1167,(R Z5059 u84 84),Z1167,Z1167⟩,⟨Z2193,Z5863,Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R (R (R Z7350 u30 30) u52 52) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4168,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1393,(R Z5230 u84 84),Z1393,Z1393⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R (R Z6524 u30 30) u52 52) u94 94),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R Z3228 u94 94),(R (R Z7706 u30 30) u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4448,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R (R Z6836 u30 30) u52 52) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3393⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4680,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5662,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z7122 u30 30) u74 74) u94 94),(R (R (R Z2882 u24 24) u40 40) u52 52),(R (R (R Z2882 u24 24) u40 40) u52 52)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z961,Z4732,Z961,Z961⟩,⟨(R u104 Z2010 104),Z5740,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2940 113),(R (R Z7216 u30 30) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z247,Z3885,Z247,Z247⟩,⟨Z1268,Z5112,Z1268,Z1268⟩,⟨(R (R Z2265 u12 12) u42 42),Z6023,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3115,(R (R Z7567 u30 30) u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z449 65),(R Z4238 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1436 76),(R Z5269 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2510 49),(R Z6611 u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z7743 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4515,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1797,Z5541,Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R (R Z6906 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),(R Z4783 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u104 Z2073 104),Z5765,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R Z2990 u42 42),(R (R Z7247 u30 30) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u102 Z288 102),Z4002,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1309 u30 30),Z5149,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2340,(R Z6147 u74 74),Z2340,Z2340⟩,⟨(R u127 Z3153 127),(R (R (R Z7638 u30 30) u94 94) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4340,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1496 u94 94),(R Z5302 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2538 113),(R Z6731 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3291 127),(R (R Z7846 u52 52) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4543,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5577,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u86 Z2788 86),(R (R Z6991 u30 30) u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3817,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,Z4854,Z1129,Z1129⟩,⟨(R u106 Z2167 106),Z5788,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3024 63),(R (R Z7296 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4048,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1357,Z5191,Z1357,Z1357⟩,⟨Z2378,Z6311,Z2378,Z2378⟩,⟨(R Z3201 u30 30),(R (R Z7688 u30 30) u94 94),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z619 15),Z4400,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u88 Z1649 88),Z5427,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2577 113),(R Z6813 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3325⟩,⟨⟨(R u79 Z786 79),Z4626,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1892 u38 38),Z5614,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2824 63),(R (R (R Z7071 u30 30) u74 74) u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3616⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3861,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5065 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2203,Z5868,Z2203,Z2203⟩,⟨Z3071,(R Z7359 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z385 88),Z4178,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,(R Z5234 u84 84),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6531 u30 30) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3234 63),(R (R Z7711 u30 30) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z676,Z4458,Z676,Z676⟩,⟨(R Z1736 u42 42),Z5472,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,(R Z6845 u52 52),Z2678,Z2678⟩,Z3399⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4692,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5706,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2886,(R (R (R Z7126 u30 30) u74 74) u94 94),Z2886,Z2886⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,Z4706,Z888,Z888⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5714,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2898 88),(R Z7143 u74 74),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z190 u84 84),Z3873,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5071 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2236 u108 108),(R Z5959 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3093 u52 52),(R (R Z7423 u30 30) u94 94),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4194 u84 84),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1407,(R Z5247 u84 84),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6551 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),(R (R (R (R Z7724 u30 30) u52 52) u94 94) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z693,Z4472,Z693,Z693⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5519,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2695 u84 84),(R Z6869 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,Z4764,Z972,Z972⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5745,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u113 Z2953 113),(R (R Z7227 u30 30) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3927,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1287,Z5125,Z1287,Z1287⟩,⟨Z2304,Z6079,Z2304,Z2304⟩,⟨(R Z3122 u108 108),(R (R Z7586 u30 30) u94 94),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z476,(R Z4246 u84 84),Z476,Z476⟩,⟨Z1465,(R Z5275 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6667,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3264,(R Z7763 u52 52),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z731 15),Z4524,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,Z5549,Z1814,Z1814⟩,⟨Z2750,(R Z6966 u108 108),Z2750,Z2750⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1057 86),Z4816,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2104 u42 42),Z5776,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u106 Z3001 106),(R Z7262 u52 52),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4012,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1323,Z5155,Z1323,Z1323⟩,⟨Z2347,(R Z6163 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3165 127),(R Z7647 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4358,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5307 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6747 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z752 79),Z4552,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1851 104),Z5582,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u102 Z2796 102),(R (R Z7028 u52 52) u108 108),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3572⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨(R Z1153 u24 24),Z4862,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5829,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u63 Z3037 63),(R (R Z7332 u30 30) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R Z5219 u84 84),Z1371,Z1371⟩,⟨(R u102 Z2383 102),(R (R Z6494 u30 30) u94 94),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,(R (R (R Z7694 u30 30) u52 52) u94 94),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),Z4418,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5456,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2619 u52 52),Z6828,(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3359⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4640,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1899 102),Z5653,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2846 127),(R (R Z7104 u52 52) u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z914 u84 84),Z4716,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z7167 u52 52) u74 74),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1248,Z5102,Z1248,Z1248⟩,⟨Z2241,(R (R Z5985 u30 30) u94 94),Z2241,Z2241⟩,⟨(R Z3097 u52 52),(R (R (R Z7441 u30 30) u52 52) u94 94),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4209 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u76 Z1423 76),(R Z5260 u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2475 u40 40),Z6571,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7728 u30 30) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4492,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1783,Z5532,Z1783,Z1783⟩,⟨(R Z2699 u84 84),(R Z6878 u52 52),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z993 u24 24) u52 52),(R Z4773 u84 84),(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨(R u104 Z2064 104),Z5749,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2965,(R Z7235 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u102 Z277 102),Z3959,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1296,Z5140,Z1296,Z1296⟩,⟨Z2316,(R Z6103 u74 74),Z2316,Z2316⟩,⟨(R u63 Z3126 63),Z7604,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4318,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1471 u30 30),(R Z5288 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6683 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3268 63),(R Z7787 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4534,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1820,Z5564,Z1820,Z1820⟩,⟨(R Z2775 u22 22),Z6980,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4823,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u106 Z2110 106),Z5781,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3005 106),(R Z7283 u108 108),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4032,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5179,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2358,Z6219,Z2358,Z2358⟩,⟨Z3182,Z7665,Z3182,Z3182⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4370,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5311 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R Z6761 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z760 15),Z4576,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1860,Z5586,Z1860,Z1860⟩,⟨Z2806,(R (R (R Z7042 u30 30) u74 74) u94 94),Z2806,Z2806⟩,Z3591⟩⟩,⟨⟨⟨Z153,Z3847,Z153,Z153⟩,⟨(R u88 Z1159 88),Z4866,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2189,Z5859,Z2189,Z2189⟩,⟨(R u127 Z3051 127),(R (R Z7345 u30 30) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z354,Z4158,Z354,Z354⟩,⟨Z1389,(R Z5225 u84 84),Z1389,Z1389⟩,⟨(R u106 Z2387 106),(R (R Z6519 u30 30) u94 94),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R Z3225 u94 94),(R (R Z7699 u30 30) u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4432,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6833 u30 30) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3378⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1923,Z5659,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R (R (R Z7118 u30 30) u74 74) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z924,Z4724,Z924,Z924⟩,⟨(R u104 Z2004 104),Z5731,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2921 49),(R Z7185 u52 52),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1264,Z5109,Z1264,Z1264⟩,⟨Z2259,(R Z6011 u108 108),Z2259,Z2259⟩,⟨Z3108,(R Z7479 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z426 1),(R Z4222 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u76 Z1430 76),(R Z5265 u84 84),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2479 u40 40),(R Z6591 u52 52),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),(R (R Z7732 u30 30) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4506,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1789,Z5538,Z1789,Z1789⟩,⟨(R u49 Z2719 49),(R Z6891 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3745,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R Z4780 u84 84),Z1037,Z1037⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5762,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2980,(R (R Z7244 u30 30) u94 94),Z2980,Z2980⟩⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,⟨Z1303,Z5145,Z1303,Z1303⟩,⟨Z2328,(R Z6131 u74 74),Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R Z7631 u52 52),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4330,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,(R Z5299 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R (R Z6720 u30 30) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3272 63),(R (R Z7809 u52 52) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4540,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5574,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z6987 u30 30) u94 94) u108 108),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4849,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u106 Z2116 106),Z5785,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u106 Z3010 106),(R Z7290 u52 52),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z317 15),Z4040,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1349,Z5188,Z1349,Z1349⟩,⟨(R u106 Z2375 106),Z6263,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,Z7683,Z3198,Z3198⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4380,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5421,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2572 113),(R Z6776 u52 52),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3320⟩,⟨⟨(R u15 Z767 15),Z4584,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,Z5606,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R (R Z7050 u52 52) u74 74),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3613⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3858,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1181,(R Z5060 u84 84),Z1181,Z1181⟩,⟨Z2197,Z5864,Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z7351 u30 30) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4170,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1394,(R Z5231 u84 84),Z1394,Z1394⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R Z6525 u30 30) u94 94),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R Z3229 u94 94),(R (R (R Z7707 u30 30) u94 94) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4450,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5469,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z6837 u30 30) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3394⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4682,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5667,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R (R Z7123 u30 30) u74 74) u94 94) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R Z4751 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2015,Z5741,Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z7217,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z249,Z3886,Z249,Z249⟩,⟨Z1282,Z5113,Z1282,Z1282⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6031 u74 74),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3118 u108 108),(R (R Z7578 u30 30) u94 94),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4240 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1439 76),(R Z5271 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2511 49),Z6615,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),(R Z7745 u52 52),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4516,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1799,Z5545,Z1799,Z1799⟩,⟨(R u113 Z2739 113),(R Z6912 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1048 u22 22),Z4799,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u104 Z2081 104),Z5766,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2991 u42 42),(R Z7252 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4005,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1311 u30 30),Z5151,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2342,(R (R Z6151 u74 74) u108 108),Z2342,Z2342⟩,⟨(R u127 Z3154 127),(R (R Z7639 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4346,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1497 u94 94),(R Z5303 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2539 113),(R Z6735 u74 74),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3292 127),(R Z7848 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z1845 104),Z5578,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6996 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z4855,Z1141,Z1141⟩,⟨(R u106 Z2168 106),Z5824,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u63 Z3025 63),Z7299,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4122 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z5192,Z1364,Z1364⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6335,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3203 u30 30),(R (R Z7689 u30 30) u94 94),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z620 15),Z4406,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1650 88),Z5428,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2593,Z6817,Z2593,Z2593⟩,Z3326⟩,⟨⟨(R u79 Z787 79),Z4632,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),Z5615,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),(R (R (R Z7096 u30 30) u74 74) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3617⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3862,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1216 88),(R Z5067 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2204,Z5869,Z2204,Z2204⟩,⟨Z3074,(R (R Z7389 u52 52) u108 108),Z3074,Z3074⟩⟩,⟨⟨(R u88 Z391 88),Z4180,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1399,(R Z5236 u84 84),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6535,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3235 63),(R (R (R Z7718 u30 30) u94 94) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z680,Z4460,Z680,Z680⟩,⟨(R (R Z1737 u38 38) u42 42),Z5510,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2681,Z6846,Z2681,Z2681⟩,Z3412⟩,⟨⟨Z864,Z4694,Z864,Z864⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5709,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u104 Z2891 104),(R (R (R Z7127 u30 30) u74 74) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z889 u22 22),Z4710,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1975 102),Z5715,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7144 u74 74),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z194,Z3874,Z194,Z194⟩,⟨Z1235,(R Z5072 u84 84),Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z5963,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3094,Z7426,Z3094,Z3094⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4198 u84 84),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1409,(R Z5255 u84 84),Z1409,Z1409⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6555,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3244 63),(R (R (R Z7725 u30 30) u94 94) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4474,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,Z5520,Z1765,Z1765⟩,⟨(R Z2696 u84 84),(R Z6871 u52 52),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3451⟩⟩,⟨⟨⟨Z35,Z3732,Z35,Z35⟩,⟨Z973,Z4765,Z973,Z973⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5746,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2955 113),Z7230,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3931,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1288,Z5126,Z1288,Z1288⟩,⟨Z2312,(R Z6081 u108 108),Z2312,Z2312⟩,⟨(R Z3123 u108 108),(R (R Z7587 u30 30) u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4248 u84 84),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1467,(R Z5276 u84 84),Z1467,Z1467⟩,⟨(R u113 Z2526 113),(R Z6675 u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),(R Z7766 u52 52),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4530,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,Z5550,Z1815,Z1815⟩,⟨Z2753,Z6969,Z2753,Z2753⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1058 86),Z4820,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2105 u42 42),Z5778,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3002,Z7264,Z3002,Z3002⟩⟩,⟨⟨Z300,Z4018,Z300,Z300⟩,⟨Z1329,Z5156,Z1329,Z1329⟩,⟨Z2348,Z6195,Z2348,Z2348⟩,⟨(R u127 Z3166 127),(R Z7649 u52 52),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4362,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5308 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),Z6751,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z753 79),Z4560,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1854,Z5583,Z1854,Z1854⟩,⟨(R u86 Z2797 86),(R Z7029 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R Z1154 u24 24),Z4863,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5853,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R u127 Z3045 127),(R Z7340 u52 52),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R Z5220 u84 84),Z1375,Z1375⟩,⟨Z2384,(R (R Z6495 u30 30) u94 94),Z2384,Z2384⟩,⟨Z3217,(R (R Z7695 u30 30) u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),Z4422,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6829 u30 30) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3372⟩,⟨⟨(R u79 Z793 79),Z4642,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1900 102),Z5655,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2847 127),(R Z7105 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4718,Z917,Z917⟩,⟨(R Z1999 u40 40),Z5728,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2914 49),(R (R Z7170 u52 52) u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1259,Z5104,Z1259,Z1259⟩,⟨Z2247,Z5991,Z2247,Z2247⟩,⟨Z3099,(R (R Z7442 u30 30) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z420 1),(R Z4210 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1424,(R Z5262 u84 84),Z1424,Z1424⟩,⟨(R Z2476 u40 40),(R Z6583 u108 108),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),(R (R Z7729 u30 30) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4494,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1786,Z5534,Z1786,Z1786⟩,⟨(R u49 Z2706 49),Z6880,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4774 u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5750,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨Z2969,(R (R Z7238 u30 30) u94 94),Z2969,Z2969⟩⟩,⟨⟨(R u86 Z281 86),Z3978,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1297,Z5142,Z1297,Z1297⟩,⟨Z2318,(R (R (R Z6125 u30 30) u74 74) u94 94),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7625 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4322,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1490,(R Z5289 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R Z6691 u52 52),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R (R Z7788 u52 52) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4535,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1822,Z5565,Z1822,Z1822⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6982 u30 30) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4824,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2112 106),Z5782,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3006,(R (R Z7284 u52 52) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5181,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2364,(R (R Z6250 u30 30) u94 94),Z2364,Z2364⟩,⟨Z3188,Z7676,Z3188,Z3188⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4374,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5312 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z6763,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3316⟩,⟨⟨(R u15 Z761 15),Z4577,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1863 104),Z5598,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2808 63),(R Z7043 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3594⟩⟩,⟨⟨⟨Z154,Z3848,Z154,Z154⟩,⟨(R u88 Z1161 88),Z4867,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2191,Z5860,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R (R (R Z7348 u30 30) u94 94) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z364,Z4160,Z364,Z364⟩,⟨Z1390,(R Z5227 u84 84),Z1390,Z1390⟩,⟨(R u102 Z2388 102),(R (R (R Z6521 u30 30) u52 52) u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3226 u94 94),(R (R (R Z7700 u30 30) u94 94) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4438,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R (R Z6834 u30 30) u94 94) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4676,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5660,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,(R (R (R Z7119 u30 30) u74 74) u94 94),Z2855,Z2855⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4726,Z935,Z935⟩,⟨(R u104 Z2006 104),Z5738,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2927 49),(R (R Z7191 u30 30) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,Z5110,Z1265,Z1265⟩,⟨(R Z2263 u42 42),Z6015,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3110,(R (R Z7480 u52 52) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R Z4224 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1432 76),(R Z5266 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2503 u108 108),Z6595,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3254 127),(R Z7736 u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4510,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1791,Z5539,Z1791,Z1791⟩,⟨(R u113 Z2727 113),(R (R Z6896 u74 74) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3746,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R Z4781 u84 84),Z1038,Z1038⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5763,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨Z2983,(R (R (R Z7245 u30 30) u52 52) u94 94),Z2983,Z2983⟩⟩,⟨⟨(R u86 Z285 86),Z3994,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1304,Z5146,Z1304,Z1304⟩,⟨Z2338,(R Z6135 u74 74),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R (R Z7633 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4332,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1494 u94 94),(R Z5300 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),Z6729,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7835 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4541,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1841 u40 40) u52 52),Z5575,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z2781,(R (R (R Z6989 u30 30) u52 52) u94 94),Z2781,Z2781⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3814,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4851,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2121,Z5786,Z2121,Z2121⟩,⟨Z3013,(R Z7291 u52 52),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z318 15),Z4044,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,Z5189,Z1355,Z1355⟩,⟨(R u102 Z2376 102),(R Z6275 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3199 u30 30),(R Z7685 u52 52),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4384,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R Z1629 u30 30),Z5423,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z6782 u30 30) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3321⟩,⟨⟨(R u15 Z768 15),Z4586,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1886,Z5612,Z1886,Z1886⟩,⟨(R u63 Z2820 63),(R (R (R Z7057 u30 30) u74 74) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3614⟩⟩,⟨⟨⟨Z164,Z3859,Z164,Z164⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5062 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z7352 u30 30) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4174,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1395,(R Z5232 u84 84),Z1395,Z1395⟩,⟨(R u106 Z2393 106),(R (R Z6527 u30 30) u94 94),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3232 63),(R (R Z7708 u30 30) u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z4454,Z669,Z669⟩,⟨(R (R Z1734 u38 38) u42 42),Z5470,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2636 113),(R (R Z6838 u30 30) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3395⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4688,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1957 102),Z5669,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z7124 u30 30) u74 74) u94 94),(R (R (R Z2884 u24 24) u40 40) u52 52),(R (R (R Z2884 u24 24) u40 40) u52 52)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z965 u84 84),Z4754,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2016,Z5742,Z2016,Z2016⟩,⟨(R u113 Z2946 113),Z7218,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z3895,Z258,Z258⟩,⟨Z1283,Z5114,Z1283,Z1283⟩,⟨Z2295,(R (R Z6059 u30 30) u94 94),Z2295,Z2295⟩,⟨Z3119,(R (R (R Z7583 u30 30) u94 94) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z452 65),(R Z4241 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1442 u84 84),(R Z5272 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2513 49),(R Z6619 u52 52),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3260 127),(R Z7759 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4521,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z5546,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R (R Z6921 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1051 86),Z4802,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2083,Z5767,Z2083,Z2083⟩,⟨Z2992,(R Z7254 u52 52),Z2992,Z2992⟩⟩,⟨⟨(R u86 Z290 86),Z4006,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1314 u30 30),Z5152,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2343,(R Z6155 u74 74),Z2343,Z2343⟩,⟨(R u127 Z3162 127),(R (R (R Z7640 u30 30) u52 52) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R Z5304 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R (R Z6737 u30 30) u74 74) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z749 79),Z4546,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1847,Z5579,Z1847,Z1847⟩,⟨(R u102 Z2793 102),Z6999,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z4856,Z1142,Z1142⟩,⟨(R u106 Z2170 106),Z5825,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3030 63),(R Z7304 u52 52),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4130,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5208 u84 84),Z1366,Z1366⟩,⟨(R u106 Z2380 106),(R (R Z6406 u30 30) u94 94),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3208,(R (R Z7691 u30 30) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z621 15),Z4409,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1655 u94 94),Z5429,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2594,(R (R Z6818 u30 30) u94 94),Z2594,Z2594⟩,Z3327⟩,⟨⟨(R u79 Z788 79),Z4634,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1894 u38 38),Z5616,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7097 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3864,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5068 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨Z3083,(R Z7392 u52 52),Z3083,Z3083⟩⟩,⟨⟨(R u104 Z392 104),Z4182,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1401,(R Z5237 u84 84),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6539,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3237 63),(R (R (R Z7720 u30 30) u52 52) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z682,Z4464,Z682,Z682⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5511,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2684,(R Z6851 u108 108),Z2684,Z2684⟩,Z3415⟩,⟨⟨Z878,Z4696,Z878,Z878⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5711,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2892 88),(R (R Z7132 u74 74) u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26702 ok26702)
