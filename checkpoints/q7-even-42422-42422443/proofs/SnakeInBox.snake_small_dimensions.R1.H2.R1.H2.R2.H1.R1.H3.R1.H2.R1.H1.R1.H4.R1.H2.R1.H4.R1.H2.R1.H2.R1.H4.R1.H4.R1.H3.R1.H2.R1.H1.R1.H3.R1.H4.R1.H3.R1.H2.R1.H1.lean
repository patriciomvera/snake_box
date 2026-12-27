import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s29463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539313) (lf 1044936275599491120) (lf 90117)) (node (lf 2214797329) (lf 131951596797976) (lf 2214797329) (lf 2214797329)) (node (lf 132505178595473) (lf 936853734980976648) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 7305676339897124077576) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624369291) (lf 927848736091652124) (lf 8707908135768241799218) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 95663954444328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16577650899) (lf 990873288056496148) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558077) (lf 7231790286609372577804) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 981897981551394894) (lf 7674755369545411149892) (lf 12013723795)) (node (lf 66524816023577) (lf 131953073193006) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450695200) (lf 1044957721042681906) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 1098959680723877908) (lf 3318163) (lf 3318163))) (node (node (lf 3959644171) (lf 9297996761853464100880) (lf 3959644171) (lf 3959644171)) (node (lf 98531217821735768159698950) (lf 8855401031261475225664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 1062972121162809418) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 7231952430489609371686) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1098986069003108400) (lf 1409392645)) (node (lf 1368103) (lf 85769960357916) (lf 1368103) (lf 1368103)) (node (lf 133605092925651) (lf 860278797688422412) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 801715504489578504) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3154255887) (lf 117660831105064) (lf 7674737348549831868472) (lf 3154255887)) (node (lf 62126769446929) (lf 1080966172666970152) (lf 62126769446929) (lf 62126769446929)) (node (lf 50033349713947) (lf 1098983323579875366) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609606910172) (lf 9002812825677532119052) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10268876947) (lf 131954482479200) (lf 8707908145663846449220) (lf 10268876947)) (node (lf 138001260109979) (lf 105565330604086) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852597349) (lf 122608700391484) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 909808493555843092) (lf 3326229) (lf 3326229))) (node (node (lf 33537319477269) (lf 79172891050000) (lf 33537319477269) (lf 33537319477269)) (node (lf 7047094341) (lf 14227865684) (lf 7047094341) (lf 7047094341)) (node (lf 16980517101) (lf 1044957723861254236) (lf 16980517101) (lf 16980517101)) (node (lf 3457353) (lf 8560280133385698639910) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 107212047712272) (lf 1098999263142838320) (lf 11208417415)) (node (lf 26940786663433) (lf 837755299040804892) (lf 26940786663433) (lf 26940786663433)) (node (lf 51132995624981) (lf 1004413776973873164) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 936823494652952584) (lf 16577781975) (lf 16577781975))) (node (node (lf 26939175854093) (lf 878307492667850806) (lf 9003074058645175894072) (lf 26939175854093)) (node (lf 16443187379) (lf 16912449576) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956382669815962) (lf 1099000916034355242) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 8560181039900245147660) (lf 2105535) (lf 2105535))) (node (node (lf 14429659287) (lf 7084252365015470014480) (lf 8560235120479169036368) (lf 14429659287)) (node (lf 516143) (lf 7600923351756606799930) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 1004413780731969604) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 8560181044298291658772) (lf 3309863) (lf 3309863))) (node (node (lf 8117288054694580748428) (lf 837753097467265048) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1695823) (lf 16912449656) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7305541231908302716936) (lf 16040911055) (lf 16040911055)) (node (lf 3359063) (lf 990885382684377130) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10201669766) (lf 878307490654584856) (lf 8560172053591711318066) (lf 10201669766)) (node (lf 11745452171) (lf 8043708243428550230044) (lf 11745452171) (lf 11745452171)) (node (lf 14832804037) (lf 122605479002132) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 9002902895471056437256) (lf 8255135803) (lf 8255135803))) (node (node (lf 114909770817673) (lf 1135014320964337722) (lf 1044949469739221052) (lf 114909770817673)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 138553297944788) (lf 122609640030256) (lf 138553297944788) (lf 138553297944788)) (node (lf 8658034801) (lf 7305676346494193844244) (lf 8658034801) (lf 8658034801))) (node (node (lf 10268893333) (lf 7895990169053459496976) (lf 10268893333) (lf 10268893333)) (node (lf 1597507) (lf 1135009369001230394) (lf 1597507) (lf 1597507)) (node (lf 8121032745) (lf 1099000917779185732) (lf 8121032745) (lf 8121032745)) (node (lf 3277107) (lf 9003056024455457079316) (lf 3277107) (lf 3277107))) (node (node (lf 1564833) (lf 819738703118647320) (lf 1564833) (lf 1564833)) (node (lf 8191291231262545068174) (lf 1004384089891045384) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192107217) (lf 8117233999950018412552) (lf 132507192107217) (lf 132507192107217)) (node (lf 3228003) (lf 9003056036550084984874) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548875) (lf 3309941) (lf 114354578489392) (lf 548875)) (node (lf 6509830161) (lf 83570937561112) (lf 6509830161) (lf 6509830161)) (node (lf 131955422773392) (lf 990866691188293640) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880275) (lf 9002776794681489833992) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 981891931620196380) (lf 936849882932019256) (lf 15944059559941)) (node (lf 1071961176664260774) (lf 837769590141796392) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16577650839) (lf 1062972117538930708) (lf 16577650839) (lf 16577650839)) (node (lf 68726792364093) (lf 8559955859918876213260) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 1135020368882270286) (lf 7748569367438147846212) (lf 14161436819)) (node (lf 106115288719513) (lf 927837188803641390) (lf 106115288719513) (lf 106115288719513)) (node (lf 942181) (lf 882810542673657912) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 7674647256766074994708) (lf 3244301) (lf 3244301))) (node (node (lf 10537361547) (lf 8855301925681393827856) (lf 10537361547) (lf 10537361547)) (node (lf 127008023044231) (lf 105561170116672) (lf 127008023044231) (lf 127008023044231)) (node (lf 15772246187) (lf 990906280049344592) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 882796790993616934) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3506559) (lf 936859778536783920) (lf 1006706695)) (node (lf 56628540137479) (lf 95667980976156) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605361377491) (lf 105012756086796) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549845) (lf 8560090965708674318344) (lf 16980549845) (lf 16980549845))) (node (node (lf 9731956875) (lf 131954482479144) (lf 7748569360841078079544) (lf 9731956875)) (node (lf 1466419) (lf 927847081589604392) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 860288695306485802) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056879) (lf 882782497342455820) (lf 1056879) (lf 1056879))) (node (node (lf 117108525703317) (lf 1135039060579942512) (lf 8117504250012521594950) (lf 117108525703317)) (node (lf 1126004372998013082) (lf 864791192066850870) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 120952655151164) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 7305793440084505690132) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569869) (lf 1134986279257047056) (lf 51131384569869) (lf 51131384569869)) (node (lf 1477237857751449608) (lf 119861129461846) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7584211047) (lf 1062977070374420584) (lf 7584211047) (lf 7584211047)) (node (lf 3342667) (lf 93462515286058) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 927848735286345744) (lf 9002839868166017318962) (lf 1122313)) (node (lf 57727112241161) (lf 7600923335263932383260) (lf 57727112241161) (lf 57727112241161)) (node (lf 64327672045637) (lf 990868890211549196) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 1098953083654209544) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44533509398541) (lf 981891933365026870) (lf 945863679390810172) (lf 44533509398541)) (node (lf 1515669) (lf 116554675683368) (lf 1515669) (lf 1515669)) (node (lf 53332555816989) (lf 12818284592) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 9002956940865608237068) (lf 2056383) (lf 2056383))) (node (node (lf 14429642887) (lf 783705503087001616) (lf 9003002015344788996178) (lf 14429642887)) (node (lf 1564847) (lf 864793391090106426) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8560199058696801173524) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489035404) (lf 1080947480969150488) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 43435743043599) (lf 1135023662652194900) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 8117197971152999383048) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 7748515309948968140842) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2885787659) (lf 927848735823216664) (lf 7674737345251296985138) (lf 2885787659)) (node (lf 1053944579064422538) (lf 1080949679992864796) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14295802005) (lf 81368088805396) (lf 14295802005) (lf 14295802005)) (node (lf 16980598971) (lf 8560226073697495678984) (lf 16980598971) (lf 16980598971))) (node (node (lf 936836693155233928) (lf 107215269593152) (lf 1098993765584617532) (lf 936836693155233928)) (node (lf 9076653869361651925142) (lf 7896044228741662457902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763703452) (lf 129755190755376) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8657969217) (lf 8117333085738890510356) (lf 8657969217) (lf 8657969217))) (node (node (lf 88520954912905) (lf 9297942718657935556624) (lf 88520954912905) (lf 88520954912905)) (node (lf 680003) (lf 119859653066816) (lf 680003) (lf 680003)) (node (lf 16108036326) (lf 1004418178912763974) (lf 16108036326) (lf 16108036326)) (node (lf 3424567) (lf 91263492030502) (lf 3424567) (lf 3424567))) (node (node (lf 1564827) (lf 837753101628162072) (lf 1564827) (lf 1564827)) (node (lf 1712209) (lf 1004400582565707784) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 747672308155727880) (lf 141303419347153) (lf 141303419347153)) (node (lf 3178857) (lf 891810587452260400) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 134148203708464) (lf 1597575)) (node (lf 12953329821) (lf 783712100156768284) (lf 12953329821) (lf 12953329821)) (node (lf 50033618231379) (lf 1062954524547579912) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 882780298319101960) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094170578948) (lf 1135014318951071772) (lf 1098979471933276216) (lf 1206980094170578948)) (node (lf 26941189333009) (lf 963870381587218472) (lf 26941189333009) (lf 26941189333009)) (node (lf 1753300) (lf 860285396503117862) (lf 1753300) (lf 1753300)) (node (lf 114852675792886373586534460) (lf 828739301008605196) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46731190542357) (lf 117660831187030) (lf 9002947964452679057476) (lf 46731190542357)) (node (lf 33539064487979) (lf 95665565466670) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 909832140437930040) (lf 1925351) (lf 1925351)) (node (lf 3375377) (lf 9002812830075578630164) (lf 3375377) (lf 3375377))) (node (node (lf 14698111123) (lf 116557896908816) (lf 14698111123) (lf 14698111123)) (node (lf 1035945575395639430) (lf 1135012667536113728) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 1099000918584492112) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 7305793449980110340134) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4764917767) (lf 107214061027363) (lf 1044949469739221040) (lf 4764917767)) (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056162730178) (lf 1004403881369075724) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147495) (lf 7231952413996934955016) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 878304193596047406) (lf 9002947957855609290808) (lf 11745222795)) (node (lf 12282388627) (lf 1080969471201902632) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 1004411579963850794) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 7305793435686459179020) (lf 974959) (lf 974959))) (node (node (lf 1237015) (lf 6420151563962208682000) (lf 9002956972751445442630) (lf 1237015)) (node (lf 68723570860061) (lf 12214599734) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 129755190755388) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8117450179329202356244) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 7084252369413516525592) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175328519691862294538) (lf 14630518874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449927727) (lf 1099008064269221996) (lf 7449927727) (lf 7449927727)) (node (lf 3211601) (lf 1044928579018031146) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2751537157) (lf 1080971122617221136) (lf 1044932977064640562) (lf 2751537157)) (node (lf 57728185999369) (lf 864776898415689756) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832804051) (lf 1062972117002059788) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 7748515291257270468616) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 82209907429036952849072140) (lf 1135014320695902262) (lf 1098986069003108412) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 131948912312360) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 122608700391472) (lf 53332555767837) (lf 53332555767837)) (node (lf 1958111) (lf 747678905225494548) (lf 1958111) (lf 1958111))) (node (node (lf 31337759301653) (lf 9664004112) (lf 31337759301653) (lf 31337759301653)) (node (lf 96718788228421268288241696) (lf 12483035194) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1044942872669577284) (lf 1908841) (lf 1908841)) (node (lf 3309867) (lf 8707800032884510294036) (lf 3309867) (lf 3309867))) (node (node (lf 221207) (lf 7084333434206809341976) (lf 221207) (lf 221207)) (node (lf 114912858300559) (lf 1135039055815114848) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722499121) (lf 666607514862911496) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375457) (lf 9002893906963499352106) (lf 3375457) (lf 3375457)))) (node (node (node (lf 5033385995) (lf 1080971123154092056) (lf 8560199075189475590194) (lf 5033385995)) (node (lf 1941645) (lf 9298239962830412316700) (lf 1941645) (lf 1941645)) (node (lf 134704470204565) (lf 882786897200971796) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846250171) (lf 8560280116893024223240) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812111379) (lf 14631329882) (lf 1099005860212703292) (lf 1812111379)) (node (lf 35737953558569) (lf 7822284274044454305838) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 860288695843356722) (lf 778331) (lf 778331)) (node (lf 17248952513) (lf 828743699055116308) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715631349897) (lf 7896026197850478526480) (lf 101715631349897) (lf 101715631349897)) (node (lf 1728707) (lf 138551351017536) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1044943972181205062) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 945847186716229670) (lf 3391803) (lf 3391803))) (node (node (lf 1564815) (lf 8855301930079440338968) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 74773166522376) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587536) (lf 7674593206973476683784) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3260781) (lf 1098976173398310960) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 106662426919046) (lf 3219847) (lf 945863679390810160) (lf 106662426919046)) (node (lf 864779649611399312) (lf 10469310492) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 102158438002440724053245970) (lf 1098953083654496264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867109) (lf 990866690986606600) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 107215269134376) (lf 8117450199120411656248) (lf 10537246859)) (node (lf 62125695688721) (lf 1135007169977434152) (lf 62125695688721) (lf 62125695688721)) (node (lf 1736856) (lf 1004410480183771174) (lf 1736856) (lf 1736856)) (node (lf 139104664527069) (lf 990868890009862156) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10182981044251920580612) (lf 119859854442586) (lf 9002956971651933814852) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1062954527768805432) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 8560117993903508357140) (lf 3178773) (lf 3178773))) (node (node (lf 8043618171440365453450) (lf 131951059927056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4765294601) (lf 131955220676686) (lf 4765294601) (lf 4765294601)) (node (lf 1639378441399517284) (lf 1044957723190165586) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3162439) (lf 9002902911963730853926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 117660831105059) (lf 1044950569250865200) (lf 11208302727)) (node (lf 126455515504774) (lf 819740900531290140) (lf 126455515504774) (lf 126455515504774)) (node (lf 8929206034056095482002) (lf 882810539720867852) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 8560117987306438590472) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 1080971124630487086) (lf 8707854095871248138296) (lf 13892968591)) (node (lf 133602945163411) (lf 14227767336) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 1044957720505810986) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 8117450174931155845132) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 684626316250775568) (lf 9003056051943247773766) (lf 5838921751)) (node (lf 1423205656265465884) (lf 1080963973644025910) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7986798663) (lf 891820491177246788) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 7453376399873705295892) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682645) (lf 702645112806801432) (lf 121506840682645) (lf 121506840682645)) (node (lf 981897982089117834) (lf 983136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194319) (lf 6567671468958578475016) (lf 16175194319) (lf 16175194319)) (node (lf 3227987) (lf 8560090984400371990570) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2751668233) (lf 107212584583192) (lf 7453367409167124955186) (lf 2751668233)) (node (lf 10994736881380318601250) (lf 10469769244) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 134705007206611) (lf 1004393986301149204) (lf 134705007206611) (lf 134705007206611)) (node (lf 2056315) (lf 9002893888271801679880) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059465) (lf 981891933633462330) (lf 1062958370958917692) (lf 114908697059465)) (node (lf 93696104730989123407757334) (lf 1135039055815114792) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053766869) (lf 122609103093808) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 9002758786880050085908) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428896601853558792) (lf 79172890591248) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140750441922744) (lf 1080966172667281466) (lf 140750441922744) (lf 140750441922744)) (node (lf 7047258153) (lf 1062957271447494724) (lf 7047258153) (lf 7047258153)) (node (lf 3244337) (lf 9002956945263654748180) (lf 3244337) (lf 3244337))) (node (node (lf 86441664369572614215221262) (lf 7084369463003828371480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813078204559) (lf 107764958093380) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991998988336) (lf 7305577260705321746440) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3490145) (lf 8560226092389193351210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13624254603) (lf 878297595318222876) (lf 9002956961756329164850) (lf 13624254603)) (node (lf 26941189349391) (lf 864786790262095912) (lf 26941189349391) (lf 26941189349391)) (node (lf 47834326425623) (lf 1004413777510744084) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 9003074032256896827400) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 983107) (lf 8117459212916736180292) (lf 10134659219)) (node (lf 66524279136297) (lf 9298023799943902789678) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827031) (lf 882803389875388466) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 936830091722620948) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 102264245534736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14228693186) (lf 954868680561950784) (lf 14228693186) (lf 14228693186)) (node (lf 16040960235) (lf 1099000917913403462) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 7231925408891845099558) (lf 3178813) (lf 3178813))) (node (node (lf 2214830105) (lf 116558433779736) (lf 2214830105) (lf 2214830105)) (node (lf 6510223377) (lf 1004410478170505224) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 765686706665242632) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 909828284765110320) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3178869) (lf 1062950674377408560) (lf 155653)) (node (lf 4362346521) (lf 10201530392) (lf 4362346521) (lf 4362346521)) (node (lf 16107839694) (lf 1004417075240370184) (lf 16107839694) (lf 16107839694)) (node (lf 16577896691) (lf 7674611221371986198536) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624500363) (lf 954870333855924252) (lf 9003056040948131495986) (lf 13624500363)) (node (lf 91277957943850287122169870) (lf 1080959575597105192) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134423) (lf 1004423673115541524) (lf 14430134423) (lf 14430134423)) (node (lf 68727329366109) (lf 7453151215494289850380) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 113262784675918) (lf 8560199085085080240196) (lf 14161207443)) (node (lf 66524279021593) (lf 11677925422) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095471648) (lf 1062972119552196658) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326211) (lf 7231925398996240449556) (lf 3326211) (lf 3326211))) (node (node (lf 6107127819) (lf 105562780467216) (lf 6107127819) (lf 6107127819)) (node (lf 127008023109831) (lf 9298122889031309770816) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 7674674288259443916838) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 936857579513495600) (lf 4630618117)) (node (lf 30239724216359) (lf 1134992876326158364) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211795902611) (lf 1004393985764278284) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 7231925392399170682888) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5301739535) (lf 119859854393384) (lf 8560181064089500958776) (lf 5301739535)) (node (lf 11216124835161333678120) (lf 102262634922024) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 104576584825608357357961242) (lf 105014769352746) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1139548161054703836) (lf 7231952416195958210572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 117108257235091) (lf 13087211616) (lf 9003056050843736145988) (lf 117108257235091)) (node (lf 855786745484361882) (lf 7822284278442500816950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258181) (lf 115461539381308) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 945837291111677972) (lf 3375385) (lf 3375385))) (node (node (lf 33537050976269) (lf 1134986279256850448) (lf 33537050976269) (lf 33537050976269)) (node (lf 5436383241) (lf 131955623329876) (lf 5436383241) (lf 5436383241)) (node (lf 138554573168874) (lf 1062972122370768988) (lf 138554573168874) (lf 138554573168874)) (node (lf 3162443) (lf 8707908129171172032550) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 878297594512916496) (lf 1062977062656868400) (lf 13355901063)) (node (lf 57727649128487) (lf 8855274910680699322396) (lf 57727649128487) (lf 57727649128487)) (node (lf 64327135158341) (lf 945860934504169484) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 990866690986704904) (lf 16577781943) (lf 16577781943))) (node (node (lf 44531361898509) (lf 13087719478) (lf 891820483057057852) (lf 44531361898509)) (node (lf 1466517) (lf 113256140750888) (lf 1466517) (lf 1466517)) (node (lf 1810525) (lf 105015306240048) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439))) (node (node (lf 12282159251) (lf 85771570872336) (lf 9002956978249003581520) (lf 12282159251)) (node (lf 1581247) (lf 7896071256936496496698) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 1004417079266902084) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 8707754996888236507156) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084564) (lf 864774695634141208) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535523139655) (lf 963886874932985940) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 7453115184498247565320) (lf 16040911023) (lf 16040911023)) (node (lf 3408215) (lf 7305793452179133595690) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10201727113) (lf 10200834072) (lf 8707746006181656166450) (lf 10201727113)) (node (lf 15772016811) (lf 8043735265026314502172) (lf 15772016811) (lf 15772016811)) (node (lf 16443482325) (lf 860285395295158292) (lf 16443482325) (lf 16443482325)) (node (lf 16980599027) (lf 8707773004689676255240) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 12885426211) (lf 1062963868517138492) (lf 720655664502898824)) (node (lf 135801968418983) (lf 819750797746552878) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510666338460) (lf 120959097602096) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658034785) (lf 7453250299084138692628) (lf 8658034785) (lf 8658034785))) (node (node (lf 101715094462601) (lf 783705506442493968) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 113262583201856) (lf 565315) (lf 565315)) (node (lf 108807751488355205487820840) (lf 1004413780866187334) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309875) (lf 8707628905994274553894) (lf 3309875) (lf 3309875))) (node (node (lf 1826977) (lf 9297978751853001097240) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297806) (lf 860278797419986952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192074449) (lf 8559955857719852957704) (lf 132507192074449) (lf 132507192074449)) (node (lf 3260771) (lf 828760191729549360) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 120952453562416) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 1080947481506611224) (lf 6510092321) (lf 6510092321)) (node (lf 131955422773392) (lf 1004423672310235144) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577880243) (lf 801715503818473480) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887580933094851559428) (lf 107212853477404) (lf 990893079265771576) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 864791188308672552) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804116164807) (lf 1099000914557960212) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658419804) (lf 9002677717688710758412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 116561319559252) (lf 8117504248913009967172) (lf 7748434236364146507923)) (node (lf 12953526425) (lf 8855392014166615818286) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 882806688410271800) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 7748434233061047418900) (lf 3260685) (lf 3260685))) (node (node (lf 12550643867) (lf 864770301345923088) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442498) (lf 1135012667535917120) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 990906273606893648) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522881) (lf 891803990382575654) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 1098989367538040880) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 7822203199355556839452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953375891) (lf 122604942131212) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754132) (lf 8707664918298619166728) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 9731956871) (lf 13087211560) (lf 8117504242315940200504) (lf 9731956871)) (node (lf 11289920813158002606098) (lf 954868679756480552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 121510733439131) (lf 105014769451050) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056863) (lf 891789696731414540) (lf 1056863) (lf 1056863))) (node (node (lf 14295441557) (lf 138551552344184) (lf 8560226107782356140102) (lf 14295441557)) (node (lf 9224227823600260169882) (lf 9298023804341949300790) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 122610311200828) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 7453367392674450538516) (lf 3391773) (lf 3391773))) (node (node (lf 85837127537679366701088780) (lf 702645107438092312) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663051) (lf 14362083414) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 1099005865245966440) (lf 7584211023) (lf 7584211023)) (node (lf 3359055) (lf 882798990016774186) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271623) (lf 963877532305375248) (lf 882803388063383602) (lf 13745036271623)) (node (lf 31339370061833) (lf 7896071240443822080028) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995510293) (lf 1004423672578670604) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 7305793433487435923464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940249612297) (lf 107214598307894) (lf 990899676335603772) (lf 26940249612297)) (node (lf 2007225) (lf 1080980466318344232) (lf 2007225) (lf 2007225)) (node (lf 51133398294557) (lf 14965768240) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 8560280119092047478796) (lf 2023663) (lf 2023663))) (node (node (lf 14429905047) (lf 819734300642836496) (lf 9003056058540317540434) (lf 14429905047)) (node (lf 1581121) (lf 9298023806540972556346) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 990899676537126980) (lf 16577781927) (lf 16577781927)) (node (lf 3195179) (lf 7748569341049868779540) (lf 3195179) (lf 3195179))) (node (node (lf 270359) (lf 83570937102360) (lf 270359) (lf 270359)) (node (lf 100949364644900102929465358) (lf 1080983764853325914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084186217) (lf 8559919828922833928200) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440987) (lf 8117450191423830261802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 5033271307) (lf 963877532842246168) (lf 8560181060790966075442) (lf 5033271307)) (node (lf 1400973) (lf 85769960816668) (lf 1400973) (lf 1400973)) (node (lf 16443416725) (lf 105013293056020) (lf 16443416725) (lf 16443416725)) (node (lf 16846315739) (lf 8707800026287440527368) (lf 16846315739) (lf 16846315739))) (node (node (lf 936836693155217544) (lf 13826023502) (lf 1044956066809086012) (lf 936836693155217544)) (node (lf 9076653869361651826838) (lf 8855274920576303972398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297895580) (lf 129757338239024) (lf 138553297895580) (lf 138553297895580)) (node (lf 8657838145) (lf 8560054943508725055508) (lf 8657838145) (lf 8657838145))) (node (node (lf 10805780629) (lf 6863008529720864587792) (lf 10805780629) (lf 10805780629)) (node (lf 1614019) (lf 12885688384) (lf 1614019) (lf 1614019)) (node (lf 1908966) (lf 990900782491205702) (lf 1908966) (lf 1908966)) (node (lf 3506487) (lf 882796790993518630) (lf 3506487) (lf 3506487))) (node (node (lf 1826971) (lf 9297996766251510611992) (lf 1826971) (lf 1826971)) (node (lf 6510223439) (lf 860288693024784392) (lf 6510223439) (lf 6510223439)) (node (lf 141303419314385) (lf 6789149491433807593480) (lf 141303419314385) (lf 141303419314385)) (node (lf 3260777) (lf 936846584397054000) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1204363) (lf 3506553) (lf 891820483057057840) (lf 1204363)) (node (lf 10805780625) (lf 819740897712603164) (lf 10805780625) (lf 10805780625)) (node (lf 63228026216531) (lf 1062972116733624328) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 891787497708060680) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1206980094371930116) (lf 107214061027368) (lf 7305793459875714990136) (lf 1206980094371930116)) (node (lf 62125695688745) (lf 100062001020968) (lf 62125695688745) (lf 62125695688745)) (node (lf 14363033752) (lf 860288695038050342) (lf 14363033752) (lf 14363033752)) (node (lf 139105067180253) (lf 76969840869388) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182728842672787832836) (lf 1080981571400237142) (lf 8117513256112264724548) (lf 10182728842672787832836)) (node (lf 67624059232307) (lf 1080959576134516782) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 945860937456959544) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 7231952420594004721684) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 117657408552976) (lf 12550627467) (lf 12550627467)) (node (lf 8486466157489704943750) (lf 116562057658446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314408036) (lf 990907373118521426) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 7748515307749944885286) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4765048839) (lf 107214597963811) (lf 1062963868517138480) (lf 4765048839)) (node (lf 127005875298439) (lf 9297942725255005323292) (lf 127005875298439) (lf 127005875298439)) (node (lf 8043744303020015894674) (lf 105012756185100) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147479) (lf 7305739390291907379208) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 13087653934) (lf 8560235107285029503032) (lf 13892706443)) (node (lf 16308953267) (lf 105561169854504) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 945860936517435434) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 7453367388276404027404) (lf 974943) (lf 974943))) (node (node (lf 3691192343) (lf 6715299469142098378768) (lf 8560280150977884684358) (lf 3691192343)) (node (lf 68723839311901) (lf 131953610063926) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047274535) (lf 129757338239036) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 8560172037099036901396) (lf 3359007) (lf 3359007))) (node (node (lf 121506572230805) (lf 85772107743256) (lf 121506572230805) (lf 121506572230805)) (node (lf 129207314800843) (lf 131956025983066) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1099008066416705644) (lf 7449731119) (lf 7449731119)) (node (lf 3244369) (lf 1098971775351783466) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666230281) (lf 107212048367632) (lf 1062947375842558002) (lf 22541666230281)) (node (lf 89464347826477860678582280) (lf 9298023790048298139676) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14295916741) (lf 1098983321835044876) (lf 14295916741) (lf 14295916741)) (node (lf 13872496543863466164280) (lf 8117450172732132589576) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 82209907429036952849072136) (lf 13087752250) (lf 936857579513495612) (lf 82209907429036952849072136)) (node (lf 31339772796967) (lf 8053850152) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 108864469516336) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 6567788569145960087572) (lf 1958079) (lf 1958079))) (node (node (lf 18143619751945) (lf 954842291477217296) (lf 18143619751945) (lf 18143619751945)) (node (lf 96718788228421268288176160) (lf 131953878499386) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66528037642343) (lf 1044957722250641476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 9002947938064399990804) (lf 3326251) (lf 3326251))) (node (node (lf 221199) (lf 95667712540696) (lf 221199) (lf 221199)) (node (lf 131405666967751) (lf 138546787582048) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 6567707497755597504520) (lf 62129454063665) (lf 62129454063665)) (node (lf 3408225) (lf 8560181056392919564330) (lf 3408225) (lf 3408225)))) (node (node (node (lf 5033517067) (lf 107212585238552) (lf 9002920932959310135346) (lf 5033517067)) (node (lf 15839084684) (lf 1134992876326813724) (lf 15839084684) (lf 15839084684)) (node (lf 9003002017000365523092) (lf 1004410478975811604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846119099) (lf 9003001974662858768392) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422724115) (lf 1597536) (lf 7453376426261984362564) (lf 3422724115)) (node (lf 35737953558553) (lf 864786792409727022) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 1004403883919212594) (lf 778327) (lf 778327)) (node (lf 141304157569216) (lf 81367887380500) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 10805780617) (lf 819734303461523472) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 927847082797678656) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1044957722384859206) (lf 7315742795) (lf 7315742795)) (node (lf 3440955) (lf 990883183661023270) (lf 3440955) (lf 3440955))) (node (node (lf 1826959) (lf 864774699392434200) (lf 1826959) (lf 1826959)) (node (lf 53331750412305) (lf 122604673794056) (lf 53331750412305) (lf 53331750412305)) (node (lf 1153054011731837136) (lf 8117315064743311228936) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3309933) (lf 101159096746032) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 990899676335603760) (lf 872488965)) (node (lf 319523) (lf 954848888546983964) (lf 319523) (lf 319523)) (node (lf 102158438020455122562727954) (lf 1099000913752653832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 1044909887320358920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537279629) (lf 1597480) (lf 8560172056890246201400) (lf 10537279629)) (node (lf 35737416572945) (lf 864793387331960872) (lf 35737416572945) (lf 35737416572945)) (node (lf 1794139) (lf 1004423674323501094) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131228) (lf 1044912086343614476) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10182981046450943836164) (lf 1080983770423492698) (lf 8560280149878373056580) (lf 10182981046450943836164)) (node (lf 94905178124558541550600218) (lf 8855274924974350483510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1098983324787834936) (lf 1990851) (lf 1990851)) (node (lf 3227925) (lf 9002839851673342902292) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 9664659472) (lf 1286173) (lf 1286173)) (node (lf 7047094343) (lf 138552290541646) (lf 7047094343) (lf 7047094343)) (node (lf 1639378441600868452) (lf 1062972121699680338) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 8117504232420335550502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 13087211555) (lf 1098993765584617520) (lf 13355786375)) (node (lf 126456052375686) (lf 819740902141902876) (lf 126456052375686) (lf 126456052375686)) (node (lf 1744981) (lf 882782499154460684) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 8707691939896383438856) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 107214061633582) (lf 9003002001051137835064) (lf 7600842263877932630150)) (node (lf 1089973376620322962) (lf 786472) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8191345281055680184474) (lf 1062954526829281322) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 8560172032700990390284) (lf 2105591) (lf 2105591))) (node (node (lf 10268893331) (lf 702640709391581200) (lf 9003074066341757288518) (lf 10268893331)) (node (lf 532543) (lf 100063611977782) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 891820484734795844) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 7674737328758622568468) (lf 3162407) (lf 3162407))) (node (node (lf 121506840682637) (lf 9297861658262689251352) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053955576127045770) (lf 16912449632) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194287) (lf 6789032397843495747592) (lf 16175194287) (lf 16175194287)) (node (lf 3277139) (lf 9002812842170206535722) (lf 3277139) (lf 3277139)))) (node (node (node (lf 84122371432583) (lf 878297595049787416) (lf 7674728338052042227762) (lf 84122371432583)) (node (lf 10994736874783047434250) (lf 131951865233436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785941) (lf 860280997248581652) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615731) (lf 7674737322161552801800) (lf 8389615731) (lf 8389615731))) (node (node (lf 88520417976457) (lf 107214866743354) (lf 1098987168514752572) (lf 88520417976457)) (node (lf 101717107957927) (lf 138546787581992) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733455517) (lf 114362027737136) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 765693303735009300) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345598984) (lf 1134986279256391696) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1153027620231119008) (lf 102262635233338) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098345) (lf 1062972120760156228) (lf 8121098345) (lf 8121098345)) (node (lf 3162419) (lf 8560280123490093989908) (lf 3162419) (lf 3162419))) (node (node (lf 1319067) (lf 100065759117336) (lf 1319067) (lf 1319067)) (node (lf 131405532717199) (lf 115461539487826) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991730552880) (lf 7453151213295266594824) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3514795) (lf 9002956957358282653738) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11476787339) (lf 878301993364799516) (lf 8560280139982768406578) (lf 11476787339)) (node (lf 61026184060967) (lf 11677319208) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248672278) (lf 1004417076045676564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727732084797) (lf 6272559594774731063308) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 1597560) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 945837291111579668) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 837748701971038224) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 8855392024062220468288) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 1004418179181199434) (lf 16846266603) (lf 16846266603)) (node (lf 3244349) (lf 7305712385186817523750) (lf 3244349) (lf 3244349))) (node (node (lf 2214830097) (lf 117657945423896) (lf 2214830097) (lf 2214830097)) (node (lf 7583965201) (lf 891817738707189768) (lf 7583965201) (lf 7583965201)) (node (lf 7852679251) (lf 6567806576947399835656) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 936849882931986480) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3228021) (lf 1098979471933243440) (lf 90119)) (node (lf 6509830169) (lf 138548666662936) (lf 6509830169) (lf 6509830169)) (node (lf 14027440272) (lf 1004418174752014344) (lf 14027440272) (lf 14027440272)) (node (lf 16846332147) (lf 8560054936911655288840) (lf 16846332147) (lf 16846332147))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 95665565057064) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16577650887) (lf 1044916484390510612) (lf 16577650887) (lf 16577650887)) (node (lf 68727329366077) (lf 7748299120674179547148) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 1080977173353726030) (lf 8707773037675025088580) (lf 12013756563)) (node (lf 12953526455) (lf 138550143057966) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450596896) (lf 1098983324385181746) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3350935) (lf 7305712375291212873748) (lf 3350935) (lf 3350935))) (node (node (lf 6107389979) (lf 7896071233846752313360) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 9298140903429819285568) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1004418179583852624) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 8117396146029278461990) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 1044943972181000240) (lf 4630683653)) (node (lf 30239724199943) (lf 6862972507520915324956) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605361361107) (lf 860280996711710732) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 7674647250169005228040) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154239495) (lf 6442778659) (lf 7674755362948341383224) (lf 3154239495)) (node (lf 11216124826914795094032) (lf 1135009369000722472) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 104576584825608357357895706) (lf 122606955397162) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204256988) (lf 7674674273965792755724) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 10537312403) (lf 138551552344160) (lf 9003074065242245660740) (lf 10537312403)) (node (lf 1126004372998078634) (lf 864791190456238134) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 122609640030268) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 990873288056471572) (lf 3424537) (lf 3424537))) (node (node (lf 51129237020685) (lf 1080943083460100112) (lf 51129237020685) (lf 51129237020685)) (node (lf 7046995977) (lf 14228062292) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 1099000919389798492) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 9003056034351061729318) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 878301992559493136) (lf 1099005860212703280) (lf 13356032135)) (node (lf 31338833174537) (lf 837755300651417628) (lf 31338833174537) (lf 31338833174537)) (node (lf 46734814781461) (lf 945832893937762316) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1044909887320457224) (lf 16577650871) (lf 16577650871))) (node (node (lf 26939175837705) (lf 927848737836482614) (lf 909834881834975292) (lf 26939175837705)) (node (lf 2007219) (lf 1080977167783411752) (lf 2007219) (lf 2007219)) (node (lf 53332555817045) (lf 122607492284464) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056431) (lf 8560226075896518934540) (lf 2056431) (lf 2056431))) (node (node (lf 14429642899) (lf 8855139796094808195088) (lf 8707908152260916215888) (lf 14429642899)) (node (lf 1564859) (lf 864793389479493690) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 945863686705791044) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 9002902902068126203924) (lf 3424553) (lf 3424553))) (node (node (lf 990879889489084556) (lf 10200875032) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 61028331806791) (lf 981901275053113428) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040714415) (lf 7674476113383164837896) (lf 16040714415) (lf 16040714415)) (node (lf 3424599) (lf 7453367404769078444074) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1138699) (lf 10201096216) (lf 9002893911361545863218) (lf 1138699)) (node (lf 12550758539) (lf 9298113862040845713436) (lf 12550758539) (lf 12550758539)) (node (lf 14832803989) (lf 1004400583371014164) (lf 14832803989) (lf 14832803989)) (node (lf 16980599019) (lf 9002920909869565952008) (lf 16980599019) (lf 16980599019))) (node (node (lf 936828446616682632) (lf 12885450816) (lf 990907372917112892) (lf 936828446616682632)) (node (lf 7010591510958326464662) (lf 7084387489496965791790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763703452) (lf 122610311200816) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034753) (lf 7674611227969055965204) (lf 8658034753) (lf 8658034753))) (node (node (lf 10268893321) (lf 8855220860888101011472) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 16108036326) (lf 936857586962661446) (lf 16108036326) (lf 16108036326)) (node (lf 3326259) (lf 801731996492890150) (lf 3326259) (lf 3326259))) (node (node (lf 1269911) (lf 7084387477402337886232) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125265038) (lf 105012487651336) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419347177) (lf 8707529810309797806088) (lf 141303419347177) (lf 141303419347177)) (node (lf 3309923) (lf 97860561813552) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 127550328635440) (lf 1138823)) (node (lf 10805813401) (lf 9298239960631389061144) (lf 10805813401) (lf 10805813401)) (node (lf 16107839632) (lf 1044940126038065160) (lf 16107839632) (lf 16107839632)) (node (lf 16846315731) (lf 828737101985349640) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887580933094851559428) (lf 1080971123422527516) (lf 1044936275599523896) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 12214255656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 860280998456541222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 7231871351402665394188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1220629) (lf 1080980471888609364) (lf 8560226106682844512324) (lf 1220629)) (node (lf 105565532897432) (lf 9298140893534214635566) (lf 105565532897432) (lf 105565532897432)) (node (lf 942187) (lf 1004410481391730744) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 8117369114535909539860) (lf 3293453) (lf 3293453))) (node (node (lf 14698127515) (lf 9298023783451228373008) (lf 14698127515) (lf 14698127515)) (node (lf 963883583311200390) (lf 1080969471739166784) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 1004423677142073424) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 990883183661121574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 107212852977692) (lf 945870276460675120) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 7895990175650529263644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 1004400582834143244) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023543) (lf 9002812823478508863496) (lf 2023543) (lf 2023543))) (node (node (lf 11745239183) (lf 138551552344104) (lf 8560226100085774745656) (lf 11745239183)) (node (lf 11289920815357025861650) (lf 963875879145439272) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 138003542139083) (lf 882810541734133802) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 990868890009960460) (lf 1007735) (lf 1007735))) (node (node (lf 14295474325) (lf 5756068777307456864272) (lf 9002947965552190685254) (lf 14295474325)) (node (lf 35738222026781) (lf 113261912113206) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 127556167467068) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 7674728321559367811092) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280084) (lf 6715317487938654404632) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 58829979639883) (lf 131955757547606) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 1099005860212703327) (lf 7584210991) (lf 7584210991)) (node (lf 3440975) (lf 909820588183650346) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1140924423) (lf 981891930814890000) (lf 891810587452342322) (lf 1140924423)) (node (lf 57728186064937) (lf 864776896805077020) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327672045589) (lf 1044957718492545036) (lf 64327672045589) (lf 64327672045589)) (node (lf 13872528070710259515496) (lf 7453367386077380771848) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 44533509398537) (lf 1080971125167358006) (lf 1044942872669356092) (lf 44533509398537)) (node (lf 2007189) (lf 116556286296104) (lf 2007189) (lf 2007189)) (node (lf 68725718605853) (lf 107764957872176) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 8707908114877520871436) (lf 2023647) (lf 2023647))) (node (node (lf 1253401) (lf 837748699420753936) (lf 9003056064037875679324) (lf 1253401)) (node (lf 35738222010417) (lf 116560715481146) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 1004423676336767044) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 8117504222524730900500) (lf 3244331) (lf 3244331))) (node (node (lf 270351) (lf 1134990677302902808) (lf 270351) (lf 270351)) (node (lf 100949364644900102929432590) (lf 9298239996915272777818) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722695761) (lf 8707493781512778776584) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244381) (lf 8560172049193664806954) (lf 3244381) (lf 3244381)))) (node (node (node (lf 2885804043) (lf 981891931351760920) (lf 8707755013380910923826) (lf 2885804043)) (node (lf 1941675) (lf 1134992876326617116) (lf 1941675) (lf 1941675)) (node (lf 121510330671253) (lf 122605479100436) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315707) (lf 9002947931467330224136) (lf 16846315707) (lf 16846315707))) (node (node (lf 1204243) (lf 14228676692) (lf 1098999263142838332) (lf 1204243)) (node (lf 9076653868811560468630) (lf 9297996778346138517550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 134153237332016) (lf 1826911) (lf 1826911)) (node (lf 17249050865) (lf 9002776801278559600660) (lf 17249050865) (lf 17249050865))) (node (node (lf 10268876937) (lf 7084369458605781860368) (lf 10268876937) (lf 10268876937)) (node (lf 1630403) (lf 131954281152576) (lf 1630403) (lf 1630403)) (node (lf 1966313) (lf 1004423676470984774) (lf 1966313) (lf 1966313)) (node (lf 3522871) (lf 891803990382477350) (lf 3522871) (lf 3522871))) (node (node (lf 1237135) (lf 105563317338136) (lf 1237135) (lf 1237135)) (node (lf 7583965263) (lf 74771019038728) (lf 7583965263) (lf 7583965263)) (node (lf 9445818464107210014928) (lf 747672308961034248) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3178861) (lf 990889780730806320) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597579) (lf 3539321) (lf 909834881834975280) (lf 1597579)) (node (lf 12953329817) (lf 837755296490520604) (lf 12953329817) (lf 12953329817)) (node (lf 50033618214931) (lf 1098953083654234120) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 909801896485978120) (lf 2007157) (lf 2007157))) (node (node (lf 86321394720907) (lf 107214597963816) (lf 7674728341350577111096) (lf 86321394720907)) (node (lf 35737416622097) (lf 1080963973643681832) (lf 35737416622097) (lf 35737416622097)) (node (lf 14363033752) (lf 105014501015590) (lf 14363033752) (lf 14363033752)) (node (lf 141304224719069) (lf 882782497342357516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 83418980732527781374738436) (lf 117660831383638) (lf 8560235113882099269700) (lf 83418980732527781374738436)) (node (lf 32439015923739) (lf 9298239972726016966702) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892547) (lf 990896933730746424) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 7674674278363839266836) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 119856431841296) (lf 14698111115) (lf 14698111115)) (node (lf 5436399685) (lf 117661569302606) (lf 5436399685) (lf 5436399685)) (node (lf 1639371844329750628) (lf 1004423677276291154) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293509) (lf 8707745999584586399782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 1597475) (lf 1098992666072973360) (lf 9597689991)) (node (lf 100067236438150) (lf 7084369465202851627036) (lf 100067236438150) (lf 100067236438150)) (node (lf 8929188018558074372242) (lf 122604942229516) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147447) (lf 7674674271766769500168) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 963877534318641198) (lf 9002956965054864048184) (lf 11745222791)) (node (lf 12550824083) (lf 1135012667535654952) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855771) (lf 990896932791222314) (lf 138003407855771) (lf 138003407855771)) (node (lf 909375) (lf 7674728317161321299980) (lf 909375) (lf 909375))) (node (node (lf 5838675991) (lf 83572547584016) (lf 9003002008747719229510) (lf 5838675991)) (node (lf 1423205656265465914) (lf 12214796342) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449927751) (lf 134153237332028) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 8707745989688981749780) (lf 3440927) (lf 3440927))) (node (node (lf 121506572230797) (lf 702645111196188696) (lf 121506572230797) (lf 121506572230797)) (node (lf 120410416439435) (lf 138553095848026) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194347) (lf 5460866824533992112136) (lf 16175194347) (lf 16175194347)) (node (lf 3162451) (lf 7231925411090868355114) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677860873) (lf 1135014318145765392) (lf 1098976173398392882) (lf 1677860873)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 16443416787) (lf 1099000914021089292) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259417144) (lf 8560172030501967134728) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 79724190736521) (lf 927848738104918074) (lf 990900775847247932) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 138546787385384) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718556701) (lf 122608834625584) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 7231871355800711905300) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330320810210796666888) (lf 79171279978512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 96718788228421268019740704) (lf 12483231802) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032807) (lf 1062957271447273535) (lf 8121032807) (lf 8121032807)) (node (lf 3359023) (lf 8117513229723985657876) (lf 3359023) (lf 3359023))) (node (node (lf 188431) (lf 783709906099617816) (lf 188431) (lf 188431)) (node (lf 114912858267791) (lf 1135039055815180400) (lf 114912858267791) (lf 114912858267791)) (node (lf 111225898279995991999184976) (lf 666607515668217864) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3440993) (lf 8707755008982864412714) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9597722763) (lf 1135014318682636312) (lf 8560226096787239862322) (lf 9597722763)) (node (lf 1433647) (lf 819750793317302312) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 891817739512496148) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 8707908112678497615880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570207763) (lf 16107724912) (lf 7674737355146901635140) (lf 5570207763)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 105015306321970) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 882786895388868628) (lf 3162371) (lf 3162371))) (node (node (lf 12416458905) (lf 819734305072136208) (lf 12416458905) (lf 12416458905)) (node (lf 11953940565910645915652) (lf 8855365002464456196160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 1062972120894373958) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 1044926379994775590) (lf 3506491) (lf 3506491))) (node (node (lf 8191210140627507527822) (lf 9298023787849274884120) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 62127843434513) (lf 882810539452432392) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804368) (lf 8560036922513145774088) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3342701) (lf 882806686598234160) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1044942872669356080) (lf 1409359877)) (node (lf 352291) (lf 85768349745180) (lf 352291) (lf 352291)) (node (lf 102158438020456222074355730) (lf 860268902083624972) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681444) (lf 1062924286098276360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 85771571798154) (lf 113262784528424) (lf 8707746009480191049784) (lf 85771571798154)) (node (lf 62126769446953) (lf 12482723880) (lf 62126769446953) (lf 62126769446953)) (node (lf 51133398278219) (lf 1062954526560845862) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975724) (lf 7231925394598193938444) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182981046451145187332) (lf 119859854639194) (lf 8707854102468317904964) (lf 10182981046451145187332)) (node (lf 102816351084699) (lf 837769594302578742) (lf 102816351084699) (lf 102816351084699)) (node (lf 133056612319426) (lf 107764957872188) (lf 133056612319426) (lf 133056612319426)) (node (lf 3277077) (lf 882786895388966932) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 138548129792016) (lf 15944730714125) (lf 15944730714125)) (node (lf 5436399625) (lf 117661971955796) (lf 5436399625) (lf 5436399625)) (node (lf 16175177963) (lf 1099000918718709842) (lf 16175177963) (lf 16175177963)) (node (lf 3342663) (lf 8560226090190170095654) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 878285499884830736) (lf 1044956066809086000) (lf 11208351879)) (node (lf 1035927981531652230) (lf 7084387479601361141788) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 51132995625029) (lf 1004410478438940684) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 882780298319200264) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 1135014320159031342) (lf 8707908139066776682552) (lf 1187857)) (node (lf 1515699) (lf 16107044904) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 1062972119015325738) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 8707745985290935238668) (lf 2105583) (lf 2105583))) (node (node (lf 10268893319) (lf 6420169578360718196752) (lf 8560226109981379395658) (lf 10268893319)) (node (lf 516155) (lf 1135007169977974838) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 1004411581708681284) (lf 16040927463) (lf 16040927463)) (node (lf 3211559) (lf 7748524305053594992660) (lf 3211559) (lf 3211559))) (node (node (lf 121506572181645) (lf 783709901133512728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 16107110512) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 630578718649188360) (lf 16040943823) (lf 16040943823)) (node (lf 3293523) (lf 882798990016872490) (lf 3293523) (lf 3293523)))) (node (node (node (lf 83572548509830) (lf 878301993096364056) (lf 7748515314347014651954) (lf 83572548509830)) (node (lf 10994736881380117200906) (lf 10469965852) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 117112149942421) (lf 1004396185324437524) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 8560181037701221892104) (lf 8389615707) (lf 8389615707))) (node (node (lf 114908697043081) (lf 1080971125435793466) (lf 990902974870536252) (lf 114908697043081)) (node (lf 101717107957911) (lf 6863008546213539004462) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 115461539381296) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 6567806583544469602324) (lf 8658067553) (lf 8658067553))) (node (node (lf 10330428900450345582600) (lf 7084333429808762830864) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 140750441922720) (lf 1135009369001033786) (lf 140750441922720) (lf 140750441922720)) (node (lf 66528037642281) (lf 1098986074036666436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195187) (lf 9003001981259928535060) (lf 3195187) (lf 3195187))) (node (node (lf 1319063) (lf 819738701508034584) (lf 1319063) (lf 1319063)) (node (lf 131405532684431) (lf 120959097626716) (lf 131405532684431) (lf 131405532684431)) (node (lf 111225898279994892218925104) (lf 7674512142180183867400) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3539297) (lf 9003001993354556440618) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13624270987) (lf 878304192388087836) (lf 8707854092572713254962) (lf 13624270987)) (node (lf 25841409253391) (lf 954858784151683112) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 945837291984273428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019261) (lf 666609713886167052) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013707411) (lf 16913031292) (lf 8707755023276515573828) (lf 12013707411)) (node (lf 35737953443865) (lf 116559910174766) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695248) (lf 1004411580500721714) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3285391) (lf 990873288056373268) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 8855274904083629555728) (lf 3959660571) (lf 3959660571)) (node (lf 5839118407) (lf 954868682172563520) (lf 5839118407) (lf 5839118407)) (node (lf 15906726091) (lf 1004423676739420234) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 9002812839971183280166) (lf 3277117) (lf 3277117))) (node (node (lf 4362346525) (lf 119856968712216) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192721) (lf 1004411577682149384) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 765686707470549000) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 945857082320945200) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3277173) (lf 107756703416368) (lf 155659)) (node (lf 4362346513) (lf 1080947480969609240) (lf 4362346513) (lf 4362346513)) (node (lf 131955422773392) (lf 990896930509520904) (lf 131955422773392) (lf 131955422773392)) (node (lf 16443662547) (lf 8707628889501600137224) (lf 16443662547) (lf 16443662547))) (node (node (lf 1155085) (lf 981870486713819164) (lf 882806686598266936) (lf 1155085)) (node (lf 855780147877691534) (lf 1135002771930857512) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430036119) (lf 1044957719029415956) (lf 14430036119) (lf 14430036119)) (node (lf 68727329235005) (lf 8117234002149041668108) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 113262784872526) (lf 9002920942854914785348) (lf 14161240211)) (node (lf 12416639129) (lf 8855364992568851546158) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 105015708975160) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 7453286327881157722132) (lf 3178765) (lf 3178765))) (node (node (lf 10537361555) (lf 864770299735310352) (lf 10537361555) (lf 10537361555)) (node (lf 127007486173319) (lf 1080969471202164800) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 990906273405468735) (lf 16846250155) (lf 16846250155)) (node (lf 3473729) (lf 8560118003799113007142) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1105927) (lf 3473791) (lf 1098987168514752560) (lf 1105927)) (node (lf 56628540203047) (lf 7084333436405832597532) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410819158163) (lf 1004396184787566604) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 7748434226463977652232) (lf 16443662549) (lf 16443662549))) (node (node (lf 5301985295) (lf 13087014952) (lf 8560199078488010473528) (lf 5301985295)) (node (lf 11216124835161333628944) (lf 12885426216) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 121510733439179) (lf 860285396771553322) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 8560117989505461846028) (lf 1056887) (lf 1056887))) (node (node (lf 10537345173) (lf 131954482544752) (lf 9002920943954426413126) (lf 10537345173)) (node (lf 1126004372998078618) (lf 8855301946572114755638) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 120959097602108) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 1044916484390223892) (lf 3490073) (lf 3490073))) (node (node (lf 51131384569877) (lf 9298239956233342550032) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047094281) (lf 138552693194836) (lf 7047094281) (lf 7047094281)) (node (lf 7584211051) (lf 1062977068226936936) (lf 7584211051) (lf 7584211051)) (node (lf 3293515) (lf 828755793683021866) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 1099008059235991600) (lf 7305658333200028598407)) (node (lf 57728185999399) (lf 105563585773596) (lf 57728185999399) (lf 57728185999399)) (node (lf 64327135158293) (lf 1004418175020449804) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 1062924286098374664) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 936856480001851452) (lf 44531361882121)) (node (lf 16443138197) (lf 113257751363624) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057755) (lf 105015708942384) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056415) (lf 9002947933666353479692) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 9297861653864642740240) (lf 9003056057440805912656) (lf 12282159239)) (node (lf 1564855) (lf 8855301948771138011194) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (node (lf 3506473) (lf 8117477200926966628372) (lf 3506473) (lf 3506473))) (node (node (lf 990878240020267148) (lf 83569326489624) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 61028197556295) (lf 116556286394452) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 7748263089678137262088) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359067) (lf 7674728333653995716650) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1006739467) (lf 13087473688) (lf 7453376416366379712562) (lf 1006739467)) (node (lf 15772115115) (lf 9298140883638609985564) (lf 15772115115) (lf 15772115115)) (node (lf 16443416773) (lf 860288693830090772) (lf 16443416773) (lf 16443416773)) (node (lf 16980599003) (lf 8117504215927661133832) (lf 16980599003) (lf 16980599003))) (node (node (lf 936836693155233932) (lf 13087801408) (lf 1044950569250865212) (lf 936836693155233932)) (node (lf 9076653869361651925158) (lf 7822257252446690033710) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 127556167467056) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969249) (lf 7748398204264028389396) (lf 8657969249) (lf 8657969249))) (node (node (lf 12416393367) (lf 783705508053106704) (lf 12416393367) (lf 12416393367)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 16108036326) (lf 1004417079401119814) (lf 16108036326) (lf 16108036326)) (node (lf 3359031) (lf 828753594659766310) (lf 3359031) (lf 3359031))) (node (node (lf 1269903) (lf 102264782405656) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 122604673695752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856721) (lf 9002677715489687502856) (lf 132507057856721) (lf 132507057856721)) (node (lf 3342691) (lf 882803388063301680) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204359) (lf 3424633) (lf 129749620326448) (lf 1204359)) (node (lf 10805813393) (lf 1134990677303558168) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 1044909887320743944) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 74770817613832) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206973497100812292) (lf 107212853674012) (lf 1062950674377441336) (lf 1206973497100812292)) (node (lf 35737416622121) (lf 954863182198259752) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150809) (lf 105014500917286) (lf 14430150809) (lf 14430150809)) (node (lf 114852675792889672121417788) (lf 7231889365801174908940) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496403) (lf 981902379597906006) (lf 8707800059272789360708) (lf 15944596496403)) (node (lf 1531963) (lf 1080959575597514798) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1004411580903374904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 8560090972305744085012) (lf 3326221) (lf 3326221))) (node (node (lf 12550627475) (lf 113259361976336) (lf 12550627475) (lf 12550627475)) (node (lf 1035941177349128326) (lf 9298239982621621616704) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930667) (lf 1044957723055947856) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 1044926379994873894) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764852231) (lf 13086556195) (lf 990906273405468720) (lf 4764852231)) (node (lf 100617059360903) (lf 783712103512260636) (lf 100617059360903) (lf 100617059360903)) (node (lf 133605361344659) (lf 860288693293219852) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147507) (lf 828737102253850632) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892722831) (lf 878301994572759086) (lf 8707800052675719594040) (lf 13892722831)) (node (lf 12550856883) (lf 105559559241768) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 1004410480452206634) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007727) (lf 1044912086343712780) (lf 1007727) (lf 1007727))) (node (node (lf 954848893111279762) (lf 684626310882066448) (lf 8117513257211776352326) (lf 954848893111279762)) (node (lf 68723839311931) (lf 116560447045686) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 127558314950716) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 7748515297854340235284) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 6862891440528599253016) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 138552827412566) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960495) (lf 1099005867393450088) (lf 7449960495) (lf 7449960495)) (node (lf 3457359) (lf 990885382684278826) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1677795335) (lf 107212048171024) (lf 990889780730888242) (lf 1677795335)) (node (lf 57727649128457) (lf 8855301932278463594524) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327135043605) (lf 1062954524816015372) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950943288) (lf 7674728314962298044424) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 82209907356971112272592904) (lf 107214598504502) (lf 1062957271447273532) (lf 82209907356971112272592904)) (node (lf 134152768077972) (lf 1135023662652096552) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725987057749) (lf 107758515421232) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023615) (lf 9003056020057410568204) (lf 2023615) (lf 2023615))) (node (node (lf 13745439023113) (lf 864770297587630096) (lf 9003074085033454960744) (lf 13745439023113)) (node (lf 96718788228421268288241712) (lf 117660227125306) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9076870068535266164902) (lf 1044942878508122180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260715) (lf 8560226080294565445652) (lf 3260715) (lf 3260715))) (node (node (lf 778273) (lf 6715398552731947221016) (lf 778273) (lf 778273)) (node (lf 114912858300615) (lf 131949449314400) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722695729) (lf 9002641686692668473352) (lf 62129722695729) (lf 62129722695729)) (node (lf 3318163) (lf 8707746001783609655338) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 107212585041944) (lf 9002902918560800620594) (lf 5033287691)) (node (lf 15906201741) (lf 1080949680529866780) (lf 15906201741) (lf 15906201741)) (node (lf 134705007206549) (lf 882810540257738772) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846250203) (lf 9002956938666584981512) (lf 16846250203) (lf 16846250203))) (node (node (lf 1543675923) (lf 14362894422) (lf 1062977062656868412) (lf 1543675923)) (node (lf 1515577) (lf 105564793733166) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 134155384815664) (lf 794719) (lf 794719)) (node (lf 17249050817) (lf 801722100888240148) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416393365) (lf 100065222246416) (lf 12416393365) (lf 12416393365)) (node (lf 1663171) (lf 12885884992) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1044943978019749958) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 936839987327270950) (lf 3359035) (lf 3359035))) (node (node (lf 1826967) (lf 864774697781821464) (lf 1826967) (lf 1826967)) (node (lf 5436465169) (lf 105012487749640) (lf 5436465169) (lf 5436465169)) (node (lf 1153054011731837160) (lf 7231871349203642138632) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3244397) (lf 1044932977064558640) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 936856480001851440) (lf 1597587)) (node (lf 12953329809) (lf 864776894657396764) (lf 12953329809) (lf 12953329809)) (node (lf 102158438020456222141603906) (lf 1098983321566609416) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867123) (lf 936823494652854280) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731940491) (lf 107214866432040) (lf 7748515317645549535288) (lf 9731940491)) (node (lf 62126769446959) (lf 100063611633704) (lf 62126769446959) (lf 62126769446959)) (node (lf 1753240) (lf 882796792805621798) (lf 1753240) (lf 1753240)) (node (lf 141304224653533) (lf 936825693676109836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182981046451145187346) (lf 1135024766928781398) (lf 8707809066472044118084) (lf 10182981046451145187346)) (node (lf 67623924949035) (lf 7084387493895012302902) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 1044940129259290680) (lf 1990891) (lf 1990891)) (node (lf 3522833) (lf 7748461254658811691028) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 9664462864) (lf 14698373275) (lf 14698373275)) (node (lf 7047012421) (lf 13825212494) (lf 7047012421) (lf 7047012421)) (node (lf 1639378441600868458) (lf 1044950569250971730) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342661) (lf 9002893904764476096550) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 113262784528419) (lf 990907372917112880) (lf 10134560903)) (node (lf 126456052433063) (lf 100066027552796) (lf 126456052433063) (lf 126456052433063)) (node (lf 8929206032956583854226) (lf 882782497342480396) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896951) (lf 8117396129536604045320) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 107214061436974) (lf 8560280143281303289912) (lf 13892706439)) (node (lf 16308986035) (lf 13825065000) (lf 16308986035) (lf 16308986035)) (node (lf 138003407790235) (lf 1004423674591936554) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138689183988937637950) (lf 7748515293456293724172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 8855121781696298680336) (lf 8707908146763358076998) (lf 3691175955)) (node (lf 1423205656064114716) (lf 954863184614424630) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449927719) (lf 134155384815676) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 9002893894868871446548) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 8855139800492854706200) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 16107044960) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194343) (lf 630578717843881992) (lf 16175194343) (lf 16175194343)) (node (lf 3195219) (lf 7305712387385840779306) (lf 3195219) (lf 3195219)))) (node (node (node (lf 2751602697) (lf 878287699444989976) (lf 7305793456577180106802) (lf 2751602697)) (node (lf 10994520702000933650442) (lf 119857237147676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14295916693) (lf 860278798225293332) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710125199416) (lf 8707745983091911983112) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 114908697059469) (lf 963877535123947578) (lf 1044943972181000252) (lf 114908697059469)) (node (lf 93696104730989123407855638) (lf 131949449314344) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492372788973043740) (lf 111063492804656) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2105473) (lf 7748380189865518874644) (lf 2105473) (lf 2105473))) (node (node (lf 10330428900450345598996) (lf 1080943082922639376) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115624272032) (lf 138550948364346) (lf 106115624272032) (lf 106115624272032)) (node (lf 8121032805) (lf 1062957277017636932) (lf 8121032805) (lf 8121032805)) (node (lf 3211569) (lf 8560235087493820203028) (lf 3211569) (lf 3211569))) (node (node (lf 778263) (lf 9297942723055982067736) (lf 778263) (lf 778263)) (node (lf 131405532717255) (lf 105013293342740) (lf 131405532717255) (lf 131405532717255)) (node (lf 111225344864161882050265136) (lf 7231790284410349322248) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473761) (lf 9002902914162754109482) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10403029131) (lf 107212853018652) (lf 8560235103986494619698) (lf 10403029131)) (node (lf 26941189349415) (lf 837765192095219752) (lf 26941189349415) (lf 26941189349415)) (node (lf 65426781003847) (lf 1004411578487455764) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 9003056017858387312648) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 983075) (lf 7748524331441874059332) (lf 5570453523)) (node (lf 31339772715033) (lf 864786794020339758) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 891794094777827348) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 7084387473004291375120) (lf 12416393353) (lf 12416393353)) (node (lf 1614018) (lf 9298086860234290741312) (lf 1614018) (lf 1614018)) (node (lf 7181262891) (lf 1098987168514957382) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 1098969576328527910) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 113259898847256) (lf 1318945) (lf 1318945)) (node (lf 7584096337) (lf 882780300131205128) (lf 7584096337) (lf 7584096337)) (node (lf 1153054011597586640) (lf 9002758780282980319240) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3285391) (lf 891813885987192880) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 4630585349) (lf 3539325) (lf 1062957271447273520) (lf 4630585349)) (node (lf 417827) (lf 1080949679992406044) (lf 417827) (lf 417827)) (node (lf 120410953392339) (lf 1004384090159480844) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 1098953083654111240) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 116561319460904) (lf 9002893914660080746552) (lf 1171471)) (node (lf 62125695639569) (lf 102261024309288) (lf 62125695639569) (lf 62125695639569)) (node (lf 67626072694859) (lf 1062972118746890278) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606975708) (lf 8560090967907697573900) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86321931657363) (lf 1135026965952036954) (lf 9003002007648207601732) (lf 86321931657363)) (node (lf 138001260109995) (lf 9297996782744185028662) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315726437) (lf 107758515421244) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 891794094777925652) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025429) (lf 1080943082923098128) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047012361) (lf 119860995244116) (lf 7047012361) (lf 7047012361)) (node (lf 16980484331) (lf 1044956066809110620) (lf 16980484331) (lf 16980484331)) (node (lf 3424585) (lf 9002956955159259398182) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 878287698908119056) (lf 1062970465587003440) (lf 13355835527)) (node (lf 31339370061863) (lf 102265050841116) (lf 31339370061863) (lf 31339370061863)) (node (lf 64327672045651) (lf 1004411577950584844) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 891787497708158984) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 878304194132918326) (lf 9003056044246666379320) (lf 9346855575561)) (node (lf 12416606357) (lf 983080) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 1098983323848310826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 9002893890470824935436) (lf 2105567) (lf 2105567))) (node (node (lf 12282175639) (lf 6862891436130552741904) (lf 9003056054142271029322) (lf 12282175639)) (node (lf 516151) (lf 105565599039546) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 909834889686761540) (lf 16577798375) (lf 16577798375)) (node (lf 3227943) (lf 8117459186528457113620) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 819738698689347608) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478159274122) (lf 138554572243056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 7231754255613330292744) (lf 16040943791) (lf 16040943791)) (node (lf 3342675) (lf 909820588183748650) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9664798854) (lf 878304192119652376) (lf 8117450195821876772914) (lf 9664798854)) (node (lf 12550791339) (lf 138548935098396) (lf 12550791339) (lf 12550791339)) (node (lf 134704470319253) (lf 105013292957716) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389615675) (lf 8707754990291166740488) (lf 8389615675) (lf 8389615675))) (node (node (lf 114909770817677) (lf 107214866939962) (lf 1098989367538040892) (lf 114909770817677)) (node (lf 101717107859607) (lf 7084369475098456277038) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103053717661) (lf 115455096930352) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067521) (lf 7231889370199221420052) (lf 8658067521) (lf 8658067521))) (node (node (lf 84122774184073) (lf 95667175669776) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231119008) (lf 9298239979323086733370) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584161833) (lf 1098986069003329604) (lf 7584161833) (lf 7584161833)) (node (lf 3227955) (lf 8707908119275567382548) (lf 3227955) (lf 3227955))) (node (node (lf 1319055) (lf 8855256894083166552088) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 1004379691844468744) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 7748299118475156291592) (lf 132507192107241) (lf 132507192107241)) (node (lf 3162467) (lf 8707908131370195288106) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11476885643) (lf 13087506460) (lf 9003001997752602951730) (lf 11476885643)) (node (lf 61026049777679) (lf 963865983540641832) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134471) (lf 1004418175557320724) (lf 14430134471) (lf 14430134471)) (node (lf 70926889558125) (lf 6567707499954620760076) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 963883583041880142) (lf 9002902928456405270596) (lf 14161191059)) (node (lf 66524816023593) (lf 11677728814) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600452128) (lf 1004423675128807474) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3293443) (lf 1044916484390125588) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 837748703581650960) (lf 6107144219) (lf 6107144219)) (node (lf 47834057990151) (lf 963875879816708160) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 1044957722653294666) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 828753594928267302) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 10201333784) (lf 6509830173) (lf 6509830173)) (node (lf 12396716473473078771728) (lf 1004413776705437704) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986896979) (lf 7231889363602151653384) (lf 7986896979) (lf 7986896979)) (node (lf 3506545) (lf 990893079265738800) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p29463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec2fa526581e60aac8ed811aa4c703a401e8238a4c3055c92fc7d50e4b2044392428b846a08ec2a3828aa4bb0a1c05a80ad00b91d1640887448ed320443b4525ba0061a1480252598b7617ba92bc21301d149560c581bea4a7014c7074ed98eaa202276bced71db14946108835ca49f08541ae524d8e3e20221c9c0450a9a0e4a925c0b501620062924c515002208e27c9c4ef0dd6140274ccefd2016068c74c443586e210d276bd2491dae113c7c95249888e110c76a524789a2489a922c349015a17da921c17d0359444e2239112a22b113c2239114a483065405481f48f871b8c279924108221f1c3e48823103a1f443e18501039611ea398c78d0e61489e1059226a48306143308411094548fe1098178a47b19a4192450589de141291dc4f9092148e62a1856a8b6b16dc2da851ca46f0d1c09f82e4a46b07fc26884ef0dc6140432692338faa203e408880e93b313bc0ff84d10a0126fe4ec923313860bd44df523386020bec54549d986060be417f89d8a463026c0e34dc99c8a372c0d18de29b6b48c46e481a7035236d26e4cde1034637222b3c5430acd48c66ea8dbd034a390a917cf5d223e11148a4522d8d761b0c34d4a9794420cb455144358c2210d24e5ca97139548ae0c48099037d3e7e37685a10d393b6676c8f9f088a3e5a914d0211e02111481d4435821210d2913c4ef0dd614048e08352a44b1454008823a864f0d14193522383b607940bc5221807201723a9c77f0ea52a5e91082fd05e62a5a910cab305ee2ca24f0c1e303de05e24e5c9e113960bc44f9521f81fe10da90ec01100b9486e90a9219807208ea90bc4f709f210c290ac54b0a8e1b52909c25f06490aae10f82aaa42308340bc520f8cd20c9a906cb6f14ba0cb45aa520b8aea08748d451bd8dda46f21adc6ef06b548261b88434a40f167c28e520582da0182901c2eb027e051c030520186da15041c751ffa1fe441c1e19110a3fb150c11b51fb868608541ad51f981420a12194c345065147de1a28669065147d6107809b01cd0a361a4828ca3e70d0c1088356a3e30a242e1c5c30b7e14728f7c21d00d209725d9cbb3177e131c5db51ed8db61a328bec3670aee45f48b251eb80461e528b2c21d00e609723cac52706e91d26293857506c60874034802304ba1d241ba47558f9e1e5238fc7cf0e3d1d36181861e8e430d8c0d2919d23721c4e3cb86378efe1c82141c5110a2619d2116c54d22c904de1fe82090dce13bc2d6834101420c3c3e887d710461ff4399875510421c4c3fd8283050a034406985d90bb60954299802b00d2006c2ba851f04ba1d443a687cf10161bfc3f0873f0016143c11681370c6e076435b817b0cb20ca2141c5ad06820a640508282a3d302b407351e78dde0d728f2c6df06a1478e27786e707fa140a8f0c21706b903e604d809901f200f400c51df818e265a8eec5250d0a16628edc0eb0e3147661b684fb09f20e4a3adc07304b503ae40b875a81cb03ac0ef80e492bb0a4c14e895ca3af042421c42d7867e0b5a8dfc33b237d0ae600c916b05720ba28eac0790771474e4118754a3a31f4c395c81d0e55198e33286630a39473e10b80ad01d1473603c83ba86bf0d0c1af51cb8cce137435051c982fe12928e3c5ad0526176a1f1c4fb01720f8a8e2c0790779470e277820b237e140c8e0c7890fb31f6c3ec51bf84160d528dec5b50da946ee27b83450ce61b520e4c0ad042e038a0e3c1c703b607228d4c50f235216628dcc44f01e6046a8dbc07f0a2a144413491b5831e00628d9c5bb0be546c633486d4a35f1f044118722a35b1a0c2cc51ab8a1e46a63f688170fbd469e2b98594a34b15d42ca51a38f221fbe40587eea33f1a143104749a33e1d2237ec6fd100e18828d0c64502960ba23d1c7a3233f205c3c7519d8a5200942278374a33717942ef86d4a333111c07a811aa32f07fc0ec85010e66208c3e8471d8fee1c728cac7a3102e1c1a049c1a50125464e09a86332323056c8c7c655231b1c9c3ed8812a31316e42f945f78b760a322cdc33f026618d416c86550ece208c406459786de4622283c59b0a0e165a2f8c5f10d7a17da8c5c5730b3146262c480830775454e8a98e94a30f19c4192515384e2407a1f1c5c507c51a961a4828a836f13ec2e283e681f306c40db809903ea03e48a946a38d461ae43525153813a00640d881b722a5461609f830702f11d0e27d83e28e0b1c143a1473d8e7a1d223ccc8170f451bde37b879886f30dac1bc5183902e1d228c0c14103e945fe2ba85731f891eee37e87ba8ec31bf43b0517d875e1c043a8517b8b321e9e3d1873d902e1fb2238c8190e790de62388378850f0d2414347018e021e9a8bcc46922ef0dac1bc473b902e1cea1bbc36b06ed45d63af917390161d328b8c7d722df1ff4389516d828a052400c516b828e050c00c516989ee02bc0558019084e12f425d8585077504f609e813b00310d761a1835ca2cf199c0c684bca2cb011411d435386760d4a8b1c5d30ba242f28b0c1dd03ca07128afc189031a0ef28aec6bf0d7a0db41b783e6a2ab077c0f381c4a1db1b0435c818b064d43a68aa88e6a1bf0dc41b790df21d243b424e88f0a2b7456c2e885cd2019456e80785d321dd455e8ab915987ee0fb45cb5157976e0fe44cc515591660a5c47a5153808207d28a8c20b06a1) (ReplayFast.packedGroup 6 0x1f263e487d2a64f1cbc3c45325814603428e1c5ab0146470a991c6ed0b4246ca977d2f304be0d740ed81df25dd4c8636292bea63f1f043e88504a63b1bc48f052eb82fa4baa98dc18703120062975c33125d54c66099815aa3cf085c8f353178abe015c93f5315831647da989c5052623497c0ae530f8d761b0c350530d81224c2e2cc93098e1e1fd2983c63d0da9182e30586d4a60b0844981c6f106b94c0635e828ca5e3062c97852ff804602422c3c58704d14bf605085ad23854bee0be832d035d4be60fd92f50b630cc42d852f781420a5406852f589a61b7428152f384be1ae435e832903ce4afa40bc7d70ff645bc3e891d3053e02842d691c7102e09240694137853204da978c25f25df4afc976c6c506514bae32f831aa5d3082c3758504a30313e48c052e78de217d23d0c7a10fad4b9608f8018a5c71f1423e52e180aa034a96fc20900aa4b76282925f02b54b6e0d7872b0fa613fa96cd1710a094b5e0f68178a5ab098c2c552d3a2d60baa968c0a707994b3e33984c0a59b025c00c52cb898212fc20f84ea937f18ec09c847c8b63197c0be833d09a61b740ff84ef0fa21f4c3b7872b100e0c6c18c81ad035e1a3c34689bf00d215d42fe80f30b2a1fb48c180eb0fbe096c15586390b621f8a964c21301c54b1e1fe82a125314b1609f82e88e2b0a54050835386a61c5406852c3815603a2960c0ad257f097c35247318d1e1cc440f52bd830a129295dc13f05d54ae601c8238a4ef49dc28152b78a8608e295ac17700c54ace2dc80af0bea4a041f252b1831a12fa1e5c5ab07954abe2a68390a55b197425252ab841a04a40e05293a5261762354c1970ce612fa2eec1110359175e2ee86a90bad4aa60fe92a2a54f4a7c952c7890fb21412951c6e906a51c5638a8788a54302b4352529f8dd60d4a94ed1d1035d4a6e0569288a5331bac1a99297a382140a94ac7fb0bb520063bf8800a5274a34282529186fa0ea2947d1f100bd4a363ec87fe8e2f1c5c069528b815a097c944c5bb0d494a1e2e286a4a50b16cc14252838a864862940c5410ad549fe06987170bb549f63dd8792a4f719742515279a4d649de3479275900e1f4a939d17101a549c63c487d91f2549be3aa8736a4831d4c39c52138142034a901c7030fa147e6108835ea3e300d401b81f4a3cb1bfc39b51c983b21f928e1c0d10bb21c5e38b8800a37b16e41f251b9801a01723e7c65d0f9d46b636e919789a649aa8bec4431de945a63ba86dd09a61f6493551518b760a224e5c7770fb926fe34685250d1d04de1a2813692bb02a48b442b9868e0ae2415c4ef232d1f0e31987c290530d1c9014827869247c2280c6e30a01024e0108092904b14948d648238676470a2cdc2fb0b35207627b9240903719948de481980e645f240bc34123f120461a49212901726fc4e547fd853e25723edc33b23c91e561b187948e430094390475b8aee1d6a3e7c4f123911e3601291b886ab0cec1aa4259843a096212ec21d04b9096e10e825a8a0713bc28142d9867e0b62115c21b04550a161a08284875f0d9c1d742d5867e0b52140c3410501095e10e8256855b087c156478b867645421a8c33b06a10d3e19d834e86eb0d8c1ba441986d210621c0c3650701105e1b48416883b0da420e44a589e212921e5c4f507951cd63c687348eff1e343c547778f1a1dda3b6c78d0ed91c5e3c6871683b31f6c0ec472f8fb61cba38ac7db0e291c9e3ed872680171dfc005470f8efe1c3a3b2c77f0ec91bfe3e786fe8e1b1f3c38647bd8f9e1ef23fdc7fd0ff51ebe3fe87ae8f431ff43d047c590221f123cfc8110f3d201e40e881a8f9320743e44771903a1dc23f1c8230fc51c0e41187028f8f208c3e347c190461f023d5c8230f551dbe411876e8ecf208c3b347f78fee201a3bec7f70ef91f3640587cc8f67202c3d947a590161e923bdc80b0ef51d6640587588e13202c38447b190321ec23abc8190ead1f7e40b87de8deb205c37a47b5902e1ed235bc8270d6d208641586b68fcf209435b47e590521ada3f1c8210d6d143e3f1850e8fc31f8428747df8fbe143a39cc7e70a1d1cde3f2850e83b31cdc0ec47358e720762399c73503b11c0e39981d880171c0c00546ff8dfe002a37dc6fb00151be637c800a8deb1bd4005526d88da45da18cc33d06310c6e19e831a894713c4251447b89e611ea23ec4f308f90f3627a83cc87630d9c1d8441b86d2106a935c4ef0a0113f627784fc89ff13bc27f4f9384163e4a91ec34524790d6e1a1835aa41f0d14907521f86e2487a8f1c20923c546fe37591bea2cb15dc8b251d586de47528ebc61123ad47161b791c4a33b0d8c8ce51cd86de47322fbc3490bed461e1a29186a2cf13748b3428986920a221f3c4fb07cd12e627b84b8877f0dbc1df43b986de0ee21dbc36f076d0f8627d83e087bf13ec1ef43e589f60f92173c34705cd0bae1a382ea85db0d1c176443186e210c2195c34506550c961a2832486470d14191443986e210e2219c37108650e461b68390891b13e424642e5868e0b92174c34705d10e3e1b6838e87170db41c5438d86da0e321ddc36f07750ef61b783bc886f0dc421b435986860d621abc34306ad130627b84c0897b13dc25e44bb89ee12ea25fc4f7097d457e1b7915e87270db41c9521786e2485a934c21123cd46861a391a0a4cf)) (q (ReplayFast.packedGroup 6 0x1d9439c477981d61de2619ca3716420cb458c4c258a824f02610c6f50e31307661282c31b62324415e8c4f183a34246338d131966341a60ecc4f184a0b141618db11922307461c8d1d04d632b49f38ccc983b308460e8c6b04d6316c9f38c5e98431b042c686c90d3a310c6108cb31865308611e834304d630846558ca30d0a08fc1a68ab4984303d42fd844f004a08f41a483431966332411f82771976308453c4cbb868e0d2453a4cb3a33e314e40487552339310e6218d2304d633749f38cb2989f0af41628c531a6a346c1358cbf27ce33b2612cc25189e0af468c8d3104d632ec67493e7869a08f411f834906864f9a612c271184a0af46174c2584da309411e8349068630cc614823f04ee0d3453c4db19b6214a42928c3904e2355a6d8d3f10a4e0b1462982711b614fc61628d5ca7df004c04e53ed86ea468c2ca53eb8982139a8cfc4470bf6467a9f4c64b0c3d4f9e13b8a78a48315d44124d6f893a0ec25f1c31117c535968f787510e1a4ee26a7c0f5023128f61cc83a31ac908f651e8347069247f411e4d398a2e09a25fac06900d632b49e98d3e847b0ddc11e8a3c8aef15dc9209164847b353c9d8823d1ade353c9d88bf5047a0e7c69c4d6f872e0e945fd4d4f9a9e08f46b793b1073230329f2c5110b454f8e28b85a2a7c304d49bf93dfa31a055a59bc2f1166d4f7634c862aa7b71fdc30f53d9894e10c29ebc0c500d2022a9eac069011d4f4e1a2834927a316240418268a79f15dc1d753cd89ea029c0ec423d868e0d242a6804504794f2e2be91c4a793003404e53c7879e165a9e2c4a723894f0623f93bd80760e42650c0730aee0ec264ec46122ed32560b7830c9927181c3154c91868a0d1c647c1090c220aea646c57d0b45315e3f7859297c70004001825d22ea0ab2529c40101d128f636483450d820d241a18a3d04d609c46478c8d193a32545298c9305960af4650869d19221a141888aa515da0a3c5a54a53947a32541358c8d191e09c41a286d30d820d241a1834d17c60b14648831115ca2a6c1488293049625dc5298b4697c73254647834d193a1b2436986c106920d0c650869d0d0a2be455a82910526092c4c68b8f14a72f8c06e85f2947b4ef451e8a531929308617a82f318411d362fe80f318ae0aac3b180eb0e3e200c3a6811898af0bdc17c8c218232493430f4a539926323c62b8c2103c207a41a181a3069a06fc5234a3d991e4ef462b8c210d920d140f081e906920d0c16582bd192a06fc6508c9103464f0450b8a3d144e0c441498c8d149e09b47cf8a5319394f0664a834506924f041368c8d062228549e1c28f14494f066508c950d921b041a48c9d0d3a1a14519828f1445294e3428a52a77b323c64a82c319220b2464982cd068a0d1c1a1834d277a4f049e1826d191a0c4458b82f702da27929e1cc951926328436486c1068e0d0c64e869d0d0a2cac17b816d13e94f0664a82c319220b3465086c9068a1b041a18a9b062232341368c9d277f1a743428ab4a77b30840f881e106862f8c07180c50496253a9ddc5cf0b294ee60348090a3df0c442ba91eea76f180407b8418a76b119c8bb53b38bfa187a90fc607243d4ec61a38349275f00e411a51bd880246f29d6c33d0cbe1f8a1a9c6e9040e0a841a953ab8a260e3c216848c8c17183c305468f8cbe1a3a99ec01924964cf29d4c6330c994e9e35d86cb0bdd4e96319813508f94e8e10a8356a743065c33984bca6ab1b749aa539f840a01541fc9312a73b02a40558018831306240c3939b80b6006218cc17d0cbe0c629ccc64305d94e5e36e84c70a054c9610483f326494e5610483f90a094e1e31d813905b14dee10b80ad26f64e1c352539389a606ba9c8c1350c6611ea9c7d0250732407235bc7fb0d6d4e3610b83568e630cc4398538b8faa1f5c40787fb0caa1ac42ea476da70a1db43ee5389a2d6006415882e8a70f1af41ae537b84d64dea5e4c4cd09962f2294ed29d24d54df617d937ca70b0bec099863505b11dbe406817d0662197c3b75383829612329c0c20502b54dfe3198650a6fb04cc9b5537b8392478405686bd051a00e410b8357061601829bcc187037d040e083810303e94dde21384e6a6eb157c1d45373883e125a9b8ca0509a626ca9b7c3e708054db60068060a6d71b8c96ec20525b94da61a2818b03e94d9e0c58328a633015498c53438b8a02e41f2478382724d0a18dc31b0ee21e0a94fc20b253d1dbe3b7831aa57b198495e5365814607ec1f992f526c745c406851c38dce08248e15361816a08bc1464123824600629afc20925b34b64069520389de04d49018504a69f17149a74407a50e101a9aec05502b54d6e393876aa68b4d140d653599772134c52e47af8f5e1f5a9abc0631c194d5693592750d1920863b68820a4ef1b7493b5353a4960a329a8c37106de12ea9a7c0b905194d360c581c2a697075406953438c760b5a971d34302b51eb697187aca69306440fa534783ce1d0a9a2c72f0ee91cc60be865f0e6206ba9a1c7250e654d06015853323c94cfe14f805324e54cf613086a4a6770cf43b78703063204c415482e8a673079c25f528781724a1a99bc70f0f2d4cd637f8750a66747c400c405da3e20172998d27524d54cbe0f380e8a65b16842f9531183fe044498889d8a533082c94c532b8152039a994c20d0389) (ReplayFast.packedGroup 6 0x1bd2236c135040a1b74930926a86f30c0c8c94007800e04560a69438800f11b46bf83790ae61a6c6a981151b422c346cc849d087a00043d28daf0bf6106c003800307621e8c3ca47a5961a366408a8da108da35fc24e869b1aa610f41bc80011a26340453082c7190d00062b987b90f761e943c983b100021e52530c69b1aa604546d08b0d1b3210f41bc802501ea2982586c1151b420de434d8d5309f213dc1b891d71a0227ec6438025089603cc530c4790f2927ee22b9420822b27ec3cb86370d36354c5308c87004a045421d8d2e94c3119408a49fb822a10ec1bc869b1aa61e540128465190d221e01586f4822b0de434d8d530b1a27ec36386bf09ee1384271819b110e31340de8c870d3a0094a1894230f2a2e7c6cc8797082a18dc08a488789ee138c27083790d36354c293846d1afe15cc2c6806b00464c3234dd1770a1236649da8daf08da35fc1bc858d0d8e1afc27b84611b421a6c24e8683176914262299176879313e427d941a86f30de41e4850908ce354a284c3c906f210ec2368d7f08aa11ac2318d99190e368407a8025093a221c1ba850927e6106a443c379079211546cc846b190e009407a843b08f10f261bc83c91b42119444346fd8dfa1e4a443c3c91b420de42288c871b3203d41e48da1110e354c0128daf06f210ec23c919c910f11841bc43c99b1e130c1bc943906e604ac6a98daf087613e427b8c8708e600948ce837123ae1e5c680863701e604621bcc4f909ee0de46cc837123ae5084219921728463404643800f0a2617e46d791d91ae60f246d0844d13f613ec1be8b92879313dc8bb8bad09c2138c6a98677033614a4310924d0f190de61e48c4d09ee0de46d785fb110e36848bb84e109c6354c33b819b037a14a42218c87004a50d408e488786f236bc2368cb886f336a444383791b41221e27b942486f311b46bf849d110e110421e8379190d221e27b8b9e879336a42368d7f09ee0f245868da1276a354c44394231b32127421e8b9e910f221c22a8d98910f2c349da846b1b4211b46bf849d2872021c0f592ab0876354c011806b06ce27ec27c84f709f6321c0d280f5110e298408a871906fa1bd46b9802707192c3634c846328890f266d78b0d1b420f249c194211b3217eca1c84f722ee354c011852908860dd43c987f70c4219dc09384e4a70711941e4d383190e0f24a215383810e353e0f181eb09ee06fc2714bad8876113c5d64d2f88a2353c6cc4b0d9b5e11b46bf806b288e34bc64381a501221c2c38e8b0c9a5f511c2368d7f1b5e01ac9c18d530a5211241ba87970e1e02440d48d2ea88f00840118c871aa64e0e2368daf08ba36642348cb9887e35fc363940688bb1174a104b0d80420694226811c88db11b46cc8a6789f213dc27d83b9076e004c532c517087111e69c1879688db13dc27d846d23aa3132236d43908f2321c093846c88df0a5c586446da87211e4643941d1b5211b46d0846f025627ec27b8d2f0d1206a4532841114cd11bea0e846d0d8e1afc350446d88f2321ca0e83691b522e5465c85751a5e511ca22843b08da11bc6a98daf23d651268d191dca88f1b1c35f82cd0d394c3633b8da903364c32a22c4f709c12e5627b84fb010616241df447988f250746d44479821a0f2423b8d53276a32746d7858d010e1b1c35f81e303d636840e0869b0d06297a23bc02101ea0da42228b9523d50f260d18d2e878f11e423b83c9078e4722a21c43b08ca11842288463190e354c6cc8daf004a467407a8b94a8830fc4500543f901e1952a1ec4f909ee507aa1dc4f909ee13ec1c5838d0a2200341df543989f2125aa1bc119286b49343105433825a070aa17c4c714092ebe27c81e303d6070c0968494975b45dc6a94ba9a856140a5cac713022927ee5d689fb172a13dc27c8ba91756078c0f5942f0b422ebc2638da109c2139c094809b037d50be36886bf0bdd363e1bb8d52972b13ec5ca84051b1d0de61bc8d52972b13e44c984f909f650bc1f98b94a85f13e45d54bad89f22eac5d683f709f650baa18c44f088a36bca118d98975b13e45d6542f8806363a94ad29506a950b637383fd23c650ae94685daa52b4a543c349fb89f227eaa14c2770455509e07f8438985b13e427b80ed01ea03cc6238c2d0c2210e2a12c69909c1508627c84f728412f7e5ef8c4ca847181c90b542181fe10caa0fc37123ad507627b84fb0afa0eda5efc4f909f60e941cb8bdf187e506e01d838c8d231b7434854198c6604d4372830106aa1e1439287c5101e056c23e839f0ca9505e339819706515056199833113c94fb62b9852727d94abe02292aea82713bc267861b0a0248cc32851b18dda46c2a08d1db055935be0358d6ea81f143420d540d8e3a1c2a2e6d1ab0b99501e20784c3280d502e0d19198a813199c25c5407897212745cf54058b120ef2a01c5c9080550062e4840ca7ff01ac04753fd82ea059c0fa53fb89c2063427553f9831a13029fbc82105b117362e68594a7eb01ac2b983ae8e73467c0d188090e3e4662382c7050e714fce3df93838c6e04628bdc64527051cfe035857322f60eba132c26503260c8a152c22b054a1d6439f53f1855a1e349e6c3310c4136c63f1880d0ca934d623f83e49a47203c3964d1381ee180420d4cbba79a1f92659c007055931ae3bf8814989f1fdc3f84c43855a))) (q (q (ReplayFast.packedGroup 6 0xd8c8f5475b843a1d6a3c5c6eb0f15117e22f921ea37b02bc8de52418dde493a8b3c4f722cd485e0ed81e701cd482e55b83f315754766034857504b5475e25383bca25b14f429f86d4a1f7136c87d42d78c6a0b5a895c25f282d43ee20f8e5ca1eb004c06f81bb013939760c684bc9cb7016417b93809cab1b2c36286130b6936be28a85649b53010c1c64145801e05149d54da18a8a0e3a4c7c03f03e90fbe4c7899707de2e5a4c7c3f907d6263a6b7cd6f07f20fdc4cc4d6f932e0fec5db4d538892113c7ad4d379b4234dc6b7839f1aa534de6d08d371c9e0e6c72a4da19b5235bc6d08d529b5334dc7254da19ade0e9c87a4d539aa644326b7c3a31add36766ce8397072a451a6ced139074244b26c1c533045535be1d283992255354e1d3839d21f534de69b8e69072e396a69bc3a1072a3972699c4fb015e07d2697c36d0a9a198a681c4c924d521ae435851c8b13162404184dd077934062de851c99d70a6405083fd26c6478a411c6eb1045338604084af07793366109881d273613dc9a44ccb83fe06b2662c20907e64e5a660c1fd25f532c6371937e995f360c5ca8cc0994b17f41554c998dc6081498f939098631ed420c4c2b853e034a3d2c4fb0f49304e3e0880c893b1274a078d6e89cb06fc34e84e497fb4f546584bdf888a0dd25e6c17700c12f1656883eb15892eb60d386870f712e4e0de84e2872704341c94b85843a09dc3ad4b0d97be30f24fdcc79172a31722e6c393161915de1388c8888df31fca0f8c64875f06f427b846509c50e4e1c983af037a13dc2718465072511a634e84e6875f0e4c0e08c1f17be49b461e43938d8e1afc1d786a108d20ebc1c982cd08de36cc6d286891a6d11be23786830d0e34ca237cda308bb1a14695439388d20ebc0e080070da21b1c35f81e303d617bc4fd845d0726312c6d1826b0b9e0d746958cb706522e3c5af834d06222f1222ec6d103e61afc0f184f7179a173c628826b06ba1a942378b84872727ec27c84f7175a173c628839304d629846998cbd1b02173410e836706e2475c22e8b931a06356c2fc83110a4615da5d6c4f7176527ee27b84fb185633ac672826b0a3e332c65289fb23aa33624fdc575231601cc3f691830f3245941d88311093a3314a1e8ce08b9b360424e8d9a88d3320c1d78c89000e1b4436386bf09ee1a8463085ef0b9e2eca1d7c1c1075e09c460f43af859a001c36386bf03c607ac16182c9064e0d7c1388c35038a3154618864b24190dfe07b8601188507060e0941d03822e5400384690a3e0ebc1bf8c5d043a15d42e689fb08761144231846118fe322c63983691b5117360038469075e07045ca8c5d0b9a27ee5d68d008b9b320c2ba837f0a3e10ec2e68c8b08aa119c63f8c7306d247ac3c887ef277631822e6c575043a304c3418c7308a631fc1b48dae88b31164a1143af800e11a40e0917913f60ebc5fe8d531b3a35221d7cd530a3e2e5427b84fb17fa32bc64c8d49043a01a42ba846506d236842e687070fda350c69784e109c62fe433b819b0036164c1d7808a97fb11946978397074a50ec5fe4da98bf649bc8f549fba2f2001c28f8b9513f60b346d48caf1a9232646a68d61043a15d41b486831b5f17ec8d44da989f20e5c1d2943b092e05b45fe4c1386c6112492091a323d511a600381c108d23222152c27705490e4e27c84fb0a6614c41c94469a87635d41cf83971826356c2348d2e975b2eb41cb8c769b4315d43ef8d9d8c0217ec67d82c71ac107060e08b0d08ca48ea6ccc0f70559363e1ba9337012135fe1668db29af7066c2714d738bf61a1490543939aea0e4c64f4d678c6a1f8a601c3a5072e0e846b383c91805354e22d94209a8310ec91d4d3d84161bac9388354961b2c341bb8c73072e001a5ffc4f902ee125a586cb0d06ee31ca586cc77175a001a0e0c00703820ddc6398b0d18ee2eb61e483a517c12c361cb8c7286ff13e427d85330a6231641c98c7683830704234923a83830dfc0e08b0d000e27ec5d68d7b1b3a01ac5ff8c0507920e5c6b44bff93f62ffc0628ce097ff1124011852306ea1e5c387808d035234925d6c37f03822c340038bad17d20e945ff4cf387e6028c9af4bad975a2fa60b69438975b07041bf8b0d087a008c003852306ea1e3c3da8bad074a0b0c5f44bc585860b246794b0d800e13e46a08d61178a192c5868d0c993313e427d85330a6232641c98d3c978b35844fd8d49087e127427c84f7178a31360958496973b00e40304b9389f213dca1343ad93f636521bfc1c106fe11a41d64b0d82de125a1d7c0bd0b9210221d6c0071a9a13e41d2849702da302a1bfc37f004645dc6a6437f9b4a50846ca85fb000e14846be806b075e45dc6a6844309f213dc27d8b9d173e2e4c1ba8415075a0dfc3c743af843e0b0c67f41c1989a0b340e0437f8f320d9c1d786f50fbe009c1bf8b0c990f13dc2658c869a5f13e465cc16d0925298e94685d88383508c04381e303d613dc6418c79038231fc24e8cb914c610f4680d17718e532e663c8c83284631fc24e86c7280e13dc643c4d1176131362358c8318f231343da843b058a31945d6845518fd3136035870718da06a4048802308ce31ca5d6c49d1a252c3629591d91ad9298627b84fb23a91ee62fd943523311e9606e84048f470814371926b0d3748cc32a402f805e) (ReplayFast.packedGroup 6 0x15e42d154a9841252a2a90c20b0a09547e20690aca9cb1b14a7285b48d371b8c34d551d821210daa8dc12724214c9e660932706a1534e15794d3064d546631a82f5287d54561049514aa2f18cca8a544d8dca5132a8ac6e307f2503aa25c6e307d6512aa89c385008d51fe371805507f24b7c0ea947e92e318cc4b84d998bfa3662a88c125037d543e47983eb11d552ce36286cb2965543643082f510b9542e36c8b8a91d323a417988ceaa1304248bd533189a64cc2a83c2af04c9541603f94f08f43503435043a98f420ea21a8c6e506a12d165268b4506622e2aa81c4c916d15406a808a5f147f0cbc51f5501a93a0cb45ab5359a6b22f02a7fc0ff025d53f6314869e85ab04cc16a50e3a1c6173c87054f7a9ee1302a7dc0af07c153e637186e5170d50fe372943ea9ef12fc21384eaa9eb02ac02354f3841607fc10289b0a9e3160c13454ef9a66100aa76c20f0136038aa75c545071550ee0ee943aa9d32e3c5278331168d11ee20180e50d9602bc1e980e303ba123423d94e786e23402a72c6251f3d538e4f781f914995226139832704d12dd65ba948907e22d8aa70c5810775447e88f914d072e44d2899ce7122660e6488d54df815e100aa6ec4e708e5536e36286bd1f3e118c35054d980ee01d40fa54d782ee0d7a905d20b12a1535601f838ea91b18cc1be948d08f91e2609e878900314cbe0ed932ea9a7079417454d196d60fac5b154cf802604baa64c1dd29913b1e2698ec725ed11ee23d848ca93316ec9f948c18c4a184a430c86105f6230234dd4a90c661a6a3b5c2d70ed61d9c3ec8727101a14040ab844d0ca11ebe1f5837d0a0a1ebc96843cd814e0fac1e64d9d9b3a52623c4c12102f11a9e18386a6835b07e41a887850f121c9439781aca99b04cc31a93de8ef31de419b54cb85d20b9c0a38238a99307b407354c783b60d72a62c1410921530e10f837ea9830cbca21525fa4be49aa97dc20525f552fe0c582af064d48ce9198652835b06b40ab54bd8d8a1af434e534586320cc40be9344a97714f42b24d018b823402a23c139288d52e60c5920ea4c30b2c34e47838d8a1b2c21086270c2518ee18392c4881f18ec09c86c50d961f143b4840e8d4f0acc9624657840a044493089d888f7108424c440f88f61e0c20782a90c25194e32b86a70ca552dea5585f0a96b02ec0fa4b9b87d62e6aa59c4c103ca123272dc1331cb552c605383cd82720f32998d3310d1d0f361be863b079952b624b94ad0931428685690a1072e4252a57c453091936766ce9123073643faa56c41f22f5498e95c9262a563137495853dfa7be1942a55c5b9080952a637185049fb33f641d28fc6a94f052c17654a589821144275469183f21b6426993310d21528e029937ca943081410089549d8f47449354ec59d8a192c7634eb59b8a3b141d28eb4a9170fdca45549f82661b849be93810ba61c9c409940a90430cfc31d8821270d1eb636e84cf24d50f363d683cca35f46bc0ad549d89a60ccca13548587e20814a42549b85ea502aa4ccd9d2221525e157920ea52f04cc16b478b8dd64a5c3c554958dce1412a49c13302ad524637384fca7571b849d5548f8ed20b62a46c1d50799522e2ad9484a7772e249dd8b24a9130fb45b954878c6a0bec32a54858dce4e4c28250bb8d121a1485d5373a6e61262a41c197031e10daa40c14b05d544de73a9121073244daa3fc2090a0a45c4067547d88e61242a3dd0951c6a0e6485054798ece0b62a3bc1fd0fb70ccc3ed5475880603920e8c103086d057632b88130e4e05660ae81cb02b106b60e881aca8e7519c02285c51b4151c623a8496a8df126424b84510919458e8b190af0b9e42b27c3c30313e137ae7c38e39048637aa7c3c24f04823e1aa36d0bd1c760e9484e546b806e1232a34c635289d519e022823896eb2dd41f58b86a31f18d48c792f4a8cb18d497d54638f5e1412a30ce611cee0e5c72c545d8b9e443a7a8d45d1ea1517e7998d531ec151762e985d11ebd3d467a885cf1e9d46ae8d58592a8b718d409991c8a8b300e401b82eca8af1b8c1028504a8ab04cc96e5453a66e47aaa28c769270d086610c81f48f431e842824815901a20543b3877f05b2072c1a8544f8dc6503aa1fc351287e1e12a26c20b281d512e0ff940ea88f0df423e542584160fa4a12544384165092a1dc1ed01c550c61cf83a521f9509e7c991c10f15509637592a50f1550860be882aa827085c1af540f8d3614122e3cd33015a171aa06c4630931502e31a8654a4df49bc8ce5407807648029f9c5c508054fa691985049f4b3e941208e76a7771b8431a93ab8baa195440787f8a72f02b414353938fae1fec2ea4c219842046a9c8d40d01154e0e0ed81e701c54dfe10781bea6c717f407982aca6bf008c9f65349841e038a98fc0f319494c660c3810a92bb079c4ae437f86d20dfa3dcc4470f714c4e1029312a407081490152fd85324bf215cc51b05714c3629093e8975b11045d64bdf804a2f7a97dc6d928251ce62928738a3870fd48e152f783fe4e4a97ac20126311c561038714a5bf0fe496f521ba762486a681c1ff1a0533ae1048ceaa3630d148d852c78042502a955c02306e9462e293918a979313245e4528d840e4bda938c209258d140627785008b371b8c2cd524d8de20d7a18cc3310631487e0ff92f4a3d7)) (q (ReplayFast.packedGroup 6 0x11ec8be94212576084c36986d101b205940fa816d00b656241f483770b3e163429e95650d8a1af42d2958d21d233640c4851d0c4a1a7c16784c309c60adc24781cd15765564ab48ab329162ac28bec5c70b424fca2e3d57308f60ddc2cf85a12abe14f402d82132aca1b2c0b282710b8e45f42a282eb166a4286850954321360e548514f9d847e09347ce519f8a4a467a39cc0210e711f0e26287c288b706f422d550b8dc6542aa7cc6e129f14a5e17d9296a5a316cc96841458c7a0512353c63f0d4d4ac633392b0a9031914a4054678a9a519a1e3c4f5078d310e10f8c42a62f0fec98b453d8a7a15aaab9d57308f556368008ff5072e3fdaab9c6c50d7a1b2cab18499092e1a7c228947380c251ae01d946a966b55cc59a947316dd2cd617882ff166951ce17c8b208b8f1b4c90b85c701cd151e2a39472ab1754d455c558987a63682ac3c5df297555ee14e829714f554762a2851c9e2f3c5cabd951d16dd55ee17f830313d9547617e8a02a2b303742f84a63801e018248dc2530e8a1e122ecc5d9143124365b68b53065a296a2ecca9d065a2a9a207c9131236104448641cdaab6176453181cd2af6103c2b08b8c973354748ac83eb173156160828198aadb00ec6d0555f88f605dc36582bd23ce0184a2c830caa3b45645db54db851e2c02a10c03921691f363e68790a5470204259819895cf111c75b4a2b95ce2bc41968a2aa45329dc508832d14f1452e8a584451ec145f68f490b4a047408c8be9228978b4a8c5e25261a4c23c042248ef4a4c31134225902096170a3c14e8b0a88f7557c23d926127561b147cf94db2a394986aaf847b275649829ddc5e301c94eae2f080e497030bfc5044b5985ea2a3a59dc6350aba4eaa59cc2bd05d92c3eab682f105fe2cea2ecc5d92ab6298c5c082932af607fc5134a63851e0a74a138a31065a2baa2ecca630bb22e245c3855d277517662ec8b0f167229a45ac8223065a3da22ecc8010dd217640fe87f914d628e4407855d2935298e69e8a6317032e345938b81149e2d1ca7c833f02725082531c6e714c65242ac1c0ad01c556061968b50aaff151c11b53938d960b14174440f8b4a13fc9c987d5164e103c5c0555baab60a3c14e8b0eaaf70a4c9c9855d15ed54ce373953288f7557c369957b2abe125c23d80e4aafb2a241968a12aaf7084cabcc0e5270650eca775555aaaa2aba400c8012a754e4e37393930a05555eaab8ab0aaef383480082491ecd55d602c89f0aae72afc55382f5151955c636286bd058a1a72930c6c50d7a4982ab7caa710462aea951cabb07e22ada751c801254536ee6dd83a51d4555b65c482f9164955ae5578a9305ea2b4aab4c20b03fe285aab3d0011fea0e947064dcb88920dd26e0cdc1072e372a89cc3a5073244e2a0cc203283154e63ec949090032004a9c53cf80e64f3aab2c21706b553fe01991e4959704f491f4a7d94fa2aac14b8aca9e37007c9f64f17938a2afc1808aa69e273c4c78d84431e2d2266455889505ea226285ac5470471425e84b844f088a42d284bd09f088e425a713c5fb0bfa389a6efd4ff1bae377c2218de6a9ff53fc22784451cdd53fe72c84471ca1116e22d94fea04748a4223844f2031404e2fd86209c27384c80b90131c21384e8119013072a384a811d0231c2d404e1ce83a32025557e36286bd04e21a74314955eaac718a424c55618aba54aaaafc2cb2a3b0b34a8e52db83fe4b6aaaec307027e48faaadcb8705262bcaaacd555284e555c14b8a11065a29daaabcaa1065a287aaaacad1052e2a02aa9c30d2aa345ec24b554faa9e385c81883a5202d553eaa783a1074e3842aa7ce1b074640729c7d38f1c36384c1cb8e10a71f4e3c1cf83a52025553624c849102821232aa5c6c50d7a1a7431285b4953f2abc50e832d153d2ea63738ba8aa6f0cb4a8c4e35a12a38d41d290acaa6b15842af8bbc9fb33f646ff8e050742380a7eccfd9074e54d2870d0e11c8a38f41d08e40a1c343841d383a5218d438686683a321c13db6016802b1ed9547624c821329891846308951ca61715d4034930b011d408e1cc9022a9c73fd47fb83991c194096a719537203a0e5481254e3a02e408c1cb9030936b26d4a7155498d8a1af434e86251a01551e5b683f716d52e7e2648b9eaa8b1b4c8c084ab29655316a628178a95f1264a578496aa8742841d0839b2125550608881f9299b0beca6654e3a9e6538aa95c6e52a560d52a9fc103086550aea4a855b285523a62ad85da90c32184474553d9eaa110c7984ccb82fe132466548c18d8a1b2c460553b8dd20d52a86c48d092d2186a86830110c154e637485d8a2fb45f477d553787360e8480952a5a54a46fa760c3991d8154d61d18fcca5271b9c949553394c613fa953c20b0dd64a9a4dad4f3040607f44da4a41aa660cbc1998a40aa672d741968a6ca9ef12642118496a6cf097c9b340ff81fe184a4e5d21f13964baa539c19129ed23a64748872948b29cc1978333148929ce539832d16c1109621284eaa7d31b8c9f48cb0aa6325dc4c6552f83ca07b4042813caa0b1b4c368858304d2541403d81f4aa5b186c2679354aa5731ac3295529829e1c0a99dd33b0fa1549e2328498aa4b04b40e345dd89aa17728cbc6d9232d25dea928941066225daa85c6e52a151cc62c68730aa4b0cbc199893eaa47) (ReplayFast.packedGroup 6 0x75e3598219083a357c27785631b3e0ddc6a8844903ad158e1bb836f0d6613bc10c841d1abe0fa43dd856317ba2f1a0ebc1d717412f7627a84ef172e13c45d883b50d6608641b78d5f09da0fa423f842b0966107c2148ba11a0211241f28bdd1892077c05791df266630222b1c4f509de2e5c2788bb10ac613bc5e3cbc71742110c2248d92978f13bc0ebc48f13fe2ee40eb8aba8f770fa46af836f04321acc27a84ef172e13c45d883b317b2352c2778cf909ea2e5c2788bb109da347c3438bbb0cce1a8c34f919b0d7a1bbc5db8b6b0f7630ec0d48a591cba455469a47bb89ea13bc5cb826f199e4a1c14b8afe8ac711fc21584290ac51ede6b883951aa1075e02c81d68f6702bc1f241d78606075a10cc2190d6713cc2778baa8d5702041de41d78d66073c0eb86ab23211ec636583d70919105e24383d903e9086610c87ea87ff0e8c60742199786357c5e38c71095e12b41b784f509da13bc1f48c450876119424784db0f66105c3db87bb0f621e4c63e85c9190a342c5eb83ff19f20862685cc711abe311421d87b3082e1eec66fc793233932166af8c4508761ecc20b87bb0f26119420e8c8518e131f620e8d5f07d231f4642d19d190931f62b294bb19f2337a3d9cc4509b6123c232843b1786357c6388529095e12b42538bc706de10741f48d9718fa009467c87b30aca52ec66fc5411aed1ece1b78cf917b613b41f487b3043302f42dc8d7704321b523d9c5c909ea13bc1ba87b307fd31165e183b51abe10745e38c71095a129c1b78c97089e110c63e8d9717b631140de84eb1a8e1bb46854c4586de13bc67c8bdb09da0fa46228d470b72337c36a80c90dda265c27580af23e9351e1b78cf922da55142464c71a33e10ec25784a7178e10746af91771aa2351c2238c7117862f641b7849902d646041ec8cf92a990866378848707b208628cfcd5f094e12b464b84611a8e105c3da880308ca31c45ec841d1aa213645e3836f09da467c6ac85a3233633e629f8cf8a33f357c8cf8d1e9aef56aca374d0b8b7213b489686d519f318f428e4c9789de2e825e3c7eb07662f0e27a84ef172d1fae27884ef17611fa623f8451094e475c28b84308c4711fc5d545639a020f7c1f28079016e006221ac57d0a3910766af83a107360e9c1bb8d3b17ee188c01d8521199e174c5e68d0b0c9609343f58bc30ac61fa407587b5083a351c9e0847f0a26153421a9209192e33e40768d76883b13c427985fb088e107463880f7058633e25e1c03b0a560e449e08d47178e01823f5c03b179a342c3f58d470bf6105c3da880326191fae27984ef08fe2f0a311c3a107360e9c1bb8d3b17ee00ec6af8521087657446a384512782352c295854d192e2f34685864b048e333c2e985630fd61fdc31186871a3d574621d803b0bf6105c3da8803261a2f346854dad807601826bbc2d31949105e27884f30bf6105a5e3c4ef02da05dc2478c711a16111c3258bc69abf0ddc6af83a1072a36b49408d768557180415555cf8dde0d62ae6c573076149c6269833324e1572e3738502ab931a1429285928f17082c3c555c78072017aae2c59d0a39570e1fe94a286f308040298378a80b020ca0255c1880202b42fb95bd808a56f2adfcfc31f9a0e7c6ff55bd8a9a0e3aaddc5110ad5464e1008053232556e611d85f68163165c05883ba8c13183430486d4ab6f18f436a860d091902c605886a4a9ab48042a094d5008a17daadac1f903f624d23d9c7b30f21180e30286030da956ce092924aa50b029c94255b18666332a474c8e90d621952ad7c5a10be14a96374820b07ee4a92ad6c37b268556ae0f683e4a32b4ffc8ca93f4ab530a84a9d535d84024d72ad3c5a124b1568e37395a2ab4b1b841fe95a30faa1f5c40787fb0c9a1ac42ed55a384120ff428247cd860246fa26bc44d233a1f3426b55a18a521e342fe9434950716b40509316929325245418957052a2ac2acfc5490da956761cc90209293567415082971291567653c8299129d566e957828d0b8a53aaaccc019249600e41465597a2964454a2f48e98dc223a2acac13f02f14e4e9c98f4eaa57081ca9555938a261592930c5ad0fc5452e8a59122a037144ca6a4efda4c2406c820844f1df940662259018ab23017c01a803b07c90d4e1fa8352ab1f00ec02f4e19a0360e9470c5589a07240742228efea06f406c81b84451df955ce0ef81e7013654449ce55718b0a0edaaafc30b23f1556e26f86a2aab31b1435c85eea8571b841fb942aaaab456c80455498dca047610592a4822f1b1435c85f2800704740018116aa8b15042b4551d9422287c14b8a16a9170cbc50a53f3a7f64dfc2754ef3834a06a477953939e5a0e5c79d517d86da54725a0ca4916820cc45bb4b45942e2ad41988a9a94e30cbc5384a4194822d125e5c6e70dba2e3a2c1cbcb17a21334534453daab6555223dc55f0bad074611f824d1f1d0736ab9847b02ca14f435e86c5039a1a7431286290d42016c10986d30da21b2c13995710b0645f406c958903ea1244aa68ce12a8a07428bec0e7242e02b405494888a7b45f423d80dd0a7a073435e86c50d3a18a48bb955f2ae655940b290a1166a1af436293930d3945f60e6847b06da5524ab645c78426049c0c481be839b557c365957308f645f4a1092bb2aca2cd42e385a108061704aaf86cb2ae6)))) (q (q (q (ReplayFast.packedGroup 6 0xa4c5b64c4baaf6536c55e4c498a4e148c294914e98730bfc7c34c0f94160bf45c645658a221592605c2b105c9302698d81be97b30a74ab04bc78b6a17ba112cbd91812307467b8ccd044a2f1c6568345069234741888a7697b3302460e8cf7199a08945e38cad17b2355c11e86c9068a1b041a4823f1a12347416583111aba1a743428aec981308945ec8bf5810e09ca113c0c5011d08965ec8d570d921b041a4826b044a089c68e8bf5059a357434e8685150d2fd61a281e103d20d241a181bf2451089e112826b18722f646ab8ccd047a1b2436081e103d20d2411f8d090592347463781bf0596068c6ae869d0d0a28ca112cccd047a0d1c1a18225051e088c590422597b2355c1358c3917ea333436486c10686089414c82951a3a089c3f9870d180631bc16693bf1ab9300e01081a30121089e5ec8d5704d60d241a293d11a7e15cc68e81e103d20d0c8ee85071aba19dc16681bf168908965ec8d5704d630e468e8227044a33da5fbc7f523b9089e1a28347191e0b141618d451aba1ce4637422597ee34741a4834527a234fc5ec8d570ae60d9c11e821b0d921b041a38225059a357434e85fd0d0a46a41138a98844b34741a4834527a234fc5ec8d5704d630e45fa857306ce333411e821b03c207a41a3834318de06fc01080f303464ffc383870f0dea1fd41128595052e28d25fbcd1d04d630e45ec8d57199a07840f483430a4a357416682cb18de06fc68481a3069a285a5edc331167d2f6668e8ccd03c207a41a4834304da09c46568bc718722f6467b82c318de06fc0d18a27069a0af46844bd9987208f41a281e103d20d1c1a4831115ba0b4c68482c918de06fc5ebc1a314492f1e11e827719592f0e18392ba901b16cca5841cb8dc6158417c82232816503c40681cb28f128ae17882231ecd1fae2ba85988f6f3bcc73e81a71d251ace52a8ba709a62e821d6c3ad07d21edc1bb8d4c875b0eb46c6445d843a01a437a43ad86ee353451583ad0fd635f45ca8a61196e312c034941d1b46149c8f585750d661e4464187ef059a166422e8da48fd70ddc6a68a2b09f21fac625806b0d66320c62684908d670eb43598d2b0346046c38d870901210eb621d83ad1b4a0b34a118c83088a36523f5c3771a9a2f1c6418bc30fd610ec22294231b291fae51583771a9a2f5c3f58c0a97af0ddc6a684fb01ba09c42058da30b924fb25e1ca2b06ee2f0c6a64bc794560ddc6a682cd178736946958529075a09c46d1857328920dd2515c3771a9a1b4436381f30d7e078c0f5801f004600946058c4b1906037416682c9058633941af826b2b8e018c6d28d2b064e32dc3528c9b0256049c1d6827714552d4610d94fe83af13e427d81d6875b113c22183ad19051fae27c84fb074a0e6400381d71ad91ede27d8d8d18060e541d180071ada501c60547b188864aac76c90128d6703d40798cff287a3652335c0f5088e193e2fd841a8c47188c78884431e15188e227844520f118160c8810a89db1bc42f744afa8ce02e4ade442989a607fc9aa4417841e026c0e243db83fe4a721d9d57323e9075e2a0838a839f13d42778b9703ae073c3f583db0d7a1ae435d84f309de0fa45d58417076611fc1f280af0c561bb46b743b389de0fa40e786bb0d721af41ed87eb09e62eac47983b2882f23cc22a83b38852105c1d9866a87ff1bb431543db89de188c0e786b903ae181c1ed93a11cba12f40f284af03ce1b042778ba116a245dc24c83ff0dda2f621ffc51b0a2615946b78cd907fd12be31381d687b7075c23184f309de0f6c5d5442987be2f0c3a143db839e075c30386bd0d721aec27683e9082e2f0c3a184af0d2a1b041ed84ea882f10a41f243db882e083424c41cf83ae0f6c23181cf192d0f6e27786230d660fa41ed8bc708fe2f721edc6b30c0a079c1ed87b70d86120425e460587661acc0eb83e91892193c3028c0e8c9f13b40eb86b30c9e0fa462483b3181d193e30384bd03ca07a43d886028917065c3398326839f1acc0e787ea87ff2fdc1ff8d5087af31ac32741cf87ae0fa40e787b709160f7c1d9836f0c8207c427681d70c061472245c6c309162f0a3dbc1f103da13b41f486d50f6e0db41c1841c8f6f123425883de87bb1fb48d243d78d96073c0f683dd091a075c30394e6876b0bbc1af41cf8fd60fa421d87b706da11fc242838507ae1d0c1da84ef23762d4421d917709322ee40e78bd9031a0834972918117b62f5a5ecc4ef177610ec52c84eb09aa0cc469441cf89de46ec5a884ed039e199c8b386d514b20d0c1a38bd916d62cc41d0953687af10ec3f587b708fe0fa436285b907ae4fe46048bc697ef0e841d38bf68f6f0fa41f083e522ee1eda5edcbdb088a2f62624c5c107060f923dbc5b907ae52ec3db83a1073634ea607c36f0a3910d61b784349787079c1ec84c08cdf0bec8c741d789de075c311c4f11761158e1ef83e10d9610a60f6848c83af2f0c0eb85630c460dc421486b28c4713cc27783e90c460f7a2b1cbc303ae0fa4359856306da303c3374c458cce1302607cbc303ae1acc1f48563070a0db436284c1032b06540c88018981313ac0e68d6e97bb0f7c1f086c526712f1e25c84bb0d8a4d1a3ddc197259d10a62148d008cdf0f7c3a1847f0706079c20e84c08cd70e0c28e4563a9660f7a20ec66b0cde147210cc5b90e85) (ReplayFast.packedGroup 6 0xdac28a836d0816017c2b48d36906b239c41a92691989248ea2e89230dce249aa2ec6e10dc624828c9c8a71246248443789110aba464a662d30526724efc1b6837124a24bbc36b86bb28ba227445488ad1146225c45388ab09ea028c2d58cc50cba0cf40c282090fa21f643f287030c6604c424688a0a8bb36bc20488f5053e23ec475855d07ea40c21adc21106b520d641a88e68e2f1c5c492544987e60ff4482544190f645ec442491f8d720d7238bc4c9123d11ee23d80570e2d508e37083798aba0de2a04c36f06e2502241ac8350b1a4efc475887f284623f497788d311e6197c19883f324ed508e43f81fb113620d49df88eb0b1a168447a88f3053e0fd42d59292906b4efc475887f106a23d42d5889b053e07ec051942311fa1b6c98b4835906a0d842e486f1236623cc1f492ef11a6508c97c88fca847573c16586a2a83b1bbca63920e9217242c26684d31231242e44584c711111356a0e84d509a6242aa0ec883099e222aa09c12d08e5439e87390eb087a4332a07c3310d1d4efe2e2836d06de02e41f353a183ca07740e15381a7020a6c1478842a703210414a8892a6ef42dc1d28e36a6eb0db41b785b907cd4d1e2dc83dea67306349a841b7817206da876d0ed24a14cce106812703851ec629487b0a53b08440e15205860a333255bcab7157547d61069368a39312bc352518193220a6c5b24309842a1bc4184835ea0f3265c14d8b6a87930cbca9643bb87920eea6d0d07915790f2601d958f015a0f249a78da105190f261a4803b00c2563c056959b042646041b695bd045a4a1c1e4830700fe4e228ddc6970d261b521ddc03b0776017a6d2cda515de0a444c14d2b8de234aa8cdd19b12a146d694085f4a35f2a0414a8aaea28746bc56843bb80760eec0304ab7943252745604549880217c21e4c5490c8a4ef20e5c63503950eee1dd8b0b18950ea6373855b07510eee1dd8aa907922a9a554c6f1249d0f2601d8aa908020e3c2a4941b01b20fa48dd83bb04264a041e4804906f60db455b85ef0dae1b048c0931b16d62dbc52381ff25ed2ade06c85e90b422adc11e823f26652ade0a082130daa460466c828323ea46d2554c213250217c455480af04e2039a554d2810776519c01d838f0a26506c8dd85f50dda4b9c902847f091e45dc1ff8ab7155e2acc55a8aab1552186c1f591111ea611148a14ab78be209c49f991c916c90eee1a583bb18964a04024837b237617d41f48401253a082c3758ab7051e4bdc5814ab7956e29eca3192d0a66708f412181771a2d4c1e197868ea5ef15841d443bb86960eec6254afb815e100407343bba5021bb436b834b077617c41f4840106ee4a74105803b071e144ca0d946706f648140bb848f08fe1414a408afb0c561f4459a87ab19064b4457e43bb82ee1ae41b6821328ce4a0496785e901ce4e7497b86ed007602bc1c785110776259435d88290076084c07380af06ee506c0a2928128ce4814247847f0c564c1c8e4828f15f94c1e9838c8315714c1e1a58b34a5ef084c94092cf0bd2039c1b6939d242e5442967c27122b14aa65708e5b13a54a7657f828f157549de26981ff24ed48a62548674a3eb460436a81930505477e2588472a393565c1218ed6a37716e4ab651af92aa0a6454045798af215ec36a519f82660bec9c0519b954e0a5453d5191a93a24ea8c7d4d92969438e4de8299125d425e0ee81ed26020d7283cc5c91d260a844a84a718d72184a2bfc5790afe4a82521d4e914e2290c1998b5e94e30cb45384f67a69e53847b34f87853a0a6c4cc4e9393063a4c5534f8383be1af43524f678b2e0a22789c7ef0a0d3c4630384368ba73c442e9945c9e2344342e891209de7456c8714b7b950a0a644ac400584ee15d46c1800504b52c2e18593a295e32c2c578829316f526269bb84ea92cb29cc27347fd8ffa26244b24e93853e2db26d2c29b051e257a57ac1df05192626148828f131125964b2829b15e90eee05780a90775368e2fe82ac9b3f090c7c14d978132533a6cac94f05ea252a6c9c19f01e2046a6c6c6bb0d9617d213cc279239132ce1888cb304b935f609a91af274935de05785b908021d0a6b8c3f7292a1f543cf83f726e935b632294a68ce30854aca432b84ce19c419544838206129c228953f1a8e120c28b8ce103e9357e2c284ad077935761e795bc9aaf501494383b89aa301f41e883b89a9b12b4ab84d4b847647f401e86a49a8f129c21b4d4589a2208a400c2f3052e200269fc5990e7a459269dc17d066206ba4c6c98d12b60a8455a498d853a0a7c4c64ca588924aaa114c0eb043617f407987df0dea08a46524d358a2e10da695c21529ad34a627c93069a3f144c2b5472fa5d605f44e5877507d21cbc073808725ed2fd62c68bf49a3b182c15d44bb8322109c25d4d0b9f4e3f8c1888ff291d31b843c28787101e1fec4744d09853a4a9267fc33f02661cd267bc9ff288227da672c6190b221a2a667c1e5064d0d4e05183528f9318fc15982ec894b140c3e484a486370cb4954817d063533363788358996f0fcc90f4cad8de2504a64dc30506ad325e14d82ff237d321625484309907425c7894c7d8c2245ea638c8e70031219e433801898df157412942ab81ee0aaa626c6cb28420baa596c57d07792bee5968b6315f62adc515c28f1455312e6258aa715de)) (q (ReplayFast.packedGroup 6 0x22d2067c6dd040a49ac3eb916f0fa204340e38087246213bc0bd818b11a6211c19e876d2a52033a1bfc46306fe04b42148f2526720f1a214c2c5038e4ce41b78371078e3d547a38f0d04d618044598ee8878f131c478437f887611ac1bf43b588524d54102885686ff1b741b6836f06e20dfc7908f1f18d23c8c79284d31216215c9a884b9040a05ec0f281e70d861964362848d07ce22141e3888086ff1b7430a84ef06d60db41b78371076a0de47aa8f311e8e3cfc3a4830f0a6a215c44482050cba49ac3e887d3100e0dfc345453586da3cfc1b78f4706d63cc41b88f550dba185427781ff24d61f543e887d3101e201c1bf868b0d5a197448e865111460c0c436437f990219f42b98527058a3c3410f837f0a6a14e43f1474986d60de479886dd0c2a005428c917510be21f446c820502fe0ccc68180c10fa609a439588071dd206ac3a48cb6a2eb0de400a8519065e03041348ee906220b1478643b58dba0db41b783710f764d4425c81db03ca1b0c35c848d076a0cc41978857111e22140618135040a18cc1af82ef27bd0ed636e88df10be21f446b8633026a081419993df076a030a8b2c29d1045425e30088b29d8f0db41b78ccf88061034662c0af07cd32de345865f0cba236219dc33b0682030445b4c998dd20a5c2ed4c7192064efc45b476d814602843b64c4590fe137c47e4c2b824e495257acb0b018524a61f483f4924b030445d48e7802e004400a886691c3197436f868c91bb07ac36a48b381ee225618882ad22ea45921eec18b064501be3ad918307b900be037802e902f1eec2744137826e0ff440b48758dba3b1a41bc2af05ce0b943618cce906b16b42d5876d91664efc47547358b5a16ac48393bf11751cbe361869c8e2f15442f745ed8bda16ec4594711867e0d04457468f8316105a250c36f06e23112204c6290d450fd61b6836f268d0f2e198872e86f3242c38b88908187005c008801518e10306060937b11cd0306473876d01820de41688847277e004428a80c307964c14440889111160fcc36e823b10ee17dc1fa81df10ae0c2c92643f580a60bdca2a43cb85a2030c42393bf07ea0f2c4408891111a1b6c41b88768797211c26181330402053419f82d1277e004428a836d06de0dc48f9925112460bbc35d86b90d7a08ec9fc9097051a123404f919309de512428187d10fae1eac381916f079622a4a5189268797102444e88a1114622ac1e584a119311026100805318550fd642384c3277e1c443bb886910e221cc2d5886f10b20a7c39a40c3a4820fd493480c310ad0fd637780110a2a51741ae40c3908e130c9df86ef01860d721bcc0c111ce1db442384c30d1e0de43778409277e0c1490280c306bd0de69df836d06e20fd48bd8305240a0de444688a9122647e40298135124e1b5c181892128924b721bcd3bf106a21d447f889d06f2241a43ac835106e47cc43b48378402207a41ac6d70db647e4448481f853e028c2d5931681870804108888110ee222c44680a300a6512437380c30a050fd610093bf10f623144688211119e1b6444a805307ea4c0c46643f581460fd42d5829f0aba49fa347c8e701821a3c43d885d0eef0c2c8f947358aba50b2347c8e701821a3c388cb0b10ad1a3e41a88e6881349a443d40c191ce1db442384c3198a1cd406092ef277e0db41b8840912122384468892501460cf40be917b240a0fcc48b89290dce480a204c14d277e1024198868f118a481490e889d120a014c14f8e0e8d1f10240be833d03f613d4051868f1196493c9028703114e2484388805307ea30aa347c3310cbe07ec1f99277243e272c2c687d304aa1cac13980871a75102697781fb277e235445f88db014648141f9889711ba4cfc90f40c3853e49ca060c73525de211c0fd93bf002214541b7837105a20cfc09987770182235446d84f501460fcc90f87d10e0605ec0bf88d909821ae4362835d04762bd2060c133067e07ec26193bf06c205f4198868f106e240c36e882b24d63b1c2d880c10186172420490088d1f0cc40be8133067e0b440fd80110a2a13d40518cff0e06076440f87290eea34ec975808704aa09cc2c6823b0d1e454436d86dd12411dde0fd890911c2249427a80a302fa0fcc67f87dd28ae24aa39ac847277e1cd40518b0b10d11cd69df877725de211c0fd84c30e6a2c2c43a885d10be197c198817d240a0c141ac886f10e21aec99d91e28e6b4efc3bb92ef0e6a05f4585885e8eef13bc27a89028e6b4efc39a87dd161621a443a8cb710dd1cd619f82d125de07ec28d80110a3214541b683710eee1cd409881390476518c585885f10d64bac24682550d960a22a31cb0b10e948960cd84e6a2e345c48f14cc591ce1bbcae7835d03be33142fb8305244933164738cc50ed9493e1b68371026604d48cbc8cb22f62442662d24125de211c26193bf03f6005c008801506da0dc447a88eb11e6234c43386e707e213d405191e3067a05f490187dd193723bc67f917b11851f963f286350c6621148bd884a909b1b8c27e48358422326a3b6c8e7106a33143b6830906da0dc4aa8476d908a465c4298cc524d2502441f884d109e1b8c3789303249e077c41e85f704421db46815197908a214c662884f0de221549829303249e20fc0fb81df107a465c2fb87d504421da49c2545d83be56e2662d3bf0022) (ReplayFast.packedGroup 6 0x5e42dd889703be4afa0c1c36b02560dc4239815109ce04ac1b8836f0f76060628d80170182030c924821506160d7c16786bb25760aea0abc3f7238d055626986dd03fe49ac3ea880f06de0dc430a846326aa196432e84b9121e247445185612751054617f949c82630ccc57a40c789b64ce2000c00111e5028e1b683710c6618d48cb40898ab619ba014c0a3014231c2000c8e711fa00a426986dd03fe49ac3e988070e56000400a851906de0dc404480c7018223c43dd88d304d234ec5fa940e821f0c1415782ce81a30cc492140c7a93a0c0447d408983360dac1b8849b01120434a6e40bf86da0dc4462917b11fd02260bf84d30dba07fc93587d30e561f7427783612b62332c06080c30662022441d88bb11be034442980a1026e33fc4939205119d022626986dd03fe49ac3e9872b19960cc4ad880c3018219743ea8725021e022405f813305f6055a05fc1ff24d60d8441988af117e04dc4668ccd05de4e7a044c6dd09a605fc0ff926b0fa61cacad880c119961974061810f035602243e887c70f9e01ac19884a3100e1f543e2872506c20db41b882d122f648140988135274a104c20a8155018e012c06280bf10560d0435a8831117250b4a9986ff19ca14c42b9873682630d8441c88d7122604dc276410f8dba49ac3ea8725021e03444288ccd240a0bbca498844821f1b7493587d909de0db41b880d110860d042d687e481a3085c36e926b0faa1c941b6837123c21aec1ab82ef060a055c2368131026612344634029802e004400a886711fa1b74000836b06da0dc41028029111e04b423984c324d61f543929471122a45ec4678e5b115500a610288fd0dba0004277836b06da0dbc1b880290e461c943e087d528ae49ac1f484c308e604b420d890b0f764d4425c8bdd10fa07943618881275a12341e293a5110900a647e800106da0dc4aa8802905de0bec43091f310f500a610286dd06d60dc40688473098649ac3ea880f005203c68cf88c281a304340968157026621ea014c2050dba13bc1b0836b06e21da401480d1118604cc31a9297290e4e140ab8651043e03cc29082490a6600ac086801d233211cc38c84c30e7603ac3ef926b1b0605443e885af275903462ff86170ca100a63b4820506d60db41b8802902ae04cc43d812d1e5e0e6479e4029840a1b74277843b06c20dac1b8810d003a11cc261926b0fa21f7401480f102361c64075810f01a206140c181511066013c37a41518c6a4a5c6d18650821f0d841b783710f76136c43e882d10f60604443938480531f1c261801d08760dbc1b8927b01a21eec26d887d083621ec9d68655252e33fc9c2827f0a5a03cc01482490456046c38f874081a30dac1b683711192521c1cf83a521ed033e29087b8800323f430a80cf08c6000406080d110fe0dbc1b88333293a134c1da83010cb2197425c886c81a30dbc1b8888f0666134c1da86590cba12e448e400186fe033c23186dd0c2a0dbc1b8810f09720de400080c329e63e4c3ea87d30fba203c403877f01a2223c48e833311c10346068885708360c0432840d186661f6c470830110d900061b8836f097210ec36e861509de000406886bb0de20544439886d10ae216c438865d1a060cc41a085ad0fa21f8c31986350cb621720a8c6f106e20dbc25c86dd09de081493587d108520cc40cf88fb040a49ac3ea880f0de21aec0a88cb10ca6194431a865b0ab6233232dc36d06e245ec18294d311ad13b61b68371115e45ec45a41518d760bbc17d815109da22c4a6988ae89db1aec1a0882b013e029c8ae88d529a62312214c88f10f22224446841b0682197493040d18c2a00041b8836f09721b74068820524d61f544078429111e106c328830310ed10a61b8836f0972185400080d10dba067c8f0921d085213b4420889301420d0441544eda43a10a4102926b0faa1c9427688bb10860c0c029815a89db0d04102926b0faa203c30a921d085220ac04f80a1014e214c42483030ca64dd42ae88508853043400a814f013a36d2068c6dd10da215c42d8d0303fe068c8f087d710b220f48b780d0821f1b7430a86590d72043c9a88379076a10a4436885710b6340c0ff833303461f5c061916f23c2216441e80d185224d9467580a101a221a449488708853185432c83b50d721b74277820524d61f543e887d3101e201c345858d08520ccc06182cb06b110a63628659111e21e41a0841b0ca21f8c32683010b5a154406184ed1119106e1b683710c6618d4a20410f8d8a196436186dd09de0db41b7837102f607940f3848d07ce106c2698857111e21e44428881040a0d0409a8633021d106e1b686c306e2079424681db0d72196430a83b50836030c7c983330faa215c4478885101e0c04658441b85960d7a1e3c323064a076c35c835e821f16cc65d400186d60dbc1b883b50cb2197432d84b9123a22244368691021e432c86e90e50002106a067c37f0c2a118c99c83c7002e004400a8867021a0db41b780cf07d219f40f384288cfb0fa41b6836f0386077c214c3e12a1d033e36e820524d61f743bf87d722de1f4c40387d5101e04340e3808724624ce406781c3253a10a40ef80c3123a214c470928d065e22ec29ad2f111bd10a610281c7010e48c49d086dd06da0dc40e1929d03be030c180835127d21944197862d091a235c42592f1251a))) (q (q (ReplayFast.packedGroup 6 0x502426181ab042a043c0c184a103ce076c000851506da039caa6856b0d761b2c763822b8b4217ba087c087021e030c0fe832d05fe4c9a10ac1ab01e2502426184a102f60dc48b388fb042a021c08780c30dca0cb41ed88a6842b060c07884a103ce076ca0480010a360dac28a836d06e2039c07184992a9a12440bb816d0d761b2c8bd889f0ad60d7c76388990bde4f7464141ab81e20dc48b3887e830703c41b8916710fe005407884a103ce05ec19e88fb002e00440bf88f3108e1b8c0ff89d90eda1f743bf81830356219c92080c3192e226a0d5c4ef06da0dc49018c9a83070db41b783e907e60f8447540898dc202220bfc00111d9043e00a91e7013903c647888f301e2043c06080c3002a0c3c28c8269002a479c2d0930304220274139410f8002055c33084f10dda0cf447d836d06e223b43e188ef22f6043c4614157898a23b2087c6350b421b8c7c987d50fa2203c3f1949b0b4a1c5a078c923067a23ec000836d06e203c447688f311ea20d447888470f8613bc262866123c6043c47741558c6a230a078c0f111d613d4491833d11f600041b6837111da23cc47a883511e21f0c26283f10cc223bca48810fa2f61f446b388c281e300041b6837103561b2caa640c79ea6110c7964001800223ea051c6ed0b4200a60e685ee8003043c01480a3091e000428a88a10ad608ac06382ff2a9234241478913116a1bb4ad340c786de0fe41f583f7109623fc6bb8912814700a408780010cee10ec1b68371092e45ec05183e911ce031c46194570faa203c3b486e306d60db41b882fb0c6a521c94b86510aae0e7c1d285fd0c4243dc40187b5276d031e014836d06e2125c8bd80a311ce0fa49be88c2814f158417c9514814714542b580012b5e0db41b8849722f600a4000836f1b5e028c2b1827f002e004400a80a728ae219a053c6e309de055c1b5836d06de0dc43ea87d10e4a34dc02480f110da2174063887110d20cfc2ad85ab228244f424f87e28147000420681cd1d8d00a6087800106da0dc4051891122f6123c465886f05f600a4053892312420554445817f0e4e204c2ad865482ff123c43781f906da0dc48bd88cb026600041b5815b009207346d781ab080634da053c0a704064c7406140a786de35dc48182fb0266055c48c84f10676060c3b393850442491445b80a70e0605fc0c2888b11b6137c34741838f02060c46d821502aa222a10ad31d01860cb41a841838cd218a47cf4029891e21bc1b6837122f6232c17d813302ae2464427820100521c8c97a4029909e00a4278833b0ece1c0c0c182d7030a0aa4a5c88da821f23cc087821507f2211a10ac00128e20854371810f00020d04a388677002a145426f8463013a20fc1b081ff06fd0d06371810f000251c433b80150a2a08241a084df08c602741b0837f8dda16842b58379080a17b40c088ea86f316e42f7436186d60db41b88daf081a34dc6ce817721423b14325910d0f6245021a0c00128e208561b583710c5204ac239410f86da0dbc10a83e9021d09fe1f583f71209085610a88f2845749040614215a8e20004371924102560734061820b2a421f543e281ab0dc6084c31988eb06fa511c461918500924bdc44d41ab86da0dbc662419f85de573a0c1c88b0676213c0bf80290e05055e26c940882ab137c1b583710c52504a098c20f0136560a087d4fb2a1d031e28d85190a2a0db41b886330c6a21ac8bd885c8003031c4958001091e245c31988f30dc622b4095856102aa22440ff815705de0bfc17c80c10186234445e8215027e19c40878131121206062d987ae82af07fc319836d06de512ca8a869b121221541f494fa82ab04ac24789170c660834087819b188a48c2087c8ad0ac2004442a805f2a2a461417c88d0818f23cc08780c7113504c61b6836f277e35dca7d8c4d1d8d031e0638001091e04ac0988915123a131c36e815501863e4c3ea87d10fae1f743cf87ab0ff61dfc0ab89270302509c69e832f05360a3c46f8853251622ea0c0c20d00220db417782f1119e5654024805f237a241c1f5837d03564b4412688bb253e02b4197853482af157c1fb829d0e6a176a0aac34b2abe1bc40c189270ffe0fdca9c4131818e1b742778001091e14542b0856b02620bbc17f82f90182030c924955f0d761bc495d8711119a22bc46388c902ae16b4319865d0d6d04c60cd848f0256053421d836b06da1ddc0618131060e05540bb83e91a6d0556105944d0d3618d4463413184160dac1b68371214242cc78c83e901ea000ca26869b0e3218bc618410f91e600040988877111e106c24788850dba04ac2b0819f018605543fc880f2752195430a82f910f6043c0c0419f8ac2082c17f8d090d3622341f483eb07ea22020aac8770182030c43c82150616055c926888c82630004098815483072494493855f02ad055647984d30002123c0aa89151156060c48393bf11762bd414792268307134c36e81ff24d61f443d587d50f3e0fac1be92d111760304a4e9227049a092c0d541558002123c479812b02aa134c36e81ff24d61f4c40387d10f561f543e2879f0306228457a834b293a489c44c82ef027e067c420923f009208ac44e83eb291a06ac357864b0d1908ae1b693bf237a43a20d5c3eb2521067ea4e82ef105e134c36e81ff24d600441b080bd24e2017c9c085b11152) (ReplayFast.packedGroup 6 0x131c5b84835801a017a419d42f13f920c627b84cd89922eec5d884cd14b113262648a5f098e295a264c4c909a62ed2416c4f7105a131626284d1173d131652b84c514a920be2fd85fd1a9250f467d482d94b2321c5d044ad895a477a415c6ed2659209ea0a89af065e26c2412c32f284d20860bb958c902f1bb42d086f90be520561778cad10151ffe14a829b15011ff62fe85250d0a15d43108803230603ac659441981ea111420c47f98a52112434186fd0f291f969fa87a7234d010e021898e8fb74f2c1de85850d411f3e1069223037d1f0e2f384028f8302dc00c449f89b6063424f47b1a8ce0f8cade47af8a8615043d5c04700311e7e333869c8eef29ac3bb8a388f132dcc5798b25101a2dfa3c0ca27146a29244068a4a8eef1b9427682f50c6a20522a2c5452b3d00060009352883b000420e476d800233e23b5c001178d065600081948ecf00046044749800256623a0c00126351cde00095728e6b0004ad9472780024b4a391c0012b89171e00085c68e2f000456547118002552a381c0012a5d1be600094e48dbf00043c446b78002340235ac00119b11ab60008e548d2300049cd418980020622347c00126791a36000939c8d1700049c4467d80024b92091c0010245170e00085c28ce3000496645b5800216d2337c001104d198e000920681f3000407c46618002198a32ec00122d504f6000813c8cb700044ae4651800245b200cc00100311476000851c8c9b1a0c283409381261a0c385870f0fee1fd4310850d104918b62ae88e88c3303cc2fe8c428beb1b142fa461783d22372087c6df021d146e0ff851a8c0307fc43a45ff85f6527a2f6c5ad1931029e31a80a68bbb183464245b38a5232922b1c2072b51155e0a18c0a8a6b1bac5e541cf839e362a296c00124950cfe19f945a8a371b7499845198aa2550a28ac1f90bb913c6279882089df16aca4242b98c7e0ae2276c6e5293513560578742897304d4971427f8dce09fa251c7ef0df112866b68496893f083409481c288db008c9dc4429887610da20dc55d0bb50fc610583f12a65105617f855d0681104e1fc954888230c8c0ed891f0649103e0008213081e016c9cd92cd2655103e00080e524ae02ac966431983f245a418c43f58dc6502a1d9c00107650f6e23f92ae879b0094294874c879302bc52943c5837a0f0e03c809c876b00b429d824105490dfe7138e2d0c0239ba1b8c53b16a10dbe3db8e9886db1ff44a4436b9592286c555949d159d0d867498f871b410d063749294867737b47c583991f110b5e16b8e3d073e433216bc399072e391213fc20907fa4bf20cfc39f212505fe1368288823b16cc1e640f18dd60472061c26b2535030671983971c7102fe1cc83a52145005e29d80f516a10056362869e80230e947e9400191f6004400083010029000600b887f000223b406080bf29720aa400888f311f6030c06080bf0cd252fc46140c3840a1b8c31a81330ed5030606088d2802f03044698017000200440a6819b025e23cc10288fb0dc60dac1b6836f06e21eec47684e3022213447aa8f31092a110c8bd94cd1185005605f819f0185004606088fb0002005c008801506da0dbc1b8817f11a6219c078887e82ff05fc00b8011002a219c06088d3041e026c615417f91f600041b68371092255348bd862d11e6211c46180a7113503c63dd84e301e245ec0a088c3091a18d435d80bf0182234c33488f3000223b447d869f0d4218542d092350ab623d205fc17f11f60cec47988fd017e03041b7837111a61eec47840bf91f602fc0bf84cf109a1f5440786e30936146c000862b11f60dac1b683712a9a18b4270864d0aa2447a10ac6190c2e49ba05fc00111da02fc1bf827f0a360004315839506da0dc410a8449088644ba10ac36d06e244c421e9134817f23cc10a88fd06824ce413f836107d2146c000862b11f60dac1b6836f06e2133c89a922f22920f0c08680bf07ea53ec2b1840f07fa211a05fc0bf0822240210ac2d7076902fe1b68909120602fc10a8869072a0e8c7a2816d1cc10ed600084e084ff03041b7837104fe23ec19d83e90a360004315836b06da0dbc1b891ff223223c420888eb0ac623ba1bfc0c100020dbc1b8881711a50d8628d80010c5623ec1b5836f06c20cec88343618a360004315836f06820db41ca9126842b18d410a434191f60cee30d88fc85af03041b7837104ff1eec46941838d861a7a0abc2ff17b105560e685f2821f4c1c93a8f9281e3000424840c182aa043c47d81831116000444181ab01820054187851904d2030c30d851b01e218ac00b836b06e2055c7ed8fd1088a3bb4585812e82af043c47d81831116000444181ab0186186c26a865f0a3603c4315830f002e0dac1b68371161604bc24a83b522f60c4415d862320c9055647981552672060c28d800101e218ac18788fb002e005428c836d06e223b447881570c3606ac3e180c111de09a48bd8fdd057641fc18890de82ab060c07888fb00020db41b7837111da23cc27093f90d860b5c8bd815504fd0b5e1b78371000203c427093f90d7223ec0c188ed11e606ac061955f092909fe00b8011002a0db41b8917b091a230c0a08867042b0bec97d41ab8cbe082c1e4410f81e2060c32f8331021d060e07888fc821f23ec00088f311fa23b40ff952c81e323ec078837122ce)) (q (ReplayFast.packedGroup 6 0x165404e81b103e91b5620091888287050c08546d187ee4ba2366c3f901e11b1e0ef92d68d7f0d1c09f81c08cfb515c8e087cc8c3f081402c8d708c171b8c104805725ed182610980ad0381180e3d995908b9b17341fb83ed12aa1ecc56145cd95a2255c1f587b315891656234867d01390106020803d038110662fd84188a8f151c8e49466887f165421f8f5908923cba21fc43d087e3cda2cad53d1eb915e63719487231a467a021c07f0381001e003804280bb001c02e4545800e15122bbc007231d148e003857889f7001c8fa44f9800e46ea27bc00727f9124e0038d1c8907001c241446f800e56da234c00729b111660038608876f001c30143af800e4a3a1d6c00722590e4e00391b086e3001c305435f800e4da2081c007020507d600391f083e7001c40d41ef800e48520f5c007243503e600380f883af001c36a41c1800e07d208ac18d09ba4ca2067c28f0522261200bc00700860e3a003c4fb019e045400381c1280e005c1af8c76802f075c1ca8016800f045406784f903d610ec0038cb9183d001e00381ef14c2045463c801703ae09c413581f31912317463083710a4e174441f41ef905a0eb427b843b172507ae0f5811503ae07bc29385290aee09c46bf41ef822a17340f781f3819e078c36881f304d61a920f7c4fb019e501c08a837103de0ebc63b4371822a0ebc62c41ef822a14ec138826b07260edc1b88c8b1912317463687fd03dd0ede08a882d075a11641668c7e872709ac530811507260b141668c6518f2317484b8c6c872709ac138811503ae0d8c1b88c8918ba322c6b98c6c86e320b41d681bd0d8e1afc27b827108d107ae08a801703ae033c27d8c1f0726501c1ca8c3e822b075c0128017019e13e427b84fb072a506c5ff88471a1e35e4227919d108a1e5c67e8637283e35a407a81150231005e00b8007a476075c00384fb09f2033ca0d83970a4617340128049105a0eb421d846308a220ec6bc8d690f1e1e5c3c985fb01ea1ed431b87f7261a11e420c919903d6187a00bc4f9092e005c1af8c7b105a0eb491d84511b0a03d44238d9103ae023e227814d08f1005e06784fb03ae0d8c36881f309ee124c1af88471a821b34237808f06e236046288c891b662e540118529197a1a9453383b700d2078c6cd856f193e17ec00b437186be211c6a0846f011e124c36681d70a4e0dc401191eb0f1e1e5c3c891830e1e1fbc2ca8cef195e15d4034825b27aa0a648d2459583ae3504249835f108e13e4366846f011e0dc48f587930fee1e5c31b80230a4e20b41d685950a1a15d431086850922125c228814d13f6046407a8d248b2b075c6a0849306be211c27d86cd08de023c1b891eb0f221fbc29394030b290dc60eb852706c6033c36881f309ee13ec62a8c1f185a31040128b95184e1a9453383b90aea078c6238065184617ec1b8408f89261ee42b9808f183e31540eb919d0f221fbc8ee8c34811f075ca29808e8f73124c0eb8c51191236cc0479337233911be27d87c2811f075c035802309f611bc04747a5973a0baa366c1d709f6033ca038493187e008c2028403017a17242f38d7523d64fb43cb8d630e1e2e545fe41e380724ada0ebc84b108e078c249835f03ae078c2498c3d06be31cc4238d61105a0eb46a784511a921b34404871f258e3482366c1e306be20b41d684931a9e10ec06784fb0806179c00388471ac220bc9868bff1a190d7e5f480ce83c7350c06786bf03c613ec6688bff1a1a0d7ca68834d1a41139629d87de89271e9406743af905a0ebc1d6446f817a10120f7c4f909ee11ba067d43903de033c41683ad08ca27820f7c82d075a13e427b81ef09ca124a0f7c0cf03de13e40f181790925139609384e283d707e46be41d7905a0eb40f5846108a221546b040cf89ca033c0eb85cd000e0b2441683ad0d8e1afc64e82cb1086356c690869d1ac2147c342882d075a13dc27384e1033611443dc8d4889cb075c00385cd019e0b2c35f86c70d3a139441683ad08a21b3407a83a518091b3600385230b9a009435f86c705961a74272843b06ea1e5c31b882d075a13dc912811a89cb20b4a2283ac83d720b41d686c70d7e078c0f584f709c9033e0eb85cd000e0b2441683ad04e2327458680cf0d9a118c22883a517e6306c60292c70e262122366c2c904e220b46a783ac819f078c0f581bf000e210c5868d21034620b41d684f71a9e139c23184510cee35840678d4883af212c15e82cb0592075c138826b0d7e1b1c34e882d075a1b440f981ef03c607ac36684f709f6475427384e10b1648ac2288613021621320ebc1e3059207ac0df82cb03e61afc1ae80e303ae214c428884e90ab34846398c3d1ab61ce46a4485399a22f9c1cc8cd490a320b41d686d10d8e07cc27b826d0d4a0db47cf84e6909f20b41d684f703c607ac0df86bf0d8e11a2426c7af0a3911de0d18476909720b41d68461247521262918bde908f20b41d68463247512763cc87b5093921168ce878f01d603cc2fe931f0a52467423c879305f64f6a421c843004a007c5f0484398e600745fc43bf94ca0efa420c511257120fe13b806e9077148c012837488f34674012847890630bfc59b482d905a130c0f181eb107650cc418483b8d8e1afca7e482d898607ac4169333107520f6a818a469077130c5d744c7933a131c4ca483996d2) (ReplayFast.packedGroup 6 0x52749e18d3c8397130c26484bb09a106c64f7931d065656ec4f0821305de039496493832b060fa42f380a90e6e09cc0d882690ce613244828a491642072c5b74a499a7a0a3c5148b0302a22c1250dc07f04d127f657b8223165125767338f9b048240ba300cb3f148e0cc45b8436ba01643547218f8d076a3f02195c9e106d6026c04389ef0656084c1e482ef091e257498e827104d60fa406b95590da64a6c27b82bd02f60c9430089fbaa0220321b5c37713c227bc9c192c901520cac055812310d6084c1e4848f071a560c07283e90876053417780bd263a0af434680ed06d609b4aac8327101a540416b436b85ae224c1cb80110042068c08c806927210cae1bb89e102de27bc17789fb2ab20cac04d931d04d60b2c15e832506d6134427582d710a2447ca80868516e10dae268849108fe0daa447d22f111e444c21f436b89d624141b590371bbe093cacb49b1a9ea55341c7c1030ce10cae4fd89e102de26c44f789e1259202ac05482132b064e0c2f883e92ab20f241778aa903620af4288832b071e241416b920d2a022c840e5c1cb15dd27ee4f089ef04e20516248816f02ce084c1e488a727564b249c1958311460af4346810b028a11fc3208722901b2c845778b67101a2d8a300d443023a18043c049ef82ee278698e830c8d67529427344d189a21aca466c32d1199134626784d114bd276627f87d50e4a24143758b211cb627b24ddc73729d926c69f992308dd71bac105926b1a7a1f54147872525511e8637687a0935f4e149ad919e932b4804a0392c293234ddc84c498f81c203640e0488d911a075a3d0c7a111910b06376866911921a841608629241e065c271451b8662146a4c2c041047125762f8894984e20392455c18d115512a625484e092570ddca0389299fea0e547fb49278666510a492c1fd06a9248e33488c89243199c0eb491f8d8a1a8248ec125003122ae0f48617031622aa1a7c6e5069d24660818436922f1afc0408690922b0d140c9438b9b52519c9cc838a832701840c98848908707a442143218642041415d4913868e197400c81c1020a0bb2488c1950d55243e55a82f7165504765bb8b2b1706047457c490b8dba49e2484c3832379132e157863a898b13145d88ba109962962320c6410a9d130625f84c108a24822483c5bb2841241655b8aa686d72e9c1b58b6514aa2e940a88ba092072afc4e28a8d26fa2aea480c2b1028523fe5108a1305ea285a47ece3511eb23d41d383a3213523ee59c82ea91eb38c41d08e3891e7197409e830c91e30c0c17e8a5091df04ac38b48ed805a00ac7c548eb970227ba2bcca8d157627142bc8abe91cf003411a48e195764a9c55348df8c8a052c17582bd1ad923768678e47074a43ba46dc79f09d52366095917691af2a6455a82f515b523564e28abb157e19f455348d3a01a383c1d2900691a3403470782491ed1233e10986de919b209c4dd443988fe10e2465c22517ca0e9467348c98dda1a72463cb3117562bfc4068b9682ab1bb40aa48c59742208c5b248c386060bec4a548bf90fa0ba245ec87d258922ee14193730919222e43e82ec88f3113c23c43b7876e222a212c42509cd22e691c9398916f02ac45ac0a90dbd22ce370865491631b8c36c8bd0915f085c1a1957890f738ac836839920c51e263c492db0f0121ce4398e3a812b035406d8189012a21ea24ecf1521523a94852849d2155106678a90a9216242548ce927d083122b608184389157148c33a48a98dda17ba014c6ed0051229e0f081f101c517d635c85f48b0713242c148a3808208d2450c89f08d2066244fc0df01ae070244ec87d03ad216600688589127224c6e083a51d81226e003838c8f7713ac27384510f75226650c89cb1539225e1798a9891273ac475d839f1b7d2246225843e911f10fc227922e911b34a4320851c87e70fcc5b1488b88b211ca444c4c9284d221e7618ebf0732373a442cf5f1e6a0e946f24883888a113c76448819d023a2c2218e84872f0e5c7998de307323d021cbc881074a0e5c6ec48819bae0e7c794487f9e7e3cc41cc8de090fb190c31f851c90f704f40e045858b0a075a43cc44f089a447243bc10308e512262448496909f213c43b8e3f072a38f243bc39d0746430a43ac1210d1921ce84e83a3215d21c68448e2f0746421a437c1e103e203a2436d481092d21ae10681be8da71b0436985ee90d308945f783a51a59219ea1a811a87130e2424b4851a26e50c472b83971cbd0046adf885100223802428c3970732381216bc2d710a2430a430cdbb1d4d217e1ab835903be4c0242ed38326fd216e0be86008e2325144be899f0a36269a1b8c6ed0e2217ba171c221047a0dc417185230a392166007874890af079c0ef81c290ab06ec0da81c090a7266c4c8861b1339214686b83a51c7d213e8698e410732431a0b8c17102c611a2426c21301cd212e8dc884982ca05cc0e047418e8207022f9c6830d1240422e6c6bb0d9617ca1f5c3eb0b99211e4b1828f130d210e36484be87d72dd429e828f053a0fac583483fa57620ee29f856a896b12d430b482f8ad614fc5e1482d8aea34fa40dc12b059d1f361a68b2a8f8715acadd83ad068a09a23dcc6a90871127607a81a50042127438c811a8b2b039c90b810b0d1906c615e94888327064c0b4c18f0031057e0af816908d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c60a28cad166a02c42f39217299217942ef9283248a15440a28cad236a15ac959853f09920ecc0d8835f091a13440e8837d109a4dca0e8c329056a0742268c92b1ff50ad61e4828f06662c120d8c0b10bce05149418cad248a17949598551242e13241d994c9092e1244109840f02da06c416284550b2906c61bb881b056a04240d8847329a224ac2618a4909d913260248579120a05b4435435f89d6139c20f848f28e50ca65b594d1107a42aa0e8c88915fe28ac59841799576510c55340b1828a32b405881790136025c96783292ab209ac1bb9417064a074440582c30e2d074627381d1157613244c8432984e205e60a2832902f24e0caac80b1064e09cc07284010b2e0fa4a1d928b195a26ec161923f102a24140e886a92596130c40686eb118d0ca60bc943b270602c40a28cad04da505c19189bb058648fc405890503a3139c43a819309921e245b541939c6e3ffc12790b682f302c41a28145195a07440bc81930be105e61a28145195a09b40bc81939016036402d819283a302c49458345028a32b40e885f1274e0fa407080d9032600ec02d803703ea51bc24b849906be065c24689b508ae1e0c26489d883a34a2c9d7834504da05e406c85e10326016c31e41798bea485c19440b1828a32b459a80b0823b294417c8a34816302c40e885f101be4e9c369854902f2026c0a28cad04d60ddc94d88bb045a228c11a81e5001e228408e822305ad04760f283e910ea2904ab38633023a1234255841f09a2264243ad08d1fe6093c71741d184e202c20bcd2cf0163051465680b102f20dac4054179816250ec0a2817903a202c44dd8145195a210c24c849728764e9c0a28777045a123422a8c8f08ae0b3a058c145195a2cd40e885f101b203841f493a70da615240a28cad0b9221d44c493af045a241c94d826304c202c41bb89050e92040caa6843b132a158485e909b1d4e4d7c853499597724834a218b6e9313074443a85f101b203841f493a70da615240a28cad248a22dc0b286b509ce06c424784c51ffe3e1485b8243120906c60d888c6916f4db45318061092e07d4a359373033121d69d385c700c200ec01b849928de54920e8c145195a1674136929b03a24eac9c180e5114e50ec2f48377137622dc45d880b02f3084c964887502f122ee3bb8223211a38bc1d29086916f08b4451823704261e0624b888d0d8622ea3bbcdeb2aed0746136929b028a32b445b8b350eed06060e88f69048e403208ecb41023a1e0419886dd03fe2b940c08b428c7b018424b849900761904391863d084251aa3bbd3af028a32b4421890f0c032904a8086008c671ddc319490f9efe3fcc121908c919b42b46cf8ffa916f4ebc1d985c70bc2018401d8037092e126432095250e4618f4a37436b842622dc964422386d6088a44bca9b15120bd45514877a0020e847fa4843966a241236ac90f13e912ee17e88cd13d505ee44b89cc82ab16840aa4145828a1bb42d086d502f627840aa83e90976026c13582cb25361a8c3cf884309c512ee43b81450b42479cadd89e1042627bc64a92c9270621acac18273015212ea43bc0a302891dde1478333065a2bb2319c28f144a0cbc519458783fa5464a1f863315210f262c38a4686d72d14199832d1549088e511948b142d051698e887713de0514186816704d60af494d91fd0ad61504a7a86710446063c191422390ee05ec0a289ef0ad61504135929b23fa0ddc04d8a4106d62bcc5578b2504460cea1b5c14502f621dc4f7830d04d64a6c2b5854106ee084c1e495bb239a47f404d8a41109e035c1f4853f02ce15443bb836b1087123c463436b8136172405e84eb13620dac4218bc917611dde51c8a1d145e088c3bb4877828a21dc2f883e922b255642a4809b02f64c744f0826b06ee4a6c15e83251482234c16b88c7091e11fc55d84eb09da2e245bc856121cd257615a832290ef09c40a2478994b20ccc5dd42b7856e0c922c3ca19051e28a20a2c17b13c2084c0bb816f25922becac1938301524c7442e814504e6165c3c186b30f76161a3c1cabb14b22dac57f828f06dd05164f0817706ee09b41098afb259203942f3816f10ba4c74055938302f60af40a28323091e29041c682d68e6f1e0c2da467384da496232dc6a30f3e138a276c28f15fd12d620e8612885712d4239437d815202ac00c865b085612420e5c827140906c64fd9443101906560ca801909ce21da0c8c20513d905ee0c886ed23ce168436a81cb0136028c0d8881701ae05ec160d239248905ee40b83e90b420b042a880870dda0bbc165879f11921a8c27186c9098613dc247817b0ce620347c9837d0faa55f440784ed152d0df61058d3d1f260a3c3ea87d30f8a1cac39b869b06fa26fc571473795d23304516437d8d360df458446738f161e220e5c1cb032216844539383287606c49648609015209cc05182c910ba56ec25dc2c104d10cae06e8154839706440bb81b1a3ce0c320c8c5c9017a2784109832b2b7627bc1e481b10136025c8e6813d0976178c2f580d704d60af42b585410a7e1ebc0e586730c2e063c0c882828ce705bc27b810b047a26246b58c0719c60ed465a44bb865627840d889ef04260f24add91cd01364c7417785c9017a495c997886f081e265405688a3039609c413582bd022e0c8c4b2836b120a25745cd94d1065e) (ReplayFast.packedGroup 6 0x20ec41e82472b1120f67688f6b088a3dc241dcff51de211147fe4831976e0a745b547c383c206fa264cafd17462d9459784c913f11db63b6806323c21af42f191e70f860364030803b191a4dba413c49928de549445b47c38eda018c10b8343242e07d403047a58f861e9240ac29914e91c464a28711066225f2406c80d05260a7c4b4480d934e0a4458a4801943e2b64568851b15411f0e3e18293053e259a3e1cb13052226923d2cb7b15ad1e2635b83e4851b170c14647839d2a008477a478185220a7c580476d8bc6018c136876d0ada018401d8f170f020ddcac647818afe312a3b6c2bd061a1bae03084970c8a51622bfc57f254207342d146df86022b5a347d3610d1d1b4e3368333162a0a3c56c46a98abe156c559466daa3a0a3c5184643aa3a0a4c513463da246113488d463389a62832307d3b100724ebc056828a846308c428e460b90fa1c9a304c65d05c91806906890d0aba17622f1c02900c5173639385c78c7e190c39193a68b6b4ee4048806b1f59165e0ee81be805f0d94017447b853e11ea264c203099116561fc860a879b113c1e6437d889e56821afc37d06bd0ade33682b68af31b84458454983fe46b2276c3490c110c86307832088f70fec23d44d18dc24e2a264c5ad100112fe014947487e316ac1f8406f8a4e01ba1d4c3f7075112ee14f8a82894311546494457853603c2200c7230b6a153a195cda523350ca605d81c0864f077498141e390622c8c17c8b7c83931bc48fd41b192523fea061c3291575011e0308a63033207d2014c0470052030c0d8859d10fa18ea0d8c0470052030c0e481e2805300a41388029008e0c9c20080c3065606c2211c5e30bd6185a0d8c347012e197444f809b092e12640d88d6d031e56f4338917b0466108413591870a390cae02383270b764d84ae080b10d1d0c9e0238029012e197406182c10be10b765b884d3148d06c606f8347092e052c6b69467016206c20f7c65d05d1072601480970186011c32e82c0836352b4450415583620552014c02905ba011c0e4859d2876030c18388be83c74e9c31d41c985ba0394200943b2706030c0238347005216842ce93ab0bd209b443e832305da075cade8347092e52b4237867480530b74a1d938303c6030c0238347274e556417680290de2085c0e481ef130900a616e80e506ee1004023943b0186078c9d382ed2b7a0ba41779559270600a44dd83270c020b5a16ec2dd0656167402380c302ee22f2195c2dd008e078c06193a702ee4b1216ec1e30186011c9b68061173a1974a2c9399274e18fc39141e38186011c0f1943b058322e42b541e3808e0b7416081e3105d0b76061804705ba078c25042dd85ba011c2f1936100c10b76a6480c3008e0b040f193990ad5062662785928187030c02382dd06560abc109818901ba0b0c8c241898426062496480ab01520af436f4189827e0d1c13980d9131e1ad403f81892b090e4e220889122310cae16e840f0562011a16ec047057a0b7491c886c85bb0af465680c3008e0b7401482af13763c5c175860110e90bae78b890485bb2e7402380c3057a4e9c9b687268187011c16e80c3008e025c32e859d10fa16841a382b105660abc33887230b6a08cc17585e50a821e02175c3890a9d030e02380c305bb084c09f859d10fa16841a386a7060e0ac415787230b6a4aec20782330bd2075c33a881d0d22233a061c0c3008e167443e85a1068e0acc15787230b6a0b742f4832b28760bac2a687808657011c5ce882885bb011c061859d10fa53243d280e483a30bfc17e89d4836323ac17e8303171105565578ad30602271a0a2ce432016093c87540c3808e0b6c16e859d10fa23ea058c49729ee45ea023c145195a2cd402340a3959a2d645554047808e051405180c3012e06c4058813d0e2e055406b856b02421eba058c1b10146030c04b80b101ae0c7c2b541b1808e030c2d0832a8187030c0a2836b0186125c24c80a32876011c2d081b10ad61504a37848d08aa1a8a0d8c4972b761db2061c0a3008e168433b81450b9202f49418377248a02c42f180d92b7620ec1c980c30362212450d827283634db41348272818734641128c2f0046149c283930b0fe632a438693d327fe3442058c155008d028e05180478362030c0a28cad166a011c0d8809b028a32b44214047816247f40d88097028a074406e80d70ad6150418f813d008e233a18fc53f0a82126424b8651091a108c3d741d1836202c418f91fd012e026c0a28cad022e56ec2b5854108ae46f420791cd001e29cc4b281d1119d115e058856b0a8206c42e691fd012e026c0a28cad0932125c4848651091a51bc21193730d1a1ebc0e8c1d109a10f2608281c087670bf441384ba86fb08f4122823f17c90d7e11e8cc704822faa18fc271036302c416080b123fa06c407295bb0bce17ac9dd943b114e05142b585410a7e0eb4a7a835f0932125c3c0848d063e09ca1afc213116a4b22194c89915810ad64ff89e7140a272c4d941b1828a32b459a8145036209cc058856b2506491465682b50bd6038406c832900b605b42e38165236e07046178d07198e319c0d183c8865315ac29f95bb26da125c24c80610f8609a4a35831f88ae0c7c22a82ce856b051465680b1036209cc94192450ad615048de85970aa2045c90b83b309a2132435984bf03a1)) (q (ReplayFast.packedGroup 6 0xf9a0f2c32303ca1f3a522ca0f09a626e251dc5790dba1b9c5ea47c181661f0251cd14722220e9473640158d7a0052483c90701e22202519c1010925241e5b68aef120e2daa0c1c6bb0305284e509893a8c830e0c32049e199c22782275c4eb27f606e60b7886a836706e40d981c08c1b1a4c3069228918313e4460917c92e728ec59e8331163925564b9895516762682321c3470c8528c64f98a0f066626e2517cf5b03463b2a516d4170c220c94191860d2905175e2ae85d6945715748e34a298aba134250dc1072545284e4ad8331129923fe7e3905b2202425c88446cf8d861b2c367888c8d5715f43554883860e00da440cb6b2b022962421c1bb036a15da2e3d14b222a3d5c2218f328723518489c90ff073e448a090c2951421045e08b80c102410de6440888315ce3afa090c121072256bc2d086ed06f1078e08e88fe8147078c051421999c208621bcc02906f210121c8c121022e07241c88b35022e04841c881c90eee210a1c8c5c725750bc61fc8aba823b047417f82f11475001e1c8800d001e001a36ad49d150d067e2ba85731f7d0306060819e8243284c2b581170242000436a8541039200a459a8a1a9427045c41f811703922cd408b86c70bee07245094a279c7a031475447038e06092c11f8dec8183049c0604a21937e2ab23e7c2650646079c3d7419f824e1f3a060c09900f704f4908404380f6010a05fc19f017e030250dc32b29c5284e014856b06561504a7149fb872a37624f7d4b70bdd27861e881c093b342ec86086872171270e808900f0d06402a381cf69048a383a0a4c1490e05240e11188f580b2072a436c47f29d5045e666811710da202a439ce9b074a36da422cef91fd6211481a4117822e21cc3bb956711ea125ca40827110c2270c0628902938721cc3bb898780522542439c1170bce270c136915110e516f62de898690e700a4666832a90e325544a7895b104a253228dc9551276256c28d894c8e93020c3a441178052333408b85f12ace10149a7832a8f43253c4aa919112b51c0e05b9512822f045c6668029080a4d3c01485c9093210ec202832b29c60f3c7fa8e0d20063c6c7fc4117822e33343d089c310e621c4014832b0e064d3ca6a947a93873fd44e18e0c8e071c0c7188395250238ca381c029019a0e8c4ec8703281a256c342909e93b3033401483a30e06421c84c868912b5270e1d18ffa833f426c0cf8e3093632aec5608a190a362a724d3ca2105f6284a4d2c07d0381268e2138e5c925b08240ff892c932b2ae455d8aa71a8a28624c8c4690139262652a8b65065a2d324c2c5bb0d1d25f6014832a92f7270c14a89bc8f57049407c476d95660a5454240018b760002381cff51c6209047c046d5a47220fa042c0850e061eaa2d1ca450b4505ee36a876d02f5259e01484048b6336544ac45498b6215224b2c0b7256d25162a18d4a92574dc494c492983ae151432342e790fa0b9a490c1010575001e0cc8006863b0c740cc490980824ada483c5ad252522b627388ad08e521661118a4310b215742d148b7aa760d54a7c8bce8b47168c5a4833117212246a8381690645223e0d38e888a472d5c5b8832d14bd0e46291839090b3088c521855d148916f64d1832f12f5165e2cb8eb9034e3a022d1ca4514a1165e0d481a31e61148e141854480c3168c3798522808f07942cb403780c600a402383430692312c023803700c200ec03180dd19b6334c1ca83770449036e1f087b30b7a3382023c04700c64e340318047006e026c06d849710b222dc01b826b057a104242cc6bb0c8a2162023c377008e018c01b80290ada018401d80dd173a125ca40880b2141011e03180370136125c01b80610076018c06d8b9d26da0c34a568d6d055e011a24acf511df10f2663e8494820304041e4443f85ee2cf21c9c88f087e11341c946a98d52224221ecef5087a3bea307c60f272d23ae2689456918f54d455e855b157d16062c083bc9113438c4e4463da8be222431e45858dde24822c0c5810b0922ee55e83f7157522e645c8efc8127113404948b9894e408a219c4a708651e0e3c18025004639f245ac20f24a922c61ca8f4082b30564102925e89ab506c9de85c109a9227649a8a0107fa27fa44cca9b052e29da354c5610d522e32448c6a915612226a2f8d530896453242cd1e10619209e1a3889c8edb0bf417889e28e933d9c133466d8916507487684e68c87167c43e8216895719b4321829d2a39085e0e684f8806f085c01b938d00c50f36444901d208a3bfc1e68fee82f705ec36a43eb895610da118c31d1a720aea070c263046100de78b85e30eda085c44883bb00c60fac0708037189512f654e8aa7065e2b0201bc061006e2e74531936d069249743a4825f0d96209a1f5c063017a178c2b683bb242e53248b18899276a018424c94af08c2114c36186cb245a12f442c87b307d62ecc85548998ada4282448c21706ee3c5c2f1856d1b5a563236fc89113921b7c55848919872303a444c2471eca3dac76883cd1eed213616281ee8dd72bc453e454f9d363bfc8228fef203a068c342837c8843100c1f38267a80a122c9e842178eda09cc15e8061006e00ec0318b9d0bc615b4375830d0686085c8f086bb0d7a153c24b8499104e51ac13384210a3919b63368a4e8ad34f942b4483da00a3bc42278ff49077) (ReplayFast.packedGroup 6 0x84c014848f259205b40b281e301ce098c1a386b5051a07ac1bb8473059d0a3632184e684c7084c07381e32592123c014842703d718a420193e5277a10d20f1d2c902ca225c109827303c60d1c35a807f117a098c1e541e384e6095410980e707d2225c9c68029259215b402d891502ca05b42478377029a109c22a86270c520b1437981e303d6060414688592a0a11dc1dd842083d74ec49d781eb0d6a098c33a4427912e4e3401492c902ca05b42478377029a0b3c213894688ef3bfc80e8e9b208640e423b900c928f15b44638b35128d0b9617282e90a96498a4a6cc4b0ada40924a3d09b217e42cc78c80f508f111ce2138472912f05dc2c3441f918e107a420c89b128e1afe4a68a9e877f041c1df45878426038e01480e301c90efe04084b3077d078e11181e2879748dc42088be83c700a42c3889711ae078c1e585a880ff0d1c35f810100fd0c76a2186a880ff01fc18e494d81e21aa24a3c947069f2b4c5578ad1069e23a62ad88e881c7537c07145878b0e251eab49443128d252615b851c928f2ab455986a90d35226e2b0855f1135161e5698a1d155e2b442ad858681271494049481d868a332442c8ce681b734cc05780db13c20f9a213cc91283e084c213881d0d2124de33880e287eb141434d87d51522203c1fa49318c6a25c2449c1ed02161f0232ec8932942271a0d2d00b208240fc7f687fd1f5d05160d2814488b32a8453b82991299107e821854f20190bb620f841d08b1010632e804105d923ceada88f314b124b66fc8e0f1c3e1ff4705492992524332400c801049e090c6f94929a24641847e687fd2241116622c8928922f0d8c1b290f28d971b2c35247b785222bda320ce4504823e3a087c10f131505a6191826502d1033e0678960898f0a6c14882dd15e512d614a8a74834b06943db4425898e265a087c9a11352043c4bf43b7876e139c21284b481f3047c07c400584860012118c07f0461183658580368b831704320457b8af6183226dc4db134516161a18584916b026c45a491382ee36b20cac1db032904de37381369143037c450421586c60852487c213122d2086410938e8fb701e43ed41818302243a2d4cb0f2ad5169e2d385a90fbd241e1ac8f8306ad223e64185c7048e3b5a0d2cdb5049e06944478eae91ff269c4d548459ff6211480b48fb95a62a4c17d89c691e7081449648eb8d562694596463f8a2618fca6548b18a5a170c35240f9844208f407c489b979e03c45c646cf8d761b3a337c5672b2619ba0e8c1d115ed175637085d4912752844964891aa6225dc4c0832d128d09261248ed091130ddc00b47cf845a06dc3e743e3856e2244119851c86530f8ca33832890e740d4343902e8f9345dc00b46639fe240ec7d990972055005e2368016890f46749c983a111611116222901688db05dc01b4389a04e567470f40178ada005a0fbcd33113501864398e94802f005c030816708da09c4331954e80c309c400b938f092e121c0fb846d271e229c24b8485115e01820fbc46d2706229c00b954f07d24e3c2c682ef23ce222420180af1a664d240fb88d304da47dc483401788da25242b6827108da22bc00b426f9c520e64835401784e211b41c4821304de560c3e493830426229ca1d8d3327ca005a1c4c27104de0e24236830d137612ac47582d71126068c164839691d7519c46fc8df092d0e26138846d02620fa42c682ef270615fc1c4888905ad15fe960825f25d90e262d18a43039629042ad88ea84df0e24236857f042609bc13887c982de0e5c16b93830372224c0d184aa84df09bc236457f871211b418686430afe09c416b93831126105ca4b84ab07c206a435491328aff11b4136857e8713222423694670712059c13886638426229c9c194ee8713167c186887d11f6025c06f80d711e6244c3e483890cc523eea1d88fa911309b452a480d901a2a1c56c829912b50e2e6b6838a8e230894388839507462fea388c225147a3002236c56d08d917fe86890db07323922268ca3914920e841d18e76871b566c05a80b9071911b62ff840d21c234dcaa784d103360db49348b0b0932125c21d847f04da3f6413882cb057a32346b788ff1d6a28e4294846d266e4aaa2ffc26d0e211346444840d21c234dcaa7826d0e221634177836d16160c1424c849708fe0b2c15e82c9082211cc2ff84c3101a1e942b08d6f0f021342460cf2d1e9e0e946ee4889881a34dcaa7826d0e220db45858499092e558c23f848511120b24239488986da0d0c2cf82bd1181205670c903c900339c41208fa08bff1e9444491431426200402a85ff10291c46943840b14aa34da2bcc937052624c2268c5790e22255426884fc88fb035c9b741398c6a04e423e8c1307e928be0f383e6834b06940d48f26933f14b414349638486093c6fb4145828a36d41b7824f145d205640a8a9492ab258c4cf85ad12a9095e188825694af365c04e426f8afe09bcac14899a50e50140db4441a06e110480c4435a7c64f9421a952307cd1eae110823d0f550f86255832d07c2555c1478aea87c30a7444c43dfa50e12fa194c3e107be02dc85a404180820b7c194498d9486088c4c6829f12ed295694395bd0cde406c1434a5383ce077c0df40ff851219bc14386cb0d8a14b407e80fe9497505c13283bc949339641d391228f9f519c11a957f007a))) (q (q (ReplayFast.packedGroup 6 0x1eec30287c107ce0dec482814301ba168c09588908287050c46885a30257165452040b18592222409582130bd217842ce837703661684186882705be125ca5680b108de1c8c33a82332a0e0062109c26d0a8d083e2d18561044506ce1829303045a126424b81df080a0f9c44684ad1132239c1de412b85920ddc09588df0619050e28d889111a104ae444859d0bc217a42d093050932101424b82bd0d9e17041db872281cf2884545407f80fe026c42e40dd8c82093c1218dec80ff00a406e88af01ba0ddc03f82bd0052312c20f40dd8052037c04b80dd06ba100c35d86b90d7a0af413583250256194444f80e7079e0e0c1c2858b0a3a19c408381b281cf00a4073848c81bb0ddc03f800700520c3415e826b025635b42a382b680ff001c9bd830d00fe0af41ef9383097e4d3c2e280e10d1e050c216842f01b901fe05680df04d64e5c95082e10d8a01fa0fbd467071501fe03f85c2838b408470f83a5208906ce35d8a7081d3083c0e2812501d10606358944e82df296c1fb8a588283098c82d412b800e125a091c6870be6411a07ed03f0d0a410206cc1a31d79016e46d84e2800f001c093805b03d2001c04d886a812b11247a6405b800e036404a80d902da036402d82130ece001a06cc0d9000e026c07240d981b2026c00340e98d1a06ca06cc0070052537c9a440d59de65552055c5d9178a05e203fc2db045e0e3c3094007805205bc03f800703ee02ac2b680d5198e345c1dd851881ab0d1c1a18b34815707c492b400780fe05bc1098007015a47a4074840f02ca040413580ad01d204ac307400781b202ac06a816d02ca016c0b7807f005215b40a080fd000e45dc1098491046e048c20789150d6a4e8c0c0810309c61314aa3824907c240da07ec097042604f407e80d50d22038c08082e5275d03f604b813d04261c5c99780e3081e228c07e82e4828300a445d816f271a001c0b780ab02ca01fc248823702460bb2055c0d9012e01fc0b78213015603a206cc02900fe05bc0038213092205040fb831d02da485c6998b9901b24e344a641f7800e45da071c8cd1f3a40c41238f6e81b315b41dd941b08fe3be4818902d2b1645dc222407f81c603641b5813f068e05bc00382130922048c8d086b503ee01fc2a3436b82de4e34071805b02ca03640148403070e08d4003856d02de0dac1e586b5118e312c67343cb8ada138c2628b35216e3ffc1218f84870f0d24943934f0d6a50143e7436b87d20bb60148007166a312c4ca40e382de00a4109840301c609ac9c6928705d90c760b7836a815702ac46742ed8426038c04b800702de53148bc84910052100c2b688cf070a0ade625938e849315b4ac580a30dd64002094c3e7010204a430b41e39dfe09246e8416f8596001c01487c90616225c135800722ee059c15b84ed005215b40b782ef04260e1c0e08d33113e1a345cc831d03c60bb44ae8858870f1b04364869d1896207218ed0311e9e451c886844f0dd50bb6177924103c60af4907838707c21aa20f1c1e3063a14f215bc30b02ee0bb49c1826b265e00a42019287000e0fa48bb816f05de0f2c21382bd056d109e0148c4a856f15b4213958b070e408c15b9482884f3ec48228fef203a410c77f83f5889e1ff21e5cc4b0ada078c806434f8aea0a320f1d58b1136078c35492a5069d0e1e44d86be85db001c01487c88517412c7108399209909be8928e79073244ea11dc55b0ca508de1098237015a1a3425793af2a120b9211bd3b100b61ad4137823b045a144c2a58237091909be9d88007042646840fb8101121e1ec211bc00704261ad448c41f798fa46820f5c0290ad9078e5688ab1248e287a094c4b70779048ea40849081531b3c2464007800e02a402d82130252026c3b340dd871a2262054c0070136161a003c2130152001c1a3813f08d2048c02d80d501ba0064080826b02ee04ae17486cb05c9048e0958122832b2ab434d8ab282475574003c0a904d602a4003860f00b6025c0918195027a123c338938d010e0ddc0f181e9183a07aa0f1c0dd01aa016c10980290382078c4a6419582ee001a06dc92d1c39035e62480d72246149489040d78a3e148489240078152025c477848f0152025c09e8377042600a42b6800710de07da003c0290ada0ddc00b816f05de123c0548097027a084c1f4840304d60b2c943842716160af400386c1068a1b2411e88cb086a1a7460682410445001e0148403250e035c0e08007045a0a2c3e782372afe003c288854b0796036c1de86f30855001e0e0802908064a1c1f4856d08760fd413786f3032a53d41c383cf07a6135423b84fd000e0bb423e44fd832e0adc45644d58d52157c369889a84df100c94383e90ada10ec204923d08a210d4494847708fa0f3c00883910ffa09ba23ecc4b0cc63ec43fe8fee88ef410c73a82411f450fd601483f5032a088ca7a838708e7461c4a443f5881248f42619557153e55a437384fd0fae1fec21a83f5150a17b455944358d520f844204427a50e00a42b688d30616312a210c3991e750f2e351923d09b22282146c5250b32468c8ce41f7a65e07dc69b426384c638a41d08e2284c70e9c1d1906083c74ef426a85111221039e50d847c8153039c0f68897015602a4091923f015e123ca0d80d9015a0ddc0f141eb9036115408541e3a71a00a44a640e7912e) (ReplayFast.packedGroup 6 0x1f648f18b6a8407291c15b8943000e26cc1018029121a1ba444086d10fba1dfc11b85d8856f297452382b707d2176414d82ff2a92296215bc2e90a46205c2ec8a47056e0bfc52e42b7948e243415086e90ac61e1c3fd920d0c020adc1fd85da880b016410186e90abe246c11b42b78d621ba42e485d90c020bfc32a8c6b0ac5057690682b71312291c088802913060ba429186ed0b42053444083c70cb61b8cad786150bb23c5c2a8805302b90ade014898305d2148c2d08a4703f2483420484c311020f1c28093230fae1764577832b07f201648b79212811330cc044920d0dc217240998635029a202c52382e90a46220432b89890812130c30087a2811348340e680891305073617485230b4218042ec800713da0734906890d0b1a22041e384ef16c60adc3d943c787d2291c44081ff05d2148c1e380290b421bb437c89830bb217bc0879239269e0cac57780a108071b8c02b92d8878f243444086e311c6291c59f88e507d20ba429185d90c020f1c30a840d000e27b478b945714521f543e8858d0a4a203c3e386a31166130c318862f235215cc95e8b6909b2262402c9310878f1804486888107d2100c003898306c20f1a201c9ed1e2e047a1e3d5a511010ba61748a3f148d0ba61998bda857317941d6856a82d70f941f74161800e05ac0b0899082c715b491c8116828b220c90c40ff807204e2006c0ff028a38b40068ea102c641247f880c504962542151c377022d099613082b901c105160b1831d059d003600680ff82c641247f88007006e38b4125938d20aa0d34553400d828a42140b1904904d63fc47dd9055059e0d34086800d1efa03fc11f827714f233348f98b0b2b9e10444068459142219743449344801b0514842826b20aa058c8248ff1059e34143d583c71c5a092c1518275013a00341328239256e08d42a582e903ba0d5c1b6837104450f1e0af922085470b3c3d5905520923fc41a68fbb04960f0c839875b0e961d5c15185c90b9e159c8414145828a09c47504145828a09b40b18ff1059e0f1c3068037000e0db4ae380fe878f3fc40b1904920aa0d34167826d010e341471680c504960f1c003938d270650ec19180e90446167c45f880a878f253c8f995cf078e284a0a2c26d02c641240148ccd1fe241542018e2d018a092c0a2440381ba571c4cf832a87c3129ca02416388da38b40b1908306ee41941cc928120dd058e0b1837720c9058e23683a51c5901760dd885502c601720b8c17123710f7e441823487ab00a444440818102212a028c1c507220f54a338a5504da09ac1c883d52b7a0f042688d5d07be453c73b913f1d9e015c028919487bf093c2ac855f1cf239943f28dce87ab258c7d243cb8cbe0cc493b4337a3de0c443a7877d066d0ede6b7951e871f01ac8c5930925fd0e1e33292d4870b026c4214015870a00542048498802b09c42d08377002e0e140e382cd058604b400a438589be12621adc5c329e107c6a5e88a883d31504aa6411fa466515a05cc11f263102de35d872e816707a43e14033806615b200ac35b0d4645548b080150b1a167c13686a5117e00dc9a4840d06da35bc81784c9202e112481a405f8a7e5532019c0290066101440b4033870a4c142d080290b9219dc1e085b9070e130c26f9177071e079c0ef81f114a602e405980b704d6242400c805f105603b408b83e907aa0f4417782cb057a15ac46488930a56177423a83b700660cac4628389089e3bdc1cc8dd0806700cc80f8fab200e38447f39021202a45fc10e95c91eda17f45f1836700e6128a019c3df22fe0f2c0198e4b04823e421efce5704823e52019c381005a00cc6f743cb8f3a1e6c3a987ef0b2614948838f97170a3f421dbc32b2add0e3e1c285b9070e168437691cb0ad656ec2a083e70b124714139438b8c8e10c448043878b72168437691cb0d42071c33087db0a82215c1f34385859a1684351926d0592049c1ae436b83ce061c3d7435d805248e40318116863b05b401b42f3a7724c243f542ed8de24962172ce2b1c421a1471642e18426563a16fc007081904d636e82050a0a1f54392813485b717f40798866856f0dec30f4237853a0bf41aa4135826a4d72072c03701c908ce2ba825c8427001c01b41e395c20bcc4e9419183222dac10189fe8323082c0c841e18d7a247a0d9c0292955051601482ef069a33344a74143801a04e601b800700bd04ae2f5856c8253186c91987ac821f259c201406186ee01842f3801680c309c41bb806103c207a406782c9037e11b4465823d068a0d0c43482230482090c60640e786920d0c195406180c2179c44440dd801e017a067c5a1002d02ee01a80ba80c34ad416580608163292c517832280c309c416488890bd217842ce837701620c1c0ba816700c208b420287cf07a2278447584f7025212cc367947c80c302c4185830706ee0b2444485a105de10149a7826d057a01840e38905028a033c40084c71285033e4688815038a20849ac89430d0e0dec2ca8a6c80c310149a7816702ea05342ce85e10b420fa4177858d09862784275843b091e1144095819b14a613ec1f3837b00c221c4ab791af0eda52a43ea87c501ce0a5453f89bf14e9018603080dd019e0a4414d8af70b2a2bca067c5bd019e043c4988561289a04e44b640618f06078c001871b0e1216d4030412b89ce)) (q (ReplayFast.packedGroup 6 0x145c6a8843721ea040a0afc3cf021d04be1bb815f1ec204bc6f383a51e6d057e94083771e6e04bc6f383991e8904be0978f5306ee3cdc17083951e8904be097815d84260b7c031412f8426571c10980dd00023c0410980631a560caa07ec5e701f9048e8d082e3290103f601480fd256a399c2ef85e5236a44a41bb8399221503f666680290bbe20ac8178d890572196491c8f9b01fa048c41f837706b9048e7cd90ab205e361c0e7858d0b62235c2d4820909fe242c36e87d1069a2a2c55986350fc609ec0bf8a7881fb08fc12090ab256a399a07cc26d120d02a632880a881b7270c09180fc81ab16fc1c3407780ee09ac16482c301b6057c1b080d504d60b2416180db02d205840ae815f006e3fcc706812f1205035613582c90586036c0b4816102ba057c01b82cd00ee09c406a836101f204bc0e5822311ea0bf47058df906222d2a097c271059a057416482c301b6058435180b703de1194a6740f982c205ec01b8087025e155c2b380f882f7404480785251fca17f47d4843b0c4220143f787ea81ab19dc13582c90586036c0b4816102ba057c01b80770dbe05ec06a898d0446216447a8e1a81ab01dc16482c301b605ec135815d02be00dc1668271010e035407c840706d905ee2b3856505cd05a68c383e3106d058604c87ab0c11057e0af83570a22077445f40db85860b240ae8037059a01dc1358271010e036c8f995cf0822241c1ab835903b61ae435e816102d205ec0c981a506060be44d689df126627740eb89ce834b06944ea8939141626e450481d789a633aa0d2c2f712ea25cc929419391fe23ec26981a503262b5c4ac8ceb150906964de89c919d624ba0c9c2fb118629d46758a9482f705ec4e68a9905f62b6a0bdc17b087e283a0bdc30305f2278a0b4cff3200a400c685868513d62d7c5528981163e2d74ae18b6082c3021c406816106ea0f1422d93ea82c31e940b08169060615e417c829f13bd05a647f833108b1058601b816102962514381416191fe116442d914281b701dc1b080da81f7414c341904e81b709c4166826b00ee057416482c302c2036c351846514ad036e01b80db02f63fcc70690051f4e400c7f187fd087604bc07d895d1205036e01b808701b605a4239800f03ca202c92d80f881b7549c06d843b14ad036e01b80db034a17cc481900e82c30b0c164815d059a01dc1358271037a0f74351836102c2202c1ba416182f6342c5ab415f86b2241c16186bb299505760f1812702c103e67078ff3201a4044128864b15ae2acc4ac915b0dd21c541a98a85250e2b1a05ac169016a057203bc2c900ee078c0af88d9022e03e40b0407780ee0b2401b83770f56045a03bc03705920b0c1358271013a4fbc1e193c900ea01dc2019289199a08d495b81d7234255641b88f17006e1acc2608905099a064a201d179022d078e0f1846503c606f416686c104e2016a0f1c08722f2307411283c7059a0d241a1826b03c60db436086c90d3e0d141a48ced1986338c6518cc908921a1c18887fd16ba26045af827f15d9078e201826b010e45e460e82cd047a1b241a286c106920b2434f81e3198e346c6838ca919e21a1c13b831115d9078e135823d068a0d1c0f18ced1986328c66482d306221a1c58f41e384d608f41a38343080a0b4c0f18277197e32ac34387cc880b33d49f38ca683c7001c1a383490686078c56f440384d632d467182c91a2a4f9c69343c7847a08841a38343063a45e464a811686eb2764848908b0d06423a180c0231b1d0ba60d382c788960ade012811b0e260dd2159c451093103a642e9383287603a211bd117224a111c79a42038a52188206cc0d91e6907ce0f982fd06062d220f9c9e905fe27920ebc2b30c7d0736342833682bb4c84408414b90ea09341258e4481c321d4044c0890406052c19689ed01c20c1c61985d9000e260c90680a716d50386101814b065a02244f68007130607ec906815d121a1b842ec80e109762bba070c1cd0406052c196815d0c0202244f6800706c24d3c943856720022cd435380e0839b080c0a5832d02ba02244f680070bb2483448686e1130607ec40f8b6282bb080c0a5832d011227b4003898303f64834174852311020f1c99185d915de0cac050815787f2100a0a5c8810112279c906800712f22cfc1fc85d905fe115a044c20302960cb404485d905de2204684890d005225e414d86cc829748340a680370bb20574300856d00b20f1caa38e68811305341748523241a052c2d0890d011207344c180550ab63c5c2b680631c710226906830105d2148c0a585a1121a176430082370111052e906815704060ba429182b70c2a18a44c49541029630ca0abc6e10dca0574486414b829a3c5c2ec820305d2148c31489890222483430a81f9068e0b1c19686e502ae4f844868b4f0dda1be432291a1029652040eb81f30562199c6978f1101510b1e0a68f1704060ba429186291312044430a920d03f2057448686010dc24f845b391a129020b1c2b38f18856f0adc01485d90c02053478b802900b215b401b8e38846f4834101832d053a1014a0c822129022d3a044d20d0dc2080c0fc8c33011208dc3c2880f290d0ade0a682030bb23c5c15b832d12f2016414d9356856f053478b85d905d2148c35184c3241a05744c1890d06c2014ca11808916ce52041108c6f0e8e) (ReplayFast.packedGroup 6 0x3ca2037c01b057a0b2423692811bae3ca42b68ef50b9248e40628ed50e920ed476f405f80720b2c164812f069a1a1429282bd0a1a17f42fd8e7f1e1616643f9875500be47ac2848f0280bf0b2c164812f057a17f421d805f22ee3c0a02fc43b0a1a0b2c164812f0a4a0d3434282bd007217f473f85990fe61d542fd8f0b0bf2006c2d98f0d27b2351c23f800f1e0a2f341e2401b80720b2c164812f069a1a1429282bd06ee006c28685f90bfa17ec2cc8e7f1e0e3c0c78587ed0fe601ac01187990eaa0ec43ca849b087610c423f83e280370b2401c8377059604bc1a686850a4a006c3108809100a1d543f785990ae63a0c8f58f2a80bb23041d1817a80370b24165812f0b1a0d34342803906ee006c2618449038e1a8c2cb8a5e80370b241bb801b1e5601747a4846d074a376a02ec46d2502376c1cc8f3880370b2401c8377059604bc1a686850a4a0af41b385730b321fb43f9870d00ba3a047818ef500d6087c00d91a91bae14ac1dd81451e520d5c76a405d85960b240978525069a1a1401c83770ae616643f9870d0fde0d9c15e805d00d60e3c02f806f05ce18f42a785c700360acc0bb8dc880df3c347878623074a0acc0bb8dd280bf0af4164856b247214ac3f0821b043e3b4a02ec2cb059204bc292834d0d0a15cc1b38039057a39fc10f82e7235201bc744401b8036089a01cc37700be0b2c164812f069a1a1415e805d04d602ec7838f031dba3bbc8c587ed23061d6c5c282751da600e4a3383de81771a14292821f0bfa096c77183670ae646a4037c52b0ad50176037805f05960b24097834d0d0a149415e826b04720be43f5825b0fda318c78191830f320e946e98f070eb64f3c109817104ea0f0404e80bb036a01720b8c21302e10be676e8ee31dbe0b9e1b185fd043e1a142928573231646a43f887f70aaa187212dc6850a4a15d43f587ed012b460c075809484733c3c7a48eeb062220b204ac5fd196501be165805f05920d3415e83770b1a1a8c09786850a4a09ac560806f012a031c77e82e6818f0a4c14e829f160a2dc49bd899c812b3b747838eef0aea01cc3f582930e7a096a037c12f0d0a16343518ac1177e00a44ce80951e063b747838eef052201ba04ac12f0d0a141c3f887f70a4a17f4310843b0725017e16582c9025e0d34342858d00f20e1c8bb826b00be031c35183b31dfa02542e88bbf0052027442b9289020f00a4982832a812b025479640c7870e031c25384e3072a09ac16582c9025e0d3434285250b1a01e42538d57278a145c21b800f27b219448ea85110ade357c09785fd22ee08e404d810707b20eac76d8ef51da23bdc188853b05f10eae27088c924d20db2083c85501ce317a063c2bd04d601e46af832500be0e541c3917705960b24097834d0d0a041c2ba87fd0622408c2c680c71e9617445ab88c916a5031e0978525018e36642e88c570ebd041e8bb812f0d0a163476f8ee51dce110c5d383a111921a741e18eeb0cde1bbc375405f85960b2409783950bfa087c135838722ee0eac1a686850a4a0bbc1c984c300be1ff43108edf18b6200c1b180eb0f6a040c7738d990556344c9db849b257a47548e287cb079e15bc3b48ee10fbe14ec9c3405f85920b2c1a6838704d60e541c9812f07ea110c02f8c5b02063b9a02fc2cb059204bc1fa844306c601e41a6838704d60e541c985fd043e45dc34285250aea0c4402f93c5094e145c8ea8d5127b210dc17c83cf0ca243d408381c1047a14ec63a405f85960b24097834d0d0a149477d815f1e7a017c2e385310b9e46aa02fc05f0ad50fd616482cb069a0e1c1358395072645dc0978525044a3b7c2ba831102be040c7948f2f298614ac298856b0b8d0e4e8bb812f0d0a163435183b3072628b420283f51dbd10162248ee907eb0c445ab43b38d0a2e9a1cac38722ee0b2c164812f069a1a142c682bd1e060e541d983f50d462e9a1fac2c905960af41c391771e0604bc1a68685072a0ecc777826b1dba15d410e836318c60fd40818f0a87eb0af416482cb025e0d3434285250bf6404c0c488030b92173c3ef8f0f0a561594ac9851c8767318c09786230892040c7864395a2ee3c0c03c812f1e120ecc31184491e1a1fa41ca8f04876745dc2c683b3174e3c3ca5e882b0ad90ece78183a11e110e1e21d834d05960b24097826b07660fd43fe83871dd6100e2e4856c87eb0b2415e83b31e1e0b2415e83771e064a041f1c46d07bf3c141e2c3991ba50ece15e826b08760d3416582c9025e0ecc1e1c2e71ddd0ece15e826b08760b2c164812f069a1a142e783871dba15d40c485fb1e1611b42298dd3074a3c0a1c3c43b0d0a14941bac5fd0c423c4c40241898a4a0624310434d88da0d321abc36509c90d36164834d06ee3c721a6c2c91baa0e94793839925023c7a17cc21f06c6143c62187f701da10a410142858b5a0a1217bc6e108350b9e3fe8eda85c70f6c16b42cd81e617f4a1b427b89be1374308423581e617f444a423185960af489f83f520e104ee29391a6817304ec05c403980720f7a0c7c18f12b90416082823083df0d9c48b4137841204da0edc373090d075e8df88b6839f0d2c1d941cba30e292a074c09b01d106964a98a8f15922b340659468832700a41f740e5800e03920bdcde30742375a0b4c89107f229020b0c36d002e0d5a081d3c5094e)))) (q (q (q (ReplayFast.packedGroup 6 0x48e42e4852b032a024c82b8f7b27da00ac1209067054a1d247db409386ee01bc15e82cb001a006c1cc80931ef209ac1da8fb4834b0ddc002846d057a4a0414540cb800a0af41bb80fb019615ac2a081959fce0e647f440fba0b60e64940906881970af4165800d00de1a1402a8057000600142a8812b0ad6150c29f854101f61a8c34e8669021e4d3c065856d28de0c9c4bd40cb8196015c05e82ef06160c1c0ee8aaf034a123c0ca41dd852a015c05e810f034a4d3caad8a77065a02ea07dc56b0a8627341858ab5052a2a1c9a7810e81271a1400e85251d3a068c39c80c505e606fc82e80931f6a41641f0905e81db00b429d8241285101be00282bd08da000c1bb928110f5001615e846d000603b400290811c5632741d29062800b03b464e82bd0596003407d868500360014830844f03ba01bc74f41dda0c20034342826b069e3ee2002c2bd0596003407d846d0036001471181411c46003434281db84d60d3c6fd4141889e1a140378db8800b0af4165800d01f61a1429280ed028211b4001801b05920e94112807f1fce173c0ed905d08a2001474e80c513320dc4429400588a2173c112826b02063ed48bf85930fda460c39d80051ef20f6c1cf905683b71a1422385fb0e72062474e857504d63ed207dc0ed057a11b48288e21193a0e9482540ed857a0b2c00680030d4603b482880fb03b503b615e801b000611b4165800d01da000c16586a3057a00340ee907d0d0a076a0eec2bd0596003400186a30d0e076e5e08561158103b683d90811c521a1c0d38525003a2eb483b850920c21fe416383990bf2135c076906b093610e20a0c2bd08da076c1bb814083b70dcc131907506e60e941318e248027114421980130fd107363bc9362837f15cc03591dd2612300a0c7c31100e608ca0bdd19d0f261fdc3cb86370f1e03ac22780f30bfa4c7c9b18049276611e410190ef0db207e4341940b1a4634ea024c44f009102363428374801703cc10f876500164c7c01682d1045a430a025d0151c223a541b3806b0ae62fdc31b870f0226002c025808c82e31134097868305b63a74711809300ae288a0b5c5fd24c904be010812e82d30c2c98181df063d0516193946e825f00740128dbe824308440df410b8a4a14a486740cfa1fa3f0c0e68eb0817702ec058893d051e24ea05dca4d142e250452880a7146902c614d8120810b061c2598d3522bd01be063850d051901860d1802101e617f418894110235017611a9104809314a407985fd27e100e614d8978802f0cac2fb83608007000c1ea806080070ddc13880e504da000c00d82bd05960b2401c801703364ad47128e4f1cda390470183110f1a476c9b1401785920b2c15e800304e209b401c80170036012436285bb064a11b40728e251c2e39046e28e030622068c49f8a2505222852024c2c905960af4001827104da00e406780170036012402e85f5064a11b4734820f1c8101762b5923908da017c6f882891c4a385c7208dc51c0609dc1888bd68093005c16482cb057a000c138826d0072006c1a1830b0c1a1bc498192e7057238947278e6d1b8a46d40ee86c30e4251bc7334039802e039401c804900ba1bc498191b503be05aa02ec0170b3a033c02e83ef2b2202c40b4884e80bb563c8da86b90bca0c940b490e08073005c2ce8a53260a4a2401c80498bbe01bc2368d368073011c52980e50072222ca33816a8073071c52980e50109000e00d82bd05960b240248377007209c41368017019e167452981c7008e2174982806100ba151c4458003010b0c34435821907dd01be35685b910d9000e03785b9000501be529928903ee000c43686ac8007071c0cd801d236a0c342f2814d10d64fec21d80030e361c240248eb52a9e4f5c7ec405d8092217403083dd260a294c02380b3038e34dcac385e50572347c1f286c30af648e41608d4d1156042c042830c807309b41bb8049057a005c067859d0052018401c92811a3e15ac388884f0a7e0ae402f867500ba0c2c981937303ba543202fc18f03c900e60148049057a17d48708325007201761118057112100e618592e7092e1cdc24c401b86ee0b24236801b00ba00e4442405d87aa11b401c82c900c20ddc02e8f331e9e0e8c6f1405d91820e9c0bd403980360b2401c805d0ada179c02f405d859211b4940803900b9017e1bb8f3480bb017402f839d06ee375a02fc3771e5101761bb8f2c80734a04236801b05920514940846d0ada179c6f283991e85006e16582c9025e16341a686850072006c02f806f06e602ec01187f9018e10ec02e856b0ada56ec2a08029256a21fc0a2812b19c2016c0dc8498828b05141d18420828b27ec6ee405d85960b24097806f069a1a140a285070fe61d541b9801b02e2076c489805c82e30dcc236815f072d05160b88403028a0b2400d815f0b1a12520b8c40300de0b241b9846d072d0516164806f0ba20e8c2368dd0818f14943108ed923d502ee16482bd007239fc165812f069a02ec12d8e7a81770b2415e80391cfe01bc1b9805f00360b2c097834d0d0a501473e80bb06f211242538e868177126c09785250b1a188440188050f6a1fbc6898e85094e3a1c351864d018e2b02037c06f059200e41bb8e8080df0ddc164806f1e6602ec796839b1e52244c1d38dd681770b240378f33003611b46eb839f02be) (ReplayFast.packedGroup 6 0x113422783791d720f8475983670ae6019c3f087ef2b92173c74a40678a6214cc75883db1d19014634285fd003a03cc10f82db059a18841d28597029e200c4028c3b186e03ac3f7931f26c60c4c0288eb707c23acc1b385732b921f7c2e585a70a5e14cc9fb40518f6a17f410f83690c9e4edc24d94051d6615ccae487df0b96169c29984f0809b0134012846d00060b2c1bb8051250209ba028d125074a453a026c377009a11b416581c525020e22026c05103d601449408377009a0094165923912a209047cb83991f310146026846d05960ddc268805100ce500402f406788da0b2c1bb84d1004a000c1648067074a08940374067859611b41bb84d100060b246d5806e80bf261c4ab404d804a0b2c0628377009a3afc02f83a51d9d017e23682cb2502221a026c37700160094002846d057a0b2c135804d2502015402b92390ada15ac8a8805f00ce0c444e08a7706160a5454d40679fa20e647eb404d86ee009406682cb00da451c165912306c609ac7f0800b0036009400e800501e6087c236804d0722057c033823080db09ac1bb800b0036009400e800501e6087c23682cb074a01341c884d11fa2057c883836700cf063c03993348017002c165806721e20ddc86883a50049019e165800b06ee11b494085fe8017009400d800508da000c16582c900da021c1bb810b014a031c112800b109e0b5c91c806f200e0cec513824112a1002e00d8005004a01b41bb80030216029406385fd003a03cc10f837b00ce431c94090cd02be043c86283c106ce15cc03593f526821ea40058f8880b704ac02d40c78bfa0074079844f23d6031c23c82b70f1e1e4c33f80eb0fee4c7c9b193b306c60e94027948708ba1dba052c377004a11b400190cf014a2372036c377000601b423688dd000601b48678025014b0e6494090d880db006c00285fd00da0ddc01280a52502066c0818525003a03cc10f8141247215b429588ed005209ac04e806500f2067c0f791e4828315ac03641039d520e64755406d86ee029429280050036009400182ef00da0e940bd406d88da0b5c03690e10aea14940b840a588da0654052837721c102960528575020614940a041958a4a02942ba810308da0ddc0a082d702e305c40af90c482e30ddc23682d7219a00142fe801b004a0074079821f06ce01cc0b88f8905c64abc00590c908ea1efc22393b682e30d9c039934082830ddc00285fd004a087c803856b247214ac2a08f8921860d9438280ec82071494002801b01f703cc07d40a58a4a001400d80f3014a03ee22782b6814b149400d8025003a001405282db0d0601b407d826b193a3ab207dcc9d1f81029621d917700db3aa41358fbc80cf00941d3837721864a04866402580360014236800305960bbc1bb80fb00da39245f88bed021638f40528255004a09ac6de4025889e00941b185fd01e6031c8f58479056e19fc33c878f0f2607e40ce80eb0fee4c7c9b193b302664bac31a87730eea1dc43b481d90fce0b64033857104510296236837700da38f407d82cb1c92006c01280050bfa1fe422783630006042c5f68bf101e6087c1778dfd0aea467423c82b70f1e1e4c3c881f9230603ac3ef87f70fde4c7c9b18621276604cc18b83150cfe040c0d7845d234a476405285a7067d040e31c872d0e521da43f1853705b101be014856d00fd01b623682cb05de0b2400d800501f601bc0b883771cb203cc0ca8e09057a01b40a08e650a4e009460b8d65056e373c21d8ddf02064f14add84d082830c440c7881923060f043f68141027501b60b88e0906220ddc72c802501e606540cd806d1cca063c0d287510cee1d543808795194210ec24d84e880db068c6e78e090622066c03c81cb00da0274088800713cd0696293882c80db03cc1bb819500da129c22884e280db38241888c15183203cc1bf8e6f055a1d8c3de806d276d05c61bb85fd0d0a05c42278c53040505c63428dff0ffa0c4411a843b089a377c0e68e4d1ca6032e2538d7a80df03ec1bb801b000a03cc2368003057a0b2c16480cb0d4606542928685034a0df40378e53038e05c20d2c26b1b69065672c8e730a4e0ba2065c0fb06ee006c00280f308da0b2c16480cb1cb2149c1358dcf03460adc6ef83e11cca01ac60187070e1e1e643fa93f502760f040a0c3ed021e39b2065c0fb06ee0014236801b05960b242fe85250d0a032c4018621089e377c1f0826b1c9a06fc6df40cb81f60ddc002846d00361ed413581411b7e1ce40658e5082831a142fe844f0406031c40287ef2316370ca0283e1093619ac6e340fb86ee0014236800300360b2c73c8e471cae050470380fb0f1a1c7466f41418596000c2368e7900360ddc72b844f000a304472382c9062201849b18dcd0ec61c7c3c6819b046a398c03c809d005215b473a807f074239aa07dc1a304d63732065c3e1037e3932049c311039901be002846d0036394c22687fd04d637fa036c0f3055a1d7c8b987630e3e15d45f182330232046c6c9806d03f212e2006c02103460b6a002c46d057a0014165800305ca3884037800d00360ddc71181db0281001600282bd06ee024c1d1839d2502415a049c377000a0af4165800d0006006c07d812b012610ec226844f088e417c112905d00b615ac1d680330951024e15e801b000a01bc1bb81a501960074940856d0ad6)) (q (ReplayFast.packedGroup 6 0xd0c059808880131ba4492400586d203d4610400386ee0134012801b000a002c015801d06624d8c3ae847100220034004800305920364009826b00524a0480f8fcf0ace43f40768f94803b00440068009000600741bb802e803b0dec0238003002200340048377203e002c026802b0d0e4474112801b004a007400280f308da0b2c164856d0ad648e4087806f0a7e4d3c0168049029a0c1c0b38175022602ec915871906d603ac0dc806d26c501261599552805b0c2c0a2402b80220034004804d0016006c012801d000a03cc10f800305920ddc2b68029002600b4135802b1d7a44141b3806b203e031404587070e161bd438e804f0225011e1bb8011001a00240128003221e0e74017d28121f900b60498fce8057002415e808304ce48e47b3401383360364135809d1f9e01e402e40118012013400d8025003a0014294844f0ada00a400882cd00aa01644a840118006002400d8005004a0074005804d0ada00a42e4844f01e60af4165867700221d8c3af871f0eb21e3408c819b0666015402c894f054e284c33680da8023002c026801b000a113c29480f326c60cc415b400d8012100c026800b000a00342ba809500cd003600d8005004a0134292800b0d0a00242fe801d08da0ddc006844f04060b340278803029a01240758065263e0b44186856b02d215b2006c01b000a0094026852500161a1400e805f001215442fe80f305de0044940801303461ce40df800d039a10ec19e8313005600b424c814d02261c6438d871f0dee03ac3bd87ef10124c7c19c85930c3a1b9428585710c6a36c427984f5070100ae87c90f307c243da009c00905920b2c00d80050016013401285250d0a09ac9408225003a017c07982ef1d7230ec61b8eb1005600b40cd82db08760de40098eb30ae6011c0898153029e00bc3f68592805f0d942fe80f3043e03ac37a802f0fbe0d5c98f80710e6614e4a4740478a4a315c38d402b8016013429280050036000c15e82cb005610ec046402b8a4a0234342802b09d2297c245811101120c2c502402b816e52f4271848b0b0a0222008c22500360014012801d0016013402f86850a4a3f2c0088e8f0e7206fc0068fc91f8a10ec25384e30027002415e82c9008e294c04284f702420b04186401180360014012801d0016013402f8fcb044a1a1400485fd00060b2c008843b088e3f249408fc3002600cc1ce8fc7025615ac25483ac80273f0c21d805b073a3f1a008c5250c420624401856f22fe1ed40304009800a01342fe800b0036009400e804b00261494342837700be00ac1d2800900221884401826b0f6a3f2c02881890ade45fc030d1c500f2475c24d866b1f9101462e78faa80131a1429285fd062215d49b180950ebe1fb440191730b261874119855300121862008c05106ee006c0268447004a00ac1d28fc9087611b4052801080a309ac025402b80a200aa02fc6850a4a11340d382da80a3002c02680130d0a14940258087000a000c00d82ef00a100ae1bb800b009a004c0258005003600ac80e93630ebe1fbc3bd91730d0a149413583351f9a15d42c9829704b100ae1bb804b00160014188826b1f99004e1bb804b009a0094002846d0006006c16582c9002600ac032805f26c61d8c38f878d074a066c1d18da7013a01fc8a2405f80960014005802500060c4413583a51fbd00ae026801b0016009400e800501e6000c1cc80490056017c075931f26c60b44188826b1faa08b47b1405f889e007438c804f023101261b180f3043e1bd437d871910061d84024401380060b2c06b804b000a01342fe821f00360b24890806d26c61d8c3b0805f10f208dc030807300f2004c8eb90fd0ade14c41b2850e80e7006c012801d000a03cc10f8003220a0d9c37f802b005a3e541ed90fc80c30b241658003046e013400d8879004a01841cf90fc80c3000c009910500e6018202fc01b009a0014025806d26c603ac401875f0eb21d8c38f80032242089416580d7010e17f40058025003a03cc23682c900be046c310806503360ccc04e9153017a01fc12785d3054d01b6005800500060c44030c26b1f9d017e6ac8d55010e17f400e80f30e32200c08d81191b264f3431093b30342053c9b1867b0d021924135875f1f9e45cc12b825d0b5e09e48a9404b8006012c00d846d000a0094005804d06ee0b2c06b806d2242017c1648851074e443c030843b046e029623f849080c3006c00581a3009a009400e800501e6087c001806102d6046c7e782d10e3a4f1c11691051f2a0d9c035802b0df501b602f81a301f5017e76683a51d79012e005804d0d0a000c165837701ae001400d82c905de012c02f81a3001a0cdc0df837d222a18f47e683e12205017e3428ebb00a305ec1be404b80160134342800305960ddc06b8005004a006c164804b00a20e94747805f0ffa0c44759843b089a0de40e680cb1d71017e11a8e8e80a31a140d18739001a0cdc1be844d1f923f2c02881bf1f890146009839f019d004e23f80128097002c026868500060b2c1bb80d7004a0014236801b059201440d1800d06fa0894025940500be22e2025c37700a2002c0268685000a006c0d1837d044a009400e80f3043e11b4025805f8b9e0314127898700be03a450f40678fda5722028c00b009a000c165837701ae00142fe801b004a087c16482ef00a2) (ReplayFast.packedGroup 6 0x1c600584f880db002c241406b80160eba033c00b0759019600581f480c3002c0e0405f85420ff4953405d80161bb433383ac80b7347c315405389a607fc90f91d11a75010e005804304d1014610092e0809f3c5c5e18b34809b09c400186a3261e2132025d1f30136026403b807b003a3c5cab3404993da014c553403983262e62018c20503f22962017d42b0ab60fdc0c0402d83f607f44f68007130500ae312851c8043002c1068740803b008400e800716160d8200ec037003a00b4017802b04be00c2017c0030042007409891f306c100ae0248255005a0fa401580370006008401795cf0072030a017c02d07d200ac01b8003004200bc01c8aa6805f3c5c010802f0056510a024c02d003a00c6943810e805b000c00e802d120e00dc00e802d239e000cae792ef23e600ac0108255006200e62b6814a806335bc061402d806e008400e8361015a53b4072802d04d600841b0802b006e000c00e9287272e00c42b3814a80633c5c055402d806e00841b0932f0afe0072015c0370006008400e802d00560d8401c932f0afd00ae0018021271a35bc00e8003120e03e4135802a805b00dc018402b806e000c010801d04e60954130825f00720d841ac95cf10be47cc35d80c3044200ac016822f0d1500e600e80ad271a53b404440318006008400e810f081a02bc943938d29da097c044402b804200ac018829f0aba24d42cd8996806326645008bb700a626ba016cb33053e25ba010c02d003a0084018934f250e48e433940318b76043c93391b3247205fa010c04b0d7600c40158021009100c600e82ef1e2e2cd402692c4804300a4027801d00424bcc01c40218dda2dc447288e3005241e42e48031004215245234031805241e44c182090dda2dc48c08561025100860cd86ed16e2197c01489830412239447186b90dae007421d805113da014c02d8b6721f62da441c818502b216541fc92df28fe129401880ef00d60084610405b841204d46be83e92b5a0fca028c9830412123c5b385612a2d013e01490790dda1ae400e82ff053626740a8894326ce00e40d588252302109426d89848097007402486bb00963c5c31d804d85622612025c02912a21bb45608aa70d7224149b38a9d065e0bc40bc40498dda1ae4014802b003a2cd40248951154e2aec560890526ce2a741fc94c080931bb435c8029003a41e4024804b04160a6c4ce896f13260544a32894323024d9c87d8039084a2092024c6ed0d7200a4024804b9306029c5904049803a082c14d899d12de05444a1936700720cbc1a895190f0a090ca2840478006058a01cc039167d00be4188aba80572afc017802b0052266c14d8b6f0006573a017cabf005e07ac5e0801d13360a7c14d8bbd16de1bc455492ef260a2ee49ac8b5514ba23cc36e804707d2032439891b2808f29745aa8bc111f223dc97c402f803a00bc55f8bc1008e266c14f829b177a2dbc2dd92e705da4bbc98283e90b1a2ee45aa83cb14b9011e55f801d00522ef414e937b16dd00be017802b0dda08aa017c01d0b7600ae5de8abf053a0a7c5b791e71335007600e802b005b000c666402b805600b44cc8781157900b6015802d12be0a7c53d402d80560a64149895080570074012c003271900764be8c4a802f00341f34001803a11b400b934f003a00dc00380dd0002009200bc377002d008e005800702e60eba00bc023002e00ac0ae801c8057007401b80071ade038a012c01d006e001c205915701c5005e00e8037000e0094138958f00464e9c95d80171042007401b8aa91669009600e80371552008c00b8025246e00ac18e802f005a028c23181c706de0472016c037000e00b2017c017003a00dc00383cd005b563c410402b803a00dc011816d002e00b40158607107500b600b83cd107900ae005843b003a00dc00380dd027200d4016802b109100b61ff876b0b4218aa015c43b002e223c1f58efc804b002c00e8139006a00dc0118849004a4e9c414810504e50096005801d027200d401b800701ba563c41a802304da173401285e10bd2124ca0b8b2d07ce043a012d025002f007401b8007027200d43068016804711b400ec023004a093400e4025804a008c6fa823f00390096011824b0039008e011801d04a209147ba40239bd2386c123801d80061dda00dc003059d004e2d081f08023097c05a400d83661032005c3770016004c006826b00390036655801b001a09cc00882c30055006e1a28343010e3074008809b0111004e0058ca306920d149e88cd71992089411e801303c630a4011806b0036066c04887070e1e03ac3cc87f50586000c1368cc3198e33a416985732b9a4774155849b19da117c66e401b99920d141a18088802733241a28343011209ac059400b868a004c00d80251992002c6744025804a006c009800300564f9c68c402b868a002e138800a804b004c6988271003b0034073401b8026006c0f18349068600341e3836c80370b0c0f1823d068a0d1c1a483431992330c001800d06220f1c66382d315ba25ac58b8b1b04fa081c23d8a88802709542c6801303c609ca009c0030026317c6648cc70036330c6488c1d058a337439c8cec8037332411e8345068e0c441698b18802708f413b834901ce084c1af8a7a8023000c6538ca9047a0d1c1a48343047e0b4c54584b51295003610988a68017))) (q (q (ReplayFast.packedGroup 6 0x3a8c267893500e627e203bc08713fe01c4500928713a609fc04d893480bb27fc03883f7140100be01289ff00e228044318865126a00bc977805c805f01c444e89ff002a28144f3802f00620ad41e5807580a609545fa402f93fe24d410480711402007450191f305de00ba039c015140a0cbc19989e7006204b445a402da50e274a00ac07300e2280478b801d002a00c40168a03005e27fa02ec05d13a501ce038801d23ce22740204071940627fc0388029126a01cc18289c5014e276a039cccd00e1019e1bb806680e327b44ff8029126a00745018f170825019e0148063003a553a032cabb003a1aec37886ed154e238425e80f1166a132c46a4041881a007a01dc01d003d00d635885d4806700ec020401f803e142401a8064803f00d4038801f206a119c032401fa05a17ec03880351c2e0ddc80b8073003e40c40338ef908ca185421d8033201101960398065206100ce81a90170a5240bc43986fd006501c601a8e1700ea40c41d2807080eb00d48bb8064806b0ddc18e8ef9006a40c4039c5512a9e0b848124071a2ee405a033c03500cb4a047094035806a40b40259035202e03d40478036806b00d4025c02b0ad900d6612846d1ff6084c0869017206a113cae38139006e183441780350146347c3c4808908a2123c1df804b1089018603095650b3e0234003887d1015018634b869300ce018464e90a10d261a5c03c88fd277a4f0423a86990b420194003848f02da0edc641958a80cb3274a93801d00c901862d0810f193a103403083d3042602fa032c87708310186038840d000e126424b848909b2118424280bf199e1aac045405d826e568a02dc22f04c901464f68a01126a0d4c4fb404f803a2352026c5b92b21012e64781090f71011600e8ef0806300c452e80450096291a022ca5d05fe2862018ca5d14b200c4523801d2a921b340b78029128500c652e801d0062250c014800714b626cc2ad8a190ada0164022403194ba012c0188a3714ba007452c86e304120fe49ca802f00a2296c18489b2806300c44d9804f009a00c44d980071286297400e82f508262962027c0311366001c4a18a5d0c6a296c585855b07f6291c17a944d14b100c652e82fb0266296452e86e325be00c44a1802914b501365548a468063007452c8031005d012e58589b306062862022c0371c35010e1f381b712c90086022803b0041010601a83e6807f542c32a402ba76a48e401f846308d615ac020804b08da0d740e484550a8205940b9853f0b6e00a4add843b058a04e403580350056122c2fb8043009a02942f38271096e180c1f7804f0939013609c8029279209ca015d3b5247200fc231846b0ad6010402585410b6e00ac01485e70c060fbc26680fc805704e401a92390bee0b149da803f08c611ac2b58041009611b41ae81c9107e115401486150aa2013401587a11306016c423828f017652744b4402b805601747ff952b26b1017605880ab052a0a6c36a402b8056542c32988130fb2016c9ca80aa80b73ffc7fa90031fc63ff47788ff30a4e03dc174402b956627f401593591ee5013691c93b508da0d740e4883f1669012e236835d039205cc41f85410a7e071c24f934d0386215c141842304d60a1c59a810703610106314803f805215ac06e805b0a7e150402e8f112a9900f60cc806a806714a46e5402b8eda0a6c3db40218292043a009c01d002a00f40198377002602cc33b819b041a049c915802b022a09cc5299255280a18941b8835b081a1d0c8ab802080570834093922b007a00ac02081b5081200f40198127041a48ac0158041036a0784454818d1aae0ddc9348085007d010609e820d0026070c03084dd09be1a548e280930772144428b87c1058a02e4240838a805702cc1068127245600ac0e1800300aa01ea015c03d036a102401e8033036a0784454802b0a26004c135818711624ac4106812724560ddc9348f11007f000c02680c3049100ae01f802b002500fe01e826b01660834093922b027a00cc1bb85170cca03542c581e10d6e06d404a8073007e00d49c7403d8b4202cc6b78033081a231c8184021803a40a480b9033071e3a5a009c0b30042000c1bb8033002a004c093820d018248ac9bc8019007610340374021800602cc03b8021016649a400d82710d46556ca5e826b036a06ec13d9177262a00f404c86a5015a1bb4041836d2b2600048118ab8807b09c435181bb036a02cc00a806b0d8d008601081e703be07b4020803d0036070c15884df22ee1f04296803300ca012a01ec075037a24740c1803d0e4d0106010807503be079c05980c5037a049415f873503061f0402040c5860e008403a81df03ce006c0e182b109ba137c00c803f079100860628021002903160a3809504e21a8a061c441087a40da05ec0072ac5019e033856a816b06a418040ab8ffe2abc1488af281034fd43d3813a80fb01f40404065837606d403280aa8167001c01b89ba804304fc010406f803a409202ac1b500d5014602a82010faa1f5c392916f02b60754028406d800638e200bc10f00da005a005c00b00dd02b600589208157002c1c2408180160202052c00b057101fe005807e8083002c0204099801628ca04ac00b10a9024e00585808123002c080408d8016085a045c00b131d022600588488107002c451407980161512039c00b0aed) (ReplayFast.packedGroup 6 0x347c15d801a801f01141f480ff0002002400585b900ca17ba005c039021e00ea004c00306ee00240028162801300241bb801d0099002600180092b7a0ddc01e4009800a4a04001800928ce0a8a004c5b900060e349a78383045a01142f48122800f002405e8003005215b400495650166084c1f48007001e002c1368271270647dc070804e8017003c00480070932043c0578497005215b4017867706ee084c35180d70016004406f8097012224dc328802128dd004608783c10ada02fc430946d02be1cfc46390a6801f002400395651e2d002e35184650035002600480b3000e00941754009801202cc1f480070052002c9bd800f002e2e3c4f88a4f243e1f543b48019004e2d1c12f8011272e0aa4157822105aa2c9a013c3cb00ea272a00bc027001e002400583e9002e00643c54027801e002c9bd80b30052290ca4c92c080334dec00380290dbd005e00780090166001c0148035001e002c9bd80290166160c8958a43284a0022007c55f003a00241f4800f01e2003c005810f269e088400e800900524dec29a80b3000e26d41f482dd0a061f543a2825300b20052007c00b021e1714960801d00124dec0598007136a0ddc10983e9002e0144007401785fa073c495400f80120fa4014800b26f614d40598007136a0b7428187d50e4a27d49a792871cb6003c595400b801202cc1f480070052002c3738047004a26d401f829d002e45943c387fb26b219f401385d700321a0c4eb403f8dce0fa400389b505ba140c3ea87d7101e1fec00e83e916de157401f86b105ed011e005800901660fa400382ef271a014c16e800707d202cc004800b05de4e3402989b50dce0ddc10985030fae1fec02a88f1060607445c88293008e012c0f9405593a200644f94053853a0bfc17e8a31148a4a62028cb3f0062011c00a404b8b5a0c3c37383e90a062ea43e8824723a61f1c14292850502074c12a8819282e4ab45b44047a43e1f4c403872b09a60cc41e580530cbe05f418c80d123da16440438515025e1d3201ac2fd0c6626da005c025005215b40048a3b0166084c1f480070dbe011c0288055171a1aa4025811f262638e401a8615021a002a02ac92714de12ac33e4051971e2f5458a828f0cf9011e0038029136e283449389f0801300940044035800615a471c4009800e00540288009155e2e242ae800702aa084c014856d00b201b2004c0b300a20024003815507d200a402a829d143a229455f94770f0a1e1c40787fb0ada011c11d88b3006a51dc3c2880f116618c430a83330db60ddc10986830b1a163c0d6810d042a01fc84d4055800e05544da83e900aa011c1a04055800e26d40aa953b0d5e16942d6805516224b049508b5b04aa0c6c5354055800e05541f488e88013001c0aa83e915aa29b45c58bd3053a18b4004405180522f445c380b314d20ccc0038a07157a0bf40038029140e016400182131c5d012e00380292ae9011e2ad855f157d00f6002811680574ed402580468027205c91c801306ee00ac0284013a4720ddc01480130bce1bb40018117106a037403181730f3e248c01e40518596045a026c005271d011600185f1000a0ddc2f88117008a1c8c2a6806e808b019c08b806f0d4e08b2019c3e91ade0134905402f8306018405b402da6964daa013c2ff0aba10541aa86b107ad008e9a6805524a9007e104815680331b8451540178696075a007c00300b5001601b8b0b005e007c002801f006e001c41a80dd04da03fc00c899f005a0db2002c03702da05dc0228377000e20d406e8173001e09c41368e911fe61e0c8028ff50046563c00c8fa700d2068c294844f03ce009c10e8005016a3ff400b8ffe805f00dc00380ff106a007c0bb82df0bce173459a401f803a0ddc01b800702e601acac7883502da05dc00782cf01fe007c017859d0c160c840529024805f00dc0038d6e801f00cc01780ff276a09c4136813901ca00dc0078d6f02e6267c0b0801e806716842ce8029106a00ac01780ff0942563c0548d8d0922189c200402f81fe00dc09c815d005b17840bb810f00661684151857d005a0ef41bb802f014a00ac18e86c30962107425681e8805f00a4031857d005a0ef42c6802f07a20224000818d032e26c2017c5b900525642016c02900fa0a8a00ac01d002a28144ff802f13da00b401893710666489a016c05d002a281401789ed00be00b419789e704be274c028819113fe01c4500886310ca572c09b80b31269017e028802f13da27fc00e805d2531014600a8a0500a21a244ff8833031a130c20b807680a300b401789ed13fe005450280711402014449a805f065e01ec4f3808704be09fc4e9405f80e2017c028c05d003a00bc4f689ff002a281426789f900e64a9a016c05100f601e4017819113da27fc0388a01003a0fc44fb805d2a6616b4016407b802a28144ff84cf13f2130ca924079816600545028071005e27b44ff801d113a01dc197868913ce208c0c58323055e202a03bc07100bf24d4500802f13da017c4ff4051805e27b40388a01002a281436d808700ee026c49a889d00a201e438a802c80f3021c03b8015140a01c4500809b00a224d44ff868919d600b2028c935005e27fc00a8a0500e2280400e89f700a24c94344917080ef021c017819113da27fc00a8a0500e2280400e807713ee33dc2d583f12386)) (q (ReplayFast.packedGroup 4 0x1c021938e800f006400082a328ce005c009800b0f9e0044003801507d2009c032805705fe006a00cc00124720a8a00bc01300160f041bb801d001e00242e48ff91fea3a440409002802b004c00a83290015005600082a28027004c1bb80030002058a009c3770002004c00583cf0089003e00a81430046003c00ac00306ee045c91c801d06ee045c9c7826b0a8d004e00e938e8023481400b400796d6004400e8b6f0dc600545538057003e029c6798007013e02845908b630b722bbc00980190061004e2e4801107f2238c47292bf00262cfc97c8b70800f00445b583f929521f5c8b78209003a034c0508aef0dc633cc5b1800716d9005600a801116d6082400e802507f22dbc78b8020800f0ea41bd8006804f002492c40258092004200bc01d0009004e00480131151001e0039342800b001400b400d800a0032011c0050139006e002899a8023260c002c3770021000601b8213000a006c07f8023008a00041f4806513dd008e00d80ff0002007410980330081006e0b9816d01fe20bc109806b0ada15ac2db801b042600ecac88038803714fc01584230642006a00cc30700310086a2b87d722de00b200cc13f001e546a00bcd6f0081001e003840c802307ac00e8213000e553a007c0ff0052178c06e8127041a008c007882f0056) (ReplayFast.packedGroup 1 0xe80050006004c000801d06ee002c00383c1001e00242e48e111c3a38540408db6800f005400980010546002c0068377003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29463 : (runProg 6 (evenMask 217) (s29463,get4 s29463 0) p29463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h82 h86 h88 h90 h94 h100 h102 h108 h112 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s29463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R Z7509 u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),(R (R Z5026 u38 38) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2066,Z6002,Z2066,Z2066⟩,⟨(R u49 Z2932 49),Z6784,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4160,Z7630,(R u65 Z238 65)⟩,⟨Z1151,(R (R Z5218 u84 84) u112 112),Z1151,Z1151⟩,⟨(R u108 Z2218 108),Z6153,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3190,Z6891,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),Z4632,Z7741,(R u65 Z446 65)⟩,⟨Z1413,(R (R Z5478 u38 38) u102 102),Z1413,Z1413⟩,⟨(R Z2477 u44 44),Z6440,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,(R Z7094 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z632 15),Z4848,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1791,Z5740,Z1791,Z1791⟩,⟨(R u113 Z2738 113),Z6624,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7333,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R Z7530 u88 88),(R u1 Z40 1)⟩,⟨Z917,(R (R Z5071 u84 84) u124 124),Z917,Z917⟩,⟨Z2112,Z6038,Z2112,Z2112⟩,⟨(R Z2990 u26 26),(R Z6807 u94 94),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4232 u84 84),Z7653,(R u15 Z308 15)⟩,⟨Z1202,(R Z5255 u84 84),Z1202,Z1202⟩,⟨Z2313,Z6290,Z2313,Z2313⟩,⟨(R Z3227 u94 94),Z6970,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4712 u112 112),Z7766,(R u90 Z488 90)⟩,⟨Z1492,(R (R Z5599 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2543 49),(R Z6496 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R Z7120 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z683,(R (R Z4899 u112 112) u124 124),Z683,Z683⟩,⟨(R u36 Z1830 36),(R (R (R Z5798 u38 38) u102 102) u112 112),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u86 Z2794 86),Z6692,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3656,Z7392,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3984 u84 84),(R Z7563 u88 88),(R u65 Z128 65)⟩,⟨Z976,(R Z5134 u112 112),Z976,Z976⟩,⟨Z2143,Z6072,Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z6832 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z356,Z4428,Z7687,Z356⟩,⟨(R u90 Z1318 90),(R (R (R Z5284 u38 38) u84 84) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨(R u127 Z3252 127),Z7006,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4757,Z7820,(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z6540,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,Z7142,Z3505,Z3505⟩⟩,⟨⟨Z719,(R Z4925 u84 84),Z719,Z719⟩,⟨Z1977,(R (R (R Z5816 u38 38) u102 102) u124 124),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6722,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3716,(R Z7440 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4080,Z7594,(R (R (R Z191 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1052 86),Z5167,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2173 108),(R Z6116 u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3140 63),Z6855,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z397,Z4512,(R Z7715 u94 94),Z397⟩,⟨Z1376,(R (R Z5434 u38 38) u102 102),Z1376,Z1376⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z6380 u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u63 Z3269 63),Z7073,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4807,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1659,(R Z5707 u124 124),Z1659,Z1659⟩,⟨(R u36 Z2667 36),Z6568,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3559,Z7171,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z745 79),(R Z4989 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2025,Z5960,Z2025,Z2025⟩,⟨Z2888,Z6744,Z2888,Z2888⟩,⟨Z3769,Z7487,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3848,(R (R Z7515 u88 88) u94 94),(R u1 Z14 1)⟩,⟨(R u15 Z767 15),(R (R Z5052 u112 112) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6015,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2952 113),Z6792,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,Z4172,(R Z7636 u94 94),Z258⟩,⟨(R Z1177 u88 88),(R Z5235 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2225 108),Z6164,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3197,Z6898,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),Z4648,Z7748,(R u65 Z452 65)⟩,⟨Z1426,(R Z5486 u124 124),Z1426,Z1426⟩,⟨(R u49 Z2511 49),Z6454,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,Z7100,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z646 79),Z4856,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1811,(R (R Z5748 u112 112) u124 124),Z1811,Z1811⟩,⟨(R u113 Z2745 113),Z6638,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R Z7343 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R Z7539 u88 88),(R u1 Z89 1)⟩,⟨Z937,(R (R Z5093 u38 38) u102 102),Z937,Z937⟩,⟨Z2121,(R Z6046 u88 88),Z2121,Z2121⟩,⟨(R u90 Z3010 90),Z6815,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4244 u84 84),Z7667,(R u79 Z328 79)⟩,⟨Z1235,(R Z5260 u84 84),Z1235,Z1235⟩,⟨Z2327,Z6302,Z2327,Z2327⟩,⟨(R u63 Z3234 63),(R Z6982 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z498,Z4728,Z7778,Z498⟩,⟨(R Z1497 u94 94),(R Z5606 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6519 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,Z7128,Z3451,Z3451⟩⟩,⟨⟨Z691,(R Z4903 u124 124),Z691,Z691⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z5802 u38 38) u102 102),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u63 Z2811 63),Z6704,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3670,(R (R Z7400 u88 88) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z4020,Z7577,Z141⟩,⟨Z980,Z5140,Z980,Z980⟩,⟨Z2153,Z6087,Z2153,Z2153⟩,⟨Z3073,(R Z6838 u94 94),Z3073,Z3073⟩⟩,⟨⟨Z369,Z4452,(R Z7691 u94 94),Z369⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5294 u84 84) u112 112),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2352,(R (R Z6358 u88 88) u94 94),Z2352,Z2352⟩,⟨(R u127 Z3256 127),Z7026,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4769 u84 84),Z7839,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5661 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7149,Z3517,Z3517⟩⟩,⟨⟨(R Z723 u94 94),(R Z4934 u84 84),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1990,(R Z5849 u112 112),Z1990,Z1990⟩,⟨Z2859,Z6727,Z2859,Z2859⟩,⟨Z3735,Z7447,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4092,Z7598,(R u1 Z200 1)⟩,⟨(R Z1075 u81 81),(R Z5187 u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u108 Z2177 108),(R Z6125 u94 94),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3154 127),Z6866,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4548 u124 124),(R Z7722 u94 94),(R Z404 u88 88)⟩,⟨Z1390,Z5448,Z1390,Z1390⟩,⟨(R Z2399 u102 102),(R Z6394 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3273 63),Z7078,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z602,Z4812,Z602,Z602⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5720 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),Z6580,(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨Z3575,(R (R Z7309 u88 88) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z749 79),(R Z5000 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2030,Z5980,Z2030,Z2030⟩,⟨Z2899,(R Z6765 u88 88),Z2899,Z2899⟩,⟨Z3793,(R Z7492 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R (R Z7521 u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z787 79),(R Z5058 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6796 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4188,(R Z7642 u94 94),(R (R Z272 u22 22) u38 38)⟩,⟨Z1188,(R Z5241 u84 84),Z1188,Z1188⟩,⟨(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),Z6242,(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2289 u100 100) 108) u112 112) u124 124)⟩,⟨Z3203,(R Z6947 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z472,(R Z4680 u112 112),Z7753,Z472⟩,⟨Z1452,(R (R Z5504 u112 112) u124 124),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6462,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3392,Z7106,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4869 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1815 u100 100),(R Z5752 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,Z6652,Z2764,Z2764⟩,⟨Z3635,Z7353,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R Z7549 u88 88),(R u1 Z103 1)⟩,⟨Z961,Z5099,Z961,Z961⟩,⟨Z2130,Z6056,Z2130,Z2130⟩,⟨(R u63 Z3023 63),Z6819,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4324,Z7672,(R u79 Z340 79)⟩,⟨(R u90 Z1264 90),(R Z5265 u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,Z6316,Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z6992,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z512,Z4736,Z7786,Z512⟩,⟨Z1510,(R (R (R Z5621 u38 38) u102 102) u112 112),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R Z6526 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7133,Z3458,Z3458⟩⟩,⟨⟨Z702,Z4910,Z702,Z702⟩,⟨(R Z1896 u38 38),(R (R (R Z5807 u38 38) u102 102) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2824 63),Z6710,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3690,(R Z7408 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4040,(R Z7585 u94 94),(R u36 Z157 36)⟩,⟨Z990,(R Z5146 u124 124),Z990,Z990⟩,⟨(R u108 Z2163 108),Z6096,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3094 u44 44),Z6842,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z377,Z4468,(R Z7696 u94 94),Z377⟩,⟨Z1341,(R (R Z5307 u84 84) u112 112),Z1341,Z1341⟩,⟨Z2361,(R Z6364 u88 88),Z2361,Z2361⟩,⟨(R u127 Z3260 127),(R Z7054 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z568,(R (R (R Z4775 u38 38) u84 84) u102 102),Z568,Z568⟩,⟨Z1629,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1629,Z1629⟩,⟨Z2647,Z6559,Z2647,Z2647⟩,⟨Z3524,Z7156,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z731 15),Z4955,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2007,(R Z5870 u112 112),Z2007,Z2007⟩,⟨Z2875,(R Z6734 u88 88),Z2875,Z2875⟩,⟨Z3758,Z7452,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4112,Z7609,(R u1 Z212 1)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z5191,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2182,Z6131,Z2182,Z2182⟩,⟨(R u127 Z3165 127),Z6878,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4604 u38 38) u102 102),(R Z7731 u94 94),(R u1 Z411 1)⟩,⟨Z1399,Z5457,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6402,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3299 127),(R Z7083 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z608,Z4832,Z608,Z608⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5724 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6591,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z7314 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z754 79),Z5009,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2038,(R Z5987 u94 94),Z2038,Z2038⟩,⟨(R Z2908 u88 88),Z6772,(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3814,(R Z7500 u88 88),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3868,(R Z7525 u88 88),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z810 u112 112),(R (R (R Z5064 u38 38) u84 84) u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2107,Z6027,Z2107,Z2107⟩,⟨Z2976,(R Z6802 u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u86 Z281 86),(R Z4212 u84 84),Z7648,(R u86 Z281 86)⟩,⟨Z1192,(R Z5246 u84 84),Z1192,Z1192⟩,⟨(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),Z6256,(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2294 u100 100) 108) u112 112) u124 124)⟩,⟨Z3220,(R Z6955 u88 88),Z3220,Z3220⟩⟩,⟨⟨(R Z483 u26 26),(R Z4696 u112 112),Z7758,(R Z483 u26 26)⟩,⟨Z1470,(R (R Z5589 u38 38) u102 102),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6486,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,Z7115,Z3412,Z3412⟩⟩,⟨⟨Z669,(R (R Z4873 u38 38) u102 102),Z669,Z669⟩,⟨(R u36 Z1822 36),(R (R Z5793 u38 38) u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6664,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3642,Z7369,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3950,(R Z7554 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R Z5123 u112 112),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2135,Z6062,Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6826,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4360,Z7683,(R u79 Z346 79)⟩,⟨Z1277,(R (R (R Z5278 u38 38) u84 84) u102 102),Z1277,Z1277⟩,⟨Z2342,Z6340,Z2342,Z2342⟩,⟨(R u127 Z3248 127),Z6997,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4749 u124 124),Z7795,(R u15 Z531 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5647 u112 112),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2608 49),Z6534,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3467,Z7137,Z3467,Z3467⟩⟩,⟨⟨Z710,(R Z4919 u124 124),Z710,Z710⟩,⟨(R Z1919 u102 102),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2840 127),Z6718,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3701,Z7420,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4056 u84 84),Z7589,(R u36 Z161 36)⟩,⟨(R Z1045 u22 22),(R (R (R Z5161 u38 38) u102 102) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2168,Z6108,Z2168,Z2168⟩,⟨Z3124,Z6847,Z3124,Z3124⟩⟩,⟨⟨Z386,Z4496,(R Z7703 u94 94),Z386⟩,⟨Z1366,(R Z5311 u84 84),Z1366,Z1366⟩,⟨Z2380,(R Z6372 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3265 63),Z7067,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4782 u84 84) u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5702 u112 112),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u36 Z2663 36),Z6563,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3547,Z7162,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z741 15),Z4980,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2016,Z5915,Z2016,Z2016⟩,⟨Z2883,Z6739,Z2883,Z2883⟩,⟨Z3762,Z7471,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4132,Z7622,(R u65 Z227 65)⟩,⟨Z1132,(R Z5211 u84 84),Z1132,Z1132⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨Z3182,Z6883,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4615 u38 38) u102 102) u124 124),Z7737,(R u65 Z434 65)⟩,⟨Z1403,Z5463,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6411,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7088 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z612,(R (R Z4840 u38 38) u102 102),Z612,Z612⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R Z5734 u112 112),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u113 Z2727 113),Z6600,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3598,Z7322,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5022 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2048 36),Z5992,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2912,(R Z6779 u88 88),Z2912,Z2912⟩,⟨Z3828,(R Z7504 u88 88),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3842,(R Z7510 u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),(R (R (R Z5027 u38 38) u102 102) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6004,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2940 113),Z6786,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4164,Z7631,(R u65 Z239 65)⟩,⟨Z1153,(R Z5219 u84 84),Z1153,Z1153⟩,⟨(R u108 Z2219 108),Z6156,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3194,Z6893,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R Z4636 u112 112),Z7745,(R u65 Z447 65)⟩,⟨Z1414,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1414,Z1414⟩,⟨Z2478,Z6444,Z2478,Z2478⟩,⟨Z3327,Z7097,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4850 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1808,Z5742,Z1808,Z1808⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7336,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R Z7532 u88 88),(R u1 Z42 1)⟩,⟨Z922,(R Z5072 u84 84),Z922,Z922⟩,⟨Z2113,Z6040,Z2113,Z2113⟩,⟨(R Z2991 u26 26),Z6808,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4236 u84 84),Z7657,(R u15 Z309 15)⟩,⟨(R Z1204 u22 22),(R (R Z5256 u84 84) u124 124),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2318,(R Z6294 u88 88),Z2318,Z2318⟩,⟨(R Z3228 u94 94),Z6972,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z489,(R (R Z4716 u112 112) u124 124),Z7767,Z489⟩,⟨(R Z1494 u94 94),Z5601,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2544 49),(R Z6510 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7122 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z688,(R Z4900 u112 112),Z688,Z688⟩,⟨(R u36 Z1831 36),(R (R Z5799 u38 38) u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6696,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3661,Z7395,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3992,(R Z7564 u88 88),(R u65 Z129 65)⟩,⟨Z977,Z5135,Z977,Z977⟩,⟨Z2144,Z6078,Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z6835 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z357,(R (R Z4436 u38 38) u102 102),(R Z7688 u94 94),Z357⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5288 u84 84) u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2348,(R Z6350 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4759 u38 38) u102 102),Z7822,(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5657,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z6544,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7143,Z3506,Z3506⟩⟩,⟨⟨(R Z720 u94 94),(R Z4926 u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1978,(R Z5839 u112 112),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6723,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3718,Z7444,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u84 84) u100 100),(R (R Z4085 u38 38) u102 102),Z7595,(R (R (R Z193 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1053 86),Z5173,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 Z2174 108),Z6118,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3151 127),Z6861,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4517 u38 38) u102 102),(R Z7716 u94 94),(R Z400 u88 88)⟩,⟨Z1382,(R Z5441 u124 124),Z1382,Z1382⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6386 u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u63 Z3270 63),Z7074,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z599,(R Z4809 u112 112),Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5717 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2669,Z6572,Z2669,Z2669⟩,⟨Z3560,Z7305,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z746 79),Z4990,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2027,Z5966,Z2027,Z2027⟩,⟨Z2891,Z6745,Z2891,Z2891⟩,⟨Z3771,(R Z7489 u88 88),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R (R Z7518 u88 88) u94 94),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z5054 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6016,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2953 113),(R Z6793 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4176 u112 112),(R Z7639 u94 94),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),(R Z5236 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2229,Z6168,Z2229,Z2229⟩,⟨Z3198,Z6900,Z3198,Z3198⟩⟩,⟨⟨Z455,(R Z4660 u112 112),Z7750,Z455⟩,⟨(R u90 Z1432 90),Z5491,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2514 49),Z6455,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,Z7101,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z647 79),(R Z4857 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1812 u100 100),(R Z5749 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,Z6639,Z2750,Z2750⟩,⟨Z3619,(R Z7344 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R Z7545 u88 88),(R u1 Z91 1)⟩,⟨Z940,Z5095,Z940,Z940⟩,⟨Z2122,(R Z6048 u88 88),Z2122,Z2122⟩,⟨(R (R Z3012 u114 114) u124 124),Z6816,(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4248 u84 84) u124 124),Z7669,(R u79 Z331 79)⟩,⟨(R Z1259 u26 26),(R Z5261 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2328,(R Z6306 u94 94),Z2328,Z2328⟩,⟨(R u63 Z3235 63),(R Z6983 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4732 u124 124),Z7779,(R u90 Z501 90)⟩,⟨Z1499,Z5607,Z1499,Z1499⟩,⟨Z2594,(R Z6520 u94 94),Z2594,Z2594⟩,⟨Z3452,Z7129,Z3452,Z3452⟩⟩,⟨⟨Z693,(R Z4904 u84 84),Z693,Z693⟩,⟨Z1871,(R (R (R Z5803 u38 38) u102 102) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2814 63),Z6706,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3680,(R Z7401 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z146,Z4028,(R Z7578 u94 94),Z146⟩,⟨Z987,Z5142,Z987,Z987⟩,⟨Z2154,Z6088,Z2154,Z2154⟩,⟨Z3086,Z6839,Z3086,Z3086⟩⟩,⟨⟨Z370,(R Z4456 u112 112),(R Z7693 u94 94),Z370⟩,⟨(R u90 (R u82 Z1329 82) 90),(R Z5295 u84 84),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z2355,(R (R Z6360 u88 88) u94 94),Z2355,Z2355⟩,⟨(R u127 Z3257 127),Z7031,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4771 u84 84),Z7841,(R u79 Z557 79)⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6555,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3519,Z7152,Z3519,Z3519⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4935 u84 84) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2001,(R Z5863 u112 112),Z2001,Z2001⟩,⟨Z2870,Z6728,Z2870,Z2870⟩,⟨Z3737,Z7449,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4100,Z7602,(R u1 Z201 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5188 u112 112) u124 124),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u108 Z2178 108),(R Z6126 u94 94),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3162 127),Z6867,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4592 u38 38) u102 102),(R Z7727 u94 94),(R Z405 u88 88)⟩,⟨Z1392,Z5451,Z1392,Z1392⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z6396 u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),Z7079,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4826,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5721 u38 38) u102 102) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R (R Z2697 u84 84) u100 100) u114 114) u124 124),Z6586,(R (R (R (R Z2697 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2697 u84 84) u100 100) u114 114) u124 124)⟩,⟨Z3578,(R Z7310 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z750 79),Z5001,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z2035 36),Z5982,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2902,Z6767,Z2902,Z2902⟩,⟨Z3797,(R Z7494 u88 88),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3863,(R Z7522 u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z789 79),(R Z5060 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2095,Z6024,Z2095,Z2095⟩,⟨Z2961,(R Z6797 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4196 u84 84),Z7643,(R (R Z273 u22 22) u38 38)⟩,⟨Z1189,(R (R Z5243 u84 84) u112 112),Z1189,Z1189⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6246,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨Z3211,(R (R Z6948 u88 88) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z480 u26 26),Z4684,Z7755,(R Z480 u26 26)⟩,⟨Z1454,(R Z5506 u124 124),Z1454,Z1454⟩,⟨(R u113 Z2531 113),Z6470,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z7108,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4870 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1817,(R (R Z5789 u38 38) u102 102),Z1817,Z1817⟩,⟨(R Z2775 u22 22),Z6659,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,Z7356,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R Z7550 u88 88),(R u1 Z104 1)⟩,⟨Z963,Z5101,Z963,Z963⟩,⟨Z2131,(R Z6058 u94 94),Z2131,Z2131⟩,⟨(R u63 Z3024 63),Z6820,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4336 u38 38) u102 102),Z7675,(R u79 Z341 79)⟩,⟨(R u90 Z1265 90),(R (R Z5266 u84 84) u124 124),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,Z6326,Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z6993,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4738,Z7791,(R u15 Z518 15)⟩,⟨Z1516,(R (R Z5622 u38 38) u102 102),Z1516,Z1516⟩,⟨(R u49 Z2598 49),(R Z6528 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3460,Z7134,Z3460,Z3460⟩⟩,⟨⟨Z704,(R (R Z4912 u38 38) u102 102),Z704,Z704⟩,⟨Z1911,(R (R Z5808 u38 38) u102 102),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6712,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3691,(R Z7410 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z158,(R Z4044 u124 124),(R Z7586 u94 94),Z158⟩,⟨Z995,Z5147,Z995,Z995⟩,⟨(R u108 Z2164 108),Z6098,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3095 u44 44),Z6844,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z378,(R (R Z4480 u38 38) u102 102),(R Z7698 u94 94),Z378⟩,⟨Z1343,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1343,Z1343⟩,⟨Z2364,(R Z6366 u88 88),Z2364,Z2364⟩,⟨(R u127 Z3261 127),Z7055,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z576,(R Z4777 u84 84),Z576,Z576⟩,⟨Z1630,(R (R Z5677 u38 38) u102 102),Z1630,Z1630⟩,⟨Z2652,Z6560,Z2652,Z2652⟩,⟨Z3525,Z7157,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4957 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2009,(R (R Z5871 u112 112) u124 124),Z2009,Z2009⟩,⟨Z2878,Z6735,Z2878,Z2878⟩,⟨Z3759,Z7458,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4116 u124 124),Z7611,(R u1 Z213 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5192 u124 124),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨Z2187,Z6132,Z2187,Z2187⟩,⟨(R u127 Z3166 127),Z6880,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4608 u38 38) u102 102) u112 112),Z7733,(R u1 Z414 1)⟩,⟨Z1400,(R Z5460 u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6404,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3316 u112 112) u124 124),(R (R Z7084 u88 88) u94 94),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4834 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1712,(R Z5728 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2706 49),Z6592,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3593,(R Z7316 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z755 79),(R Z5010 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2039,(R Z5988 u94 94),Z2039,Z2039⟩,⟨(R Z2909 u88 88),Z6775,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3816,(R (R Z7501 u88 88) u94 94),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R Z7527 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5066 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2108,Z6028,Z2108,Z2108⟩,⟨Z2977,(R Z6803 u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4220 u38 38) u84 84) u102 102),Z7649,(R u86 Z287 86)⟩,⟨Z1199,(R Z5247 u84 84),Z1199,Z1199⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨Z3224,(R Z6956 u88 88),Z3224,Z3224⟩⟩,⟨⟨(R Z484 u26 26),Z4700,Z7763,(R Z484 u26 26)⟩,⟨Z1471,Z5595,Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6490,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3415,Z7117,Z3415,Z3415⟩⟩,⟨⟨Z671,(R (R (R Z4874 u38 38) u102 102) u124 124),Z671,Z671⟩,⟨(R u36 Z1824 36),(R (R Z5795 u38 38) u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6668,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3645,Z7379,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3966 u124 124),(R Z7556 u88 88),(R u65 Z118 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z5125 u124 124),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2136,Z6063,Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z6827,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R Z4364 u124 124),Z7684,Z349⟩,⟨(R Z1287 u81 81),(R (R (R (R Z5281 u38 38) u84 84) u102 102) u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2343,Z6342,Z2343,Z2343⟩,⟨(R u127 Z3249 127),Z6998,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4751 u84 84),Z7796,(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5648 u112 112) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z6535,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,Z7138,Z3498,Z3498⟩⟩,⟨⟨Z712,Z4920,Z712,Z712⟩,⟨(R Z1920 u102 102),(R (R (R Z5813 u38 38) u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2841 127),Z6719,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3703,Z7422,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z172,Z4064,Z7590,Z172⟩,⟨(R Z1046 u22 22),(R (R Z5162 u38 38) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2169,Z6110,Z2169,Z2169⟩,⟨(R u63 Z3125 63),Z6849,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z390,(R Z4500 u112 112),(R Z7704 u94 94),Z390⟩,⟨Z1369,(R (R Z5312 u84 84) u124 124),Z1369,Z1369⟩,⟨Z2381,(R Z6374 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3266 63),(R Z7068 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4783 u84 84),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1655 u94 94),(R (R Z5703 u112 112) u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u36 Z2664 36),Z6564,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3553,Z7167,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4982 u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2019,Z5931,Z2019,Z2019⟩,⟨Z2884,Z6740,Z2884,Z2884⟩,⟨Z3763,Z7478,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4140,Z7627,(R u65 Z232 65)⟩,⟨Z1136,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1136,Z1136⟩,⟨(R Z2212 u44 44),Z6144,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3184,Z6886,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4616 u38 38) u102 102) u124 124),Z7738,(R u65 Z437 65)⟩,⟨Z1404,(R (R Z5473 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7089 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z618,(R Z4845 u112 112),Z618,Z618⟩,⟨Z1765,Z5735,Z1765,Z1765⟩,⟨(R u113 Z2731 113),Z6608,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3601,Z7323,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5023 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z2049 36),Z5994,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u49 Z2920 49),Z6780,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,(R Z7505 u88 88),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3845,(R Z7511 u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z765 15),(R (R Z5028 u38 38) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6008,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2943 113),Z6790,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z244,Z4168,Z7632,Z244⟩,⟨Z1154,(R (R Z5220 u84 84) u124 124),Z1154,Z1154⟩,⟨(R u108 Z2223 108),Z6159,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3195,Z6895,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),Z4640,Z7746,(R u65 Z449 65)⟩,⟨(R u90 Z1421 90),(R (R Z5480 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2479 u44 44),Z6446,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3328,Z7098,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z634 15),Z4853,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z5746,Z1809,Z1809⟩,⟨(R u113 Z2743 113),Z6632,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7339,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R Z7536 u88 88),(R u1 Z44 1)⟩,⟨Z934,Z5090,Z934,Z934⟩,⟨Z2115,Z6042,Z2115,Z2115⟩,⟨(R u90 Z2998 90),Z6811,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4237 u84 84) u112 112),Z7660,(R u15 Z317 15)⟩,⟨(R Z1205 u22 22),(R Z5257 u84 84),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2319,(R Z6296 u88 88),Z2319,Z2319⟩,⟨(R Z3229 u94 94),Z6975,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4720 u112 112),Z7768,(R u90 Z491 90)⟩,⟨(R Z1495 u94 94),(R Z5604 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6512 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R Z7124 u94 94),Z3434,Z3434⟩⟩,⟨⟨Z689,(R Z4901 u124 124),Z689,Z689⟩,⟨(R u36 Z1834 36),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,Z6700,Z2806,Z2806⟩,⟨Z3665,Z7396,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R Z7565 u88 88),(R u65 Z130 65)⟩,⟨Z978,(R Z5136 u124 124),Z978,Z978⟩,⟨Z2145,Z6079,Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z6836 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z365,Z4440,(R Z7689 u94 94),Z365⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5289 u84 84),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2349,(R Z6352 u88 88),Z2349,Z2349⟩,⟨(R u127 Z3254 127),Z7019,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4765,Z7830,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5659 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6546,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7144,Z3510,Z3510⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4928 u38 38) u84 84) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1983,(R Z5845 u124 124),Z1983,Z1983⟩,⟨(R u127 Z2852 127),Z6724,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3719,Z7445,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4087 u38 38) u102 102),Z7596,Z194⟩,⟨(R u86 Z1057 86),Z5177,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u108 Z2175 108),Z6120,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3152 127),Z6862,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4519 u38 38) u102 102),(R Z7719 u94 94),(R Z402 u88 88)⟩,⟨Z1388,Z5443,Z1388,Z1388⟩,⟨(R Z2397 u112 112),(R Z6388 u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3271 63),Z7075,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u108 Z600 108),Z4810,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5718 u38 38) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2694 u100 100) u114 114) u124 124),Z6574,(R (R (R Z2694 u100 100) u114 114) u124 124),(R (R (R Z2694 u100 100) u114 114) u124 124)⟩,⟨Z3561,(R Z7307 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z747 79),Z4991,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2028,(R Z5974 u88 88),Z2028,Z2028⟩,⟨Z2896,Z6746,Z2896,Z2896⟩,⟨Z3773,(R (R Z7490 u88 88) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R (R Z7519 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z785 79),Z5055,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6018,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6794 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4180,(R Z7640 u94 94),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R (R (R Z5238 u38 38) u84 84) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2241,Z6234,Z2241,Z2241⟩,⟨Z3200,Z6922,Z3200,Z3200⟩⟩,⟨⟨Z459,Z4664,Z7751,Z459⟩,⟨(R (R Z1445 u84 84) u124 124),Z5502,(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u49 Z2518 49),Z6456,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,Z7103,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z648 79),Z4858,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1813 u100 100),(R Z5750 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,Z6640,Z2753,Z2753⟩,⟨Z3620,(R Z7349 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3902,(R Z7546 u88 88),(R u1 Z92 1)⟩,⟨Z941,Z5096,Z941,Z941⟩,⟨Z2125,Z6052,Z2125,Z2125⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z334 79),(R Z4252 u84 84),Z7670,(R u79 Z334 79)⟩,⟨(R Z1260 u26 26),(R Z5262 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2329,Z6310,Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R Z6988 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u90 Z504 90),Z4733,Z7781,(R u90 Z504 90)⟩,⟨Z1503,(R (R Z5617 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2595 49),(R Z6522 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,Z7130,Z3454,Z3454⟩⟩,⟨⟨Z694,Z4908,Z694,Z694⟩,⟨Z1885,(R (R Z5804 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u63 Z2815 63),Z6707,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3683,(R Z7403 u88 88),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4032,(R Z7579 u94 94),(R u36 Z148 36)⟩,⟨Z988,(R Z5144 u112 112),Z988,Z988⟩,⟨Z2155,Z6092,Z2155,Z2155⟩,⟨(R Z3092 u44 44),Z6840,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z372,Z4460,(R Z7694 u94 94),Z372⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5296 u84 84) u124 124),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2358,(R Z6362 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z7034,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z565,(R Z4772 u84 84),Z7850,Z565⟩,⟨Z1617,(R (R Z5673 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u113 Z2636 113),Z6556,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,Z7154,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z728 15),(R Z4936 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2002,Z5867,Z2002,Z2002⟩,⟨Z2871,Z6729,Z2871,Z2871⟩,⟨Z3745,Z7450,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,Z7603,(R u1 Z206 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5189 u112 112),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2180,(R Z6128 u94 94),Z2180,Z2180⟩,⟨(R u127 Z3163 127),Z6868,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z406,(R (R Z4596 u38 38) u102 102),(R Z7729 u94 94),Z406⟩,⟨Z1393,Z5453,Z1393,Z1393⟩,⟨Z2401,(R Z6398 u88 88),Z2401,Z2401⟩,⟨(R u127 Z3292 127),Z7081,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4827,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5722 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R (R Z2699 u84 84) u100 100) u114 114) u124 124),Z6588,(R (R (R (R Z2699 u84 84) u100 100) u114 114) u124 124),(R (R (R (R Z2699 u84 84) u100 100) u114 114) u124 124)⟩,⟨Z3579,(R Z7311 u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5003 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2036 36),(R Z5985 u94 94),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2906,(R Z6768 u94 94),Z2906,Z2906⟩,⟨Z3810,(R Z7497 u88 88),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3864,(R Z7523 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z790 79),(R Z5061 u84 84),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2096,Z6025,Z2096,Z2096⟩,⟨Z2965,(R Z6798 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z275,(R Z4204 u84 84),Z7645,Z275⟩,⟨Z1190,(R Z5244 u84 84),Z1190,Z1190⟩,⟨(R (R (R u108 Z2291 108) u112 112) u124 124),(R Z6250 u94 94),(R (R (R u108 Z2291 108) u112 112) u124 124),(R (R (R u108 Z2291 108) u112 112) u124 124)⟩,⟨Z3215,(R Z6949 u88 88),Z3215,Z3215⟩⟩,⟨⟨Z481,(R Z4688 u124 124),Z7756,Z481⟩,⟨Z1464,Z5507,Z1464,Z1464⟩,⟨(R u113 Z2532 113),Z6478,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z7111,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4871 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u36 Z1819 36),(R (R Z5790 u38 38) u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6660,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3639,Z7360,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3938 u38 38) u102 102),(R Z7551 u88 88),(R u65 Z115 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5116,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2133,(R Z6060 u94 94),Z2133,Z2133⟩,⟨(R u63 Z3025 63),Z6822,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4348,Z7677,(R u79 Z343 79)⟩,⟨(R u90 Z1267 90),(R Z5267 u84 84),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2340,Z6334,Z2340,Z2340⟩,⟨(R u63 Z3245 63),Z6994,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4742 u38 38) u102 102),Z7793,(R u15 Z519 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5623 u38 38) u102 102) u124 124),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2606 49),(R Z6530 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3463,Z7135,Z3463,Z3463⟩⟩,⟨⟨Z706,(R Z4917 u112 112),Z706,Z706⟩,⟨Z1912,(R (R Z5810 u38 38) u102 102),Z1912,Z1912⟩,⟨(R u127 Z2834 127),Z6713,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3697,Z7413,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4048,(R Z7587 u94 94),(R u36 Z159 36)⟩,⟨Z1023,(R (R Z5158 u38 38) u102 102),Z1023,Z1023⟩,⟨(R u108 Z2165 108),Z6100,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3096 u44 44),Z6845,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z380,Z4484,(R Z7701 u94 94),Z380⟩,⟨Z1362,(R (R Z5309 u84 84) u112 112),Z1362,Z1362⟩,⟨Z2367,(R Z6368 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3263 127),Z7058,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4780 u84 84) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1631,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1631,Z1631⟩,⟨(R u36 Z2655 36),Z6561,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3536,Z7159,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z735 15),(R Z4964 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2010,(R Z5872 u124 124),Z2010,Z2010⟩,⟨Z2880,(R Z6737 u94 94),Z2880,Z2880⟩,⟨Z3760,Z7459,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4120,Z7615,(R u65 Z221 65)⟩,⟨Z1129,(R Z5209 u84 84),Z1129,Z1129⟩,⟨Z2189,Z6134,Z2189,Z2189⟩,⟨Z3175,Z6881,Z3175,Z3175⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4612 u38 38) u102 102),Z7734,(R u1 Z415 1)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6406 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R Z7085 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u108 Z610 108),(R Z4836 u124 124),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1737 u38 38),Z5729,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),Z6596,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R Z7317 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z757 79),Z5011,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2040,Z5990,Z2040,Z2040⟩,⟨(R Z2910 u88 88),Z6776,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3817,(R Z7502 u88 88),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7528 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5069 u84 84) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2109,Z6030,Z2109,Z2109⟩,⟨(R Z2987 u26 26),(R Z6804 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R Z4224 u84 84),Z7650,(R (R Z295 u66 66) u102 102)⟩,⟨Z1200,(R (R (R Z5249 u38 38) u84 84) u102 102),Z1200,Z1200⟩,⟨Z2300,Z6286,Z2300,Z2300⟩,⟨(R Z3225 u94 94),Z6961,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4704 u124 124),Z7764,(R Z485 u26 26)⟩,⟨Z1490,(R Z5596 u124 124),Z1490,Z1490⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6494 u94 94),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3417,(R Z7118 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z676,(R (R Z4875 u38 38) u102 102),Z676,Z676⟩,⟨(R u36 Z1825 36),(R (R Z5796 u38 38) u102 102),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u86 Z2783 86),Z6672,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3651,Z7380,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R Z7561 u88 88),(R u65 Z126 65)⟩,⟨(R Z969 u81 81),Z5127,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2141,Z6064,Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z6829 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,Z4368,Z7685,Z353⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R (R Z5282 u38 38) u84 84) u102 102),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2344,Z6344,Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6999,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4753,Z7800,(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5652 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z6536,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩,⟨⟨Z715,(R Z4922 u84 84),Z715,Z715⟩,⟨(R Z1922 u102 102),(R (R (R Z5814 u38 38) u102 102) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6720 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3704,(R Z7434 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4072,Z7591,(R (R Z188 u66 66) u84 84)⟩,⟨(R Z1048 u22 22),(R (R (R Z5163 u38 38) u102 102) u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2171,Z6112,Z2171,Z2171⟩,⟨(R u63 Z3127 63),Z6853,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z392,Z4504,(R Z7708 u94 94),Z392⟩,⟨Z1370,Z5431,Z1370,Z1370⟩,⟨Z2384,(R Z6378 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3267 63),Z7069,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4802,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5704 u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2665,Z6566,Z2665,Z2665⟩,⟨Z3555,Z7169,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z743 79),(R Z4987 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2022,Z5939,Z2022,Z2022⟩,⟨Z2885,Z6741,Z2885,Z2885⟩,⟨Z3764,Z7485,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4144,Z7628,(R u65 Z233 65)⟩,⟨Z1141,(R Z5215 u84 84),Z1141,Z1141⟩,⟨(R Z2214 u44 44),Z6147,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3186,(R Z6887 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4620 u38 38) u102 102),Z7739,(R u65 Z440 65)⟩,⟨Z1411,(R (R Z5474 u38 38) u102 102),Z1411,Z1411⟩,⟨(R Z2475 u44 44),Z6416,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3324,(R Z7091 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4846,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1770 36),(R Z5736 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2732 113),Z6616,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,Z7331,Z3602,Z3602⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5024 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2050,Z5996,Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R Z6782 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,(R Z7506 u88 88),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R (R Z7512 u88 88) u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R Z5051 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6014,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),Z6791,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z247,Z4169,(R Z7633 u94 94),Z247⟩,⟨(R Z1176 u88 88),(R Z5221 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2224 108),Z6160,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3196,Z6897,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4644 u124 124),Z7747,(R u65 Z450 65)⟩,⟨(R u90 Z1423 90),Z5485,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2510 49),(R Z6450 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z7099,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z645 79),(R Z4855 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1810,(R Z5747 u112 112),Z1810,Z1810⟩,⟨(R u113 Z2744 113),Z6637,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3617,Z7340,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z88,Z3884,(R Z7538 u88 88),Z88⟩,⟨Z935,Z5091,Z935,Z935⟩,⟨Z2116,Z6044,Z2116,Z2116⟩,⟨(R u90 Z3001 90),Z6812,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4240 u84 84) u112 112),Z7664,(R u15 Z320 15)⟩,⟨(R Z1208 u22 22),(R (R (R Z5259 u38 38) u84 84) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2326,Z6298,Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z6979,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4724 u124 124),Z7775,(R u90 Z497 90)⟩,⟨(R Z1496 u94 94),Z5605,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6518 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R Z7125 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z690,Z4902,Z690,Z690⟩,⟨(R u36 Z1837 36),(R (R Z5801 u38 38) u102 102),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2808 63),Z6702,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3668,(R Z7399 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4016 u38 38) u102 102),(R Z7566 u88 88),Z139⟩,⟨Z979,(R (R Z5139 u38 38) u102 102),Z979,Z979⟩,⟨Z2146,Z6080,Z2146,Z2146⟩,⟨(R Z3068 u124 124),(R Z6837 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z366,Z4448,(R Z7690 u94 94),Z366⟩,⟨(R u90 Z1324 90),(R (R Z5290 u84 84) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2351,(R Z6354 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3255 127),Z7021,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4767,Z7831,(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3514,Z7148,Z3514,Z3514⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4933 u84 84) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1989,(R (R Z5848 u112 112) u124 124),Z1989,Z1989⟩,⟨Z2855,Z6725,Z2855,Z2855⟩,⟨Z3733,Z7446,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4088 u38 38) u102 102),Z7597,(R u1 Z195 1)⟩,⟨(R u86 Z1058 86),Z5186,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u108 Z2176 108),Z6122,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3153 127),Z6865,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4520 u38 38) u102 102),(R Z7720 u94 94),(R Z403 u88 88)⟩,⟨Z1389,Z5447,Z1389,Z1389⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6390 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3272 63),Z7076,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4811 u124 124),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5719 u38 38) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2695 u84 84) u114 114) u124 124),Z6576,(R (R (R Z2695 u84 84) u114 114) u124 124),(R (R (R Z2695 u84 84) u114 114) u124 124)⟩,⟨Z3572,(R Z7308 u88 88),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4993 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,(R Z5976 u88 88),Z2029,Z2029⟩,⟨Z2897,Z6747,Z2897,Z2897⟩,⟨Z3774,(R Z7491 u88 88),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R (R Z7520 u88 88) u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z5056 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z6019,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R (R Z6795 u88 88) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4184 u124 124),(R Z7641 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1187,(R Z5240 u84 84),Z1187,Z1187⟩,⟨(R u108 Z2272 108),(R Z6238 u88 88),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3201,Z6936,Z3201,Z3201⟩⟩,⟨⟨Z460,Z4676,Z7752,Z460⟩,⟨Z1447,(R Z5503 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6460,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z7104,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4868 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1814 u100 100),Z5751,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,Z6644,Z2755,Z2755⟩,⟨Z3632,(R Z7350 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3906 u84 84),(R Z7548 u88 88),(R u1 Z101 1)⟩,⟨Z960,(R Z5098 u112 112),Z960,Z960⟩,⟨Z2128,Z6054,Z2128,Z2128⟩,⟨(R u63 Z3019 63),(R Z6818 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4320,Z7671,(R u79 Z335 79)⟩,⟨(R u90 Z1262 90),(R (R Z5264 u84 84) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,Z6312,Z2330,Z2330⟩,⟨(R u63 Z3238 63),(R Z6989 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z507 u66 66),(R Z4734 u84 84),Z7783,(R Z507 u66 66)⟩,⟨Z1504,(R (R Z5618 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2596 49),(R Z6524 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩,⟨⟨Z695,Z4909,Z695,Z695⟩,⟨(R Z1894 u38 38),(R (R Z5806 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2821 63),Z6708,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3684,(R Z7407 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4036 u112 112),(R Z7584 u94 94),(R u36 Z150 36)⟩,⟨Z989,Z5145,Z989,Z989⟩,⟨Z2156,Z6094,Z2156,Z2156⟩,⟨Z3093,Z6841,Z3093,Z3093⟩⟩,⟨⟨Z375,(R Z4464 u124 124),(R Z7695 u94 94),Z375⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z5297 u84 84),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨Z2360,(R Z6363 u88 88),Z2360,Z2360⟩,⟨(R u127 Z3259 127),Z7035,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z567,(R Z4773 u84 84),Z7852,Z567⟩,⟨Z1628,(R (R Z5674 u38 38) u102 102),Z1628,Z1628⟩,⟨Z2645,Z6558,Z2645,Z2645⟩,⟨Z3522,Z7155,Z3522,Z3522⟩⟩,⟨⟨(R u15 Z730 15),Z4953,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2004,(R (R Z5869 u112 112) u124 124),Z2004,Z2004⟩,⟨Z2872,Z6730,Z2872,Z2872⟩,⟨Z3756,Z7451,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4108 u112 112),Z7604,(R u1 Z207 1)⟩,⟨(R u86 Z1112 86),(R Z5190 u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2181,Z6130,Z2181,Z2181⟩,⟨(R u127 Z3164 127),Z6873,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4600 u38 38) u102 102),(R Z7730 u94 94),(R u1 Z408 1)⟩,⟨Z1394,(R (R Z5455 u38 38) u102 102),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6400 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7082 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4829 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6590,Z2700,Z2700⟩,⟨Z3589,(R Z7313 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z753 79),(R Z5008 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z2037 36),(R Z5986 u94 94),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2907 u88 88),Z6769,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3813,(R Z7498 u88 88),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R Z7524 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),(R Z5062 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2104,Z6026,Z2104,Z2104⟩,⟨Z2966,(R Z6799 u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u86 Z276 86),(R Z4208 u84 84),Z7646,(R u86 Z276 86)⟩,⟨Z1191,(R (R Z5245 u84 84) u124 124),Z1191,Z1191⟩,⟨(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),Z6255,(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124),(R (R (R u108 (R Z2293 u100 100) 108) u112 112) u124 124)⟩,⟨Z3217,(R Z6952 u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z482 u26 26),Z4692,Z7757,(R Z482 u26 26)⟩,⟨Z1465,Z5587,Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6482,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3399,Z7112,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4872 u38 38) u102 102) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u36 Z1821 36),(R (R (R Z5792 u38 38) u102 102) u112 112),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6663,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3641,Z7361,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3942,(R Z7553 u88 88),(R u65 Z116 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z5118 u38 38) u102 102),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2134,Z6061,Z2134,Z2134⟩,⟨(R u63 Z3031 63),Z6825,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4356 u112 112),Z7682,(R u79 Z344 79)⟩,⟨(R u90 Z1268 90),(R (R (R Z5277 u38 38) u84 84) u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2341,Z6336,Z2341,Z2341⟩,⟨(R u63 Z3247 63),Z6995,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4748,Z7794,(R u15 Z524 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5636 u124 124),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2607 49),(R Z6532 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3465,Z7136,Z3465,Z3465⟩⟩,⟨⟨Z708,Z4918,Z708,Z708⟩,⟨(R Z1918 u102 102),(R (R (R Z5811 u38 38) u102 102) u112 112),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6717 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3699,Z7414,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4052,Z7588,(R u36 Z160 36)⟩,⟨(R Z1044 u22 22),(R (R Z5160 u38 38) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u108 Z2166 108),Z6106,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3097 u44 44),Z6846,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z383,Z4492,(R Z7702 u94 94),Z383⟩,⟨Z1364,(R (R Z5310 u84 84) u124 124),Z1364,Z1364⟩,⟨(R Z2373 u38 38),(R Z6370 u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3264,Z7062,Z3264,Z3264⟩⟩,⟨⟨(R Z588 u44 44),(R Z4781 u84 84),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5679 u38 38) u102 102),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u36 Z2661 36),Z6562,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3546,Z7160,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z737 15),Z4965,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2015,Z5883,Z2015,Z2015⟩,⟨Z2882,Z6738,Z2882,Z2882⟩,⟨Z3761,Z7460,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4124 u84 84),Z7620,(R u65 Z225 65)⟩,⟨Z1130,(R Z5210 u84 84),Z1130,Z1130⟩,⟨Z2203,Z6136,Z2203,Z2203⟩,⟨Z3177,Z6882,Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4613 u38 38) u102 102) u124 124),Z7735,(R u1 Z426 1)⟩,⟨Z1402,(R Z5462 u124 124),Z1402,Z1402⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,(R Z7086 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z611 108),Z4838,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),Z5731,(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u49 Z2719 49),Z6599,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R Z7319 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z758,(R (R Z5021 u38 38) u102 102),Z758,Z758⟩,⟨(R u36 Z2047 36),Z5991,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2911 u88 88),Z6778,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3823,(R Z7503 u88 88),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3879,(R Z7529 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5070 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R Z6805 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,(R Z4228 u84 84),Z7651,Z300⟩,⟨Z1201,(R (R Z5254 u84 84) u112 112),Z1201,Z1201⟩,⟨Z2312,Z6288,Z2312,Z2312⟩,⟨(R Z3226 u94 94),Z6968,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z486,Z4708,Z7765,Z486⟩,⟨Z1491,Z5597,Z1491,Z1491⟩,⟨(R u49 Z2542 49),(R Z6495 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7119 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z677,(R Z4898 u112 112),Z677,Z677⟩,⟨(R u36 Z1828 36),(R (R Z5797 u38 38) u102 102),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u86 Z2788 86),Z6691,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3654,Z7387,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3980,(R Z7562 u88 88),(R u65 Z127 65)⟩,⟨Z975,(R (R Z5129 u38 38) u102 102),Z975,Z975⟩,⟨Z2142,Z6068,Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z6830 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,Z4424,Z7686,Z354⟩,⟨(R u90 Z1317 90),(R (R (R (R Z5283 u38 38) u84 84) u102 102) u124 124),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2345,Z6346,Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z7000,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4756,Z7816,(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5654 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z6538,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3501,Z7141,Z3501,Z3501⟩⟩,⟨⟨(R Z718 u94 94),(R Z4924 u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1923,(R (R Z5815 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u127 Z2847 127),Z6721,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3706,(R Z7436 u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),Z4076,Z7593,(R (R (R Z190 u66 66) u84 84) u100 100)⟩,⟨(R u86 Z1051 86),(R (R Z5164 u38 38) u102 102),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2172,(R Z6114 u88 88),Z2172,Z2172⟩,⟨(R u63 Z3128 63),Z6854,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z394,(R Z4508 u124 124),(R Z7711 u94 94),Z394⟩,⟨Z1375,Z5432,Z1375,Z1375⟩,⟨Z2393,(R Z6379 u88 88),Z2393,Z2393⟩,⟨(R u63 Z3268 63),Z7072,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z593,(R (R Z4804 u38 38) u102 102),Z593,Z593⟩,⟨(R Z1657 u88 88),Z5706,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u36 Z2666 36),Z6567,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3557,Z7170,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z744 79),Z4988,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z5956,Z2024,Z2024⟩,⟨Z2886,Z6742,Z2886,Z2886⟩,⟨Z3765,Z7486,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4156 u38 38) u102 102),Z7629,(R u65 Z237 65)⟩,⟨Z1148,(R Z5216 u84 84),Z1148,Z1148⟩,⟨(R u108 Z2217 108),Z6148,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3188,Z6888,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),Z4628,Z7740,(R u65 Z441 65)⟩,⟨Z1412,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1412,Z1412⟩,⟨(R Z2476 u44 44),Z6436,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3325,(R Z7092 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),(R Z4847 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1783,(R Z5739 u112 112),Z1783,Z1783⟩,⟨(R u113 Z2733 113),Z6620,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R Z7332 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5025 u38 38) u102 102) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2054 u38 38),Z6000,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u49 Z2926 49),Z6783,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3831,(R Z7508 u88 88),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29463 ok29463)
