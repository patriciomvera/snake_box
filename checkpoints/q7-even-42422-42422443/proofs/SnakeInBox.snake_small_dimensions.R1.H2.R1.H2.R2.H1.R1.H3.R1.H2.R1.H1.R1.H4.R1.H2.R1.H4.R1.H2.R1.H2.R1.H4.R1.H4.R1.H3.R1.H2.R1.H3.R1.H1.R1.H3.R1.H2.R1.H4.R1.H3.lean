import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s31087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 8560235087493820203028) (lf 57349)) (node (lf 8486322024707295297670) (lf 837748699420753936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241853509) (lf 7896134310629814681664) (lf 6241853509) (lf 6241853509)) (node (lf 8121131061) (lf 122608700489796) (lf 8121131061) (lf 8121131061))) (node (node (lf 9731907717) (lf 819744752043212816) (lf 7969876236634862157862) (lf 9731907717)) (node (lf 11363716796102272647188) (lf 7084333436405832597532) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 9150593986731289870426) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 990907373118521426) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946329093) (lf 123156241842216) (lf 972892974139195472) (lf 1946329093)) (node (lf 516143) (lf 1080963973643681832) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 118753631862796) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 747672310303211528) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 1080969474624847936) (lf 270363) (lf 270363)) (node (lf 129207314800843) (lf 7600923348458071916596) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 115461539381284) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 945863679390810124) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138823) (lf 3260771) (lf 1044926379994693668) (lf 1138823)) (node (lf 25841409253391) (lf 7896017190651223769104) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 9150593972437638709312) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 1099000917779185732) (lf 2023543) (lf 2023543))) (node (node (lf 1206980094371930116) (lf 1116982327450206224) (lf 107757508788266) (lf 1206980094371930116)) (node (lf 3691421737) (lf 8043645193033766928412) (lf 3691421737) (lf 3691421737)) (node (lf 139103053766813) (lf 1004384089891045384) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224719069) (lf 1098997069152944216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 712727) (lf 927848737299611694) (lf 972892975481421906) (lf 712727)) (node (lf 1663171) (lf 1116998268757737512) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 891787498379329544) (lf 3227913) (lf 3227913))) (node (node (lf 1269903) (lf 136353133650040) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 8265069185507607035956) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 134155384815652) (lf 7449927727) (lf 7449927727)) (node (lf 3473729) (lf 1098997064119549964) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 1098986069003108388) (lf 2483134469)) (node (lf 16174817425) (lf 8855301925681393827856) (lf 16174817425) (lf 16174817425)) (node (lf 729175) (lf 1008926176989413466) (lf 729175) (lf 729175)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 9346855575561) (lf 981891931620196380) (lf 97863783284786) (lf 9346855575561)) (node (lf 991297) (lf 8043744272225569259548) (lf 991297) (lf 991297)) (node (lf 1843423) (lf 1004421473286946824) (lf 1843423) (lf 1843423)) (node (lf 2105591) (lf 134148204101727) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 1008905279020490804) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 1008926169741606952) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 972858889278578708) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 8117540244724680163336) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 1008923977362178134) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434513) (lf 9298276004821570879540) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186217) (lf 122608700391466) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195211) (lf 6567788569145960087572) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 990910671452045348) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 9150566924451595370512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 104575551798932480008470554) (lf 9150566958536455831630) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284696) (lf 118760074313808) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3422773267) (lf 107214597963816) (lf 9002956971651933814852) (lf 3422773267)) (node (lf 2072763) (lf 819754091852234792) (lf 2072763) (lf 2072763)) (node (lf 1153045214564909216) (lf 122606686879756) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658067553) (lf 7748299118475156291592) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698373275) (lf 1116992774085738550) (lf 14698373275) (lf 14698373275)) (node (lf 127556637982856) (lf 9298023799943902789678) (lf 127556637982856) (lf 127556637982856)) (node (lf 13282160193960349040680) (lf 12818137124) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 1098959680723648524) (lf 3309861) (lf 3309861))) (node (node (lf 10773348921001831055364) (lf 1135039058432458864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361344659) (lf 9150593966940080570422) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577896691) (lf 882803389875388466) (lf 16577896691) (lf 16577896691)) (node (lf 3162451) (lf 7748515297854340235284) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 548869) (lf 3342685) (lf 9002983966861419020308) (lf 548869)) (node (lf 2751782921) (lf 963849490866176016) (lf 2751782921) (lf 2751782921)) (node (lf 5973254165) (lf 9150512907644345892928) (lf 5973254165) (lf 5973254165)) (node (lf 139104933028083) (lf 972885278027612228) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885787659) (lf 864780748316999696) (lf 972868784883367974) (lf 2885787659)) (node (lf 16443154581) (lf 7600869292068403839004) (lf 16443154581) (lf 16443154581)) (node (lf 6241869853) (lf 105013293342740) (lf 6241869853) (lf 6241869853)) (node (lf 68727732084845) (lf 115455969452114) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 434197) (lf 136350381572136) (lf 990910671452045392) (lf 434197)) (node (lf 1564847) (lf 112162668757032) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 122610311200780) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 747672312182259720) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 1116998268757762112) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 8855301945472603127860) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930661) (lf 118753631862820) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277107) (lf 1098987168514752524) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3211625) (lf 127550328487972) (lf 1204363)) (node (lf 11745419407) (lf 9150395787665754980368) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748167) (lf 9298276011418640646208) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147447) (lf 122608834707526) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301739535) (lf 85766403588124) (lf 127550328799274) (lf 5301739535)) (node (lf 532535) (lf 9298023790048298139676) (lf 532535) (lf 532535)) (node (lf 139103053652125) (lf 747672311309844488) (lf 139103053652125) (lf 139103053652125)) (node (lf 1153060609606975708) (lf 1044957723861254236) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159239) (lf 1008913530592428078) (lf 9003056058540317540434) (lf 12282159239)) (node (lf 15369609413) (lf 123158993305640) (lf 15369609413) (lf 15369609413)) (node (lf 15638241477) (lf 882810540257738772) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 7969903241739952013320) (lf 3195149) (lf 3195149))) (node (node (lf 1564815) (lf 981897979403911246) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 8043744285419708792884) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194319) (lf 1004410480183771174) (lf 16175194319) (lf 16175194319)) (node (lf 3178821) (lf 747678904554389524) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 111056043720740) (lf 4630814725)) (node (lf 32439150206995) (lf 1008918476381487120) (lf 32439150206995) (lf 32439150206995)) (node (lf 8120967257) (lf 1117015866581385312) (lf 8120967257) (lf 8120967257)) (node (lf 8121131097) (lf 972888576562495562) (lf 8121131097) (lf 8121131097))) (node (node (lf 10035389073414974177288) (lf 1080971123422527516) (lf 1098976173398786098) (lf 10035389073414974177288)) (node (lf 32439015923739) (lf 8855446047466539712540) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1044957718224109576) (lf 1843297) (lf 1843297)) (node (lf 2056439) (lf 747672307484426248) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 837769597188259894) (lf 3959644179) (lf 3959644179)) (node (lf 14564253893) (lf 1080987063388209192) (lf 14564253893) (lf 14564253893)) (node (lf 16577781959) (lf 990873288258060308) (lf 16577781959) (lf 16577781959)) (node (lf 3473693) (lf 8560280116893024223240) (lf 3473693) (lf 3473693))) (node (node (lf 12953329809) (lf 1008926174237950042) (lf 12953329809) (lf 12953329809)) (node (lf 1513271052884099088) (lf 8043645207327418089526) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 13577380161132323242064) (lf 14965932074) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3359055) (lf 7969741118750436147220) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 3441023) (lf 1044956066809085988) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 783712100156768284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 9298167932724164952142) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 122610311200848) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 105564055535656) (lf 1044942872938086468) (lf 12013707411)) (node (lf 16980123829) (lf 927840484519739432) (lf 16980123829) (lf 16980123829)) (node (lf 876647) (lf 107758515421196) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 9002677715489687502856) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 927843788759089210) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033081278475) (lf 7084369478396991160372) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145191) (lf 107764957872164) (lf 16175145191) (lf 16175145191)) (node (lf 3227943) (lf 5369004044) (lf 3227943) (lf 3227943))) (node (node (lf 30239724216359) (lf 702640709391581200) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 8265006138411358617658) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880275) (lf 1004423675128807474) (lf 16577880275) (lf 16577880275)) (node (lf 3490133) (lf 9002893894868871446548) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 1098959680724369428) (lf 155659)) (node (lf 7046766629) (lf 1134986279256391696) (lf 7046766629) (lf 7046766629)) (node (lf 7852498965) (lf 8855401031261475225664) (lf 7852498965) (lf 7852498965)) (node (lf 136905641205941) (lf 1044942872669577284) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 8560235097389424853030) (lf 13624369291)) (node (lf 65424633258023) (lf 8855247889082935050268) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057693) (lf 122610311200831) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 990910678095855704) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 98966516703378) (lf 138546787147816) (lf 1044956066809086032) (lf 98966516703378)) (node (lf 2105537) (lf 1116994970222805032) (lf 2105537) (lf 2105537)) (node (lf 1876069) (lf 7248535564) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 801715505831755784) (lf 3260675) (lf 3260675))) (node (node (lf 188431) (lf 113263389204558) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 963882482523619380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868458) (lf 127556167467044) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3359035) (lf 120952453726220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3178861) (lf 1098976173398310948) (lf 1597587)) (node (lf 1071961176664227982) (lf 9150404794865009737744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798002144061571270) (lf 1080977173957705806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130803) (lf 1004421477447696454) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 1098999263142838314) (lf 13892722831)) (node (lf 991287) (lf 1008918477186793500) (lf 991287) (lf 991287)) (node (lf 9298167940976811278492) (lf 1004411577682149384) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1056863) (lf 1098999263142862940) (lf 1056863) (lf 1056863))) (node (node (lf 188425) (lf 1135002774548742190) (lf 9003056064037875679324) (lf 188425)) (node (lf 1630279) (lf 981897974504865832) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1004411578487455764) (lf 7047274567) (lf 7047274567)) (node (lf 3375377) (lf 990866690986868744) (lf 3375377) (lf 3375377))) (node (node (lf 270365) (lf 1080977167783411747) (lf 270365) (lf 270365)) (node (lf 131405532684431) (lf 8855419039062914973748) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 1044926379995160614) (lf 16040911055) (lf 16040911055)) (node (lf 3342661) (lf 909808493555646484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 107762072748165) (lf 3506553) (lf 120952453726244) (lf 107762072748165)) (node (lf 92487031301390908245950482) (lf 8043708236831480463376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101272279) (lf 1135043459230433400) (lf 15101272279) (lf 15101272279)) (node (lf 136905775554777) (lf 1044946171204460618) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731956873) (lf 1135014318951071772) (lf 972885277557784644) (lf 9731956873)) (node (lf 16845856947) (lf 864786790262095912) (lf 16845856947) (lf 16845856947)) (node (lf 106390194929471084095471648) (lf 1099000913752653832) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 972852292208394248) (lf 2023647) (lf 2023647))) (node (node (lf 6107389979) (lf 927841589735833654) (lf 6107389979) (lf 6107389979)) (node (lf 14564253833) (lf 1135039055815114792) (lf 14564253833) (lf 14564253833)) (node (lf 1908841) (lf 1044957719029415956) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 882786895388639244) (lf 3408159) (lf 3408159))) (node (node (lf 303139) (lf 1080987066810892384) (lf 303139) (lf 303139)) (node (lf 7718199315) (lf 9298023804341949300790) (lf 7718199315) (lf 7718199315)) (node (lf 17248952553) (lf 122610311200810) (lf 17248952553) (lf 17248952553)) (node (lf 3490127) (lf 1044916484390076436) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1122313) (lf 119859854393379) (lf 134148204101668) (lf 1122313)) (node (lf 7852171315) (lf 927827290380107804) (lf 7852171315) (lf 7852171315)) (node (lf 138003407855819) (lf 8855419057754612645974) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 7248412735) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 13691805736) (lf 990900775847329862) (lf 12013756563)) (node (lf 2072757) (lf 1080962874132037672) (lf 2072757) (lf 2072757)) (node (lf 942115) (lf 122608834625548) (lf 942115) (lf 942115)) (node (lf 17249050873) (lf 74772159692808) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164980977407000588) (lf 112163072270400) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12175328513094792527882) (lf 8264961099116549947444) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16712016101) (lf 108858027065380) (lf 16712016101) (lf 16712016101)) (node (lf 3195179) (lf 127550328438796) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952419553314) (lf 7600761199080276983824) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 7852466259) (lf 8265105217603160948794) (lf 7852466259) (lf 7852466259)) (node (lf 16309182643) (lf 97863783407666) (lf 16309182643) (lf 16309182643)) (node (lf 3473751) (lf 945837291111841812) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 891803990382395428) (lf 1138821)) (node (lf 58827831894059) (lf 6862999522521609830416) (lf 58827831894059) (lf 58827831894059)) (node (lf 12544308438262711205908) (lf 8855419045659984740416) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 1135043461982863540) (lf 122608700719172) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9887580933094851559428) (lf 981874338628845584) (lf 9003001991155533185062) (lf 9887580933094851559428)) (node (lf 1107989974220161174) (lf 9150404801462079504412) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103322218715) (lf 105012487356424) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824900700) (lf 1044957723592818776) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1237015) (lf 837765199141748782) (lf 1099005860212703312) (lf 1237015)) (node (lf 614467) (lf 963875879145439272) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 134155384815628) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 7969876220142187741192) (lf 3326211) (lf 3326211))) (node (node (lf 1319055) (lf 123158993854560) (lf 1319055) (lf 1319055)) (node (lf 13758972100) (lf 1117004869854494772) (lf 13758972100) (lf 13758972100)) (node (lf 7584211051) (lf 7248535588) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 990907372917112844) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 972885277557686308) (lf 1409359877)) (node (lf 16174669969) (lf 7600923328666862616592) (lf 16174669969) (lf 16174669969)) (node (lf 9076798001593970114710) (lf 1008923977966157910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 1044957722384859206) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 112163273539612) (lf 9002902918560800620594) (lf 13892706439)) (node (lf 8120606761) (lf 7896134290838605381660) (lf 8120606761) (lf 8120606761)) (node (lf 794719) (lf 122604673957896) (lf 794719) (lf 794719)) (node (lf 1007679) (lf 127558314983528) (lf 1007679) (lf 1007679))) (node (node (lf 5972860937) (lf 864790095440904244) (lf 5972860937) (lf 5972860937)) (node (lf 12027736546106338197510) (lf 1135020364117164072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798631) (lf 122605479264276) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 7969939270536971042824) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 1135020366734786638) (lf 270353) (lf 270353)) (node (lf 1071978770998018190) (lf 9150593965840568942644) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385)) (node (lf 3260743) (lf 990873288056274964) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 972892974139195428) (lf 4764803079)) (node (lf 133602945179827) (lf 8265105194513416765456) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354476007638) (lf 9150548944137946316878) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905641238745) (lf 1098989367538212938) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675923) (lf 98966985670696) (lf 1098986069003206724) (lf 1543675923)) (node (lf 12953542813) (lf 981880382318559272) (lf 12953542813) (lf 12953542813)) (node (lf 1153045214564942040) (lf 12818087948) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9445859000902036996286) (lf 6567707497755597504520) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 12550627475) (lf 12550627475)) (node (lf 15637979273) (lf 9150395804158429397038) (lf 15637979273) (lf 15637979273)) (node (lf 62129454227497) (lf 1098959680724262932) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178789) (lf 945837291111350284) (lf 3178789) (lf 3178789))) (node (node (lf 1368227) (lf 1135030262339436640) (lf 1368227) (lf 1368227)) (node (lf 102158438020456222074355730) (lf 8265069186607118663734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 14966161450) (lf 7852679219) (lf 7852679219)) (node (lf 3244369) (lf 7748434233061047418900) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541129293829) (lf 107212047712272) (lf 801732000385220646) (lf 22541129293829)) (node (lf 3557072917) (lf 1080949679992406044) (lf 3557072917) (lf 3557072917)) (node (lf 9224371956933029675162) (lf 9150593984532266614870) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 134155384815696) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 119852807553059) (lf 972886378411655238) (lf 1220629)) (node (lf 1564735) (lf 864791188308672552) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 115461539381260) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 1044909887320260616) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805813397) (lf 927848738507571264) (lf 10805813397) (lf 10805813397)) (node (lf 113813212455051) (lf 8264979113515059462196) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255283307) (lf 5369225252) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 1044926379994693644) (lf 3326251) (lf 3326251))) (node (node (lf 819750800901554310) (lf 9150287701274697891856) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241804309) (lf 1008918479602712640) (lf 6241804309) (lf 6241804309)) (node (lf 8389566579) (lf 1004411581708681284) (lf 8389566579) (lf 8389566579)) (node (lf 3391835) (lf 81371108868116) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3178845) (lf 9002956945263654748180) (lf 90117)) (node (lf 2751782949) (lf 864770297587630096) (lf 2751782949) (lf 2751782949)) (node (lf 7852499033) (lf 8043708263219759530048) (lf 7852499033) (lf 7852499033)) (node (lf 8389566565) (lf 945863686705791044) (lf 8389566565) (lf 8389566565))) (node (node (lf 79174032212100) (lf 878301992559493136) (lf 8560172046994641551398) (lf 79174032212100)) (node (lf 12148170901) (lf 918829991964557340) (lf 12148170901) (lf 12148170901)) (node (lf 68725987057755) (lf 9298167939321234718810) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1004423677276291154) (lf 16846119099) (lf 16846119099))) (node (node (lf 3557007381) (lf 123151745310760) (lf 990907372917112912) (lf 3557007381)) (node (lf 1581247) (lf 1116992771199516712) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 122610042732556) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 7969741112153366380552) (lf 17248821441) (lf 17248821441))) (node (node (lf 270359) (lf 1080971125838446656) (lf 270359) (lf 270359)) (node (lf 120410416439435) (lf 7896071253637961613364) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 115455096930340) (lf 16846250187) (lf 16846250187)) (node (lf 3522863) (lf 107759387836428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1204359) (lf 3309923) (lf 91266713174052) (lf 1204359)) (node (lf 61026049810471) (lf 8043591143241168617488) (lf 61026049810471) (lf 61026049810471)) (node (lf 103366625961301253300994070) (lf 9298167925027583557696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 8121147507) (lf 909835982755938374) (lf 8121147507) (lf 8121147507))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 111056043720746) (lf 1140973579)) (node (lf 450613) (lf 8265006121918684200988) (lf 450613) (lf 450613)) (node (lf 139103322218701) (lf 105012487553032) (lf 139103322218701) (lf 139103322218701)) (node (lf 17249050869) (lf 1098997064119607384) (lf 17249050869) (lf 17249050869))) (node (node (lf 5838921751) (lf 963877534318641198) (lf 9002984000946279481426) (lf 5838921751)) (node (lf 1728707) (lf 1135012667535654952) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 105013292908564) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 7969885227341442498568) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 138552156905596) (lf 1237135) (lf 1237135)) (node (lf 44535523139655) (lf 8855364995867386429492) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 105014500868134) (lf 7449731119) (lf 7449731119)) (node (lf 3506497) (lf 1044956066809085964) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 108857020432420) (lf 4630618117)) (node (lf 131954281660560) (lf 9150449830861283524624) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526963769431) (lf 1080983771027472474) (lf 66526963769431) (lf 66526963769431)) (node (lf 2039929) (lf 111057050402890) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898505) (lf 1008895937198424092) (lf 1098976173398556722) (lf 44531361898505)) (node (lf 991273) (lf 8265105201110486532124) (lf 991273) (lf 991273)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 134155384815724) (lf 2105583) (lf 2105583))) (node (node (lf 1946378259) (lf 1080962874132037667) (lf 1946378259) (lf 1946378259)) (node (lf 15503909063) (lf 1080983764853276712) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 972882532805312532) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 8560262102494514708488) (lf 3522841) (lf 3522841))) (node (node (lf 6510092321) (lf 1080981571400237142) (lf 6510092321) (lf 6510092321)) (node (lf 62128917192721) (lf 7084387493895012302902) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695761) (lf 122608834625578) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244363) (lf 7231871355800711905300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 1044953867785797668) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 9298140877041540218896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 104576584825608357357961242) (lf 9298140911126400680014) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933528) (lf 118753631862864) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570453523) (lf 102265520603176) (lf 8560262135479863541828) (lf 5570453523)) (node (lf 16980074653) (lf 837768490630152232) (lf 16980074653) (lf 16980074653)) (node (lf 843877) (lf 105015306240012) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 7969660047360073564168) (lf 8658067521) (lf 8658067521))) (node (node (lf 8043618171440365453450) (lf 1135007172595253302) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127557845958792) (lf 8265105211006091182126) (lf 127557845958792) (lf 127557845958792)) (node (lf 13282196222757368004648) (lf 14965620772) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326245) (lf 107756703219724) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414891845003001860) (lf 1135039060579942512) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1089990970954113218) (lf 9150666024534118629430) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846332147) (lf 1004410480989077554) (lf 16846332147) (lf 16846332147)) (node (lf 3277139) (lf 7969876226739257507860) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 90119) (lf 3318163) (lf 9003001981259928535060) (lf 90119)) (node (lf 7046766631) (lf 1008885487810969616) (lf 7046766631) (lf 7046766631)) (node (lf 7852466197) (lf 9298086860234290741312) (lf 7852466197) (lf 7852466197)) (node (lf 136905641320629) (lf 1004421477313478724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5033271307) (lf 864770297789153296) (lf 1044926379995037734) (lf 5033271307)) (node (lf 134152566751380) (lf 7896017197248293535772) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718605853) (lf 107764958093380) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 122609640243282) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3557007381) (lf 136352529055784) (lf 1044953867785797712) (lf 3557007381)) (node (lf 1581121) (lf 927843783054671912) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 127556167467020) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 74772159741960) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 1116999922857476160) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 9150449850652492824628) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788193594314408036) (lf 122610042732580) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 1098989367538040844) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3228009) (lf 882803388063301668) (lf 1335435)) (node (lf 16040452263) (lf 9297969740255699828752) (lf 16040452263) (lf 16040452263)) (node (lf 119311441649815) (lf 963883583645859918) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896983) (lf 945864779774967878) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301985295) (lf 107212853018652) (lf 7248412714) (lf 5301985295)) (node (lf 8120705079) (lf 927853683893977116) (lf 8120705079) (lf 8120705079)) (node (lf 1135030266232520908) (lf 1004393985495842824) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 1056891) (lf 120953527591004) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 1080959579020197934) (lf 8560280160873489334360) (lf 14429642887)) (node (lf 13758931077) (lf 131955086458920) (lf 13758931077) (lf 13758931077)) (node (lf 16443547845) (lf 882786897200971796) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 9002920909869565952008) (lf 3244301) (lf 3244301))) (node (node (lf 1826959) (lf 981897981551394894) (lf 1826959) (lf 1826959)) (node (lf 131405532717255) (lf 8265105214304626065460) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194287) (lf 1004413778718703654) (lf 16175194287) (lf 16175194287)) (node (lf 3195205) (lf 81366679322644) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 972888576092618788) (lf 10000343173)) (node (lf 63225878454323) (lf 1080976070419546128) (lf 63225878454323) (lf 63225878454323)) (node (lf 794713) (lf 1135030265090900064) (lf 794713) (lf 794713)) (node (lf 8121032793) (lf 1004421477716131914) (lf 8121032793) (lf 8121032793))) (node (node (lf 10035389081661512728588) (lf 1116982328255512604) (lf 891820483728162884) (lf 10035389081661512728588)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095537232) (lf 74774039224328) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2056431) (lf 882780298318807048) (lf 2056431) (lf 2056431))) (node (node (lf 6107127827) (lf 878304194132918326) (lf 6107127827) (lf 6107127827)) (node (lf 15637995717) (lf 1117015860944044072) (lf 15637995717) (lf 15637995717)) (node (lf 16577781927) (lf 1004423673115541524) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 9003001974662858768392) (lf 3490077) (lf 3490077))) (node (node (lf 15100813457) (lf 1008926176385433690) (lf 15100813457) (lf 15100813457)) (node (lf 1728595) (lf 8265006136212335362102) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323209296) (lf 122609640030250) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3408207) (lf 8560036929110215540756) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 1098999263142838308) (lf 11208417415)) (node (lf 1482805) (lf 810733698323644444) (lf 1482805) (lf 1482805)) (node (lf 121510733439131) (lf 9150666037728258162766) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 127556167467088) (lf 8389615731) (lf 8389615731))) (node (node (lf 14161191059) (lf 105557613084712) (lf 9003056050843736145988) (lf 14161191059)) (node (lf 1581213) (lf 963869282075574312) (lf 1581213) (lf 1581213)) (node (lf 942183) (lf 122608700391436) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 747672307484622856) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127537679366701088780) (lf 981886984287633466) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829174300683) (lf 918834391621746740) (lf 58829174300683) (lf 58829174300683)) (node (lf 16712016103) (lf 107758515421220) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 115454224138252) (lf 3309863) (lf 3309863))) (node (node (lf 56628003282983) (lf 6641530507245635469328) (lf 56628003282983) (lf 56628003282983)) (node (lf 8929206034056095482002) (lf 8855301948771138011194) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 1044940128856637490) (lf 16577880243) (lf 16577880243)) (node (lf 3359063) (lf 891794095449096212) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 91262283989028) (lf 548883)) (node (lf 57727112224777) (lf 6641611572038928285712) (lf 57727112224777) (lf 57727112224777)) (node (lf 7852302357) (lf 9150548936441364922432) (lf 7852302357) (lf 7852302357)) (node (lf 139104664461493) (lf 1044957722250641476) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 111061010333835) (lf 927848735286345744) (lf 9002956955159259398182) (lf 111061010333835)) (node (lf 135801968418983) (lf 9150395794262824747036) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 120959097626716) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619420) (lf 990910671653404760) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 98966046916740) (lf 810743601377476654) (lf 120953527566416) (lf 98966046916740)) (node (lf 1597507) (lf 1135009369000722472) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 14966161420) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 9002812823478508863496) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 113263389466702) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121509793849541) (lf 981896881033134132) (lf 121509793849541) (lf 121509793849541)) (node (lf 1639378441399517284) (lf 127550328922148) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3391803) (lf 127550328799244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 891820483057057828) (lf 7158066364012550996100)) (node (lf 1581231) (lf 7084387473004291375120) (lf 1581231) (lf 1581231)) (node (lf 8191327264458147414166) (lf 1117005970976735310) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 990900776048754758) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 882803388868755506) (lf 11745222795)) (node (lf 4362510377) (lf 1080976071224852508) (lf 4362510377) (lf 4362510377)) (node (lf 1135028616763637916) (lf 909801897895477256) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1007735) (lf 1099000919389798492) (lf 1007735) (lf 1007735))) (node (node (lf 5972877321) (lf 1135014320159031342) (lf 5972877321) (lf 5972877321)) (node (lf 56630687948871) (lf 1008919572671741992) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274535) (lf 909808494965243924) (lf 7047274535) (lf 7047274535)) (node (lf 3408145) (lf 1044909887320621064) (lf 3408145) (lf 3408145))) (node (node (lf 2214830097) (lf 1080977171206242382) (lf 2214830097) (lf 2214830097)) (node (lf 1071978770998051014) (lf 9150566944242804670516) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 105014501408806) (lf 16040911023) (lf 16040911023)) (node (lf 3162439) (lf 81369229459476) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1105927) (lf 3187075) (lf 127550328799268) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 8265069165716397735952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136904298930391) (lf 8043744299713359953998) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 1044957722653294666) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715081) (lf 95668450738216) (lf 990899676335702084) (lf 10805715081)) (node (lf 1126004372998078618) (lf 112161863352360) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471083827036192) (lf 105013292728332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023615) (lf 990866690986311688) (lf 2023615) (lf 2023615))) (node (node (lf 10537361555) (lf 927848737836482614) (lf 10537361555) (lf 10537361555)) (node (lf 15637995657) (lf 1135043453861691432) (lf 15637995657) (lf 15637995657)) (node (lf 66528037642343) (lf 105013293449236) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 891794094777597964) (lf 3440927) (lf 3440927))) (node (node (lf 319523) (lf 1080987068958376032) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 1008918478931623990) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 127556167467050) (lf 140753663541480) (lf 140753663541480)) (node (lf 3539279) (lf 1098959680723828756) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1140924423) (lf 734172510832263184) (lf 1044926379994726438) (lf 1140924423)) (node (lf 29140480991253) (lf 963856087935942684) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 9150566962934502342742) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 7248535632) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161240211) (lf 113260637044776) (lf 1044943972181082182) (lf 14161240211)) (node (lf 16980025501) (lf 1116991671687872552) (lf 16980025501) (lf 16980025501)) (node (lf 106994141370981130044981282) (lf 122609103093772) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 945830694041714696) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875768844) (lf 112163071483968) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12175328519691862294538) (lf 8855256909476329340980) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712081641) (lf 122608834625572) (lf 16712081641) (lf 16712081641)) (node (lf 3244331) (lf 7248052236) (lf 3244331) (lf 3244331))) (node (node (lf 88859811084653856798556166) (lf 8043483056850111528976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973368853) (lf 927853686309896256) (lf 5973368853) (lf 5973368853)) (node (lf 9224480056519836713138) (lf 122607492759602) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490135) (lf 972858889278717972) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 91264834125860) (lf 1204357)) (node (lf 10994736874783047434250) (lf 7084360451406527102992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308436063285182484) (lf 9150566950839874437184) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 1117027414004498612) (lf 1098986069003108415) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1206973497100812292) (lf 981891930814890000) (lf 1044926380263669798) (lf 1206973497100812292)) (node (lf 1107989974220062870) (lf 918839887569354780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709890977949) (lf 74773166129160) (lf 123709890977949) (lf 123709890977949)) (node (lf 139105067245789) (lf 118760074477656) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 188435) (lf 878304193596047406) (lf 134148204101712) (lf 188435)) (node (lf 680003) (lf 981890277923356712) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 81370236092436) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 8117450172732132589576) (lf 3350935) (lf 3350935))) (node (node (lf 1564833) (lf 123158994116704) (lf 1564833) (lf 1564833)) (node (lf 14765629642) (lf 1135019268364009524) (lf 14765629642) (lf 14765629642)) (node (lf 7584211047) (lf 14966161444) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 1098993765584617484) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 990899676335603748) (lf 2483101701)) (node (lf 1581201) (lf 7896071233846752313360) (lf 1581201) (lf 1581201)) (node (lf 1777753) (lf 1080981572004216918) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 108858899685446) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 927831143905607708) (lf 945853783786258482) (lf 13892968591)) (node (lf 991285) (lf 8043708243428550230044) (lf 991285) (lf 991285)) (node (lf 778331) (lf 945830694914506760) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1099005865245966440) (lf 974959) (lf 974959))) (node (node (lf 729109) (lf 112163273736244) (lf 729109) (lf 729109)) (node (lf 12027736550504384708614) (lf 981902372551442472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 945860935041040404) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 8117513223126915891208) (lf 3522833) (lf 3522833))) (node (node (lf 532513) (lf 1135020368882270286) (lf 532513) (lf 532513)) (node (lf 8781650092016033906830) (lf 9298167918430513791028) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1099000915765919782) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293511) (lf 1044916484390027284) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 990907372917112868) (lf 2617434119)) (node (lf 133602810945683) (lf 9150548910053085855760) (lf 133602810945683) (lf 133602810945683)) (node (lf 1794139) (lf 9298122896727891165262) (lf 1794139) (lf 1794139)) (node (lf 141303956185305) (lf 1099000918181838922) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3422724115) (lf 98960543219752) (lf 7969939303522319876164) (lf 3422724115)) (node (lf 16980123835) (lf 1008901980485435432) (lf 16980123835) (lf 16980123835)) (node (lf 1013431976714764448) (lf 6375637004) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2105473) (lf 7231790284410349322248) (lf 2105473) (lf 2105473))) (node (node (lf 14698111123) (lf 1008913531129298998) (lf 14698111123) (lf 14698111123)) (node (lf 15638143113) (lf 918836590242381870) (lf 15638143113) (lf 15638143113)) (node (lf 66528037642281) (lf 1099000914557960212) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195173) (lf 972858889278226444) (lf 3195173) (lf 3195173))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 133605361377491) (lf 9150512902146787754038) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896947) (lf 134148203995178) (lf 7986896947) (lf 7986896947)) (node (lf 3260753) (lf 7969795161945964691476) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2751602697) (lf 878297594512916496) (lf 9002812839971183280166) (lf 2751602697)) (node (lf 7852171301) (lf 1116978477548240924) (lf 7852171301) (lf 7852171301)) (node (lf 9224371956933029609626) (lf 9298167937122211463254) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 972892981051457618) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946329107) (lf 119857706909736) (lf 111057922818122) (lf 1946329107)) (node (lf 532543) (lf 112162400288808) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 115455096930316) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 74774038741000) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506840682645) (lf 981891934036115520) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314784459) (lf 8855274923874838855732) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742795) (lf 12818448420) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 97861903990796) (lf 3359023) (lf 3359023))) (node (node (lf 1035927981531652258) (lf 783705503087001616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7852417093) (lf 1080976073640771648) (lf 7852417093) (lf 7852417093)) (node (lf 8389599349) (lf 909834883244310596) (lf 8389599349) (lf 8389599349)) (node (lf 3440987) (lf 1098959680724140052) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3277149) (lf 8117540251321749930004) (lf 155653)) (node (lf 22542605918217) (lf 112159850037264) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241853461) (lf 8265069192104676802624) (lf 6241853461) (lf 6241853461)) (node (lf 8389566517) (lf 945863680263340100) (lf 8389566517) (lf 8389566517))) (node (node (lf 1138699) (lf 837759150552727568) (lf 9002893904764476096550) (lf 1138699)) (node (lf 16443154611) (lf 6715425576528734748700) (lf 16443154611) (lf 16443154611)) (node (lf 53332555816989) (lf 9298239996915272777818) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 1044950569250971730) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 237589) (lf 123158389325864) (lf 1044950569250865232) (lf 237589)) (node (lf 1564859) (lf 1135007169977434152) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 120959097602060) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 8117315064743311228936) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 270351) (lf 1116998268757737507) (lf 270351) (lf 270351)) (node (lf 129206509461643) (lf 8043645206227906461748) (lf 129206509461643) (lf 129206509461643)) (node (lf 137454927306954) (lf 122609640030244) (lf 137454927306954) (lf 137454927306954)) (node (lf 3162419) (lf 1098986069003108364) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3342691) (lf 1098969576328445988) (lf 1335431)) (node (lf 11142328850567594852366) (lf 8264952072126085890064) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 9150666030031676768320) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147495) (lf 1004413780866187334) (lf 8121147495) (lf 8121147495))) (node (node (lf 1140973575) (lf 85764591607836) (lf 118753162035242) (lf 1140973575)) (node (lf 8120623157) (lf 8855301932278463594524) (lf 8120623157) (lf 8120623157)) (node (lf 123709890863261) (lf 74773166325768) (lf 123709890863261) (lf 123709890863261)) (node (lf 17249050845) (lf 1099000919121363032) (lf 17249050845) (lf 17249050845))) (node (node (lf 12282159251) (lf 981880387217866798) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 1613893) (lf 113263388508200) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 122605478952980) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 9002902895471056437256) (lf 3326217) (lf 3326217))) (node (node (lf 1564823) (lf 963883580894396494) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465414) (lf 9150512901047276126260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347)) (node (lf 3522881) (lf 1098999263142838284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 972886377069330468) (lf 2483200005)) (node (lf 1466419) (lf 9298023783451228373008) (lf 1466419) (lf 1466419)) (node (lf 6510288983) (lf 1135026966556016730) (lf 6510288983) (lf 6510288983)) (node (lf 66528306077785) (lf 1004418179181199434) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143082815497) (lf 1008913529384468508) (lf 9002983983354093436978) (lf 18143082815497)) (node (lf 11511308769138041061416) (lf 8265123215508996046876) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 666607512983797768) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1080962874132160564) (lf 3959660571) (lf 3959660571)) (node (lf 14430036103) (lf 1117012562409111592) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 972858889748545556) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 972852293551194120) (lf 3375389) (lf 3375389))) (node (node (lf 10805813393) (lf 1117010368419266646) (lf 10805813393) (lf 10805813393)) (node (lf 1513271053890756686) (lf 918839889314185270) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323242088) (lf 122609103093802) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293515) (lf 747678907372978196) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 118754504278052) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 9150593946049359642640) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 104576584825608357357895706) (lf 8855446074954330406990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186392) (lf 122610042732624) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10134659219) (lf 107214866432040) (lf 9002983993249698086980) (lf 10134659219)) (node (lf 1581237) (lf 864790088797028392) (lf 1581237) (lf 1581237)) (node (lf 876645) (lf 97862910623756) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 8117233999950018412552) (lf 8658034801) (lf 8658034801))) (node (node (lf 1286173) (lf 1135014320695902262) (lf 1286173) (lf 1286173)) (node (lf 127557845942408) (lf 8265123225404600696878) (lf 127557845942408) (lf 127557845942408)) (node (lf 13282196226605860028456) (lf 105015306240036) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162407) (lf 108856349065228) (lf 3162407) (lf 3162407))) (node (node (lf 10773348927598900822020) (lf 1135043456478969976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 981902380672499858) (lf 918839889582620730) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662547) (lf 97862910869554) (lf 16443662547) (lf 16443662547)) (node (lf 3391829) (lf 8117450179329202356244) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 1044916484659019796) (lf 155655)) (node (lf 57727112241161) (lf 1080943082922639376) (lf 57727112241161) (lf 57727112241161)) (node (lf 7852499013) (lf 8043744292016778559552) (lf 7852499013) (lf 7852499013)) (node (lf 139104933028069) (lf 990899676537126980) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885902347) (lf 878307490117713936) (lf 91266713518118) (lf 2885902347)) (node (lf 1499191) (lf 8043591149838238384156) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 115461539487826) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 1098993765584724050) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 138546786926627) (lf 118754504278096) (lf 810733704834072708)) (node (lf 1441222253865320480) (lf 1008908577555300392) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1990819) (lf 127550328922124) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 945830694041763848) (lf 3219847) (lf 3219847))) (node (node (lf 516123) (lf 1135012670153392192) (lf 516123) (lf 516123)) (node (lf 8634004080183119200394) (lf 9298023803242437673012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408036) (lf 120952655151140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424565) (lf 115454224498700) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597579) (lf 3309929) (lf 97861903990820) (lf 1597579)) (node (lf 16040452239) (lf 7084369458605781860368) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 981897982155374670) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 1004418178912763974) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 134148203872298) (lf 9731956875)) (node (lf 450601) (lf 963882480913006620) (lf 450601) (lf 450601)) (node (lf 1008927827197264028) (lf 882780300131205128) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 1056887) (lf 122610311331932) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 9003002018643323879512) (lf 14429905047)) (node (lf 15369543813) (lf 136353133035560) (lf 15369543813) (lf 15369543813)) (node (lf 134155989721284) (lf 1004410478975811604) (lf 134155989721284) (lf 134155989721284)) (node (lf 3293453) (lf 945830694042075144) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1008919577168183374) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 113813078204559) (lf 9150548929844295155764) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943823) (lf 1004421475300212774) (lf 16040943823) (lf 16040943823)) (node (lf 3227973) (lf 882786895388770324) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 115454224498724) (lf 13221568645)) (node (lf 92484965266054652776169490) (lf 1117004867438575632) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 991321) (lf 1117024662674407536) (lf 991321) (lf 991321)) (node (lf 113643749955258445950943320) (lf 990902975072010314) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10035389081661512728584) (lf 1116999920441557020) (lf 7969885260326791331908) (lf 10035389081661512728584)) (node (lf 11585104751532957909018) (lf 810743593928343592) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 106389051217826615441096736) (lf 122604674187272) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2056415) (lf 74772159496200) (lf 2056415) (lf 2056415))) (node (node (lf 3959644171) (lf 864791194952532022) (lf 3959644171) (lf 3959644171)) (node (lf 13356277897) (lf 1135030259721961512) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1044940126843371540) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1098953083654602760) (lf 3522845) (lf 3522845))) (node (node (lf 15101075617) (lf 1080983770423492698) (lf 15101075617) (lf 15101075617)) (node (lf 6107619411) (lf 8855301946572114755638) (lf 6107619411) (lf 6107619411)) (node (lf 13577380161132188991568) (lf 118760074313770) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3440975) (lf 9002758786880050085908) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 127550597431332) (lf 13355901063)) (node (lf 3557187621) (lf 864776894657396764) (lf 3557187621) (lf 3557187621)) (node (lf 138003542139083) (lf 9298239990318203011150) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 127550328922192) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 107215269134376) (lf 1098986069003436100) (lf 12013723795)) (node (lf 2072769) (lf 981883680853491752) (lf 2072769) (lf 2072769)) (node (lf 942187) (lf 108864469516300) (lf 942187) (lf 942187)) (node (lf 8657969217) (lf 801715503818375176) (lf 8657969217) (lf 8657969217))) (node (node (lf 10478164982626875818004) (lf 1080966176089964602) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12175328519692063694914) (lf 7896026217641687826484) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136905372803301) (lf 122608700391460) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 118753161674764) (lf 3326247) (lf 3326247))) (node (node (lf 56628540203047) (lf 7084252365015470014480) (lf 56628540203047) (lf 56628540203047)) (node (lf 6241853523) (lf 9150449853951027707962) (lf 6241853523) (lf 6241853523)) (node (lf 16846315731) (lf 1044932977064927282) (lf 16846315731) (lf 16846315731)) (node (lf 3408215) (lf 9002902902068126203924) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 801731996492808228) (lf 77978150488493595035746308)) (node (lf 7046766601) (lf 7084333429808762830864) (lf 7046766601) (lf 7046766601)) (node (lf 12544308438262711205956) (lf 9298122889031309770816) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 1135043461982863588) (lf 107764958199876) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944059559947) (lf 963859940119330832) (lf 8560262118987189125158) (lf 15944059559947)) (node (lf 855784546461073558) (lf 9297969746852769595420) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12839492374438441861148) (lf 127556167467103) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227553884) (lf 1004423677678944344) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 810733704834072708) (lf 819750800632234030) (lf 1098999263142838352) (lf 810733704834072708)) (node (lf 565315) (lf 112163071459368) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 134153237331980) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 882780299124572168) (lf 3293443) (lf 3293443))) (node (node (lf 1319067) (lf 117661435977814) (lf 1319067) (lf 1319067)) (node (lf 120960038027460) (lf 1008918478797406260) (lf 120960038027460) (lf 120960038027460)) (node (lf 1639378441600868452) (lf 127558314950692) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506491) (lf 134148203872268) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3244397) (lf 107757508788260) (lf 1089541)) (node (lf 1433745) (lf 9150422809263519252496) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061571222) (lf 1135020369486250062) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 1004423676470984774) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 864776894657355804) (lf 7969876243231931924530) (lf 13892706443)) (node (lf 532533) (lf 1117004868243882012) (lf 532533) (lf 532533)) (node (lf 1135030266232406172) (lf 1004413776705437704) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1007727) (lf 127556167499880) (lf 1007727) (lf 1007727))) (node (node (lf 270357) (lf 819754099167117364) (lf 270357) (lf 270357)) (node (lf 12027736550504854511682) (lf 1080977167783411752) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449927719) (lf 1004413777510744084) (lf 7449927719) (lf 7449927719)) (node (lf 3440913) (lf 74774039101448) (lf 3440913) (lf 3440913))) (node (node (lf 4362346525) (lf 1080977173353726030) (lf 4362346525) (lf 4362346525)) (node (lf 999912930287337614) (lf 9298140896832749518900) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 91266713640998) (lf 16040714415) (lf 16040714415)) (node (lf 3211591) (lf 945837291111481364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 7248412708) (lf 1543577607)) (node (lf 102816619602099) (lf 8855364976076177129488) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711885015) (lf 8265105228598277226574) (lf 16711885015) (lf 16711885015)) (node (lf 141303956283625) (lf 111057922941002) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 87970662170760) (lf 107214061027368) (lf 1044942872669454404) (lf 87970662170760)) (node (lf 12953542837) (lf 927837185984806952) (lf 12953542837) (lf 12953542837)) (node (lf 141302345474265) (lf 81370235961356) (lf 141302345474265) (lf 141302345474265)) (node (lf 1958111) (lf 1044909887320064008) (lf 1958111) (lf 1958111))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 10537361547) (lf 10537361547)) (node (lf 15638143173) (lf 6715425586424339398702) (lf 15638143173) (lf 15638143173)) (node (lf 62129454243881) (lf 81371108990996) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490079) (lf 909808493555515404) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 1117015863829921888) (lf 352291) (lf 352291)) (node (lf 63227757748243) (lf 1080976072969682998) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990771) (lf 127550328922154) (lf 1990771) (lf 1990771)) (node (lf 3178833) (lf 7231925398996240449556) (lf 3178833) (lf 3178833)))) (node (node (node (lf 22541129293831) (lf 878287698908119056) (lf 801731998506172454) (lf 22541129293831)) (node (lf 64324987412517) (lf 981870486713860124) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 9298140915524447191126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255266875) (lf 14966161488) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161436819) (lf 113262784528424) (lf 108858899562566) (lf 14161436819)) (node (lf 2072733) (lf 1135006070465789992) (lf 2072733) (lf 2072733)) (node (lf 1892581) (lf 6375997452) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 972852292208590856) (lf 17249050849) (lf 17249050849))) (node (node (lf 10537361557) (lf 112163273834560) (lf 10537361557) (lf 10537361557)) (node (lf 120410416455883) (lf 9150404814656219037748) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 111057050353700) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260715) (lf 801731996492808204) (lf 3260715) (lf 3260715))) (node (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241804357) (lf 963882483328925760) (lf 6241804357) (lf 6241804357)) (node (lf 2007157) (lf 1099000916571226162) (lf 2007157) (lf 2007157)) (node (lf 3539287) (lf 990873288056635412) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 972868784883023908) (lf 1335429)) (node (lf 10994736881380117200906) (lf 918833289694183440) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1761367) (lf 9298140903429819285568) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980596) (lf 1098986074036666436) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1206980094371930122) (lf 1008895936393117712) (lf 9003056034351061729318) (lf 1206980094371930122)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766861) (lf 122604673400840) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599029) (lf 118754504335448) (lf 16980599029) (lf 16980599029))) (node (node (lf 188423) (lf 864786796906020910) (lf 8117540285406610391122) (lf 188423)) (node (lf 1614019) (lf 1008911876090232872) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 122605478903828) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 882780301003620360) (lf 3178761) (lf 3178761))) (node (node (lf 1826977) (lf 131955086876784) (lf 1826977) (lf 1826977)) (node (lf 120960038027460) (lf 7896134304032744914996) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211023) (lf 134153237332004) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 990910671452045324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 1044942872669356068) (lf 4630585349)) (node (lf 1974465) (lf 8043645186436697161744) (lf 1974465) (lf 1974465)) (node (lf 6510288983) (lf 1117010369023246422) (lf 6510288983) (lf 6510288983)) (node (lf 16577781975) (lf 122608834936902) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 927848736091652124) (lf 972875381953134642) (lf 7600842263877932630150)) (node (lf 532521) (lf 8265069172313467502620) (lf 532521) (lf 532521)) (node (lf 778327) (lf 1004418174752014344) (lf 778327) (lf 778327)) (node (lf 115457138689183988937637950) (lf 1099005860212703327) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 729097) (lf 1008905279020367907) (lf 729097) (lf 729097)) (node (lf 14430101703) (lf 1008923970718318632) (lf 14430101703) (lf 14430101703)) (node (lf 16040927463) (lf 945837291984273428) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 945830695786921992) (lf 3375385) (lf 3375385))) (node (node (lf 794657) (lf 981902379597906006) (lf 794657) (lf 794657)) (node (lf 62128917192783) (lf 9150666023434607001652) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 107764957872170) (lf 62129856946257) (lf 62129856946257)) (node (lf 3342663) (lf 81371108507668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4765048839) (lf 3441021) (lf 1044950569250865188) (lf 4765048839)) (node (lf 102816619585683) (lf 8265123208911926280208) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 8265123242996786741326) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360920) (lf 115455096930384) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 5570207763) (lf 107214463729704) (lf 8117513256112264724548) (lf 5570207763)) (node (lf 1532085) (lf 1116988373152940072) (lf 1532085) (lf 1532085)) (node (lf 9445746397716005191840) (lf 14965571596) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067577) (lf 7453151213295266594824) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627467) (lf 1080963977066709046) (lf 12550627467) (lf 12550627467)) (node (lf 127557845958852) (lf 8265006131814288850990) (lf 127557845958852) (lf 127557845958852)) (node (lf 13282196226605860044900) (lf 105014500835364) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 990873288056143884) (lf 3227941) (lf 3227941))) (node (node (lf 10773132748219717271556) (lf 1117024659922944112) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 120410953375891) (lf 8265105215404137693238) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 134155384815658) (lf 8255332403) (lf 8255332403)) (node (lf 3293521) (lf 9002812830075578630164) (lf 3293521) (lf 3293521)))) (node (node (node (lf 9740061023700435124228) (lf 810727101253836816) (lf 882796791798988838) (lf 9740061023700435124228)) (node (lf 7852171285) (lf 1134992876326158364) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956382669815962) (lf 9150666042126304673878) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 972892974609006674) (lf 16980599003) (lf 16980599003))) (node (node (lf 172051) (lf 119852807774248) (lf 1098989367538090058) (lf 172051)) (node (lf 516155) (lf 927841584031383592) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 122609640030220) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 747672307753074696) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832345237) (lf 1008911880586788928) (lf 14832345237) (lf 14832345237)) (node (lf 120410282221707) (lf 9150422829054728552500) (lf 120410282221707) (lf 120410282221707)) (node (lf 7315742763) (lf 6375997476) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 1098976173398310924) (lf 3440943) (lf 3440943))) (node (node (lf 1035923583015338118) (lf 810727101253877776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5570600981) (lf 1117004870659801152) (lf 5570600981) (lf 5570600981)) (node (lf 68727597867061) (lf 1004413780731969604) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473755) (lf 7969939277134040809492) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3293533) (lf 972858890620960788) (lf 286725)) (node (lf 57727112241189) (lf 927820693310341136) (lf 57727112241189) (lf 57727112241189)) (node (lf 7852466245) (lf 8855365002464456196160) (lf 7852466245) (lf 7852466245)) (node (lf 112434676557187077582389300) (lf 1004418178778546244) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1812045835) (lf 864770297587589136) (lf 891803991053746214) (lf 1812045835)) (node (lf 134702322573461) (lf 7084360458003596869660) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369947) (lf 9150666047623862812768) (lf 8389369947) (lf 8389369947)) (node (lf 2072701) (lf 1044957723190165586) (lf 2072701) (lf 2072701))) (node (node (lf 172037) (lf 131952334995496) (lf 1098993765584617552) (lf 172037)) (node (lf 1564855) (lf 864793387331960872) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 120952655151116) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8560036922513145774088) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 1116998271643877440) (lf 778273) (lf 778273)) (node (lf 129207314768011) (lf 8265006135112823734324) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727060930667) (lf 118760074313764) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195187) (lf 108857020432396) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1597575) (lf 3178857) (lf 5369053220) (lf 1597575)) (node (lf 11142328850567594819598) (lf 8855247882485865283600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 9298239982621621616704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147479) (lf 108858027147334) (lf 8121147479) (lf 8121147479))) (node (node (lf 3154255887) (lf 89620666974236) (lf 120952453726250) (lf 3154255887)) (node (lf 4362526761) (lf 9150449837458353291292) (lf 4362526761) (lf 4362526761)) (node (lf 139103322218653) (lf 122604673597448) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549853) (lf 1044956066809110620) (lf 16980549853) (lf 16980549853))) (node (node (lf 14429642899) (lf 981891932828155950) (lf 1044950569519480914) (lf 14429642899)) (node (lf 1459221259480481796) (lf 117661435084840) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16443580645) (lf 1004400583371014164) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 909801896888844296) (lf 3178765) (lf 3178765))) (node (node (lf 1826967) (lf 963883583041880142) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465358) (lf 9298086853637220974644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194343) (lf 882796792805621798) (lf 16175194343) (lf 16175194343)) (node (lf 3547567) (lf 127550597431308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3277173) (lf 1044943972181000228) (lf 4630683653)) (node (lf 32439284441139) (lf 927853683088670736) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901719) (lf 1080987069562355808) (lf 8120901719) (lf 8120901719)) (node (lf 8121131113) (lf 972888583004946506) (lf 8121131113) (lf 8121131113))) (node (node (lf 44531361882121) (lf 1080953531236483100) (lf 9003056040948131495986) (lf 44531361882121)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 1044909887320743944) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 74769206706184) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 1135014320561684532) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 1135026961187029032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 1004421474092253204) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002983960264349253640) (lf 3391773) (lf 3391773))) (node (node (lf 15100813469) (lf 1135024766928781398) (lf 15100813469) (lf 15100813469)) (node (lf 1513262256791076880) (lf 7600923349557583544374) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577312605488510992464) (lf 6375997482) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3342667) (lf 7748380189865518874644) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208351879) (lf 3408255) (lf 1098997064119549988) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 9150666003643397701648) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733439179) (lf 9150593980134220103758) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968664) (lf 120952655151184) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10403094675) (lf 105557411561507) (lf 9003002007648207601732) (lf 10403094675)) (node (lf 12953493661) (lf 112162266054696) (lf 12953493661) (lf 12953493661)) (node (lf 942181) (lf 107764957872140) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 666607518889443336) (lf 8658034785) (lf 8658034785))) (node (node (lf 15944730714125) (lf 864793393975787578) (lf 15944730714125) (lf 15944730714125)) (node (lf 1663051) (lf 6863008549512073887796) (lf 1663051) (lf 1663051)) (node (lf 136905372803303) (lf 122607492284452) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 111055640756236) (lf 3211559) (lf 3211559))) (node (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 7600923351756606799930) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662515) (lf 972882534818578482) (lf 16443662515) (lf 16443662515)) (node (lf 3424597) (lf 8560172037099036901396) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548871) (lf 3408225) (lf 9003056024455457079316) (lf 548871)) (node (lf 2751766537) (lf 1116971880478474256) (lf 2751766537) (lf 2751766537)) (node (lf 6241689621) (lf 8265105220901695832128) (lf 6241689621) (lf 6241689621)) (node (lf 139104933028021) (lf 1004423676336767044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5033517067) (lf 112163273441296) (lf 1098969576328790054) (lf 5033517067)) (node (lf 3691405351) (lf 8264952078723155656732) (lf 3691405351) (lf 3691405351)) (node (lf 6510321693) (lf 118760074371160) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 1099000918718709842) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85771907383428) (lf 138549404860456) (lf 1098997064119550032) (lf 85771907383428)) (node (lf 1581217) (lf 1080966172666970152) (lf 1581217) (lf 1581217)) (node (lf 8929278100447367282850) (lf 127558314950668) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 972852292208640008) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 1135014321366990912) (lf 778267) (lf 778267)) (node (lf 8634058123378647646346) (lf 927853685504589876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639371844329750628) (lf 122610311200804) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277113) (lf 118753162035212) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335443) (lf 3342697) (lf 972875381952888868) (lf 1335443)) (node (lf 131403384938639) (lf 918834389205827600) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 1008919579919646798) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 972886377539240006) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 118754504278058) (lf 9731956871)) (node (lf 8120623145) (lf 981896879422521372) (lf 8120623145) (lf 8120623145)) (node (lf 1135030266232520860) (lf 1004410478170505224) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056879) (lf 1098999263142838335) (lf 1056879) (lf 1056879))) (node (node (lf 1543675913) (lf 1116988376039227438) (lf 1098997064119713880) (lf 1543675913)) (node (lf 1026932878448541828) (lf 138552156323880) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 891794096455729172) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 972852292208951304) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1008919579315667022) (lf 1318945) (lf 1318945)) (node (lf 131405532717199) (lf 8265123228703135580212) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943791) (lf 1004423674323501094) (lf 16040943791) (lf 16040943791)) (node (lf 3293509) (lf 891794094777729044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 118753162035236) (lf 13221666949)) (node (lf 92487031319406406334308386) (lf 7896134284241535614992) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8120967257) (lf 1135039061183922288) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 1004423676739420234) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10035389081661512712200) (lf 1134996726765027356) (lf 7969903274725300846660) (lf 10035389081661512712200)) (node (lf 11585104751532957843482) (lf 837765192095219752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 106390194929471084095537184) (lf 1098953083654496264) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023663) (lf 945830694041518088) (lf 2023663) (lf 2023663))) (node (node (lf 6107127819) (lf 112163273752630) (lf 6107127819) (lf 6107127819)) (node (lf 15638143175) (lf 1117024657037197352) (lf 15638143175) (lf 15638143175)) (node (lf 9076870068535266164902) (lf 1044916484390510612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 81366276538380) (lf 3359007) (lf 3359007))) (node (node (lf 1008911880453062800) (lf 1135026965952036954) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7718264915) (lf 9150449851752004452406) (lf 7718264915) (lf 7718264915)) (node (lf 16175194345) (lf 122610042732586) (lf 16175194345) (lf 16175194345)) (node (lf 3457359) (lf 972858889278406676) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 117660831105059) (lf 1099005860212703268) (lf 13356032135)) (node (lf 3557187605) (lf 112160655343644) (lf 3557187605) (lf 3557187605)) (node (lf 121510733373595) (lf 8265123247394833252438) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 127558314950736) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 13691543592) (lf 972886377069412422) (lf 14161207443)) (node (lf 1482909) (lf 1008905279020367912) (lf 1482909) (lf 1482909)) (node (lf 942147) (lf 108858027065356) (lf 942147) (lf 942147)) (node (lf 8657838145) (lf 882780298319003656) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478164982626875817996) (lf 112163071459363) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12175256455500754599946) (lf 8043600170231632674868) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175145189) (lf 108864469516324) (lf 16175145189) (lf 16175145189)) (node (lf 3162411) (lf 120952453365772) (lf 3162411) (lf 3162411))) (node (node (lf 56628003266567) (lf 918820095554453520) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973368901) (lf 1080976073238118458) (lf 5973368901) (lf 5973368901)) (node (lf 16846315699) (lf 1044957721042681906) (lf 16846315699) (lf 16846315699)) (node (lf 3424599) (lf 909808493958610964) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 882796790993436708) (lf 1106053)) (node (lf 32438747488267) (lf 6715425569931664982032) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544200349672228290580) (lf 8265123235300205346880) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 9298276040563618513076) (lf 107759388057668) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15944059559941) (lf 963877532305375248) (lf 8560280133385698639910) (lf 15944059559941)) (node (lf 1107989974220161190) (lf 7084369465202851627036) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709890977997) (lf 134153237332063) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020088513050675347548) (lf 1044953867785855064) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 98966516703364) (lf 878301994572759086) (lf 127550597431376) (lf 98966516703364)) (node (lf 581699) (lf 927847081589604392) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 134148203995148) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 7748515291257270468616) (lf 3318163) (lf 3318163))) (node (node (lf 1319063) (lf 119860459233370) (lf 1319063) (lf 1319063)) (node (lf 120960038027460) (lf 1080976072835465268) (lf 120960038027460) (lf 120960038027460)) (node (lf 1957999) (lf 12818677796) (lf 1957999) (lf 1957999)) (node (lf 3522875) (lf 972892974139195404) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3309933) (lf 945863679390810148) (lf 872488965)) (node (lf 1974447) (lf 918839886764048400) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061472918) (lf 981902380201885782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130743) (lf 1044943972181205062) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 9002893911361545863218) (lf 11745222791)) (node (lf 434217) (lf 1135019266753396764) (lf 434217) (lf 434217)) (node (lf 1826911) (lf 74773166686216) (lf 1826911) (lf 1826911)) (node (lf 1007711) (lf 127550597431391) (lf 1007711) (lf 1007711))) (node (node (lf 172041) (lf 878301994975412276) (lf 172041) (lf 172041)) (node (lf 12027664488512300269574) (lf 1117005965339246632) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7986798663) (lf 81370236452884) (lf 7986798663) (lf 7986798663)) (node (lf 3457297) (lf 1098953083654373384) (lf 3457297) (lf 3457297))) (node (node (lf 6509830173) (lf 1117005968225271886) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 8855446060660679245876) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 122606687453222) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227975) (lf 972858889278357524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 134148203872292) (lf 2617319431)) (node (lf 100617462112403) (lf 9150512881256066826256) (lf 100617462112403) (lf 100617462112403)) (node (lf 16711950553) (lf 8855401038958056620110) (lf 16711950553) (lf 16711950553)) (node (lf 141303956283609) (lf 122609103372362) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 98959536488483) (lf 107759387934788) (lf 1204243)) (node (lf 1581243) (lf 963865983540641832) (lf 1581243) (lf 1581243)) (node (lf 123709890961569) (lf 122605478772748) (lf 123709890961569) (lf 123709890961569)) (node (lf 1958079) (lf 666607514057605128) (lf 1958079) (lf 1958079))) (node (node (lf 14698127515) (lf 981891933365026870) (lf 14698127515) (lf 14698127515)) (node (lf 14564237449) (lf 8264952088618760306734) (lf 14564237449) (lf 14564237449)) (node (lf 66528037642341) (lf 122605479493652) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522847) (lf 81369229328396) (lf 3522847) (lf 3522847))) (node (node (lf 417827) (lf 1117015865977405536) (lf 417827) (lf 417827)) (node (lf 63228026183699) (lf 8043708257722201391158) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 127558314950698) (lf 7852679251) (lf 7852679251)) (node (lf 3211601) (lf 801722102901522452) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1140924421) (lf 89619861667856) (lf 8560090982201348735014) (lf 1140924421)) (node (lf 64324987412501) (lf 1008892084880736284) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 8855446079352376918102) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 134148203995216) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 117660831105064) (lf 1098987168514834502) (lf 7748434236364146507923)) (node (lf 1135012671697354908) (lf 837769590141796392) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1925349) (lf 14965932044) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 990866690986508296) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 927847087293972544) (lf 121506572230805) (lf 121506572230805)) (node (lf 129206509478091) (lf 7084387492795500675124) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 122609103093796) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 91264834125836) (lf 3309867) (lf 3309867))) (node (node (lf 100617059360903) (lf 8855139796094808195088) (lf 100617059360903) (lf 100617059360903)) (node (lf 7852499027) (lf 981896881838440512) (lf 7852499027) (lf 7852499027)) (node (lf 8121131123) (lf 891820484734795844) (lf 8121131123) (lf 8121131123)) (node (lf 3359067) (lf 1044916484390387732) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 990883183660941348) (lf 1597573)) (node (lf 1433647) (lf 7600869285471334072336) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 8855446067257749012544) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982748852) (lf 1098986069003329604) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1206980094170578948) (lf 1080953530431176720) (lf 1098976173398310954) (lf 1206980094170578948)) (node (lf 4362526773) (lf 7896071240443822080028) (lf 4362526773) (lf 4362526773)) (node (lf 121510733389981) (lf 666607518017028104) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599005) (lf 122610042896472) (lf 16980599005) (lf 16980599005))) (node (node (lf 450583) (lf 112163273687086) (lf 8560262143176444936274) (lf 450583)) (node (lf 1630403) (lf 1080969471201902632) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 860278798225293332) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 9002893888271801679880) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 131955087138928) (lf 1269911) (lf 1269911)) (node (lf 14765629636) (lf 8043708256622689763380) (lf 14765629636) (lf 14765629636)) (node (lf 7584210991) (lf 134148203995172) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 118754504278028) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 107759387836452) (lf 1409392645)) (node (lf 1974417) (lf 8265006115321614434320) (lf 1974417) (lf 1974417)) (node (lf 8120901719) (lf 1135024767532761174) (lf 8120901719) (lf 8120901719)) (node (lf 16577781943) (lf 1098987168514957382) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 963877533110681628) (lf 1044932977064804402) (lf 1187857)) (node (lf 8120705065) (lf 8855364982673246896156) (lf 8120705065) (lf 8120705065)) (node (lf 778319) (lf 972852292678778888) (lf 778319) (lf 778319)) (node (lf 2105595) (lf 1099005867393450088) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638220111880) (lf 1008905283517022260) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 15503843527) (lf 1117010363385823272) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 9002956938666584981512) (lf 3408153) (lf 3408153))) (node (node (lf 4362346513) (lf 1008923975214694486) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412305) (lf 9298239976024551850036) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856913489) (lf 107758515421226) (lf 62129856913489) (lf 62129856913489)) (node (lf 3162443) (lf 1098959680723779604) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 1098993765584617508) (lf 9597689991)) (node (lf 133603213631667) (lf 8855419019271705673744) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961290) (lf 8855419053356566134862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1153058410315284712) (lf 122609640030288) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3422740499) (lf 100066497314856) (lf 8560235113882099269700) (lf 3422740499)) (node (lf 1532061) (lf 1135002771930857512) (lf 1532061) (lf 1532061)) (node (lf 1153045214564941984) (lf 105014500835340) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 666607517010395144) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111115) (lf 1080971125167358006) (lf 14698111115) (lf 14698111115)) (node (lf 118760544960648) (lf 9150449847353957941294) (lf 118760544960648) (lf 118760544960648)) (node (lf 108807751488355205487820840) (lf 122606686879780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260709) (lf 1044916484389896204) (lf 3260709) (lf 3260709))) (node (node (lf 10773348927599102173218) (lf 1117024662070427760) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 133605092909203) (lf 8265123229802647207990) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 882810542271004722) (lf 7718199347) (lf 7718199347)) (node (lf 3342673) (lf 882786896194338836) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9731907719) (lf 810727102260609040) (lf 7748515307749944885286) (lf 9731907719)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 8855446081551400173658) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1004421478253002834) (lf 16846315739) (lf 16846315739))) (node (node (lf 29139004465171) (lf 119859854393384) (lf 972888577434910794) (lf 29139004465171)) (node (lf 516151) (lf 1008906378532012072) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 118760074313740) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 7231871349203642138632) (lf 17248952545) (lf 17248952545))) (node (node (lf 990879889489084564) (lf 1008913531800387648) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129206375243915) (lf 918839889179967540) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 14965932068) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 107757508788236) (lf 3457327) (lf 3457327))) (node (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7852417045) (lf 1135019269169315904) (lf 7852417045) (lf 7852417045)) (node (lf 8121131109) (lf 107758515519556) (lf 8121131109) (lf 8121131109)) (node (lf 3490139) (lf 8117513229723985657876) (lf 3490139) (lf 3490139)))))))
set_option maxRecDepth 524288 in
private def p31087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf9619183e483f307640fc4439898a10e221bc4c5086d10d62628434852b0c1c14a4299860e0a62134c1db04d1098e0ed826284cf076c1334347863e0d1a1c6c32107190e3e190838e87d30c8c1f44431898a10c2219c4c50865137626084dc88fb130c23e4479898611e223bc4c308ed11ee261847a89b7130426d44d98982136226fc4c109bd494618f9250a41b0c8c9065173898a45ca8d2c1db234945e61839178a4ab013c8a7525382fa0442842c8110e83213c3a047518ea2064a30bc5270aea140430b47f3902e1fca7e3cfc7210908be36c822f03594946037854d068d02ce05b80b30065493e25c86ef099d436e377844b091e041491b91b9249541fe91c85d29f933f241f8840b080e3f827e4cfc907fe0fec7f14fc99ffa104c86d43e786460f9a7e1cfc32102104c7e44fc38816101c7e14fc7a49e3f1c209907ea49f0ffc1fd8fc2a49b123c912524b836a49260a2816ca48f0ffc86e50df88260ffc86f524582be02b40d652438dce12f491d83cd0fee1fe4432885b101a1fb48f38183084949063738449091e48dc91fc1b7103248f60b6874d8f4e1d32912c1c3244948ee0a88677079a118a269c4b909a548e62d385a50a1d2136427884ca46f12e40db848f099d48d616182c105622be2919c2c3058223b2918c8ed244a2412917cc11079a3062916c5430ae948ae03192298096020a913cfe921ca0fcc87050e7a016439c1fe912487cf17c41f35093898a18f41a18436a10b3f3484983fd2109262e6ad8e8f07fa38821f3c0f507cd242e48582bd1315489625c86ef099e46ac1865223828e0f34230522180c6020a90fc57d011213cc10d88250ef31e643bc432f87260cba5e7cbcf057a0aa45814bcf96420ab45e7521d81d60fa290dc01f004e020a90cc04b021e485e0118082a42b0fcc1fe8d8b06ae35b2908d2111b1d484e26284c108b148466c283ed1b15483e03181fea41b130c26283e2a417152c2a386d884a3075c1285209864603ac1f34f41a4123cec1f98f40a41310141fc8f38a34f1bcc8d3520786460f9a902c82d0e47202c39148f591ea0af44bc4f8b857a25d27c4cf891f160e8c7ca516383b2150c0fd477b8b96458c3bd5203814e089a148c5390bb60a4427981f50e362092900d1f723f947fe28b85628b6716cc2d7850ea3fb0754044821c89c31bfc27051fb827a04dc7ad51f98afa075404491db043a47de3b78726a27344e48fb8b6905822dd28fbc2a905622e2a8fac6c90d7e19928f9c6df0d2547c618285e30bce0b4a8acc3190afe45648f7c1d5011e08723d7c80b0f5d47b62e885cf0db13d2e35386189e373cec7a583fb1e3547ae8f5841107f23cfa8f5cf3b07fe3d2a342c4ff0a021a1289dc54d227547a6085816ca3cf112426751e58e06137a8f1c59f0602029c11251e189721bac1e184d0a3bf0c5428e8326a3bb031c52451db811246228ecc51f0afa075404481e504361dbc3ac51d78cf21bc436c51d5863e131c2628346a3a31c0c8e851d3811e086a3c2c8530f09474626081cd09c1473e05880d4a39b083c1049016a397472c291851f21d9472e81f851b208147268e490d70a42446a8e4c51b0a3a43628e3c0f507d5471633387aaa38700f419351c1863e01a405d8346a37f0f0c1de8a46a37b21943bd51bb833606a406a51b9901e46de42d8746a36b172c8d9d1630f9119e633d86790a1d07f60ec81fca277076489d51b1828e11928d7c59f0b9546b62cf81e9044d0ede26380bb076d46ae3d18815902e20528d4c67702a20b328d3c5a50db146962f880f504c9468e2f0850f0c66186a8c1c4f32306164a8d0c2bd055a2f128cfc51903c5467629d805d0675466e102919983c21c7e03e875b0ccf215438f46638cce1b0433151978de61aa28cac4e90b1d464e41a875ca32319f4354518f8fd6219439e518d842607828c5c68d0b25462601b80c70135461e38487a8a30b13cc8c1c83110a6206a0efc1d103bd07960e8804103c946062e1917f8af6163a8bec57d0b1d45ee3d68835909220d28bcc641025a0a628bbc1d103c945d6291827f03c945ce320812d086945c60db8193099e1d3c432880c8f7f1efc4298726a2df193c32a86d8a2db05a405041178cfa11e2088c117003604428b5c4c109c11656329865b0db116462ca84e50b2145a68ad810ca2bb13a42b04007800e00148b4515b81ce03940d647658ac645743b243b78b6a0eda004c0090006456a8b4c5d904a11db626383b68e371c6c3b651678ed61eee40587baa2cb1af42e5886322c7219441e516190a61efa3d9c31d065d1c2638487b2a2bf1ecc8aec853104d453e18e914e8edf214c3b747e38f6a1f02389c7130fc520a600480010a620ce2386c70d10511e2638987888f6b1c343da515b8af60dc23b3c76710aa1e1a8acc37122af1c5c3bb51558b261efc4298830a2a71b7c2e5515190aa1d9a8a7c52b065d453601d80371ed11f1607481148e2f1c5c3e2514b90a61d923b9c8490ee545262998562a28f03ac08a514590261cde4208736a28707140bf5141824e04ac019513f82520494019513d8cfa055c23c513b80de07fa30fc4c306ea0eda186c2fb0619186630f84f90c3144e615d82b505462f3a0f0c1d103c144de1f784011ffd44d68999135006e00ec7a75135a2663b5c0208ec4a26700e401f80451d8d) (ReplayFast.packedGroup 6 0x49fa514c7f70e891d363a6886088d749ec5e08a29177212342358b8b14522ee492ec44b2449489e0a88464977b150c5d6c06303f92e6692e84d088d708f423545ab8b56174a579c54303f92a4e371830c945311ac37f8af324ee489c5cc846b0dfe073426f84a5175a2a4a235d2a1253611ac51482f50e092e960ab847a94534a6c5dc8b9908d61b0c5de92a10e0a1a945498b8b036e28a494a4b7d8b3a0e9a514ca9317164a243d1874b0f320f0c1de8a29174a2df4058876d06ea4a32950c31108d54a7e192839ea53b068406a529b88d61c0c9135299828e122c94bc66d08c94a562479280a52702a42ce80cd0426172a5beca9317162df49124bb386ea11ea5bec2e116fa0e6c0a2924b06ce0dd45d983f308c14a4628f928fa4ae49a68c9859288d72bcc93482ed08d54a362428bb288d7489c175846a96b30dd41db46af838e129426f446b95e611ac5de8bc10dbe2a4c357928d177212440db84d1250220344098b8b237a20fc11d823314522d642cf91af040e214a946ca9317322eb491351e7867a0ed25d6cbc1039a474426f91e708a206c424b928d175a2ecc3a287f724e11abe5498af3177a2e643579268a51b125c5d98147251704140b646af85ae2df411d8a2903660f0c5dc81cd23a2137c8f3843b08a2125c03d8bad17660414090885b0b9b04fc3a188008b8f173435785c6a51306d4943c6ed061949ce24d84de894f129c93952858dde0c32941d1b902dd4a06377830d2356134293fc0a9074d49f641f85ca88d711ac93dcaf305da49a2422c7a5108949e60e584dea4ef49dc0e69268a4ef137c2518b98a4eb49b42695273838e137a938c1470cda49be1e68462a4db2054421526b8f921cc2934c2bd1715499e2d18226a4cb150c9075263819a46c42e552618e6e1d2292fc66d08c5497634a925b908e203a922d1e124874514066523b838e45aa235c46b244f489c5c547798ef21d5a919c39f07320dd42575227857a2bca911c8211019487e38c880c88d70bac235520380be01840d651e788fe137a8f2c193104946c639d884488d74794187846a96eb16a41dc446b95262f04235847f0922137c5dc446ba3620d6c1ab807115e62a4c18186190222484c0828fbf1f723eb47dd82ad07f6082c5ba8fb51f52018c8f38459095e04b4320846b08d2482c11781fca3cf10ec0d88451175a048409f873f236e05b40a38b99092e2eca8d8ca93022204147db844b236147965498af30222041476b807b047628a28e9c5a90ba5470e19e8436a36345ac5dc51a7815203328cfc6e10922133a3cbc7971031466e07a85f104cd462e00b8023022945d6349851b0d2908be184822ea2e3075490f516d897245c28acc62724850a460e98290979f00ec8cd490b9f92489a436c4bb244521ae37391e690d300fc8b648678a36462a432c4c32489216e25d923a8cf719ec8d34859811e456242ad23312150cbe190832e90a70c04901484fa46a2f3a424c4c123c9210618a91c2902f15fc8e9480b897646c23ffc04522e91e9e0e8919e849b075c12641dd83a20772112c301044908760ea821c8437075410d44d18972134219ac31706690cee18b833a83eb074c0fa41f183a607c20f9c1d303e5089e180822686e30c641b841e383a2078a129c1d704a5093e0eb824e864f0c541934337862e0cda19cc31706710f6618d83d888c312ec2304465897611921d3c4bf074d117e25d845e8ea71e9c3a947a58f4e1e923cbc7a70f2d1e0e3d387828e871e9c3a1473b8f4e1cea0c9c81703251fa640b87e88e97205c3a547d1902e1f423ccc8170ffd1ce640b8738802b1e6400a47638f321d8a397c7990e5d1c963cc87248e2b202c38a48079016201a3eec80b0fb91cb6405872c907f210441f47cf90821f3a3bfc8410efd1f9e42787e68f1b213c3c647ef909e1fba423c85b10b11fe642d87f88fcb216c3f2479390b61e4a410c86510411c6643287188fef21943fb47eb90ca1faa3e4c8650f911e464328790907720ec4234805907620123c7c83b0f1d1f6642487d88f8721243e1472b90921caa3ebc8550fad206e429881a8e0f214c38347e190a61f8235ec86d0d79218e43386bc904b21ac35e482390d21af2410c8630d7913ce41084f2903f207c279481d903a13ca40dc81b09e51d5e41284f28eab208c27941938eaa064a3a9c75703251d3e3a981928e331d3c0c940158e32005238ac71500291c4638880148e1f1c3c00a470b8e160052383c70700291d1e0db84b909a2203c42d8747028a05b442c866f0d262034432879104ee0b3292cc04f0f650b3617e82cc859f0bf416744638976118a210c4bd0841109625e8424884712f42114427897a109a1d2c4bf07490ea625f83a886df0c641b7437386320dca1b6c31906d9133e25c84ce899712e426544cd8972133289bc409226d493e0e1924e822f130c08b44e189821382907c1d9241d4876191921ca3c307048f051ef8afe47ba8e3c5f1238d495e28f81e4a3530bf48d4519d862e467289ec4a1227908c618482308777131c1dd4475898611d21c8c32107210e2e190838a87130c841c443b5898e0ed21d9c4c707650ee626383b8852f0c1c14b429b860e0a6a14ec30705390f8e19183e285a70c1416941ff83b207fa0fdc1d903f508060ec820084c3076c130426583b609921f5c32307d5)) (q (ReplayFast.packedGroup 6 0x4f846698ce71b660ff467c53e1860a0c1c1419324a7bf0c24181824290cf15f443353dd88ba0dca9edc1df27b3464c2c753d78a624e9e2e185608ef702243ac87610eba1dbc39688350436026c8c4858f0b26167c36f877b10a500261d180090fc620a29b4c5310ac1085e10b93a726d21b5c36393d586120c0c8dd85d304854f4e18483032376090a9e8c5e5240d4f3e01180170512044a9e6c0891b791fc613d81e28f9f1f3c3f853cb81c61c1a9e4d3b710594f1e23383e2a6df4dbc57053c5802e044a9dec049277a078a9e1c04927754f0600b93bf8046044a2afd2c10abd4ef63ad870d26d94eee0f193b98ec24ede3d78326a6ff0c141838e1d26fe377a6e9c57d1ba54ed608a82f50c394ece044809aa7631c342b053af8e121ea44205363a6c60c9a9d6c03b04ea1e9a980d3010ac54eae9608560a75315f440d53a7a72a085a9d2c3070606213a9d1c57f06e14e8600b87b2a73f146496187a6a73b148c13a81e294cb111c2278a5894b7296c2228a64a73712fc0558192a7331c543b053978a9a01bc1005395860e0c248b153938eb21d843ae91610e5a20d41b8809b0782163a9c8ca93271f4b740b6538d8a5249629c5c08b26e31d84396809e9b7314c419a4da38b86163a6aec08f0afe0dca68fc08b013d337e3af883b0c0d085e6ae93711a3e357410b826b008a45dc3b0872d19be36e49bd8da2a713179430a4db9820a347a6d9c305060e369607a85f104d1347e66f8d1f042e36cc9c48d5d051236e429182831b4a09ac92b938b0eba1a3441a858f1b46495c3b0872d0eb21dbc02091d923fa02249bd82c90b3e026c0d9885302da1d2c3c0538ba712357410b826b251d4e262be8da2a70f20d42c6538583ba4e0e3b0872d01354e0623384b28f071e0c35e537f8bce098a9bed2cd013d4dee044809ea6f315f48fe53778e561d729b9c53100b20cea9b6c53123fd4dae214920896cf012c5aac0eb0225085e183830326da085c6d2936b16d20af457042179aba09b4183936d06122d541828b671aba4dcc66f8db31b46010492b8219042e1d843ae872d106a0c14181859326eb027c343816505ed4dce6ae93718a3e36ca96cc0bf25b14db69b6830326df0ab41548ae4a6db4dac6d2826d1ab94dae182830704c64c942f38d1f1b7209fc6ae5369860e0c2403181f8a6cf167c2e4534f888e4d3a9b2c2fd0cde20829b1d29503c117be1ef84388bd717bc2f553618cde1a529afc19f08f94b1e05592c6a6530704054932909a54d762a88360a6b705843418478a63f1b8498f53598df619829abc0ad015e00ca9a9c6fb26a54ba637a92e8a6ab051433782cc909307344245353838e13729a8c1cb22d54b6e0e083bf25b54d3e090862708494d3689f803304ae0a629a5c83f0e914a0e94184cea69304b421c534781e603bc0d653458cda121c8f952ed817216a4976525d82ae0dec23d4a67891a497252bca57190e299c1df8c6a94af295c1e183c118cd295e53283bd14ad4d0e2da80bb07714d060bc915aa67f013c089533d8f261e7297dd2fb064d4a160e19284a44f19dc91352a7893a4a9a526ca4d18920f0c626533b8bce186a99cc147091247a295ac59f014e1d143a491bd0e6e20fc95a52cb83660f0c375848f25954cde8a280caa43f12e42228121243e134a996d32d02b6098299ac05703e94cb68d2932d04c54cce08181b102d94cc6986816ca65f1b2431d8641241211e2996c5ef08f1496e246925aa657049414a5329874e4c9e3e78812a64312340de9320a64b03a41305323825a10da92dd1f324b64782990c44b263f133c92d869297331b845cc531d86460c8423b531b86fa057c23d531386ea4c4a98cc7530fa54c5e0ad81aca62b49ac06653138d7e1b0c988c47b261f06843b65261819a49840b6530d8e961e523a7c7410e9d4c2e3a686928e8f12443a3530985fa1e4438c82cd02324c1e1228298a60b051c2315303834211ea980c70d10394afe1d483a70a624afc1b952ff81364bf639787b0a4ef087402b87778e2a1dda07fc0ff24ed4bee2b192f98e1a1eaa927c44b249d4ac60e392b0a5ef012c08952f58096480c01952f3a406020a5d9c67d17654bc61a083b4a5df13dc283861aa5db0d041dc52eb8a4e186a974c4a309bd4b9e3fc880ea5cb071c25292b0a5c70f3422f52e183724b7e03d80cc82df0c340b792dd8e961e8a96dc0a901954b662dc8242894f1bd425352d78fd620342694711823a046c12887890e21054e0a9815500654b562f29208a5a71fe43e552d18a56186a967c593259b1cbc41c52cba56e4782964c6390db14b1e2d183a68bd717ac36c52c58b460892961c56325831c343ad52bf8e2e1d5295ec14502dd4aee3678230a573124437084d0a56f204c41f8737101a46f4053859f256b46bc429820d01994ace0a2866f059d4ac637f84dea55f1b8c956c30d0d2a4aae423879ca5531cbc3ab52a78cfa4a960ab8bb2a503070c9405275a4ea1722951c70d10654a861b383a6a5371bd425192788e6b1d0439a52958ec61ec2946d14509a549fe89f829aa4f71a0c23e5277828605b25e0c62f0246109a316c66f028a0bf424886e1036e12e4406880f0f2246dc42382cf059a05b40b786950d2645d4044857d0bb2036c2c788310ede1e1440d821b04a218b42d0882097730f0c9404b8b8b3a) (ReplayFast.packedGroup 6 0x29461a68d73001235fa523c5330a62357c9288d728e1750f404f43d7999234d41eb870b1a5a145c02183270f52458469c83a327ee355a4d8c4c109861a9c255470b8632332438586d50d8a131426184c71a720e8c5238d570ba6144c2bd85c327ee26c462f8c570f82458438b83290e1a20c43aa855d0b1617541e985f70c861a1c90686152005291e69c84c1098a131c6158c2f148e32841ab843d1a8d291e0d5819d098e01c406380d5148d0f5e69a8cc91a62294452f8d2d1aae131c26292511a420d346508057041a00dc75c8d3f03a6022c18c870b0a2615ec1eb8827274e34e21ebc70707ae206a52fcd3514a2131c2628d3124a234840e9831919921c2c28b8043064e1ebc6ab857b0eaa175490683cf1a7d29466988a511a5a0d346508cc90daa06ac362819d098634e406a8d570ba6031c2e18a5e94a33324045851700860c9c3d491611c4a0dca22ece1314a2352c69a8d5b08ba1034696470b898a131c29985311a424944698445d9ab6332422e84031a8d11763858d3f08ba30ea712c57b1aad30ee69c81ab033a130c263834906ae34c465080d528751c2e18e808b0632131426191c71a4e48341f281d70a02035c011835723aa32846988d39006e0e8c02c870b0f6a4fe2528ce13035613040ce84c3098e30ec712941b1dda4c641a4835701aa510c72f8e2d197a0e8c0638a5309022942a21ce1318763894776931907ee39e40d5819d06920d5c72080d519a2293e1d180c7149d4c66a0d931907da100c7475429997a0d3471653199d4a0fdc73f4eeda83639141fb8e5a9c4b30ec70993191dd936ae26284c70a6614c46d592511c494c661fa941b081a3a3a956d319074d1d3e3a7813ea51b0efc05481c1251a0332776d41b1c420fdc7034ea9898a131c29985311b5249446fc4e998af63862737d41b1c0d36b626284c71b5a49447184e53898a131c6dd92511c81310e074826698770e6ca0d8e8319921b5436284c509863ab473485d30b86310c1e68c3a9c7336bc9288e349c2733247098e391ca639bc707839700863324a0b8e8301161b5436284c51d5a3a641e68ea90ba630ea754c5c31cd13a662bd851706e63a1e8b087a9064d39be729808b072e39bc28b8043064e1ec4397809f0982130c244848f188139bea0b84c10986381c22e8c41091a123c62282f5155d394ea0b8e451c9e0fd46fe4e3987364952709d4171a9634d469f8d570a2615ec77687c70ec634740208def842207826ebc51903c936562f380e9050e099a6a8c64d109a208a687c41f0746130426284c708963152664ce53255a384ca0b8e87063650a475494431aa2013c144811301ae03a46f78d0f03ae51146648037288e3a641a48e6f1c72031c02c8d9500fa1c7438380891bad511ea148ea91ca6505c1f68e86a88b4ab47098e53282e3a1c1ab83ed1d31510e729941707f23a1aa14ce53282e3a1c26084c30d4e12bc0be8d5128520fcc74c5429a55a384c1ab813719914ab672994171d0e1304261942907ea354475486a7255950fe9dc91768673017429d8338a863113c62c4ebfa41a13e43d94e53a862394c7094eb9898a130c1f2920d004614048ea4e53863a3afc26284c3287e354408383ff0816104407e8e871d323aa48e3920d07ca37bc27c801b06920d5c75c81d7065e343c7378e391992394c18b805901160e8c38794418f864fdaa1fcebf03560674a0d8e8707ee0fc47548e9906920d5c6878e6f01aa38e466480c7149e0e8ca178e52949f131426184c7149e0f345285431a8623afaa1ec165022150c620983fb286235426cac20f1b2950ee06383a314a150e600d83e4a86f179c133542f872650baa1ac6a7095d50ce34384aea863506c743542f8986131c1c58389003213dc3d953dd898a130c9ee542d8bce1872962c0ab258950ae0db942509a150a620983fd1d7e505c74354278dd60f0c8f09425a4da172aa11c72b0e1d49f693e87a0a8434aac349541f87de506c67e541d888e2eaaa0dc4c509865052a0cc3fb19f9505e2f2920ca82b03ac1f254138c8611629eec323238d4ab60be84ae99c333c49288ce08bbb1b8c33692ac84a717743378252a53b1be43324a65832a4a7252dca6514b507ce02e81f29ddb022c9ee479390c61e4c1664ed99db209d413b8ed69db33b6413f8eeca727022c2bd9392a8231b3c2e95185a30a368aa07c67d08e950360e887fea817144c9eb9409a5820782a03c0c7014150160058098a807022c04d5401895612d49ffc15708f94ff63ac81e0a7f709d47eb53f781164fda9fcc53100b20ce29fbc57b06e14fbe2999334a69314c42b1533b8c824d228aac34700ca0d92765c08b0af645541b84d05808200ec7654cf9850e4cea676cce304da4fbc68285250092085c1fa8cf90bca100467f936b19da0a3c101853b00ba078c0fa93f5a2a21d6a9f7c289060a0c0c0be93eea7e717949f8c46724394f9e292804922ed326664c8ce699a7148c2ec81e304a2139e3c2875883e3334c3ac81e309ce138c128876703e1334e8a5878527cd326666c93e319c6334c06d82730a4a01242048cff042e0a3c10181e30eb2452c3c2825109d607d402b805d19320d44676416f836a05ba9f7c6a705ed4fb69cd8824a7d715f42c953e989ee141c30a471b8e361ec29f3c1f109d609429f2c305060e179c1428262a7c7))) (q (q (ReplayFast.packedGroup 6 0x138c26284c3098e1e2c6d48e2104fe0ffc7038323238e0f949068de301ae00a428085d50a0e0e446fe836b195e483c14682510f123a64279478b94aa011428c87ff01f213142618413131636ec19191c707ca48346fa80d7004614042ea82730f160944658c28d03fd0dae28c81d1062e01646f787590e121c1c40d836b27f11e2e9db878a94ab1ffc52a8d6d0826368252aca55282e361252ac7ff149f0ff46b647ff948e1ffc1ab8d73285e293c6bb840b07e632c4a0b8a549aef14647258d031cca463474f4cb18a3233f47228e5f231a3a2a52ace5b1a32394c7614a4fa42a362c6c2840b282e36823ffc0f9148e06ac0ce84c70aa232c4a179135149e505c69880d50ffe370c66e8d771b3629546bf47ff81f244d46538c9d196a33446668cb903a214649c987fe949f03e489a942f0daa1b142a88a4f193a174c7098ccc949f03e489a942f035606746e18cdd1aee361406a8a4f1afd370e02c8317042614640e884e30272042407e81e30eb21d6c383870d0ac6190c9098e4b0116340a658cdc319620fe409b8cbc9b870c7426284c3098e471ca0b83e5241a00a428383911be610446d08cd11bea396c73c8519042600ec13983a31b86078a6f9cd8f1d6633147348e4f1bd2084c1d193ad1b874fe43ddc7bb0ec135ce6b994171b863acc2058e949b8710442028ea49ae735cc6d6c40507f239fa6b9ce8307e63a52658c1371989295606383a30b862952655c0290721291e2a88cb1148e32aa670c03b1c59291e5238e2919c2291c6b985190aa20f5c71e8dc30afa368c41c876304f2375a523c551148e355c26384c524a20d346d48351081236b2523c55101f232c2271c5510a6614c465884e304f2291a6f7c21303c534c636a86c50ba5138e29885330aa2138c658c3d719c1138e27185310a6604ec6d64cab826e13142638cb124a232aa271c531148e084490986431a62138c024803b1d520d241ab8cb089c714c427181e30ec21d6c3d7870d0aca170c6f78ea9069238a26f7c4e3064d338626284c719c1291e26284c7148d372639287bc9b6f12346314d63889e50726abc3d719ad3496413855c94a3484c68145c183aa144c9d443d787ae170468e43d79a4a17041eb8cc914a2506c9088cc91ac629446c78d571ada15f42898d7f1b4620dc39691db1cad355ea0d83f51b0929466b1942f1ada010c28983270afa02240218a509a6b4be48ff4d259b3617061eb8cc91a4a17046ab8d311a6a506c7454d31898a131c29985311a6134d60208db7199a34d41098e2d0ec21c8c03e80c71ce936de26184c703a214646f78dc90aee0e4401480190e1201042608db703c21d843ad872d0f5e1c349d983270ac238641a68e751c7a0f041e18335079a31726dbc041040e36dc91580bf1dda4eca6f7c0410a321c9c3ac81e11c5a081c6668db72456372e05f93b29b930c6c3b7881b23fa177c2eb82c71be636547614bcf80ae2f3a2e0c5c11a4a15f40208cc90a32372469c45c19a4a0f5c2e08dca9bb31ec439793b29b97130c263838909ee0e2c0148019199215f402085190982130c6e587610eba1cb441a937b1b46164c0b28687096237626e5c57d0082146492b826b230a37bc6e58326a30b20dc396937b02ca04326f7cda324b238022e0cd250082332428c85c126f61cb43b08dee8b830f5c6928cc90b8215f40208cc90a3237646e4cdc91b45376602085191cd237646e4cdc9107137662be84930b25372e02085190f6237263b18dee8b8315f404480410a32074423f941b18760e4c6e483270f521ec43d6876f0e5e1d8c41a937904364ecc0f08da30b1e05140d985c1256a05b26e4ce071c023884754831b0bae4612692c3d71a4a376466492611b9637448ea86d50d8a174c6e485c32632164441c876324ae09ac08853198982130c245849118fd372ea0d8c3b1b96377498c839307f6370298cc4c1098612b28eac0410a32130c26391d4a5fb14646f752618082146426184c702ca475610881e10ec21d743968835013e02141c885771b463722776c72d0ec2375c13581129d734eac0f04e5786ae329a6d5c3a30671317e97e809e94a313042618eec88bb06cc93043d788ba0f5c62f8dab0af6022c5288cc90a263ae46f78e569ca7144c73c8e53231b46041d1883122c24fda72bc45d07ae36ac5288c5f2836332428986d50d8a35fc2e991811cae384c418883722c21ebc9fb8327074635b41a68d729d73130426187610eba1cb475c4dc58096485c0894dab94a2317c6bb8c3b2836391472d85d703a20c6c6648dab0a2608440f08dc527521d62776c7b10f5a1cbc75cc835013e164c0b294329caf022c2899181259a4622709c5130982131465a8cbd1972022c2bd85c3230220c441b91610e5a4fdc1b99403077e0f3463b4a51808235dc02080370086317c6648d6d14a2329a62fcc5f0082366a62fce13199a332462f87b10ec6366c716c5192319317e7098ccd1cae317c6648d9b042614649fe8d3501160c640e885190e0e035c089804f064e3862709ce131cad389628c81e09c27012c62f93bf1992012c0458083017e39d404d872f0f62384c70c8517064d384ea0d8e8b069a0d5c71e8d0f1d3d34d626284c700b2015c698ce3d24a236da62fc28928363a2c36286d11d86197c1f892131d3d30ee0be84c1098650d252fc6291041) (ReplayFast.packedGroup 6 0x2e9624d8ba4a9bb06ec0d889ec848f06c40818246a9b7443c323910aa9b3120c55054d78386134aa67d4cf006510660848605083103d607a83e8a8c70b74a315439a87245aaa6ac3c317f528c651882c1056228b2518ca43055228c2a69c19509bd5306a608f2e848f091ca4c54d19f6e01047ad54cf8dae1b540769446974703ac087444f9746113c2238c76a99b10a41b054cb8a8a0d1aa64c0b10769531e1de8c32a98b00ec669519980764662a61c489182d530609b8ff2a97f2aa42428c1ca91b525ca4654bd83622a8aa5dd0d122020fd488454b997f62fe41de8bf2a96f122c62054b38dae1b2c36a86c3296552d62c0838ca5f34be450254b3a4160802a58c62729413afe014810e813b12e404e8ebea48304149205155a2aa0d72a57c5010a0e16daa56c2b508d552ae0cb8434a73705149cd54a985320a5c09481fca7db047c31493eca8ff124ca3f51e9828a47a2a53c45726a1529619e8430a94707640ed8296a9434d94337949f90ae1a4aa4ec4bd24e219b4431c7f910c5526e29e8574a9334d540a293309c9f16c47275085891e04142669085027d525e191831f086152561928398a927096414c502f84ee40baa48c6c30d9e182c330548f8cee0544231548da28210daa45c2450be5522633794878bf61a4a05ec0bd0359521624e847aa8af10dca2b8430a90731443008b9aa90319b40a3947f8d261d363a6816ca8fb18142354865825a2192a3dc10502e151e60ab849f08f512862508ba4a847508c04f547790221f9c20c5475879610e2a39c45109c151c60e692e8a5f3132497c546f975a4f6c1b0412382461092a36c10502122a42a35c6c30d9e197a91fd23f09a151a60de81b91415519e3738b4ea38f471c82b8fb304ee40b26e4c05926e6372403e546585aa518e134828aa8c30b6c1748266a8bf1b8424684cea8bb065423c545b879a1092a2cc4512429515e09383e8a8ab11ec23a815b240d109e3138426a8a71bac26954518dd6132aa27c49908f551369288360a8970d8422a9250a89314c49cf544781e206b2a22c6891041510e096829aa87b114c332543b909a19329b1c04926c54e1e9c3875c83e714ec0f95439832e10daa1ac19722d550ce3fc879c82e701040b993b2a83b01040018173a6ee07820b8c171030205ca643c10b248131f61e584188e8f1b843a34ba3990e111463e4a279746289c1df8bb697c72f8c15882bb142d2f8e51882a308d52dce5f1846b05622dca5f1c2bb05462f8a503ca0d140e50661de8a0aa82701ac0ff540b963e0aa4580540788962d229fec49d0d514fee2258c20a7df058416953db80de07f28e2c05723894f5e60383bf183d4efe3369158a77b18a408f91e4a4471b9c0de844f09a5481682b8271205945b6902807c814305148b6409d8cee488a001c0a1000602728e2c03d00fa4714420471b8e360c9a97dc51725f54ede28f93daa43f06f490f52618c724982676d3e319d9366e2408d9aa75b0104a054cd384ea334a9d5c037280d368e2898da2a7530a240885329877e4ca2990c5172779456637093208887110c8ac4ebf836e3afa729c44d1ca538b60e08e2c9bdf14646f7482f888620ba9d3c04103c146062899180a7370c049cd4bb983822ee2938c48924e121b6244886c90d712e443551ad860246b298cc52526314c8e10693ee9a0b012468245ef8c7217ba939c1c724e5497624f925c952706d454952b9836e4ae25d9c49d17654a9624f92a4902f075440b513d898644f298cc049064d421e2988533210d4c5e28b8840a5f32c941df8b28a5af02242be821aa56b119c1c752618a1a142c8a08033068a10da927c481249d48ae1bc80b5076948563209322a42314f429f86d8a41b055c23c51ff838e136a8eac581072101a603481ac815f071405781ac8ef715f43bd4f0b9e163b3479a91d91de1471e8e3827304fe430a8e3d3fb1ff54636101821699db33b467351858bd6099a776c4c7016206b275fc485099d3aa625c84bd18f13a66225848f200939d60828109150d395e1e684891ffd394e225844118f1393e2d6850e9c7b125c1ba931309be06540cc847b0d961db2716c0a707864cdc8f04e2981520f042ce83a89c27179c30a4dfd8d861b2c3544df38de219726e1c4c3262d36ee0e291ce9b531674a13498b87e6102c204898b1c41366e21e885b25ce13326bfc1b702d935de0da92bc9a1f50646754a55874630c2523c5d904a120be37381bd25ae4d3a3ffc4c5098650e475f478b8aa220bc3ff878b1a051ffea0b85511aee1ffc5238a550aa235fc07c83d71a1250bc6798d0f19ed35fe2a8836b1aad1ffe1f687fe9aef1e2c67e4d738b860e8c20f8c5694ab291c198882f0aa20d724c5d4171c0d20be52a898b1c3229544c58e0114aa262c2a8882f07ae33aa417ca55131635b428c8a471ae64f5c417876309e70114279498b931604dc2a883d71a2615441eb898b1ae633dc2898a4727ae20bc3b18cdd007607824c5c357131535ce52a8211042a395c6b64a558ffe15441b583d71aae30ec1fa8d08931715443c58c9c8fff505c67e85510f170dac1eb44f384f2078a1b5ca5504f20daca0b8a550a32291c26084c509e610241fe8e7f0422504c9de44f394aa011428c87ff0422078c3ad870d09c6158470085c31c310dae52a80450a3207443ff8a47062e)) (q (ReplayFast.packedGroup 6 0x3ac019441b9d62345c70f804f063a12fc25e84b908360df41bd837518d626b462a914118da3a8c1f68e8d07b6325e18e832929bd31b67608d171c3e12fc25e84b906aa3af42e1835706920f146678e3f0faa1c249b94c6b9d823ac468b8e1f009e31c41aa8ebd0b86212425f8c6d25621abc60386fb058231aa636cba3021e039c23c81170d7e1b2c2e98abf092631b2638c4d923fe136c35f8ba328b9106e7588d171c3e013c20d8c711d4647fc5d18c7f87da3a32638c41b097e12ec25e8c7118a711446294c719d82345c70f83551d7a170c20d84bb097a1144acf8c7088373b047588d171c3e013c18e80f9192e12fc25d84b7030e1ac425e84b918de31744e483792282568c21d83551d7a170c63f85a90ba61b0437987011906305c249830d158a1e7c0ba81790fce06b420d83ad28e9568e0278ea307da3a3407592612439568637f84d8ab3f1bfc8e9559d9a2e387c25f84bd09721ed43eb83c50b863af4acdc3590696333c71f959980b20cda9d7c059275e0cdaacbc4bf0972565a68bcd9f2b32333c25f84b926321eac3eb83c7018e345aaccc04b1b3e12fc25c93190f521eac38487d7078e02fc04184bf097a014c03283371c7d565e98c957daafa0f1aac0c4bf09725602acac5df07b102363b7808d043a052438355938bbe09421b9c57b06e5564601b807cab1f1ef43b18ce0ab1b0d2c1c994c8ab171bac268539981564e62ac4c3c307822e822bfc1d50afd561e304860d1c9d561618386370db109de13b827f04ea3f52815c63d086d09de7d6827720554cc60a293312565279ea3e89e70c02251aa3ec5fb28f917a62f685e90db1560e1fb9036a0b70fec82d5581a63255f41e2557f8a8607faabec7d90f5917862f185e10db155ee33684870d1d55e62b985d2a4cf02ac933557783d2214a8c7d18f084955d631986310a1d55ce2ce83c10b9155c60df80a90dda16741e09262aadf18d4ab6c33d238655ae0d183b8aad315cc94e47bfa8061efc9fb44278242111c21346798ad619e2ab0c6eb2ac119e62b88678aacf1bc43545565867a4d0aab1c6e5078655844088813109a20fc32686bb0b9555860e083c309a537ce3048df2aabf00bc903555d8c6a10daaadc6fb08ae1362aacc5490db1555e300846b0c0a2d4aaaac1d904614aee95d829caaa712948ff5551837e0c32aa7d421061955369bb937aaa97464c8be53998b464b1c9cc8226a24b121c1e691248f0712fc18085a30f06089a894c5e507c543ae89490eaaa9316f4347456d8d961afc2e945678ada159c33c52c5a58a4b1c9ccc7d10f011e2e3c58cc88eab1bec8b54717a73207721e8c31b06e21f1c38b801507a21d52a15c6eb2855551e37586e1184d551624784811541110e2408442aa471494a9154dd83725372a27c67d289d524e31d94929bdf00ec6f754a78a3e4e9aa21c6fb294d128633e84a0a7b71904a21454d8a9a4f6a2f7c1270bdd4976340925ca55b12fc95653b585124ed2388c11f0e21540ea819452a12b4254108820b20394256831820321294a5694a82c3057a2ff26eccdd9064d550e845820320a555061058211203d54fe8279089040e442aa9ed04f21123e3c852910b0a32081c0b9553b8a7a16daa9cc33d242954de4858fc908120fbc801551580c654829e1c52527853e061ff8f80a25344a41fe900ea26344c4a8a8fbea2630fec2098fb4a13344c48358207213154d60e591ce8a8f151c0fd5533855a2f2a3bcc2ad179915fe2bf8779102d54c62208b3caa5f54bc5954f09962a0aa457d4efb9e1254c477d4f09aa62080c7845531841e08248114f0fa3b23c3aa97cb29077a2c928fbd1db23ee4b5aa96c121084554ae5a782c1163d4e8e04793a2aa530fcc20291249fff102c20183f11ffd3cfe20683f51e7d549e82d8fb907fe41aaa92c3ef20bd4a5659682c1162948c69f3929526313c1e9188905038623b277cd5251e0e3be41058eea9e0f08441018f06aa4b0854104820f2041548e28e851720d941761fe905ca1d3146428f852521d154862a381fcaa3f081c024939eaa3b151c11581fcaa3714cca8cc207273d10be217847caa2f545c76d8ee107f63ba2a8bd51708260ff479f55179e3e0ffc78b551587fa417aa89c29b109d544681b8fad07fe410238fc2050e3d543e480890908922404474924d114d5436a87950d1de1543e104820f203554361018f00aa17542c10682132035542e829820521151c7e02b851f0e3d542609b8fb68e3f00ec38f81e2a99f0fbc2038f3e8be3076ca6740f58be203d29c2c0892709541e28f81e2a59f15f404492cf0135541628e91ca8c27184c29654bd837652f2a81c6eb284949f6376927d251105be0a2816eaa030ac45e34a9985822a62a7fc44d18914fee22693faa97b06f4a5e54fda68e0f925f0c2c117c153ee7ff83fb1fc935fe0a384851afd53e62929362a4db49b42e354f7837604fa93ac6eb24e93a660828e98a9eb070ca79c6ef09a653c68d59284a9df1fbc21154ed8c1e1982a75c375076953a60cb81a301a9539e3138420a98f0c7c18e835e8d2b19bc0a286948e9b19b40a3848b08c51a563a6869495330aa454c4797a5721e5c9594be185522f82626d4c7189953960d9847f23d14c368d4930d2671538e251839ea9c301740fa52a98c461894954528b89264a2aa6fd0930a1d) (ReplayFast.packedGroup 6 0x10a471d8c710e121ea468b832696cf03ac1f2846707311ed668887b51d3a0d5c66584bf0972031c1e387d50e1231c41a48e3a8f6b0cb420d84bf0972100c75583931a2239541b787c10f6a1f5c5b34d8d8df61362677c04d0f65327e65f840b193d336e6a4840b1d25079620181e49937335464d8cef19b61eec6cf47d98fb21eda196cd8d013e106c92c8d55065a102c74e432d86ae36641968d11018e332a6c6c41b0a2a12ec25e8e171a22010c2038d8307f60c9c74e8e551d121ea420687091d5631c42338e3b085230da6c1c0431d0e0dba3efccef19360d44680458b897e12ec25e84b918de0cf462e44f38dea13620f2c4111a89027e279841b03ca027a2b2c2130b8612fc25c83c50fbe1f5c3ee8763106620b46f785650ac217f4274858a9a3712fc25c8c7f078a33963eb87c0994b1be42e9480798e21edc3ec83c48fb7008c087432d897a0d5c1a48ccb1c7600ec1098dc883cb1f6c2e18d111b320cb428884bf0972201c71d8c710f7a1edc3b187d9078e031c66581e506ae3aac2018e9c900f1f6c2e18d111b3201041968165069a332c10980c7097e12e41e387df0e4a1cbca0295908fb70cb428884bf09720f143ea87dd0e1220b463887db1b3238ec1a6834919963a7410986450ac91f6e25f84b9078a1f543848c710fb620143ef872f02ca32944038ce4994b059468d83351ae20d349d58ca49a37336c6f6827f02fa33520f2c1e504fe05f46aa4807897612e419a88071a0d339625d84b91b323634403c68d09290cb625f84b9100e36642e183c50faa1c246388d71065a0d341a48ca51b1204e41f88d1b1746360a403c511100e0cb468885c319ca37b66f68c9b0076084ca8387590eb61c243868c710aca33bc32283491a01339613f8ce519a937b61a6835719de34046eac53118e21914692c7091a4933961358275022a03a467248078a220cd425f84b9100e1d643b087090fba2d9e63883c71c76031c1a68cca900f144419a851103ca09ac13f82751aaa201c6f84335897e12e42e183c50fbe1f5c3ee8763106620b492b858f0b2213a42fe855c813f13cc294841b1a1a0ca429483351d4e364c04f8eb716ce36fe02784111a9d2d9e1fb8e85097e12e45b387610fba0f1c0638403198e0d5c74b4b67a4ae503413591471a9d0cd62948d93013e3adc19a9257281a09ac13a8d4f1bda201e02787c4866b14a46c980411d6e144425f84b90eb21d843ae93930e121f843ee88351ca20f1c0638cc70a523adc28884bf097612f41a68e37066a0cdc27484eb001a164c1ec868727023a1204fc0411d6e12fc25e8165100e3a9c5b387590ec21c24396809f2756002c6638337069a38da5b3d40d02fa353a403c165008212ec25c868d092a2024397937b1ba91fc610887f089e713cc70b8807083633a429684f5097e12f425c8d6b16ce34aca06827f0eb21d8438487dd078e031c6568dbf23b2087c5d68da7233a0d4c6fb4b679ad62d9c05f80c7195a05f490c4b67808212fc25c83c70fbe1cbc5b34e3f8032020a6edcecb0c0a495a403c4f3083612ec25c8e0d1bb6384470b8d6b0d1a33a471f88371072201c3b1849524ae50340b2826b022234aa71fce170d1a144425f84bd0972164c2748e1f078e1f5438483351bee100c1a78e089c3f031c656835b080638226edc4f30836383427c8ddb1c2d1eee3dd8c709bb712fc25c85c307ee0f1470287d50e1231c46fb8411080634ac9b58e089b7312fc25c85c30789367e13f8dee996711448e8436f897e12ec1b744f3883613e42798db90f521ec46cf91610ec6376c6658ca518fe0fec6598cbb08ce4874a068c9e9bb71eac3eb84bf09720f1c0638cdb0a2201ec9b1424f8bb209d41274db98a2221046658ca50092477a6cfcd9f081a330a6cfc7a90e1213e425f84bd07f6101c20684131d263a046a4936b2b3238ca6acc4671ca221043d4916118fe3ada279c41b0a5a356403280531b3e12fc25e83fb1b721ea438483371ae213cc7154db9a632477c0218cda9ab335649148db90826346a6dcd3190f621d8ca06835b080e35126cfcd591b324c643d487b10ec61c246cf9229281a35526cfc4bf097a014c03283371c75356605f84f9097e12f425c840708260fec6ac9597078e1f543eb87090f56477c00083371ae2346c6c1936b1b11356605f8511097e12e468b957d064d345e0248d98999f0fec7424c6d87fe34aa5b3d3b31b7d13ce02484f90a2233bc27993e7272610342098e231c664fc469744f384d609fc5b38d2e883713cc75e841b0422367a279cc6d1c3e345c1ac8cce8837106c6ac84bf09723b042e18513078a1f7c3b184f31b3d345e20d81371ab131fe25f84bb0af60db2638c4bf097a36e2636c41b1ab2011c09d8ea318da3af428b83270f621d8c6358d9e98db12fc25e834f06b638fc6678059066e1c243d493191b3d31ae10884f286df022c1b7441b9d82345c70f8c6b1d7a106c72c84bf097612f42bd836d0f821ed4acd4c6b8836396425f84bb1d8215ec1b691611062460220dcd171c3e013c20d83931d820cbc9c685112b3a3af441985c322fa376a20dcd171c3e013c18e84bf09723ac4760841b0f6613e427e85291d7a170c1e287d50e1231b47518c6b243a31fa636c4bd06ae0d2466793731c7d31ae75884bf09723a8c6388c2f188e0fb497683831d1a)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c6498335000a0cb404f841b097a12e44ea89bf18f6393c2fd86050c063aa45d589d9069e0d2470887d5081a3a9a4ecc4bd09720edca6483b514b2068c05c946b097212f45b1835b29262cf4a908bdd00f607a465449d586460f6c22a8e4f13aa17ec4ec4d898cfa11f26b8cc7b1a93127461c4d1787660ed43659302995b11d423b86cb261d324e19a841b097e12f425c8c55192631a42fd8cac9a0f4e4c92b4ce982c249ea649c335083612f425c84bf18aa1154633860117420b041748c04991b12e425d82c316810e0e62d8e3d187d0cd622b8451083612ec25e833518e617ec3008c7517520b041748c0c866b1144002841b097a0e0c19a8e3d0d010cd625f84bd06690e0e37a83828fab0cb420d834f06a217cc7088d59198d1a0661e85fb187d19fe25f84bb0fa911ce63082c118050e0e24c94d3289d03ce33f86810a1d001600280f31a2e0e0c229884925290e0e002832d08360e0c7538473081a3842239c005065a0e0c75380f3013e106c6df87b287070d54002841b19d235c425f84b901e630bc25d8c410706266468b80050642027c20d84b708520f7423983db1c9e323420683b91a92324c68381990162477497a8cc29ae30fec2068e8099d333a420d800501e6345c25f84b9185e383470b868d07ee312c7028dfd08520ee40588e1f1491345e07984bd0972345c61c4d6b897a12e41618b3c9a5701ec59e4d17800a212407984bd08ae1c965fa82c1187903ce25e84b9097e03cc1ba872518aa001422b84bd097e12e462a8849199f30041608c588e4b1c940798375097e12e42288cad88aa319a392c0f306ea12fc25c872519370b0c5994c8d88261044706472581e60dd400287251092106c25f85fb0582302a392c6f5232103ce00280f308a21c9252ec2bd16891f661608b1a8e4b12ec25c87251902106c2fd860119062ebc25c84bb05820ba460b47b581620ee2392c00508aa03ce25e84bb097231bc4248c0d0e4a0b046394005883612ec25e84b901e600142158c6f094631d42fd8c730e4b12ec25e84b908ae31ba215c4bf097a12e424b837518a90016079841b0856001425f84bd0972315422b8499066b31642fd8c5a800b106c04f832d0856119c19a835b06aa17cc25f84bd000a381465d8e2b0a424eba002c41b065a10ac23385f326860e0404f833506b60d5423680f3064212ec25b84bd0bae1f643da87bd0f721c9438983d907f60ffc002800d01ae038c6458cad1a563784646807d14ba15ac90884d508b129760ed835b195a143c52e82091b4d32360638ce894bb07ec0fe825927891f661fd8df68f6b12fc25e833700b20fec65643359d0a1ed41ab83348f6b17cc64d83608be70d241a78ccf1c2110ae07983c7897612f461b43c5897230e2079c5f30f6a03cc19684bf097a12e41c98e1119d20d3c1ad8df7195a031c02c83c70fb20cda079c451097612e42f98a5d0856067c20d83c501e60fa422a8c810c020ac45d7949317bd0f162f983c514ba10ac04883910342067c646858b0771323636783ab087129762f9841b08aa12ec25c84d7106732042fd860119060bc45d7442b8be610ac07a84bb0972114422a8c810fbf0ac48bc8bde885717cc3da87df0be60f14190832d013e106c25f84bb096e12e41fd8e85191a33ec22889c918ba201c1bc842b0872450402594e91976031c52e442b88560eb40d6482d882634f22f9c4510be51f7e20d841307f634f22f9c7df0836027c19683c5105a17cc23383fb1d0a33ec19084b91332201c68b833d06b620ca68bc4b923ba0d6c65d47df8836027c19683c5105a1f7c2f9c46d08ce0c8425f84b70972125c24e8375135a31a420983fb0bf618147428c8d1a7a319c5d088070be520b62368467078a0c84196809f083612fc25b84b9105a0e4c24b849d06ea38446458e05135a31a41ff88070bf618146958c67174217ce141865b0be64844287482d88a220b2665c01d005e043a5b3c0191d7d20b620d87df105a106c04f832d08ce326c1e2832116cd326e92c83551d0a0ffc6a74b67867a1154196809f083612fc25d84bd1c2238146fb835b0bae32b402c83370f721c4c1ec80e31bc2076c40384390346526c1dc4833a9d210e2416c3c5013e106c22a87df08ce0c8425c833d26762dd40d184390c7218f428789d505622562403c53f0c72143a1e2c41b078a0dec1c087df897e12e4617849908a61f7661a85fb18651f5663085fb18c51ed622884bb097231021e2c4bf097612e42288c5d06ee310219ac3fb1c210cb61e2841b065a1ed467483c508360cb43da8515066a35aa2b2c2350a990f161e283490ac90f1619685c30fba106c25f84b9078a1f543eb8709106631c42c88e328fbb159420d832d0f6a170c28a809f1a361f7c6fb8e2307261f7419a8d708fbf0cb42e184bf0972201a3eed25906ae326a2b2c41b065a1ed42e18551013e12fc25c85651a361f7c3ee88071bee388c197804d06c51f7e2e184bf09720f143ea870918e2100c71747dd8a2a3a4c6ea8e328acb106c19685c30a2a12fc25c85650c8a0f143eb87dd106620b48ca855c8acb106c19687b51c1215941a68cbe8acb106c19685150aca36222c8c68d0b211ed628a8db9080e1f543eb87090f5631c48ef884100861f7a196c41b0a2a0cb43da8e17080e3a74206841307f63aac6aa8e8916ce) (ReplayFast.packedGroup 6 0x7948f34387866e0014196833509b2126424b836d083612fc4e487dc865b0db419b8335000a0cb404f841b0d821afca4b868123fe136c0ca819708f611e48498437068a37dc1c3834b19961f8a340c335066e125c34086f50df6106c25f87dc8f7f1b0c360956c8d03027c19a841b000a0db436181e507b70cf41d9436d866e0cd425f84bd06da0f6c37d8c5907c338f461e43db866e001419a84d9092e48ec8e883db031e061c25e8bf5155a2a4c96e928a87b70cdc002833509b2126424b8383897a30fa1b6c337066a001404f841b097e12f41b685fb070613648b584990332316c0f2876c8707106c2fd8337066a12fc25e86f5070507960f28df686db190c19b8335000a106c25e86c309b2125c24c8680866f0cd4002841b097a12e419b836d1bee0f8419e83db0eda0f7463c85fb18f630e424e8dfc87bb1b0c367866087b70f6c19b84bd09720f8419e83dd076212dc0d492090bd21efc75486fd105b2cf415e8c0e8f7f0cdc1f0833d1ad50f6e04f8005066a0cdc1ee832301620f6c1f0833d08360cb41b6883306a612f425c8d2b193d0f861ee8323066e106c002833506da37dc04f84bd09720ecc1da86cf0346470c4ea89bf18f6393c2fd86051d5252445d543dd8836001419a836d1bee0cdc4ec841b000a0cd41b68df7066e32b423f882d01f2027c25e84b9063e0cf419f89bf01e60f1c9ff8ac31ae212f425c89bf030e33a43b68bf10d9e393ca45949886db0014196841b06da0f741ac8e0886db106c04f8005066a0cdc0f2836d065a1efc3f1834b07660ed436781a3016a02e48e18337063a0cd404f84bd097226fc72783e100660cac61c47e39d2e102c6a747bf83ca0c7425e84b9009e03ac3d987bf1a2e0cf41a089bf006603cc98d47bf809e367a1edc4bd0972227452c833d07b635621eec41b013e001419a833703ca0cb425e84b90f7e32b492c83dd14a60fc474287e31975294e19b8005065a12f425c8e97197e1f8e1a5958d018e11cc52c41e586ea1ecc02781e519b6119c3dfc7bf08160ffc73e47bf9a8a0fc469e43dd99f60fc4680436d863a0cdc19a8005013e12f425c85010a0a0cfc2d88d590cfe0eca19bc0051b7e1efc5298ded0f7e0d2c25f84b9013e0cb40028335097a31544d689af1b7e381420d84bb01e638341ed850f0aee0db47178cbf066e39221b6c4bf097226bc4d6809f097a315419a841b065a00146f68e051b7e03cc706840306da327c1ee8cc286db12fc25c809f065a001419a84bd18aa26b44d78ded1c0a106c205840301e638341ed850f0aee1efc1a584bb0fc63934719833780b20cdc3db87c306d91f8e25f84b9135e26b404f84bd18aa0cd420d832d000a37b470280f31c1a1efc1a583dd19aa34bc699836f00b21f8c19b43dd897a12e425f8c5507ba013c6f847bf897e0cb46df8e05198e39446868eb7018e00dc3df4e0d88fa067c219834b1c133a5c1f88e8482b7056c0194e059bda36fc25f84b9135e26b425e8c55066a0014196809f0836381474b836307e20d141a183871d09381604f8ded1b7e12fc25c89af135a12f462a8335000a106c70283db14a6143c1c3837b2741294e25e84b9097e3154849856b29d2319c5998a53089a01ec65f4e058836027c19a8ded069636fc25f84b9135e26b425e8c55000a10cc21894e90c6a201c5298c6706f649642268c9f018e34021c3c3dd07b6119c28783870066013c0f28cda9bdb0cd4002841b1bda37de6fb840708060fc470684671c0937de70483fb081a39f42338e929be312fc25c8dc9021d37b625f84b9073230ba6dfc41b013e0cb400283351b7e20cc1a98dec906720cc74b4ded897a12e425f8c55000a378690a8bd91bab0ab45994dc9893e30ba6dfc359009a3a5c3d9840308160fc47538d4f1d0a367e24f8ba29ab3393c1d983b90702068c815850e99272664287467f86ea30e22c5c6cb07564d7c21a43c783420eb423e4335800a12fc25d84bd09720cd41e38c6f18ba162c239c4330862068c36783b8878f001425d84bd078e11cc6ac8c7488e70f1c19a8005083611cc5eb833d0cfd2f5e3aa863529550f1e00291d1066a106c37a84d909460f1c8b98473067a12fc25d8c0305522f5a19ac005097612f419a8c931b3e31d437a84d91b4f128c61b4d9f800a0cd425e84bb1926356620d8ca90df617ec6394ca9a3a212f425d8c0d24762b0465491b70f3a2a4a654c18f030e4a2a649c005066a106c239833d085a324c9ac867e992712ec25f841b000a0cd4239833d0dea1364636c4a3185911ce8e884bf097631b40cb8199086e557436783b908e531861608c6098db1d548b586c10d861bd421b956b0cfd2d9625f84bb18592d8e0258ba2939318d49ac4833880e384219ac4b90976001404f841b188212e425d84bf18ba162c9a18b65097a31bc90a8bdf13920c8c91583350346450409583b9065652cc1af804b168207a47e14335a056470c367863907660ddc2874005883612ec25e84b9066a00146378455106520b65b1882d1c092d8e1fd8c6c8fab0ecc1da86cf0be7068c21c4005800a0cb420d8c930faa17cc4ecc3b3076a1b2c0d0847c8fab324c00289d90766001464989d91a2e0c8c19a809f09721f5424e89d507b6266472749d9865a106c1a7834906a238446638521081a356475349d5897a12e46a48d168fab)) (q (ReplayFast.packedGroup 6 0xcde0af809f000a17d435b84bf031e061c35883ab078e14441cf83368a23057c04f80050bea1adc25f818f030e1ac424b8336878f057c1e2809f097e0f1c24b8aaa878f027c25f815f078a0e7c55543c5893647fa1d7c33715550eae37a849909b10cde1c38c34835311e435f84d882bf027c00281a9066e0eac1d7834f097e12e455e85f50d6e063c0c386b102be2ccc1c38c690c1e0adc5d043af897a12e425f809f18aa0ebc22a8635066e2af400285f50d6e063c0c386b1078e37cc1e243c7897e12e404f84bd18aa0ebc31a83ab06860cdc55e81a9135e26b400285f50d6e12dc0c781870d62143c08283c71912353c1c38c690cf631942e18d54878f2af42fa81110c1e0f121d7c4b9097e027c19b8abd035200141d7815f897e12e463384bd18aa04142268dd51a8a2f6467c917882b7057c0ad43c5870e31a21d7c4bd097212fc1d78c54875712e404f84bf097a31541d583af88aa326c63343ab813e12fc25c84bd1bc2315219bc09f097e12ec25c8c5d1b92001404f84bf097612e462e84bd18aa06a419b83ab135a26bc3ee925d0a1e18f41958343075e52341be839a875f1f7422a861505e6186a19bc09f097e12e419b43ab897e12e404f8c2e835312fc25c809f000a14ac0d48337873e30ba0d4c005013e12fc25d84b918ba17d435b81870d6211fc617849d035231a4aa78c048353027c25f84b9000a149c295823d18ca13d41198b3328de06a42e18d93040636c20d4ceb71b32081c6da409f8756027c3df83370352027c35f80050bea1adc0c781870d6212f425c83c526264a9435083af15850f1625e833707890eae19b81a9013e1b0c35f80050cae0eac1ba83b3078e10a422c43ab813e12e419b80050cae1a020f2c1e508b10cde0d4809f066e1c0c37d84511c7a144219bc1a91c7a027c38184bd066e1f5c19b81a91c7a027c37d84bd18790cde3df809e8353027c0d487030dea184c32180050976186433f83ab0be506a604f8613097612e425e8c6f0d861b0419e83370351184e04f87df0e06184a3efc09f0fbe1b0c00284bb0972320432b956e8c2712ec37d86128fbf12ec25e84b918de1bec63947258396136a309ca5d183517ce16082b11791144625e8724878f0ecc1e3876c83cb0cf40d4c5f30771027e04f81e50a2206a400287df0d961f8c26f8849032a19fc98e84790bca481c0178e4f0a56149c30947e38a2206a404f84bb097a12646d347df83520014353809f03ca14440d48005096e136426f8849032a06640cd876d07721784190833f06920d3c309867f0cfa0e0423c955f0a1d19fe25d84bd05823032309c849097612f4309867f1c7a2ea415a8c0c8cff12f45c882b517e906a6288809f097612f40d486af24e630da0d4c511013e19fc28881a91c7a027c25e8c3f000a17d435b818f030e1ac41c341a9800a027c2fa86b70976063c0c386b1097a06a23ebc2c117e919fe25d84bd158238f4556451183ca190c04f80050a2219fc3eb47dd8bc6179490647d7897a12e425d8c6f18720dd465685e50c2a14ac1cb467f800a144404f84bd097231ec25d8c6f0bea1adc0c781870d6230e424f83871585144625d84b9097a027c63780051a9214422c5c1051585144625d84b9097a31bc33e867f28aa179465643e190c20e0e3d2830c83cb027c0f28ea9097212f4002851117560f841c18c7a87c31a1c25e81e50972027c0028ea90a220f8456184bb18de162c30e85e3254a30e22c5c0050a5612ec25c84bd18de30e424f839e8a2312f425c83e115860b9c41643e1897a12e42fa86b7031e061c35883e11756183c1d743e1897a12e42fa86b7031e061c3588383075f0e1c63d4383897a12e44df89c1097631bc25b867d2b0e56141518bdc83cb027c25d84bd03ca136491d83831952369c63a4383813e38f424c8383013e001435b818f030e1ac425e8aad0bea0e1a0f2c4bb097a115c1f08c7283530e1c63a409f813e06640d181a9075e079425d84b9190211c631a8455238510b61ae8cef06c50f6e99d80f522f10ebe0d48c8d013e06640f241a9813e06640d481e588a245aa0d4c1e5013e0ebc1ed842d07660e04190863d0c6a19040d484b7000a178405884b91926001425c85270ba61444526442d8d9210b41e343db8352068c25b86d9067a10e423883b2876320c48be43af83ca0dd41ed436d86ea0e620f2c09f03461b3c1d8843708aa1b3c04f81a3076210e400285e5075e06840f28bb30c2a14ac1cc41e58d9e027c0d183b1086e02c422885a90972162c526409f8972027c0f2836d08aa0cf41da83750d0331242c5c2c3165114461588bd2885f13f4286861488370b0c53743ab850a45e21c3c49326164a2a1b6c451013d079604f84bb0972114422a81e519020cde07a87de865b149c30a41e588a2115419e8c8126760ac45ef409f800a027c0f2832d0bca0cd619e8472865b1b3c19e9456813f027c0f2c33d0771027e002809f0a56149c19683ab06b9027e00281e50bca1b3ca4b85ad0b62027c287432d800a14ac293832d066a37ec70885c31a350cd619a8c7f1ca235d42e19580866b45843d487c10fae36e498c8d92865b001429585111caa385c6c18d1083cb1b3c2c58472813f1b2c25c809f033e065c8b5899906ea10bc1da409f8d9e470a002c41b013e001419a833706da0cb48b58199070e) (ReplayFast.packedGroup 6 0xe143b644e589ca0c9a33dd443010514e62d494ca8a6b0ef45c043d589520e7a1d3c627088e04841e0859d01520e9c3e7842485f31764138867a859734d498b42698a724102127c46701e9092e02c831b0e121c1c1ea93728493160c236838e83df17940f6c46707d107ae135955681c313dc283861c801f33fc6e680891b0e003c02093711b0e3a6c10b8203294d003e74d8cff1b0e147c070800f06060c140b282f703d63a44343830702d24a3c6a1932504da379a0f5c57d1b9903860b28cff001e0c0c18282f70d4e3a8474d851b0d0e361c6e680e10afa4a3a070c00f060a0c1c5b24011877a2a22007c0e11bce36cc0078e911cf60a141fb8ea0801f1b1c18386d3060600440708de704d6003c0098305060e14ac2f38cff04d2361c00d832f1d36391c1108e6081c3361c10b80e104060a3c1448ea10a46003c009804f04d60bbc0ef87590f0a291c0718ba31cf5038667f8d871a860114135830906063a6c92b851f0ec21d7439688351b9a02248be92d901350046330884e801f3a6c182800f1d4200446f38db31b2a39ec1fe8d42802337342be851d062a085c67f80430112361c008816526f61c9c396876f0ec24de496b80e122ed00466e68cff1b0e0224021857d0a3a0c5410b80110ede4de496b80e12772495a070c1d30496092440d81ef0e0d004618283030eb220c48bb93eb04d61a1c17b400f9b9a361c02483fb1cf636cc6f38ba10bb2147418a821703a6323c17c857d22ee1d643b0875d0ede1e1440d872d106a14d40f68a47049e004407082cb043607ac67f937b001e164a0f6c21703da4b5c67f4ba184ea361a5b2c27f04ea350c9928de696671e8c3e883c10b3a02a4950839a9557131496441858bd609a2067c22903f903260648185019d297617f811f0ea51f963f2880e94b302a498a8e2894a71344973846493b3115c8e849d586f651524dfc33d299120ce27a85010c3920b61e1926d23c11f8e30786628fbf18dc33247dd8b3e1bacab083c32849088628f82208faf17ec57a47938f2611ac1618ae68f270adc15d8b2c8ef751f4a41475792ea25c401946b7858252b2356c0e32b25139e07184e72b251a2e0718cd28d132f141518b7e8b1b33b466c453984ee42dc1398fe889df010c8ef44eb857a3092110c0411a0d087627f84f70ae905ce28284fd0ae904d690a854d27b5037e1838125288e026631b829880b7095c14a400f808207743ac876f25ae08842be851f0eba20d43c2914b0ec6074c0b9917d03661b7c04c81f5001e016c3448756813313ac29c8251104a037c0c9401386060c1c17c8217191635a4356826b05de0bc46de8ce71c2a4f3409a8e1d013215f492b87590ede08743ae88350ebe1e3c3b0872d0f0a476411082230a3e01041018012813304d470e86ad060a0c1c6ef8da505061a2a009c57d05920b2c2ec828f04a2004c00680df052216340d88099037e2a5a09acdbd1c2a15f467393cd1ad21ab413592570eb21dbc10e875d106a1d7c3c78785042e476411082230a3e010417881d319160be41838303050a0a246ef8d2905920b2c06d8203051e094427785db0e0e016c09a858d83261e8c41286b717a24a1c2c646b78dc61b7416246ad8d5a35a413686ad1ad2085c18382030d630a3c57046ad860a0c1c6ef937f1b4a4c94345ce0307fe34a2344c5db23c91a0628f93d9294d19fe29985608cf714cc147820b0ac6209c8a5878503ea003412844b7896e363a309c1d501121c1a29bc0211c7d12de68486131c1e12dc29b8cc48c2712dc662861306b219fa309cd091d5a529c3ae88351ba215f428f84c1098e163c0b98e69078216861e18b328a6f14dc75994171d060ff41f783d706b63a5229bc41307f61a046a544b79a12184c7598523096e37443568172896f3744044867b0a461adc02081d11922131425b84c7040a084c6d792511c6a0c5c35686b101363ab473487270afa4b3c3bd91f923ee023440d868b0d12495c12485a10a6e1e4a387d2ff1081184e30986b7898a131c02b80591c71184e6848dd101121adc707852b282e3a0c18d86b101ae184c0718d4b1bd2013c6ca85e7050e0454171861c8d6301040e8870f0e561ac235bc0410a4a21043d8872f0d63026c356c0c71cd11a06a0d8e828c27037406d86128cff3324103836b07ae342233dc5d90bae184e6f493dd1d0517ce3b7821a8a2314641098ce125824d2226dc491036e4c7a1e3c481249e4b9c42d43c5890e216a1d7c48926090cde24493391452216a0c7c6350861061e35686ab079a1094231815f8ff21fb204fc1b72505001625f8005013e12ec19b815f097a314a002c33702be027c25f84bd000a125c424845108ae333a002c005030e057c424809f097e2fcc1608c32830f0cdc0af809f097e12f42298c2a800b0cdc0af809f000a17d435b84bf031e061c35884bd093612642288c5b070e2ae219bc15f000a0cdc1e381a9092e0eba0d4c3ab0a56136c26c81950df64e240d443af800a057c1e383c50756027c2fa86b7097e063c0c386b1075d0f1e002815f013e1adc25f84bb031e061c35883c7185a17d425184a50c26318a19bc15f013e00142fa86b7097e12ec0c781870d620cdc1e3851118c617cc2528613870e2aea2f9c09f16c914460af809f097e12ec63643c7897e027c25d815f23a2300c26c86fb18c1))) (q (q (ReplayFast.packedGroup 6 0x203493a85530aae208433986752305189625c84dd05fa167431288210ce619d41de859d10e21a1c437801f29ae204c41f81c3062649d42e585531a7921be17689748c4b007c4069237073a23021e7c9df05fa268418f8323097619dc1e78c93125220943cc886f12b64cec4e083cd0c4921be15889a08c4b0ebc462897a82470f3409143cf93be26841e78625198e21bc2ce859f1242110c3ab82ab12a521be4ef83cf0c4a21bc1de867709760bf44d0801f08861204265880d104218a443d855b119921ee00f8c8a90df331c17e89a1003e110c4a98629013a0e7445e46258cee12ec17e89a1063e0c841918443112e323431486251042203491183bd0faa224a312c59d0b3e224c1dd887a879f054433b82fd03820f0c6cd89a1003e558440687f70786070425d86870902294c23183cf12ae21bc3128629104216742cf89a70776248a312c01f2ac2204c41f880d07860c4c6a288210b92509c312857b1a7b155c8c14957803e558440c880d03820c7c1918d3d1a8a2084310843902321d4c05380a912ad35162ce859f12af254c1dd89569a7b007cab0880d0c5220842ce859f1a7a350e15587569a7b0c7c19083230faa248252fc9df05fa268418f83231a7a266c4cf8cff132e223c22184b9090219dc8f08a5f132934f66638d3d1325137618f83230c4e18a426e4d3d897e277c17e89a1003e0c7c191899b133e33fc4cb844309020ef433b899528a2297e99d880d14be253a69ad15f269134ce3159372934332a44d04d2f820635fa4c1c3bd1305246e17e8301123521d60d881b910e925fe18f83230c4e25fa695c2b7058611aa68dc1c124853446a108a9299270c7c19186270c52324a4dec4bd097626f24a9c31f0646254c99d89a6991b0c7c1918c8c999f08ec4ba49d78296497a4bfc629199d255e18f8323122e4cec49148cd863e0c8c47b933b11c113764de933b12ad007e225843b063e0c8c00f8433032e2334a4b86c109ba25fc22689d6938b1bec26e48bf87e6437200fc8cd0876112c22089c1003e4d4c4e2401f888222fc4668031063a007c191810f020a44dc7f28d0787da3f824e2c44d138926be37685ca925316742cf89af077624a2466c441119933ee05480a719f5233621d8d0712fe344468d844d1199346e226844b13ad344618f843b292e0c841918433033e1b2423e81651a22346c65484b09a0f112c4e0843b089a2714a218d06918b2314254899a919b233425289a09a534e3caa84d1b8876525c360831f064650d42194d11887625fc226844b13ae128c4d04d0d8c6e1982684c1b5028e05b2120c66d0dc61a4a05ec2410179336e99e9354927710cc360943491eb18dc14b44e5851e1ab43c3915119cd0ec63b783b087b312f425d83d886e308f44ba409b813613941b888f5117224ec285803109f60c7400f8323022a187408586a7200a3f8c1fa8ffc89cb026c27288f585ea142c27d861d06e300c400f837089cb026c285803109f6007c08a84e50c3a336a272c09b003e00c408a897b0d4e336a1b8c11319b5026e47a826b24620c7c82283212096413c1d188f51a0e02fc7b680430116026c393872f22c21ec427283709a0f486ca6348f59a12531c90d831d0642433c18f90cd198e341c47a4d09a98e08ec90d4d0787464342680c03b0a3e4f640f04cff8b3e167467dc91f0776264a67cc51d0b1e45ec4204cef8d921afc3304ced8de253b2674cf8b11e1339e29d94e099b70c741918fc921ca335680483fd2245333e4b2933b138d332e24e898e998f0c7c19094c8998b0c841918d88998710eca9b4cbf814e32ee0e080ca995b070499b84d092eb25d4654c31d06420e624f3c31f064231ea3abc2350ead251e0d8894713ce0e1a64fc499131d0e7618e832109520e7264dc6e501520f042ce855b24c5324e4ad933b138132464ca8a5d191f4cec4a74c8d91064cec44b4c8ba84a132a4efcc8b13ae1bac4ef4c8b8dca1b9c4e9475784661d5a4c7c3210646503a4c1c59d24e9202e5be92d3101525fe31a94968eaf08dc3ab497b863a0c841ca497982161814a3f48ed893631fa446c4570f9d1d5e1dd89791306167444683c101520c7418f921b0eae263c36f88ed0372033439c884326ba172a3abd21b111a23b44c183bb12f20f04054897b12fe00c4013802d003e1d5c251831d06463c5479683f51e6125ee645897b0382033439b881309024782645c321064619f423a849d12e9322624f8c7e877716d418f832101760eea476c88d00f623b2640c65925d531fe0ab931c98f716a41d94c7984aa026263bd437233603c408b4c738cda49c436e85fb0fee527a636c5ed07c531a62498ab098cf05445294c658c22198a630d0d1221e104c7f94b99836e121491f4277892206dc5cc409181220e42134c27704d1316e15a82a315f131662468b2e98ab0aec5724c538bca187261fd0091f6e09d47ed4c3d8de2199261bc467095d14b6308852c966b2cd41df8b48986b1bec91d4c33a07241641fe8fb6985b112c63b4ba1824e2e82615c6cf0d8619921c2c0b507092fd68749523207e144c81e4bf18c12183428744e98eb613a49d84bdf87861d1a5eec6fd0fbd2f66386867e8a93152431a83469793010c1934bc58c6e0a725d0c63508692d9605880ad07190f7e18f8343024e10d41ef850e8f9f1bd425184d8870b) (ReplayFast.packedGroup 6 0x5421d8c3b1088226920b7c123046e260446389e102de25b234bc1d907825434474927d114d19d611b84fb02e6143401780250a0a007422b867b09b20d7c24b834707d22f5a339c497072118be1aa83988c4b115c9a945af83b6076436086c3053a068c118450b804a00740414503824608cc4b882bd11dd13ee05d85b52aa913760cc81a1005e00740bf82ef022505464518881110a22640a88894876326e44a889a512d226a40a8c62f02a1048e091850b126105be33781450dc606d4549816f255e1e6c3ce8791108e0ec4167412389f6140c16e89190cde22b40a284dd123a1b8c09181b50b722a4c3d1879b0f3a1d2c3c88847059e124c6bb92af076345d41d892d68b4719bc95741238a16140c27d88ad1262048c0ed828b05ba24640a280f909ba24740da8493272113ee27d82ef1225048e28585af02460bbc45641238a1624c42fa84dd123a048c49286250b45048e26e891d1256142c49885f50dda048c48c866f09263442312c8610f4a2a4a2d7c50d09fa18722d1c48b0481142e1788503922613ee26e82b51239137626e8915055a234a26ec1db03b223d449782e50576244a091c1610245110e2d78230884b06f422584d2879f1a643558696878f06c49aa84910f2a526440a813b01350eee6268c4887071c6c6734371803e1be42b9907e8647194432b86d8864314cc28c82070ac50c7e319854e863b3f244858cc319a9061e2448493091e320a0b5c1b7036a06cc51f412383b61a0c169409d8c5e048a018c48f23d1007e18e83210732007a013d4e90179007e00f8ccf061633a200fd21b298e009c22b8455013a007c0b5803112ea0af447288f7120a436c1e388ab11fe31fc23f92248063009c31b850b0062140c185875729520b94133416b830e0c7c3ab897505ce05aa18fc2a9057a23820b5c09d1236009c22b8455003e21d40b582ad129625544418917116212f4090807b014e0514082874e82d721d448d801f11ca21e447b890511c2235445584bd0242029c0a2848f020a297438c88190e7a1d14266813f018e05aa0c3c18711ba0a8c4704187856e0ab449b409d813a0af418e8321073223c205ec6370535027616b897481371b84267402793420b044ba802713420b0c15d88e505aa2372016c3cd084a062492f4027934200b436e866f0a1613ec04e861505fa007c18f83230136009c47680bd132e17ec25d8187267626543139125079a0f1489187fb0f32135442684dd104a19344cf85970aa2174a0c3c0bd030e268205ec09b017a009e01389a1058622aa04dc9a11952026c18f83232676061e158894e82a3048c0af83c48137007c22c809a805b009c04e89a1063e0c8c468802d2676271c4d180bd13b6110c64489ce805b02744d1809d004e234401689db017b12944bd402d813a259401388d1005a26844bf82fd063e0c8425c86e702a2273c24080bd101a20842cb8187076626ea0c3c5a31a8624ca0a8c09d004e234463f849f134502f60de886a805b0c8419186690cee4ffc4e74027870602744d0802713b605149204027934202741b88383079e05140b282c7006200b418f832309820eec0a886e50dd2278c3ab897513ce25ec0e6849702c6273c3128303003e009c0168187023202f21ddc321064619a433b89cf092e11d20a8c9a105fa02741b88383079e25fc18f8321064619cc4dd83bb13ce38f449989e30faa26f44e7859f02a2271a339c9a1013a0dc41c183cf12fe19cc4f1897b092e273c33a8237126519d625f814505fa0c7c19185a301561af4412879910b6271c99d896503622972339c4bf13420bf404e837107060f3c4bf831f06461674412879912f6125c4e7885b0c4b271c99d82b112c90f3e190832308fe122424789cf079e276a1c1c49307050f3e98e8475032a0e7635f84de87070e0c1728854870726842fd809d0dba19bc349885f0e960514999894686e302741b8866f13450dc604e83710926268a1b8c09d13420c7c19189a30dba17ec349885710c246f43d28a930eae25d448f823b047a223c4cf88f119f633fc8d68c8f013a26844d189950dba17ec25e94b0813b26841b8809d04760afc4ba409d86e202744c7847f193e007c11d8f0686e30274191913d199622e404e8ccb198a06840a08c9f05fa268400f899b111e1b9c0db923719f620641b884b9063e0c8c90f8c9086e30c7c19083bf076a264a189c62702a3218c42d409d813a0544424885482a302742538313073a268423f83cf133e22e44f38993046e247c2d180ab06e2054433b84bb05fa0c7c19186e9036a0e0c4ca933b277a253a1c1c6e910b60e0c40043cf813a0c4c25388b9013a0e744d083cf0eae1b9423f831302a219dc25d82fd063e0c841918cff123e13743cc885b132a4cec3ea894f132606c49f644dd8dca0c7c1918cff104a189c3148c8f13290f3e23f92890f461d2c082924a873b02744cb8313863a0c842518394813b027418989a106e20afc47f431386260274654837113420c7c1918443132a4cec155894e862732a44cd409d93420c7c190832313be297c18989d3139a110c4e1933b12be02741558757125a168c3ea89b4813b0c7c191844313864cec4af862905fa007c04e839d11910c4e52f89df0d0e0bf44d0801f06260f3c43889cb09ba12e431289ab0776331c493889b0b3e07041e195610fba)) (q (ReplayFast.packedGroup 6 0x1872034c06d00d1232e2b8856b054d054e0a9817e919302e401948c7828e06dc52948c58786070492248c18782506238bc1d10e2d22f621e94f49177013c5aa45458a8a55620f9d16703e522e6a73815f08bd007e00f8bf081e7007c0794807803e201a0adc01f02b5054e00f81528cf3007c33c4567803e159a45bc01f2ae922be00f927e9143007cac345f1803e17c244dc01f1c9d225e00f93569103007c9a645b3803e16ca287c01f2471140e00f91d689fb007c8d142b9803e44fa157c01f228100ce00f8032854f007c28742a19ac611aa017c02f003a044a0f4c1e903b213f41509023054e08fc0b990210a06170c16189dc854f13f40f482a1058600940ec801d1142020c03d8eea854313f444082b905420abc153846b05ca261a440c4fd03d2076c0ec80bf047e05cc1088f7920ee41cc84d804104da147c8bb937727650ae60f48123043e00940ec801d0572226c13582e50106090c77d85b90a3e083c77e8ec92a96495a15cc4fd12c2225c17282b9126913f60f48123043e076c0ec88f5055a22bc27e8211117222047ba88b71ef122e6091821f03b6076483c909b116f09b449a857311670b9412148af8476225a27ec4fd112f0af44a644fd83b2076c0f490150a1a00bc27e801d05ca24d413782711f524ed4812488183d214340ed802f09fa076400e888104f609e4136907b276a3f02440c51f008224d492b82f105de0b9416e87610eba258c457894d12921cb441a8a930f361e449598dcb0246087c12185b922f90b3e1ba84fa83d307a415e823d059d07a6091821f11020b9412182f103d222cca2188b1112d22ce16182bd130d22c60ed81d911e922b6549814511571e8c3a58674913b16a42854881824607a444d8935113a2204159894d05d608f416b82ed115e25744a48963114706cc36f81450cde25e244fc491284d227644d812303d208ec4a682b31269226e0ec81db11ea34aa44cc20b205116be2d78398912f258c4ac8a671299225610b820b1b21224e2b9863508aa4a72448c1db03b22f12447c45906c51ba622586e8806306dc01848898b3e26ba3f8c5190fe1221622a956e91070a24929487b8cfa521243cc51918d5016e092805a90eb114c5eb46ef8dde551a1c2c5ad070900160028d3690e700146ff4871800a32da437c0051cd921ae0028e6690c700146be4861800a33d242ac0051ce520560028e428eaf001472e474f800a39da39ec0051c4d1c6e0028e628167007c10f812301651c460db923e8dd306c484246db8916520235ec1d70e211a6602093848ceb06c49454629881654a22d7c39f093e0e4227dc0b10ed90b3e0ed81d9055a0b0c4a688f5130d0a460028dc6847300146f2416f859a05bc1674219892e21220b7c21905210546104901c8247048c0b781510b5e08e431483bf10ed08e627d823911e60ef448345af82de048c2d7823510ed16be2d7816f024608cc47445af82a207040b7812309f61bbc33a928529e610ec2d788f28ceb08dc483462989f623ca2d7c7a1107e1e8c3e887390b3a469c71485cb00e20cc42a8836282a305bc0a8890082df048c11b816e8a171be4abc45058de6174a0b7c16f0a0a054409184fb133226441de899c8a0b048c11a802503b20074041950c8a07140c0ec95428a07076426ec20b0422406a0b7c123046605ba1d8d02d04de3eca0b7c3b102a2048c27d84dd02de227c4d989d11302231c1df848f250105be26e83b102a2048c27d816f113a2224281887282df0ec426e8151024613ec0ec816f12ee22dc4be83bf0b3a05ac24791e12856204c2a887370d3105be26e812309f61bb4aa88505117605bc23f8b328a0b0ec40a8812309f614144d68503891e140a282c6ed2aa21e8441f87a30e7206fc0ec83c10b3a469c949927d041a406a26ec3b102a2048c27d850d09fa00ac28482f505de13741c8839b08fe05f430e8505113e26cc4e88981077e4a02282c12309f6076c2828503111224e41e191c68a0b054409184fb03b626b449f8675113913761d882ef05ea054409184fb093e1374282897d135a22743768b332aa1141627e850d0c3a142c451898d0a0a26e2285c48d0a06222449c83c30c0a4452282cb332509140e5dc9281077a224226ec151024613ec44f89b313a226044f083bf085f123494043b1846a048a17fc491250105be0a8812309f622ec46188c7077a4a020a8c123046a05440ec81230d8608c4281816f094a13720b7c1db02a21afc0ec81230d8608c40d082d30b5e1bec38186f50db608dc27d842f076205bc45d88c7119e22dc45388b3119622bc25f859d07820bec2ad862882df05bc4c6890f057e27920b7c50509fa048c28182370aea13ec249816f0a1625dc4748987129a259c25f859d0782156c17f86298c5219bc8b2450b892606cc0ec92890f461e7439c88470a1626dc48483c10d33542c8d3450b83b252242fd88e32132090424b896a8763227c444887311462284442928909264aaca444151824608cc0a881230a06142c1d8845703b23be434bc8e90582242233ac3c1238d0ec627d850d005e009428284d922d60d8c24b819703320d1c1f495550d9e10d20a8c50302461abc27d850d03b600bc0ec85510cea0d641aa834b0f9e474426c916b08fe125c0ca819703320fa4aaa92bb0866165c36582d302de0ec434b88950882) (q (ReplayFast.packedGroup 6 0xc5c1d1808b28364f749fb8d5b1bea0d6448c87c7007e075c664801500ba0daa1ddc31503560eeca0d83590816355a1ddc389062a067425b82f30726069c7458e4519fa08846c24389862a113c1e88e791cca0eec1c48e5e889f1b3418a43bb87a20fc473c43898356506c1ab8d3908163992179c31503560d6436283d10da21b3432e81a719920e241dd8e790c8a11ac0ce84b70982130c25582f309590eee1c4831503560d6436283d10da21b3432e86d50ba6332426084c7089e170c76186450775113e1c4831503560d6436283d10da21b3432e86d50ba61304262844e87130c5436681ab06b2332427186d50d8a174c1a683d10986131c3ff8ea51c6239fc74f8e65062e175c2e18a551c960e246e785770b811b361ab81aa8bab4e0c6eb43159c0206ac2ea8e0b06a20c541e88e21120a370470c857d06b6332427185c18b8220c46d145d5924e0f461e88ceb07a217544948d2c8bab0f442ea813b1c1517561e886cd12360f5c01f85d48d9b02246e045d5a82e0f4470380dd03560d446fc891b0f16017466481d306361c1c3ac88791ad90f460ce84b7282e06ac1ab834d009a14ac197835919921e2c69884e303a617541eb803f122e1b347188e9f1c96399402e857b0a26022c1d183d0922f06ac03894291c8a397c7458dab074651043db46cd8356067425b8359282e0d5c1a6804d0a560cbc6648d310baa04ec1eb45d5898a131c6818d1319e633dc67e8d7319e106ae36685d5195e06ac64e45d58d9a175466086c50982131436889170d9a1754660941707de32f20d5c6cd0356069c0ce8935096d2456108939e8bab484c0ce84b70baa30ec49c45d58d9a1b143688cd10cbe0d5465785d52836104c65045d58baa1b360d5820f034e4f0c366803b125a388429181e30ec21cb449b8cea8d9b1b34496813706aa2452366c1ab041e069c0ce84b70d9a04f49e18e0b072624fa366c19d096e130426184ad0d9a06740be84b6925b24a4496493f834e24fa496c13d0356069c0ce84b7125a26c41c98939127f3a7c7258d030442399249cc1ab034e246c9098cc90f16355c32184e3123924b60d5820f034e4f0c09b8d2c8357329c0d5813d1b1506ae65381372426347449581ab199219641aa892c8357154407c81aa926f37048ed8e00926b50bc65a8ccd044232e2499c75b0e1a4da2498c147173124be27c857492573614a0d8d1c924f262c4938e211ab60fbca0d8e8e924f262c20383f11cde34b2491c03b273d1b3609e86cc923f0efc58b45d599a232f41fd8cae8a772bcc11b922c862b0c5418b8df884df15cc72941ab87ae33720d3c26b033a12dc0d392530ba9069e137878b12361b440d381ab0532179c1358923033a1a9c25b41ab84de1e2c494853b24ca247c0d58d46923f09e409d8d8a8a77348413c8d5e84df09ac0ce84b70a761754353826f04f209b46ab8d270a4e50b2137c53b123e067425b85d50d4e09ac68e826f1ace179c491c6c50da218640368664923f067425b85d50d4e505c1358f4b0cb2355c13c826f1b0a359c2f3861d0a56293a2eac5d51b4209f468e45d584f209ec6ad453b8da2069c0f3829b03a609ac0ce84b70d8a1304261941b1252248c493892b0cbe0d3c1aa892f04f63a3c6fa8e411c420c6c074853b0a4a05f413284af1d8617546ee8687123d24be494941b1b0a24b66d083fb1ad924ae90989278da224a436289270cc213042628e529253067461d84b6924f3a9413d8d8a924b0a3c356492384e209b46d045418a820d1a490c2d305ed1c3e063870e923f15f48c148bd846e07ea366ccc1026e351a0d5c13d1941067636688bd033a0fe41f681ab123e0d549d48d46923f1b340ce83f9117a4ea46ab41ab833a0fd41fc86cd117a4ea4696419d8d9a505c45e819d1c0e103c0d5419d8d9a505c45e819d03574ea469f419d8d9a22f4a0b8dad06ae32f472f8cfd035613040ce84c302d2031c06a89f5090227ca366c6c50d9a11fc35488bd0982130c0c3891f0902121c565491f898613040c38ac7091a2b1248ec0452a31246e32c92129233131426180d701ba0f9474749178cc2394a48ac6c50982131436883d70cbe394c52848bd85de0bd448a8487117a13045dd82eb0982308c1598b4c922b22f426084c305de0bac5d78c1705662d0245ec4c3091a120448a88bd05ea0bac60e4915898a130c17a8c74917b0bd424088bd122e08fc48a49178902130c2638917077e36da48bc48d14c5245626184c7091a32141de8c6292271adc5fe82bb16fd242e4858c41090e312a485c48d09023112484c48509223112483c48f09022aba482c5d70bb2381c9ee8de291ff112491b48f7894a4d4a479c60509261a4a24cc49924f1225636786c30b6216b4478866090bb463444a402d90be1e6442e87ef005923c6308860b054d2396225844d1695238e2229430919f03a41438112914f4dcc10a8d3490ef07a443b88d905de0bc417282dd114e243c47488ad11c521de43b823d056a233a468c67d27f9228e393937a90ef0aec0f481db03b221dc47a890890ef2394091821f048621dc0f482ed05d6241c48788a311a123960f488e5053e23a416b88e291db18d433048e583d2237a470c6fb0d5d237680291371fc9235637585ca91a7029c46248d183d2229a43bc1e910ed233e0f488e8919b1c0c357406d8a4e) (ReplayFast.packedGroup 6 0xf5a668d2312261333e00d9216999b534401f8f6c9247205c8ab8d5c862b144c18a48c78426248a242c485118d00b6243802c9997147c9f54cc9836e467a24cc6f5093123fe37388fe97170f045c54cc788ce0e4c27b838f005213e41f443d783ce0f5a662c1b31a510e1e0d8838689e315f467c424b89e2092a046c1d5011915fe18c857e9103528c4404cc3a5f22ca248ec533123933065fe85fb17fd32f61618a428ce719cc1cc49f393e60e6265cc2a315f532de15b8b86996b32bc5c382b7163932be15a82bd15dd328614c94a305712f866508be0939b27340ec829493470fe44d190e099530f1c5384ca7858229b2650c2bd058630825f0cb1d05822d2a457d4a3115d265e5f0899681e303c40d64c9fa8064b348bf4c9d94d60ad45364c938df2197a155cb0715ee0aac5884c91855e10d2647c48d17fd268687389a1248e1ffa55bc48d091e2ada646c6351879267e4cf836a991724640fe44ab8ade0a9a234c469095532262e092ea990b15341b04c83838a03524dec6c9137931fe10b82090406328a63aceff04063bba635d4e90529175602085d498c74e1c8bb4c57841e080c7814c538b4a169c478946a989b4d6c1f382d29893079c0fd83d7842e0f5a620c359073d255e0fe802112ad30fe0e580d492fb0d0c1a2897c9877056c23b4bf1a5ca11625edc19f01260ae25ebc2d3095d2f461f3831c8b1b163464c478381561e0a5e5cb23055a2f425e2ca6522852e6628b93c90ab92d0658e82a915fd01a653291bb239e01a2599c48f091a29f2483c907188212245584b0588760d8a563cb5305822c8a557c021068d011e0238f4e9557082c108901694c7080c84e4a5f8d8e1b5c2e94a5589022b1a528c6c12821293e59b82c1162d27fe27a85010c2927ce1c8846f073d279e78e8f4d07f63cf24f2c525040a47121e4c3a3079233949d149e385860af455349e18552237a261c307054e18fc26194a893bf3d14107906493bb412c7b6904513b70e8c9fb8ce50791274e59494f5162927465bf94f51729273e83182151de925a65828b2305562d4a4b3c48312cd254e4b4895304f63fea4e6c63f0531272e15882bb16e10f7e93083df0bdd271e586866f1699270e29085252a0a41c24e0c6d3034a10da4dec585100d26e636489b893771244a6c49b98b0a18fa169c68327dd05660ac81ad01da0b4a034c069068d26de2f09206936b0de43b649b3923207e2352c69f0d4926c6a2a83e2935f1b241688298935b0d841b28455299526ae3788502923f247c50149a9855227fa4d3c2a9160926961eb81fe9347103c3ff49a18ffe104c873499f955618f4153499d85622dc2496cc3f125a40bc833499b877e2fca4ccc44b0882303a4cbcbcb056230824cac481091a30724c9c01f28d5264618485452381263e88d8647222d26368fd8ec502763b424c5c3fd08263e6a4c3c4b7240d26067a88f6107f63d62352c6a506d525fe25a8c37073118fe31f863b054d25f6079897b82b611ea2c1c58306d525de8a7866292eb0e241454971916e197a17cc6470a2a0be24b6c1371f9d25ae36486bf0cbd25a64a98fb292cb03a40194421902220343f787f70842108c359896492cf19b404d8811101a1fbc3fb842312cb062423149638a56314a4b0c105021227aa4afc95f1ee6144c7b8495f8a32147c7d3495da4024eca4adcf69204e00fc9d949598342068c07b495781e624fa4aac15b08f1254e13c827d20ad254660482a917b5253e8c98590929b147c291901092970104a0149498da61b1c33049478af61a02132c4c304c924fe2c18390927303cc23d4937912e00cc1f5893582b60df4049492d987e09fc13990c4925709e41368fd6925304ec7ef4927912e0352492c807291906ae24981aa879f17ec24983ce816702cc118491b84e2249248cc06b00ce06b2387c03d0e1d245e28a9148920b00a40894879a5aa179422a861a824f10d4093811289c7012c27147ff8ffe21e4801840d1fc121e61fa83f71fd11ffea7d900a8f170a0c92944db8cde136a36cc38d0716160c23c46d58c6a115433246d1970e0b6c5bc46cd8d9a04f409d8ed68d9b542477a419d8a3e077a034c19d00d11b160ce92f28a8b06742a24323833a0c8a2cac19d0b2906160ce818481bf067406f45eb833a53f22f4c19d230917860ce85e88b8306742f04503833a5612271c19d22d102be0ce80ae898f067490844c5833a47b2261c19d0bd513060ce9340896f06749a3444f833a480a117c19d045d0f5e0ce920a87a3067428143bb833a45ba1c4c19d22b50dae0ce86d8835b06740d641ab8dba521a0d3c44b2a6106760ce81ab071106760ce85250776010c0d3943e83570dac1dd83d706b606aa1ddc36b033a0c940d38cd72836507c6878d031a32484c48d864319921e2c271951f19b90e261b5819d12560fbc6c5436b833a0ff40ce80470712477c3d8876306d6069c1dd8d1924ae36821ddc19d008e0e248ef87b10ec6069ca0b8cfd24ae36121c4c36b1d86505c745436b8826067218ac5c322f90bce2258baa833b113c18a819d096e0bcc1c9836b127e362a1b5c36b07e20dac1c48315033a12dc179839303560d341e886d50d8a13142638e411d86396c20f83a306b233242e985c318ad0dae1c48315033a12dc179839303560d341e883bb1c823b0c68c8e5b1d1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x372c0948dc71b721be4092465f95fe0a8c5774129847a1f62092c8f5017a18dc09481250cbe50dc16885030b5226b26e7d1f10c39373634e8322932708fc43b85a50b4e264a5e1c2bd055a2f0a6e5cdc71b72372611f887718a632924d4c9a91405371e2b98db89b83070404d4dbf9dc6104c7a341f383e60ce254cca99152e0ac45534dbda2f60c9a5edc1a317b536e60b1823d08b24f6c427484b9096193263ad1cd18e935c622594fe960708dc2a6416386ca15cc0b149b991ea1f621e4c23703f9058e0b186ff046e08f491d83c9022226e4027810f00462bcc02d884e937308dc11e8163109e1bfc1e4916b032e13646c5878b05290f260b186ff22d6066c0cb84d90b9e08f411b823f10ee16e4581852906963154427826b292604d44dc854303fa130c00b80230aee1ecc19789b71ae236e41e49135197a356a1e4cf9f221a3d1406383c89b73357c15e8ae09373213c294887705364a541c989b8997b147c9ec9176960708dc6c5823d02c608dc42781350dfe45ac0cb829517a2058c11e8c55109e1bfc8b5819729260cb43e7929495c311342208b3e8bc317841f149db8b820cb24a7c2bd1979247e5818ae091c7147c4a781e08fb32da462d936e82c715a42b9856f0b9e174411e8237047e21dc4718be1109e04d426181631ca6276c6dc929506ee0dec48f910909021f645a2491f9b3e247c1df82c1166d276e11e857313b6369e1c9929493b711fc11b85d10b9e15a411f88770ade15cc11e884f098615dc62a826b069616e44ed910d276e413a4edc5cf076608f411f8da682c708dc2e885cf0ad215bc2b9823d109e04d413789db1b7208dc11f8877047a213c261830718aa4a541bd815103fa0bbc16e8023039e058a6dcc573047a36de1cd929493b7238c11b8573047a213c09a826f0ade276c1c98db693b708dc2b9823d109e04d413789db1e5e083c82749db8b9e238c1a583b30ae608f45f089db077e277e15e89dd858630224edc8e3047a15cc11b884f026a09bc1a585b913b50f2687f90af079243e24edc9df13ba083c7918ed113b63ca26dbc7b3002e2bcc0a84a5b889a11aa471c573047a4a541cf823706be15342b485730ade173c2e8823d047e21dc23f8be1109e315409a84c304d60e641bb88e31ca6369c46048e3847a213c11b813517c208fc0a8950d11c6296a5e5c2891e95269e5e582bd134d322e1eb8c8a9b6b1bfc2d54db3851218626d8c70123a536be6158ca49b5b1a9c25a4dab8afa1a026d3d225123d36961b584c70b6d18b63168cc8932349444c884428e3f3cbc827871f2111368e1dc80b915e5368631f829a996f16d46d049cf939e084465b4da1817608c26cfca0f0582280a48cc647118d058e010816312311f6e00b87da9b33082477b82031e0908261078209203d364e29385749b1f358c6c34d8b8a9a0d7a64dc07b0372326a65bc20f1e852c0e15d8b0296d30adc15e82ad16d1315e6578cb682a3315c0a844fb913613ea6c4c91915e5361e89d94132ab935fe32a864f1afd36160828930886745cc89d84310866152ca094d7f87a21704036412b826a07e42a681fb025640aa6bec59f24e905460a88ef49aef03b41334d0791360eca52acb4b0786283a46ec187091a295245fcfe3207209cc85a4405a26e22fc2028d06917f44dc45f88dc9a4f4d6c6934d75873e0e64236893e9ae7309c2418c189ae31f3c1964d6d8ba6474ca5a4d6ba26254426b4ca3707822fca668ccd12a21359e869923120a1358e22a92149abf11042268c129ab741647db83ff20cd356622a955c9aaf48c482683fb20ad35567e28ff7040e3eca29cc5390ba52f5e5eb82f69a9f19b42424d4ba08240e41f890369873112c2208c38923b3f8c840891d21c53526071804119a5351e19f8377054d238e1df88e29a8b080ca7c4d4382b611f269fcb4128160ef457e4d3d8d9e26e2570c46b058611ac078c2b115c103b607680f09a7345cc1a8933a9347169c2a749a18da61b1c33247ff93421ffc20889a28fbf1bec3ef4d378da61b1c32f4c5b856e316a69ac51925860782696c2b71a5934c695a850703d934b615e8b7e9a5316041c74b039a560a8c5814d27a41a0bda36dd4dd0db53486378865e9a3b007c2574d19896a0f9c23c4d13842253e2623c66307ba311a688c61d0b0752bc2e045818b02160a525c9fd15e20f0c5774a4994962922687c93f23aa140a681c89b0f690f9623383e492bb15f44ae4c31a1b253e482b4a4ba37e292c1df8c3099ff2c9459583c11409289e5c78b97077a2e5250fca272b12287c1de8a2486430c8428c940899fb2bbc57483bd15e1315669586b718aa2c8259ac69d1669269628189a499f70f9418e42f388820bca36dc1030db533e65cb8a1d07862e52617c049185d33de4e0899e934f269c5e54cf58c6e2202679c45922f2093c99d44ebaa560b0c2754cf191e20f72675c3bb125e0cb2674c2bd1851311e1a987b49333266415e81a6985b110461640478086011a617c041008a3d42524ca49185e0f046234b358d921afc32e46738ce60e7a497c501125d2bf657e82a9162d2b2628c941c957f02f4503d1a11e1127de55f89f7077e2b22460d0d12462413a2d0ca07166a281c46085a099cb226c1dc4cdd965628141e18b2899af010c6ec469583620414249869499ab125c26a86858d0a) (ReplayFast.packedGroup 6 0x10c629e846d047e24bc10e839100520fa411f821d02e605f41ac8431100e149c18e446d86b20e641bd846d188212742d6853d047e08d4a9d8ceb1882119c0be8359063911b6620835908da0e62036c23b02fa16b429e835901a60344177806d046a2ef2036c23f046a0bd416f806d111235dc47dc9b918a9222611f8501125e18c43ec93db17a252a22f8c3dd293516b60be83590d8e4d442f882ef1382003c729800f00261b4c676839f12fe34ea0bec35902fa1b1c1ad800f13824d4472985ad129105f606980d1071205f402584e385de043a0bec35901a603442f884e302fa0e7a2f8c303060e1f622d6c883073d14f6068823f26860ee4a75922b177a1b3c361853d0b5a0d6c04093510be2149ca4d88890bea23c467681e9120223ec9df890e91131b3c4578888808f30bc02345f1a6862ef406883b90d9e020445780d300fe17c41ad86d7047e311c0b9803307120a2c48f4e43969a2c3453b8cdb99b62a4a444c23b0fb12116444884525092be615482b516d502d60d080b4935b26b457c45d5a25641842ea8f9c9c0355147214dff9bfe380270ad4cd08b1352e29981f48c2f45b42b14583925e4baa036c61700da19542c1417b9c2a05ec6a54e4d97a20a2a725c4af126a12d261ec663187a187270ace151a95375e1f88f169b97375c1078dca9c77147c71d4e4981160dca4e1cfcb21220ff484148dd9386472a0c3c18711b9391e77382131f79391624787109c87530c5514e41971248945db492b933e10e21d8c92b076138fe10190828123349c0484e3b9c7641b428d906e9c77146428a851320e138e68348203212d38de2dd944481ef06ec0dc8a3e816b068c07b80b49b172ef46c54e358dc2134a6f4ca3d147e120c52249bb937652fa6f3c33d1a0d323e6f493d70786379a132cc8f17f1098613082649c6727f457483bf15dd04360ba810c9c633e8c76982131edd33de00b80231bc531a665086c91a8517b64cf85ed19ed2cce5998c69169934ee20483ef1a7527d64fa955c9c5f0f5c10048cb8c16232a715c64b25f538661f78fb48a9f1b042a7468f8dba1a3a706ce0d170d317e0898b551c3115062a0835e9793317c5e44e278416414a70fc6fb08ae1992682c2bd2a65085610a8f3304223bc210ac215041e414a4accd051e92084477b40b3846225640594dd588ae4d62625c23715950cfe19f8ce495970d842a6812492a337545dd8487175d14468788f3120a2144488849179c3e2542484c20b122d18f64848c4a880b10ec20240b981724bc21a1c63d068514e637d853892cb076c4b2416f8d6605ba1efc4f907bd26f636789bc92af07644ab48dd91ba2b2a711c9e91d32282a710cde31369387e16095009bc70d046fd49f7a1a64f0c82849f5833e068c6f149f193ee27d41e189f713e227d270ecf5d1f4a0ffc7cc4e1981ca10e270bcbdb0531385620395249c2304ec09e8ede922f191c48b463b8a0218eca544e0fa65e0a624cfc6c1133d317e0218c5e9c1b070450d4c85990a3be2705c35d06ca019491446498c92536a704cadd05822b42324c6490c9644626ebcdd71e3535a67ad8fa107fe3e5a625d4b718950d0e1a18430986b115c61a45b19ad22fea0aac33f0b620eca049c1550125381ea6a8a369bff37fc20883f71fe137b61db854d1bd9381644d876c927724ec2184e039c0600fc0228f689c073ecc0208f569c0337fc88183ff1fe937fe7fd910707f24452622c489188937f6802912d07fe4472093c639024d113e0bc8175089d17b62f684309bf702d41dc4261860a09826fcc15b18b126d601980b5136937a66f48a409bef176413a8cdf03bd33ee00d804b19f537d60cc916a9bd337a451f4df39e8e0fec79c4df1951e27ac1e18a9082ef05dc3ed4ded876a0ecc05c95209bd30ef41e18a389bcf0f0460248c98b3e20922dbc5b706d502d605a88c88a9f1b0c2a749f1877a27c256ac59f0b3a2b520bdd05907f6419a0bbc17b02ee06b2482c019120916de1eb85b69bcb55348bb4de381260aba6f0c0c71945377e5fc848117ed31b633e8c6c9bbb0f0460546858d0a07f26e5cddd1b96560c8204ddda0d6416c81d4dd9834633926ebcf3f1e2e0fdc78f4dd5890212345da4dd18ab646ba565cacb090e2b126e5c40d07ea417a38bc0890e2d371e0218f6893eb27dc4fa83c11579267e36486cf0da6267a6ded343227632da6dccec7042a3dc26cfc46b05822e026abcdbd0b1d3416107821520d1334657294f515dd31d687590df20020fec7f34c5981e611f23ebc1eb0fae11aa4c5cc59165126064c0898b1f023e12634c49314ed2f0658a8b29249a29ba55fcb2f092629ba55bca93162d2abe522849113d9279e55b8c6918951b9e373864c935b2f0458c494f81d217a2420c23d252914e631a943c8987006c4db4125824a058c22b84c302c6049437f845106c2174c8e9823d0a724a542d28840870b0e145574841804219ca3d7c197157d130e2b9823d252a08f442781250dfe173c0b193db0ade08fc43b8569046e130c2bb8c5500b60c1c4db8129069e0a3413585b925ca538c4ed88410f5e279c0638d5721ad1ebea82858f106220dc41c914b0f5e1d8c92b8cd1021e00d41938c75202e339c819484190823bec7c194f91ee52106a82858f106e1ebc4208d05197921067b188411d8d04a64a78d9e824b)) (q (ReplayFast.packedGroup 6 0x1fc06880d30126054c0ae82fd03ce056462a823f09d6213c9d2825b16421b9411a82591c122eb42a684f509fe152c19f8881162e02ac933877d0fde0c7c58c84470c4e04849a78783079619a433786770b6e2c8c58d82f50dea056c08b8a6d17c211fc050431f90ca0f6a12dc1bb058208fc04984eb0dda03440a981e702b23154427823504b238245d684f5067e2cdc93391bd0f360c320aec25b02ba2c44189c2c1160d096e12d815d85ba31520a9c09318aa0b740ae815304b70af41618bec82a70574161815d02a6024c67482350126096c5af808100fe056406883130e8a315413281450ce90c4e11f84eb0b3e213c9ed8c13097a1b7c62a805b00661e449b28621052e09148d48c1b126a4a52132c2ef154d096e15e815d8126315416e815302ba2d4c5888235164208fc27586df03760c343cd884f27b62cfc25e8c551c12167c9b28621052e091466d82ef14f505760408093109e315402d807f02b200cc0a993db047e13ac06886e505822c6459184bd0c4e08d416e8e09160e0c042cf866f104a1fcc9a7842702ba0cc447588e7109e0a342c48587252a48ac58b87830666339c8a88935103a0f4c58d415d8cde1b949b2883d10ae1714323869082b307a434b41538126044e1788c5481bf0bf41894093812607640ed81e911d223d44f0409382260bbc06f802b0126198c089860b05e226848fa80d3010201fc33d80d1095e12d40a9834d0726350c4fa898682a7268417884af02b606b425a8c2b0c3e11fc8fa8e4b00660abc67a815913320bc44d394bd04d6198c2fa823f08da34fc46040df812600ac0898235010201fc33d82ef01be0d741cf854d0a7a42545e040df8102024c0158c2b01a20d341dc80d300fe268411a867b02a612dc06f8ba103f208fc05f8999212a34fca9e41538102024c015811318ca1ecc1cd807f0cf60bbc331860b05e209ac05f8033010a0df41bf83e9054e0d0c0c389990ba9044e04980d3010201fc06887d901be00cc12d811302a600ac61582650cc614ac8fa87d913560bdc0ae8dce84b700ac04991f518561f64040807f01a6034406f89ab046a18dc331867b006610ac16f8e4a8127034c040807f0cf60344015835708aa096c13287d901be00cc0898637046a02fc18f8e4b02ca0b7c04983e5085635ac63a898104222b22215c833286e52a218fc6a71a4109961cf806c84b711541ab83510876034c11a808100fe19ec068802b05e20b74177852d04ca11fc25a8e4b095e0e640198cf506f610ac0fc89a7063e0a9c478825b1a6e25d218fd4bd047e153c18f89710b2e17d42368b4128164894375931f160e1acca50446d97860af4337931f2a650996135839f1782281c12c8ce508da359c15e826484b3096431d4d3b88da54ba686c6fd1a190c4e33b84bb0625173609081b10912208c08285cc99bf47d461589a48987130c3d94c4181d2076c49381790f892f6e5ed8d3d053513b6020827b0422247c27692909267148c01d827b041e078a102d031188224cc83d8205218e14cc81882070a32430c86485c31d7131060208f7c93cb031c4f24205926641ec6208f1300ae40c4102803b19be01f4333875b2192529c7be4cdf98823c4c66f90c298833104499907b2062080ca7c90309a3b04249e14cdf818e3df2623c0592b2124ce6238f131efa24cc68e90c6926740c46238f13126633843ac90c90ede337c7be4c47a19224cc11a8063213e087c041903100963df47ee827923b124ce69d90c71266311c86449339a76431c81882110a3215347be90b912664e9a62fc519042624cc670488f98be223a6cdc6371a4134ee7be8bbd1e26347681890c90a3e34745798053041e430c696c0c723313476864821f213e47dc8614ced8e5a4622675c5cf1bf5337e10f92d7213d311e2e190c298830d6485b45618a261584951917c84ef19bc13b44fd86d60c8c97784fc96ef563c9fc49c1824a090a4dccb8716ee38345c28d9b1705131e350869b0c1e131c2ba4949aa2e35ac1028fc6927f25ac354493780824e2c9d3491f8a4609ec66f81e2921f550471c49019202102470c4901a06e0fcc7d648898b86355a403d1a526b64cb23dfc8070f7d208e0a3926e8ff304447f947bf88a20cf43df8df507711fb6aae81970ea90636313866d079a4d3c3f687ef0ff2208c0c6925e900f0cf436186cf08a250e2352c66d25c50e5e1ba83972622055419480f28b5b16b437594668b5b2d243728b4a8a8315041b2402b86a600aa218c895077100ae015843104764a52236c23f057a52e2218c02b08da18dc218446d846a2ef41ad846d00560d6433086fd140e01b409a829705063932236c2350a4e00ac11f846d252a1e4c2ba82e913fd14f65038135187111b6327802b177a08ec503806d050a0a5a218c23b140d0cb6a5182970bce0a9a0f7c5811b4905f611d884e81df08ec036cd2d162a0ad4573402b86b60d641cc853d08da01fc0158081188205f41ac823f01de01b4497821d072200a449b81ef065a0c720f7c6a7063901b629e846d0056310403685ad01a608fc3aa85710ad607bc1bf88b71a3a15c435241ef81a614f4236807f005602042d6817d06b203448ea893f00660eec25b831c81df11b4620806d0b5a034c218875501dd00ae284802b072103be2b8955d031e03bc0f78635047e1a9625785f10d49) (ReplayFast.packedGroup 6 0x136422885c518da1aa22e2c4a70222128c6ff92e9032a045c37a84d906ae1754228888d253651c4a6e82e10c3e1714063894e8b8b04442e2861f0baa045c6ff80c712c20284300827513f228d49868a60859b051416645d5a3d602842ea8ee4927f14ac17885290dea128c49f947118a925d62158dfd01420fdc7fe494f92c228845118e5713d513f655584fc91932324101821121152326713901a90bb2174101821121352176836820b20450cfea388618801f003c19f444f801e113a261c00f0985131e00784c6904b003c66f4177801e05da3f9c00f129d1f160078dcc8bc3003c2f04729801e276a387c00f19151b5e00787f28da7003c4db46c7801e35da362c00f1a5103b600780ec8b03003c2c04689801e2692333c00f1365196e00786c48a8b003c2a24323801e0c8a2cac00f0b29061600781848bd7003c2f545e9801e17a22e0c00f0b81185e0078eec8bb7003c6e140af801e02ba262c00f0989130600784c087a3003c1e843bb801e0eea1c4c00f07110dae007836a835b003c0d6458d84565452290c3c329e914461ba849f07350a1e14387c48a1b12440db92b923724af21c1c27b01410dfe2a695210f6907be007865b03dd0c7e11f8d3a86133844a604307a22a14443239110860b01ec58a41b1837a06c4558430395f21a22139c165022204143bd86190141097600d825d194109be0078d1084a7351c7024251880e1024050424d8b524d0c6d14217801e3222106c68d27d507d629487b283e3013c1cf41a580fe53a20cdc3011191004e299820c801f004c36b86c7001e0d2c1a693d4801f1b5c00986c703e2003c1aa93d4801f07c40cd81a50da6003c21b836304de4f4a0f8c01306b2297c03f93de83371b1c009819b22d60d5436b85d306ae4f4a01ec3931049004e182803d1a160c1401e8d91002607c46a693e11bd6217413693c283e3004c021803d060a364464a82171d6a0c7c2098ebb27ca37ac13980db27ce32f420792910eb21b7c3c2825310ba47cc147885703e20944126859f0bb64d9201ec30510ba085c0098307060648d49d28c5b0fb234dc0fa80432a3600f4651801304d607d402182170a6638ac0078517050a35941478351070635ba0fac2170a66004c9f1858d19b201243d387591a2a338c8a5828f03e900f61828217007a4f8c2c68d0b1a2a0be4671403d861202fc0098305007a0dfa184c07106110dfe1bf8216807b085c42e8013060e0c0c91a803c8613085c0f383090606270201ec057007a145c299861686ff36444f28e6a860b0c140098d45042d0c16182801319b2010c18483030056090c2dc850c860b31fc4ba801319b226046518d61060a0224290870f1af50c160218217060a328c6b08d9d00ae02249d98d950e4e1ca46b2866706fe04f46238d81001e35bc4c3c5e526d525d600982171932011c4ba93df0b7226644d08987133e348a4d0c013042e354c4cfc2031a39261e4c382169333004c286cd611b2e15f428649878afa080c34049819bc235ea4bac02b237525c69ca8d888d371a6c35083d6929b10a49e8493580c624ae03f9228920311541b145ab8df216aa444c99f192118a6146913a885710ac314841107f2448a041c07f010514f62a68af306c100e629e8fb300723bc2440c59f044d2196983828083eb334c00681f4904b331c3d98019003634c2411c285286d0f7e28383de86ff0c6c1bf477d8912208a012c0250ef9026e246809a819f019c0674047864a011a07bc1bd01ed207603f8c828fe7149c6bf4783a946385a286c51d1aad0f7e28683de8efb005c6f147658a4637da34bd4cf1be51a4622a8d8e8d17128c66a467b8cda120c22f415f88c6057c9a7409b837a112c04d4669809e451a30fce1d0c3e02841fc8f9a8c3f0fdc2088f588bab0fdc77045c5aa4e17147df83f920bd17161fb84111f6916de1de8bc68a9f03348d888d48a7b00ec0228ede8a5b1bf412144fd9c7e40f2236c46d0dda1b8c627446d97f61b7c5ff442b8c5237f2050cffb1f7e10ac77480a109fa3fa2215d01101423fa428e842b201e3efc024846d111113f610794f88427452c15893228143084c050842b1dd20d2c7f680591ff63efc4a68d2d1ec1084e050842b09f902867b090111ff6403c1098ee91f7e0d5c804834d01423fb2236c57d1fa5084e808900f1ec23efc1098ce10eb61c342368ffa89fb3ba41078fbe81430cc421d855101420d8c7e684b780fe0134910446d8a32170c223d15d0d0110ae7df83591fd20d4c7f6852500920c9c3d487b10f5a1c243978835202210ac7e6833920223fa42928ffb1ec23f4c8be83c1015510ae1ac8fe90092149419387a90ede2ef410f8fd325ae3d82213c26d04090fa6229955c87a706840cc817e855f0abc495437f83ae4f2a1a1cca714f50cfe36086c90d9e13f2199c68719950c7e6e98eb4841b08343b2932284cb2404619425b840608444e14207920209e41368fd507de3f620aed17f01164df20a9c20b04224062086c0e70219034e1418c4081a30a3c34540ab80824eca050c2072759024e020820706410206082810914d501fe11d80d300fe020404993a5109e31540a981e702ba028406882c30156277c11a8b5f175a1534933854b0f02220418f8c13024209940acc1b12735034615e80a08157034403f81532a3a15941dc40a18102))) (q (q (ReplayFast.packedGroup 6 0x341c1da85e50bce02d23a9c04d01051d4608289f08e9f0ddc683405f80be020a006c78522960a3c1058a47001a352a39ec2850bce098c30e470b806e1c1c393870a8d371a6c4ff4601817a1f622f4c61928fa02820d6c54303b21b5c300417582ea05e40d6445388a623da2d9c5b318a90b461b582d10bd11c6e79583a31e491c661488800884f09ec213454f8382153a389c0a7019a49ac96346a3873206c20f5c26b0c3207ac08880a083ff193c2c081fe8017031c28f93a723321d840058cec8cd30aec604461b877e245a2f6d101221e0ffc7f945e385de15cc11e8c548bbf34145a045b39b361f622c5c12128b5143e2498c508837051c0a28bf717ca095416941b1883616cc55a85e3156606c4287858a8363177c26481b10bda16cc53785e315661baca29823b046627bc95b8a828bdb112c2ef45e3847a16ca2efcab5156227642d9ca9b057a29ba2c5c23b13dd143e1e189d9156108be105902482ef14042f1822f0401045e23c8117106603ca02fc05f00c205da1c1c2a915ed09f61c18fb904fa41aa0c7c18f0bca515a273c23f10ee26d225fc26d09c912f628385ec89773cdc3468f34870709e41c143b384da139c0ce4217842e1862133d1b70765098e14282ed00da098c353839e84c70a1435385e703b614ac170826704c631dc00d80290c36453c25d839a83fb0f5c0fe44bb8d461a7428188a11a1d12e68a29560892b08fc43b850e8853453c00d93d08337087c09185b2800b00140cd418d800a0632207c0051c6d100e0028a5c87f700146a843f9800a52821f6c00526c90f660029308876700143a84193800a064a1b7c0050e310a460028752850f0014410424f8d461a741b5423992ca32820ffc5270b820a9a08ac52f03fd001608a88550a3a0dbc143800510c2010c12791df1b061ea440a87e1052208e41ec83b28523215443081150086477c3d4876f050e00141278d95058e4de414843b3a7e61d5a1b7c85510d604541438005049e10041fa871b0eae17949b5873d076621bc1448c80850f0454143840f10d50a1e08a828708121c6a143c85506de21bc1d9873d049e0a1c3ab8861022a14742f28429278e360c40a43b390c20454021881c86df093c1438757022a149c204871b0cb21a9c9c4428787fa04520bfc49b02ae071c0bf4115822a21844398005050e0dbc430886b02d20ecc12784bf097612f41f683f915762ae422881a887f321844358169097a1efc55643ed82d2093c29584bf097a12e455e8ac3067a1cf43d9804d10e2218c1fd813902121ef438d876306aa37bc43743b3849e14ac25f84bb097a12e419583b3157a230c5628ac306ea25f468b43b390d6093c295955b0b8a4e241fc875686df0fb41c9881506de1f1c3b18855000a12fc25c840307662af4085925710c50ece1c9824f0a5612548f3833d01620ecc3ea88770bca226a24ac005097a12e42c54403897612f424b84030f7e04145604403897e12ec0828aba87db093c002914f07da0134201871a850f0bbc143871b07db0d5c438813700090a1e002843b050e21ac1f68403827221c21f6c24f097e12ec25e84b9009a0d348a79553093e12a462e8c6f12c611ca143c165050e21c41ac886f07da200c20143ed8e1231c41a6873c850f04e4002411590c20454439834d069221c409e871a822b1cf412784bb097a12e4439925507da21bc63887b90f6e1c4c40287c306de215440a8513072621ac144811502ca125420186870e3618641ab8643114e21c208ac04f049e12ec25e8669050e04543ab823901ae56521f6c24f24aa0d541ac871b10e20fec3dc87b7100a1f0c1b78815072621ac144840302ca19a41f687568807093c25d84b9092a0fb434389630ead0f662ef80e307b10fee25f84bd2b31093e430874f10aa093c435886307f6104400243fb88061c6c206887307f60d2439e43fb87f61d5c346840d10e61eec201871a8f7712fc1aa880910de2ddc438424f8e9e21541fd875710c61eec439893f102a093c11c8275246124fe25f893e8f770fec3ab803d102a12fc9fb87c70ec61cbc1fd87570082503492b8d1f129e00121fdc3fb10e61eec1f8871a8f770d541ab886f10e2218c1a48ce10f761cf24a7c26b02ca19a249fd3f70f8e1d8c28d8dda89db191c276480981d612ec25c8b6325ee059413584951012495a40ed1df230e31c2404c76310111fc622989c88ef31f6404c8c548deb1bd40e286c70ae60bac17789128deb1bd40e288770ef208f437a47798ef24a5450386372ad11de694a806d0ada29446498c5306451bd60e286c785d6090a0e2c07f038a08ec1778b68838b08ec0e2453589fe16ba0e2c2ef1a5607140d28098838b1bd41778d2b0c6e1de43f88dbb05be071411f881d0d8e310c0678bc5042a13d461e847f094a10ec62b9225056e14d4720481d838a140406780d48fe3150c067881c8ef308d437a81c50ef229944b8477985de34ac64180b1042a510c18f46f585de009c69545758a4e19642ba46f3847e0af43bc46018c0218622afc6470abe1fc2103c265040e09b413c8fda849b0d3c1aa824d06b6049230fc5830b9e18062c182178de6085a2e2c2f1111a17122eac51f24d207822e2c4a30b8a1bd449f84d909be065c94d947110ee003c30d85e7053244e22e2c2f10b8910ae4ba842b1ffe02822e2c4a30dea) (ReplayFast.packedGroup 6 0x4d447298c5517c213ac135825700660d0403481af149e0ef438f89828c03180462a441b8d2e106a30dd46b194917363b685408b5b1924009458b87362924a8641c383860704521454991c20442006c271001914b6220858a89cf16a427344c9878632fa1efc6e51ba1097631c83de808f011c3e3402980520972012c0230049130e0b286da831b121c0c6447588821732219c04d19f510be518861b132d095662a884f04aa0a52216c1b50392104c27e42d198ea08446b5426184c20a4c1684429889e1f6a207cfb304223fda1f4c3751bd908be0c3890e836b06d4101c211045d07260e4821104163ea20e4cfbb04063f2a0daca6320dd004e0da842d07d204240f58b2d00262d2c46681b596420fa40e481b487d32cb400982e9169507d60888ff4802707d40098b5314f60fa4588840f08522d3c217823b141d10be5ef842d85ca11aa214c23d081f004c0fa81b487d307d400982d70369004e17081f514f6123c1f48b4f081e283c8f088190f4a004c9428b20802707d453d81b7091e2c441f48b4f081e283c8f08813107e20348de8819099229540a285ad11ca08cc56e80a70fba22049b388c50806144c009440f962207d453d823b21b62c821f4c1f514f608f459090db05c22c420fac2eb03ea0bd45a9842f164107d617a8b5309920fa452a8b4f165a08f40fa8b2087d308fc5a783bd166e0dae03f8dba83eb0dac97281f486d7299c5a541f594f604140fa8145028e2c445a2830903d60b742354309892e0c220faca7b03ea2d1424b8849164206545a983098b8a0e7a0fac1f516a60ba62e294e283eb29ec173823d164106d65a98b2114f62a4c3d1874b16a62c8453d81b5020a124c0f5924903ea11aa173c147032907d616e8b1083930bbc35b41a98362124c622419591562a4a08bc5f50dbe154408b840e82a30b943c941178c42197206ac01d108101be1618a4c803b01bc06a852906b20d2c1aa82f1022e07d492c8017003a20142b5857302a253a411d823505de356457984b513ce30e46cc8bc082a3292466e8431112a033c4428c3902a1045e03780d505e215ac1aa834b2ab6510c37d8755186a21dc0ca819707d24e3429481f50966006c07981a90d9e0f749e8811719e106a61dd850306d618c4a3140d580de035422b955b2886387c37d85390eaa30d433191f5185631943f1842d096621dc45b84c3032a453c23e80170702152206ac1a900de03546158c65085a32941a681c9047615940138a06839330ac66e8a49139e221461c40d586ae0d240d4806f05ce3be40f480d50a56453c305801700360dc40e494e9046a07e463c8823013107265249343116503561a482e703d20d5c77c81a928d625ac65280d5149233dc9a1852d0d110356a35835706920b9c77c81a90f6a0ba427a80cf01aa072418f42e9a8d606a41a487b512d60d5c1738ef90f66005c34486fd063d0b9e0d4806f11de0b9ca358ca519ba1ed4a9742e78a56182c1b88cdd1a0654ba0d4c2e708ae06a2173c06f0cc631942169255069a0c220d4c06f04d6190c21d834906ae0854174898b035212d417389d285d30ba44e941a9a0a244440d4944921e1045e27f858118b101be36a882900de0d241ab845508ae10cc53284750f6a53246dd86cf0d8651ac295914f0852006400e86c5114212d408b4475847e289c15b952e886710cc037845708aa0d5c41486d514a21be444e8ca50ada324c4c9914f08521eec00c8d6d08ea242c4ac8cc2886701bc22b881d0da901be41486630a561fcc03740ef945e2f4c1e18bd480df03bc414866306c630ac65288150daa20cc4e78ef900de10cc41286fb187120ce66e89d900d920a603685730daa276411d881d99ba0adc67c46d58daa0d641aa8309271a1b5636a8357009a25da36ac06d0dfa1b544ec8643042a207421d823d047608cc5028ae716522c9c5958ad303825584151859f1afa1f740538811101a144c3a091bd044e04240908013027d208665c8ae6903b198c92a8308902b258c6468428900b0d64401c35506111c6e38d80c71f111fce1a6842c8a1f148c28f911a88373c646eb8f1e861b11b40d8841b061a0b04287441b99822f945ff841b0cde0e1a186c30d0f461e6c3a591bd02da492c0c58bef11022d6a3f0cbf912622fda3eacae5108a2b32319c49326610e0e5e18383160d0a6636489af05320a0c3f944ab8ad212aa024c633009201047bf46339b8e40d22aed20d0fb6255220fc11105ea03821d1c4f50a0218cc61e41a9a0a201047c84009a26a011c3e3800906ae2052004c0470f8e10ec89a83590cc614ac0d487e1069a1f542988e0300fe21dc0008643100a200c28985c3001217942ae8371104e1c2419d841d074600f47d8803f1ecd0e8eaad8c2c83530114020843b008e1f1c89a80010c8601fc1a6835910ee380c7a986631ebe14c429582110a32158c4138709067620a420e841f07420e8c7ac8f550bca44a401e81a906e21682401c0010fc2200c40287d5083e144c2e185311a4a0cea40ad4d1008a3332404c52b0bce1252402cf73007e3ef2401cfb5007e3daa3f0cfbb007e3dc23eacf65007e3eba3e3cc2f1ec600fc7d647c38a624bea3ddd14f12c6006422b94b528011ee607a8874848306fc12043e18c6e22ba120c6e307c209022a3c54d0a8e0ee23dbc5311a691d5e69e8782816b)) (q (ReplayFast.packedGroup 6 0x168200bc01713fe02d400b8d928247008400c8082816b17442e785c1002e149c30a8051802e0bc430f40178ae6005a00ec10502122a3a00bc017031e0bac11d812322c6193c32a82170a4e0bb4172861d04de17944ec94a50a4e18742f2811110ee085c0d6923306960d6419580b507260dd40c3805104120074081865f0786388a0d6c821056e0ab45b5418f8246063c17887d8831f005c1219443024617d43ec89a70bbe0b7424183828247193c00b856b0a4e1cf4a5440519e823b9200ed10920a2083c0d34017802e15ac02882170c9e07dc091802b003a063c14b9179019e08ac2e6418f8a4e1cf200ec017003a048e2b580510c9e149c091832b0e7a1e0a091c56b0732014610f81230c9e195429381ff0b0208ac1964017846a193c32a80170a6e0d641a9802b24ca4d0c1198d7507320eec2c0822d0b5e27cc2f340178a4e193c10f81230ad60f4411a865504660144067822b077617040ff80f30eda06b4135957f004615ac10b8d8707d6005c2938551276a44d44d3818f04421b344c6820f02062bf44d481dd0dbe02a40638759095a1dbc40b896c84433bd47a28f0f1da1063e09e8f0b01660fcc7678f3d1e1a476477940b39dae3b1476e82211dcd01461198527043e048c39e80510886232c47d40518a4e1cf410b8cb70c9e087c091856b07a208d432a8199034608b41dd81ff0dae03cc14482ef00a2063c21a834b07321d543518469020a0a7a028c21f024615ac29383bb01e6193c1e88217225202cc028832b0eaa12c42f4446d846e362a14fc6a310ee08cc65b83d11492162c31e846d0fc22bec14f89f68bcf193c2b9856b10ee149c12183d10462149c365819b0bce182c49043d18c12066c1e845e9920e29247fa8f31027244222d8c51f18c5160e28383771bcd0e763508618834306840cc839d08f115d605484ad8b3a46d45be42178cb2149c25686590b9e174439482f1042d159e1618a568a7f167c37285ca895b15d4a4d853f049e12b22a7c23f10ee159c1dd454788aa54e227cc59f2aed07c60f88b54898f1aac35a85ca89772a3c2408a8c83af07440eb902c88531f5c04080a0862327a4505849114210c3e34385e885ab16f4a4e41f381861c620c2c2ad16e103be2b98dc881db0f048d3406f89763cc2030c1f900ce151a015c35306b601848e8802b04864d0c038855100de040c5928a052ae22c52037c06f00c6020c1a9835b00c24744015824326861b6c15e85b080df0d6c03091d1252a47443d7875480c300ac0308cdd00de0ab4077406f8056018452483532686090c66e8bbd06b621dc03785710c6e343414b80bd0bce3762030c6db0106018c030802b06b60d4c038855101da557461c90ef21121a5c5948b2b140a153c3ee81f281db1b6c0158537199e03b4293835b06a621dc1ac892f043a35c42c18615124a131c9e894ba81db03b436d8429010503b638f86db06b600ac07682430056196c0418ccf0a6e018c11886cf0be222bc27c946281db00ac36d835b0cb61c7c1a9835905160c4418780ed030a48545e8418585aa0a2ca32818509f217c232dc1a10332196a2a7c0a90b3a153a38fc35b06b200ac6e28953172a112c63046db80961b561ac86d5125204ec7d994f9056e48c236ac35b06b2434482794f90d2f0d6415b88c0848f446c7ca9057128e43f20f5c23d0207091c5788103056a2c7a081c1eb02060bac53c41eb83d6091c5788b49056a2c7c34b82d7161d1a5e30284838cde4562123c1eb05ca0bbc16e8b1f14f222b458741eb96a20bc40f58b1f056a2bc20f5c2ed16a107362418dc082070b9417681eb08ae0bb417281eb15e2040c16b8b0f16a2073434b8a0d0366271423f824729322c04122863717ba08cc14b8543295107ae578810302ca07aa34bc69704762c7a34bc30b0daa2d2434b84ea8dab1b6c36a8a788db7112c0dd82f516a253c4a2f46d5856a436c57882dd161d1a5e0e586fb09be2cac35792e9092e29e45a882e716851976a538ce1222d07de00b802103ee22ba31cc59d0dd64ca2318d2251c85142649a88c889b3125c26c444f8096020c227918a8417082c00944fb8cc6004a109c2110076338419082130eb10976195825d192d12b632c89ff0ae912760ba918a88fb36e4108820f1da910ae074933e84a7094c67243e9892e36321c2d0552462435a1a3c42724090b3e4ce846a853b19b423a41a5952650cc94c4113847e08ec0898b1f14f2501c926411388fe0ef414e849d059e08ec0d2844b02260d04538411388e2044a1a0d24d162d0b3e375823b297a069c2678811101a1fbc3fb823b059e489458d81af16310b3e9128a6c853b08ec23f84af053a0b3c1ba89be859f2ce45338b16853b1bac11d94bd034e133c40888190fde1e94167837505390b3e59c8ab714e10a7611d83e929920b3c198807f0d9e1b2c53294e908fa0f9c14e928713590ae6429927704490a161e186e9032223120edc1910dd106be3be86b30a5901a61a4832913460a9a019c07f06c61594019823b00fe0d94a7480bd052a0a6c0ed863f06524a52019c07f046a04d41b1856504760d9427f84f70a0e14240348033002e006c027832b068e53a490395351b7613ec05e8295070212b462a8285085501a627f83848067142427f807f06c6159477c8235026a08ec11f80bf07c222bc15c86c1052a) (ReplayFast.packedGroup 6 0x4154a6290c081a738ec3468593106220e43c28763148e067481640d1809e1ecc36c84f509ee4d0c1c78e0f040102ae027810f01ce03945b387db0692079c07c8393065e12d412484f708ae135426b838d1ada4d0c30b8e2f29ba0c32049c04f021e03945b387db17460d241ab81d901260344194875701a612bc26b868b01560e22069c4971bf2350c27f896b055e1162068c1d90f6612d425984f509ae176c63480ab84520802049c39b060e30ec0d4408580d60d24042804f085622ec088933f120a4f04929817901ca130404984591092137c3608ca12271024e99d84390d821b241148e2e810b10ac007834906ae115c0279253117607644b5855d2ace0d1c4a88306801f0764027852b05121cf400780850cae044499f810d120a4f3c0bc82f501ca32840bb861c810b0a2429581d9001e49541a48357009e36cc2e2888e800f0034022800100d6001c1a68092800f00340228001000e021429582890e7a42f400388bb220201ac1b18f2f2216413c01d826d0f4e1d643c286290d590216006804500020344035c06b000e0d5482783591e5e00ec294804f2afe2bcc29d8637043e443411c851f010a078485287590afa17ca049c93506c5001e00386430876013c0498289179618649688b5509e6049c7294093800e190c21d86490a5248b411b812b15c1001e49a801308760764003801706c647d414488bb24aa013c0888883083e4cfc2ae8905073613041d68390800f10ec33183dd19de150c1a58691000e01ae035806702ea1f6a003c6890df6069a000c045001a034c000843b000e024c845908f0c8a13ea049c0ab01261914003843b01a613ea049c0070876034c32480070156415c0498f9481a3198c2d640ab81a6445c003911920a6148c07c90a91f2615f402094a70eb21d843ae876f0e5a20d49bc92d710ce088c8be80ab0baa4dec8a981b326964922017c51320a9001e14488bb0a56013c21d81111106107c017890523fe22240d34001801a0114069804f0002001c071908b211e406c295835705120d244678f01210e41d413680d081c7001c0278357069203c482b8ef10a560a2443c88cf209a40b40719043062e015c0e98f690e16022481340f1800e0d24069804f01e24464879852b051221e44679105097e42fa078c00706ae03c41098f3681e3001c1a48357009e14ac1448879119e03c47968f11097e3c82078c52b009e001c46782890a6600ec078816d054a34d20b6c03b0a664cd48a587591c4903c629980d191b2231c007829701e1001e069804f22164224827910f051222ec4679101217a09b414784e50d5a43bc3c3834d22a24c8c7974001801a0004141842a800317d4006804501a6000445d8347000e075c85f9075205a3dec85d85150c8e14cc020831b0bae247c2af81e30eb2206c2c390c0800f034c45d827103ee191c0b6846b11ea001c7bb804101a107de829908b1f2644141478d4882db09c4323846b11ea406c003c2710d610006006804501a60004829901b05f240b2000c26b01a605b400080411eee3dec7c9828f000e1d9c6a5416d8a4609ac06981e30eb61c340b690bf121241d20b6c26b01a605b4068c52303c61d643c285f503ee034410583490462422c48d91048463421c48c41f7869a0d5c0fb416d809e09a2069c35501a60a24141835902da4224797910f217a413c499828f0eb2452c673834b21dd05b61ac816d069608c2068cf011e223bc40688f2c846304f47808f111e423bc4766828f0082339c9fa939c82db0d6409e8f3681a714a41aa801701a608dc11985f10462068c30040d3802e0d541ac92530aa2013c0b6823f0476034c3928103068e1f54577416d8222178c3634045801a05b40228509042901160278045117609a607584e2808b0d641aa804504d23cbc1f88f2c84d3083c09e904e82db00340b68359096e23220b6c16d0019086e09c904e808b085400b804482db200c10a4045a0ae083c79b400da142435c0b68f15008a003481a8f7f26f21dbc3ac925704d6113a0b6cf7f206a00ec006851f26f21dbc3ac820f03c1011681a8fdf008a003428f827922ee1d643b793791efd00367bf82c70afa40d40208089001a436400b90d50422529c3ac87610ebe1d743b7872d0f1e20d410d821f04d20a246ca90b304da09d4185816d0c860ccc30c4275851202240209375199509a681a800d21b2005c86a8211294e1d84396804126f604147ef416da1aa40d410882c504d20a34147939720f9003600690b3053e3f7c81a80410a3e09ec8bb875d106a219c3c590d2801b40d413a829f0082147c8bb875d106a219c15187610e5a0b24006816d036602aa006c0410a3e09d48bb875d106a1d84396875923b217642be87450e9246f441f83830b1e167c8a993b3001a214a1c1c51f22ee1d7c41d85b10c0e191c29f42a3a06a010428f8de4853f041481a940d00825532137c0890eee4b5a134d0cb0f6e4352116cb8b264e4782105c6630c92442c1059088844319a46cf4209891a1814a3b809a80170c741ac8d5b0bda35a41108209225e002c7a342219dc6401c005c20f001508261ff81371e7107fe2258cb483ef43bc85e9101221e422413884e483bb012c3ed8082835b09a4128892c831f287c1a79342830f0444214405180a22a1c1548a8480a30ad41518a96802f014400b40b58ace)))) (q (q (q (ReplayFast.packedGroup 6 0x16942c68da1109d00be37f91d3049a0d4c270819916e9008e01785b90076020c08a8017004641548288ef120ae45342c888370e5a103401c816926f6409a011c02f002e020c01180410a1e01149d387610e5a015401c816926f6104485640558106008c022802f002e143c9d3875d106a00ec2dc911322fa429a01cc02f001a0d640008039008a00ec2dc8ff51f663fe447180a08077015401d802f0b72020c00b80230082143c0068045000207847fc80a10eba20d48bf8fef007a0d547f883f11fe5031658e8c671635015608a803b1f660004778811d20a900ee08a847f005e020c00b9133007603647388f3520aa446c0e880230a1e503400680450eb21d841c9876f22c21cb487d894b063224dc04580c50182059c02a8291215620048f78d5d07fe523a06cc03b005e005c041847f0b72043c00680450726091c06c86810af615f485140d98a3644cc04185b91af23bc482483190af6327c8bf815d01160314060883102ce1dbc8b08373204e07548fe867700aa0a4440083ff08c5015602a80d90e0d043e0178017023500ee017801708fe043c01d80450237008c2099056807700bc00b803b1de2415c209800d06aa086a01dc02f002e020c2dc80230d0200342bd857d06aa00ec09c90a4821f08f4017801701063cd482a911b2156008c13f80450d322b9c58a80c505e20b7459785a3161100ee79b8f27007a0ffc796402f805e16e488b9053215215f408a80231e660114680402f821e020c0118045005e4e9c3ad870d007616e4223410f824e011411b803b005e16e4087811b1055049e08a8ef1007604762dc84f1204d043e9b4867f2086153480d403ba0aa008c02285190b72020c11b811500823cd47128c5f00761d6a011c1150046047400b810e823b045408e4023822a008c08ec21529f100ee5ec803a80470c9408a8237024a2bcc01185f5064a0494918826b084e173c2e88260822b047408a8359001a049c13d9230824f047408a8359001a08dc5de80171a8a423a08ec11506b2003400b91c90b72020c82a84ef0f5a046e41a917d204d00be28c802e822b08dc2dc8083022a01040219053204e011408d4115822a011408e9027215642a428c8e2509d21a0208ec11b20a636ac88b411b823641542b0852f0a662eb480d411b8a324e9c3ae875b106a1c348be93690cfe00ea08ad523064e1ec43d68763106a04548be911725fa415208ad0271a2642a2087c5b922363cdc27890ac821b4b5c81340f98ae616aa073c9e30685020e03280f9064a3da4024852505860aec9dd405f8096017a032c10d1f1e045408782171f263da410880f900ca020c00d804b1eae09e41fe93211f1a25347c3406581f20c940248f691f26008c031806501ce09ac13c92f71ead0456087810d1f1e0d6c7c9810f021a3e3c7b480f91f2a09ec108932106a23e1a087c10d1f1e03e47668f69026e083c7ab810f1f260454441878b068e4f0a08ac0f90a4a3e442068f95022a0fd47c64115930e4b547c3841d114d043e7b48f8f042e3e5413d820f278603e2086c13d1d9a04ec7ab810d1f2a03e419280491ed2012c00b89351f263ddca8d83ef04d62d547c6410d880e03e607c8f8f000204ec7ab40f980023d5c7bf8357026e3b32078c66f0355039e843891481cb4d0c03040e38236047438a40d787e60fc405040af815e3c7c76d840b1e3103461b38398815f09446df407da7b60f9c995920680b30c9461894f920a6410c32387c2807743d42a6908c803301fc05f8235015e00ec192804501a200647fc8edf0a3e2f3c8cc8fc500b215347f5401981a200ec192804500fe02bc01c8235017e00641a583490a9a038c06b87610e4601f402b81392111038e03f82350032153401d8349069603441928045015e00e47998f2f1e02192c190401981a200ec192804500fe02bc01c80bf026e3cd47668f210a3e529c3b0875b0e5a1c34a0188691e4e3cc41c9803d1e5a0ffc79b8017229e3ccc00c85310ac6190c071807f187e54d45b2838b09324fa2071c03b072608ec62a82ef1b590376321929481af078432e895e81a300ec03f80af007202fc7b48ef11f66034438e87210e56500c434904920a200f4826831b01ba035c82180590c26409a06bcfb31de20d2410d40d180fe3bc41928045017e01f402c813920860d24827403b80fe02bc01c80bf001a00ec19387b10e5e03444ad8fb281a30034918826b01a253e2057c0af04d6035c01d800d017e48c47b48cd7204d02be03f80d70076003411a94e914ca02bc29e950d00fe02fca7c8ef1238a406a057c0af2315035e192800081a70c948e4851d0a2e005c88b40d180fe0114192823529d254342a68361002e150c57980cf093a254a055c5fb2689024e2258208810b04140d8406f9c8e4032035c1a71ab2239201dc8dd002e2fd2007c7df0c6e005c9ac40078af614c418b85131036016418b91610e0e092c4eb8372800300340008045000e01ac0078085050609ac1a48357009e0bbc17282dd05e22e8c3ed810f16ce035c07280e7012602ac18380d10652034c01d80e3022a01ba071c3f7209901be28781df0eba20d40718f3300de3cd42768ecc81c7143c071820d222e263c46340e3923242a201dcf3721ee415c7ca90ad062e016401d871681a70a344e6857701a6415c88d82050766441a069c0d31e6a) (ReplayFast.packedGroup 6 0x58c38086ff0d8222742d480251256013c2e880eb06c62c0c12b40eb869208c407581e484af2274427829705063152027c5a9004a095a025c5a9004a012c0278257824a08dc29e41638b52174c14482570096013c0b14257913a16a42e980250ade14ec11e82891256058c1a58b7504ae068c0748295109d03ce07984c48513178c1ad8355024a15a43ed83c8802300443a8418f8022063a019c0330b0502d600880b484ff004432d427d80220c420e1c011038509ee008842e84bb00cc12e4069806601a213cc033095509d6019874e84e300cc25e426d80221b1a129c03304a509a601982ae84bf00444dc4257806633aa12ac033072d03de00880f684a300446f4424b802238ca124c011191d091e0088e0c848700cc4bd423f8066388211dc0111c1508e60088e06846b00446f84231806637ea114c0331bf1088e0088cf8844300445574129802204a210ec01119fd086e00884c2842b004452442138022287a107c0111495083601989bc84170044667420980223372102c03312710806019863e83ff00442d041f7802225820f7c03311e105ae008816a83d300cc1b8401f8066007a079c03301e5056e019815a83c700cc33c41e1806622da0efc0331141076600894dc83af004451841d3802251a20e8c01117c5073e00882428397004443f41c5802221f20d5c011039d06a6008888a834f004444341a1802228620cec011145505f60088a1a82f3004450b4177802228820bac011144905ce0088a0882db00444fd4169802228120b3c01113f9057600889e882b300445014153802228ca09dc011140104e601982a6826f004450941278022285208ec0111471044e0088a4081df004450540e78022287206cc01113d5033e0088a10817f004451640bd802227b2058c011147502b60088a3e81030044521407f802228da03ec011148901be0088a2280d7004451e4033802221da014c1051a11009e1b3867a8033367c15a8220802308ec03e803300fe53a45328235002200a400c8c550fb20c7c3bc860108e218dc013836b1bda0dfc3da80210d861b2c68c86c4802301fc11a94e9006601f4014806b18aa1f643bc8601004e358c0ff83e7002214f41af836100420362008c07f196a299400c823f065210aca1680ad002207148a1810308fe0ef408e4011996a006411f82f7058e00440378cfd1666044c13e406f80fe44d405f847d00de25747d582111fa1004600c823f1cea51b404082b3249a0042056c355001501ae019807d06d602c403f94e9005248cc19482f718aa1f643bc889104be094a019c07d006602b403580cf1162049c01380bc819f01ac05880ad005201fc5038dbb24660ca409d82530c16198ca3583490f6902f668187b50c2251aa035c0ad005201fca74823500d6071415e80ef004e31e404c8901048a039a035c02900320c7c03f823529d202b411f8d3f1162009c63c809912020d84035824504ae0cac44b8c8301ce2ccc31840ad8052006403f823f0ad653a411a80ad026e009c05e8c790132358c06782451906039c15e81031c860ef459c8ca91615039e09c80e7153a302c1e38be681cf006411f83bd01ce2a941e38bea827330146118be91546303c5ae9355024205643ca40ad827200a400c823f027602b407782bd1a7d02b603f8029016236ec0569232827707a446f82a911d104e60148019063e281c09bc8b1024e15c40138d02824f08d412c40ad86aa0d2c218403380fa4a540148be1015a0bbc093803303d2543a093c07f046a00a400c839f190a044a019c2ef109e0ca41958032815b00a403f8be1003208fc27583bd109e53a417780ad06520e7c089923313bd02b60b9821d245a368203ec2f118aa0bd4014807f00fa115403694e9196a1de41f380ad0b66183439e40ad80fe044400c8355002e0e7ca8b8d6b041e044a03ec6f10fb218dc33080170cc9019e4ef8a4e805300a403e807f187e033c27f84f529d2072c11a8a650cce2734056953504761594a21945907ce06841c88db6805301f403f8c3f019e072c11a8a650cce019c4b8823b0aca510c29e8363252a152c0ec81cb00fe0cac3458029124d01f6a21807d02fa08ec09b8637252a08fc08181370c6e004c37286c124f211fc310823b00fe4a6c11a953529d22b1c56a80130bf609541fc831280fb510c03f8ef9024e0d5411d823f00fe3be44978017109e01f44a48dcb0f1631aa09bc07f29d20a6a093c07f03961d549a886c1047653a4a89411b82361fc208ed225162d046e00b8538822b124ca3d410f86924d0a077c5df003208fc69f86f3055a16da073c019047e309c1de8c22806701fc00c823f09d62f841de94e92926039c0198b051a06277c1a04033803208fc94a84eb17c20ef42b2803317b60d246a3839f13be044a003c0070e4d009e03f8565004d0366329823f073235d40f7404180820bbc11e805518a9035662a87d923ea140a02ac5731b5d0106177823d0082227462a4041847e14dc11e835705de21dc02085af09ee141c1b88c54808300bc11f8023198608dc37a403b89fa054c2988b98805f08f40178039a52a03bc036402f847a00e4017823f25ca486429b8ccf0dfe21dc339839905d20e7c27b85070b4a0dc40f686150ba6213c62a828b06b634e45e84039847a1bfc11f887701aa0ca41ab835909c229442e98e1f032e)) (q (ReplayFast.packedGroup 6 0x18ea123c03925ca08c60118025024b08f4033404f804a0104092823106c2013c9284231807201040928231048e012c5f8422f895e08ba127c07b053901360268ae6807308f401c4247804a15cca25423188da0d92103c54b175907d600b8237024a150c8b18957098a11b414982890515029605280cc83c70094033c12917c20efc033417d803605f2084c15902520ab431b80be81c700fc503929508ae003a046c6dd0c4e14b40c6802d2af61fac2dd884a80ff00dc0399422807f095c03f8bf90382078c01f8bf3234e1cdc409922317fa112c03f8bf903c60704a298e35099a2fec5ff847f0212465c33e8dde807f2fe403f802517f6078c12b81c10896514c09588111026064405280a30e821cdc09f80c9007e01fc5fc81e312de25cc07e86e9284501de2cf80a706020704a29812b1afa1f74106880d103201cc03b91bd23c6214c2be808901c602340a188a281c7100c1b7932301c61daa0a1c0a7028a050c15c41e39336009411c417daace078c59a415f889a057a061c0c302fa081c5c481f5066238a43e9873b078202a412741f583ea296c0af41f583ea2e1c0af843b08821fb45c141f58896057e5bf80c302fa081c5c4815f150e07d45c3848f045a0d9c1e09495008a2b920fac15f048e11ac0fa8b8d022208c20fac2071712030c0be83c116fe1f3c2e284a303ea00341ca845107ea0d9c1d38b82848f115c0af80c302fa081c5c483c11cea1fe20fac15f02fa081c5c480c30782128c73a81f483e70cc452c415f82be0bd45c6415f82fa081c5c480c3078202a457292e10e6e204c64d846b02be2e0c04d8b8708a62dfa0afc15f170a07cc24d8ae50586189423541f382fa081c5c480c3078202a40f9415f82fa081c5c480c3078202a40af81f3970e1bac21288130e6e093a0afc15f08d623845bf415f879a081c5c480c30b3a05f41e0882f031a2e1c2538b8c8187081c5c4817d1702091c1e18b8716fe1efc71e8b83170a07cc23586e50c4e030c2538b8d1abe19b4243818d28fa00b4aa440c3950e2e041038247171205f41e18b870f7e2e0c5bf8e3d170a0f3424481f308d610fc0a381b30c4e0414090852d02be1fd435c87430522030c09f41f3840e2e240be824707862e1c5c08b7f1c7a2e143df8b8308ae30d44468549150e07645c68e750242051c336844124e235040f98474848f2e0462a82470f7e115c61a8b831cea04442208ff2848f0a0c1238b87040e2e242da8b7f110a2d649a18b83170a0cc4090844528a620443f783cd0845081e1038b7f25ca0ba40888e75171a0c3c22b8054840f2e1c1038022849f4b84572420782fa0efc1e18b81004a2e2209ac49123c2203c42391b7101a1e4440c83c30dc20bf49b09355028a4af43378797012a1a4c2ec86bd00b604d41b741e1817a2a8c1df83c3153a009455241dfa89a049209ac0a504dd043e00d8662813b0bc4176809c81ab0f3451483ae813b0b8406a810f0d3e027409a8573132504d60e785b50425043e17a811108aa006c37886a903c631b42b687ff039e043c10940d585ea044422a843b00361bc406a88d1026a11fc70084bb0d5253d4636801d175e395c5d5413599a2097c9128baf16f22a3c0ba8bab0cee01ec23a40d58876274204ec01b0b2a16ca034cb71175e02745d5404d80f6039a00dc01705da006a00fc6a709e5006e034804d02121bc434e801b0a8a007c6468991039d006e034801b06c501a608486090c1a1944034824e809b077c3e281df0c1e1bc406a401b80361f1430786a704c6006c1ab865105da16341cf82970605006e14c80170a0a183430486a7191a183c61e81e10c6e0e8c90791f504c60bd4321801b02220134202820704ca0a6c9e18134809b483c026827f08860a3a14dc90f09fa100484a428f85da073a00dc1e113624f44894801b051e0e048a791548533005c61541ed83da01aa14ad2df02050a3e31a89d503c10426304860d092a153c28240938212024a138c6bf04e10a0e01181ce84f7195c1ce424d89ee093213ad4e5015909c6365829884af0c1403f418d8dba0632100c201065909362838274846339d4187422b88a2554a106c3c3097232ea0e8cb7303a20f0c16741ed879a02c20cdc46b058205f20b1c22b04c104d681c88bf123904ae1e18d1b2ac1039689d80e481e72efc4a18945152218b45bd40eb86a24d0a034c19b039d018608881f7061d016e18080a70521013e02580411895012e2b4804b06aa0d6c09288bd069e15bc2b483db0c8203ca025c56f046e04ac02781250696016c02595a128e600f40cb820d086d012e11b813511260094025802280b7224c11b812b024a0d2c09a8025004624ec025404f846e04d44498025004600bc025c23d04f500962d4802500c2012c6d8804f0ea60d8c581889d109e4a5462a805b0656139a027c04b1b62227402780412b3e16a428292332529012e11e804b0ade22742d4884f18aa4a541cf802506960cac29d805b0461012e44e804b069631ec11e8da6809716a4012889d00c215bc034835318f6005c2e8820b009603ac239827103d903ae369831c80d314ec0924061849a16a46d8959f14a2227401280eb069231ec9a1845903ca4a541ba8377065603d427385ef00d245e403040eb9b62567c52885a90a0a227422c81e5067a385463d8041186e0e7c94a404b8096) (ReplayFast.packedGroup 6 0x11c5f680591826114426c40598d7e02040548121010206e417e86af154e124c082814504ce4922023c2e117fa0584341849708f60d9c1638c2900b20b7c55382d305ba011c146880680b30d9c614849705ba0b7c55380590c3251f424990b080b3020409c8e3d18120f046148b8b0f9220f416f8aa70366125c16982dd100e030c3e9873b0f9a1e34054821f0dbe15d4076957301964b5c3b7875919c20124096864128fa042c4324049892e3132023c081036604e436f8b5f014e038c71e8c0907822e2c2ba871327324b143e987c926461cec41e8769019655cc3b993788087167c44f401180920d5c021839f00be0e64105812306a20d6c02c858d0022103c0239343046635d406e80b500cd011e1ab8043073e01642c680630732082c1a8802f175a081c0fc84f509fe1404075825306ea068c1ed815080230164031835700860e7c02f804706b62fd41058011001a0c9c3d4876f01ca043401780eb03f10436041821f021a09ac1d8895304f6058a086c00d070a48c408640eb8086048c1ab8d7500c60e7c1cc8351046607f438186fd19e503961ab80590b1a018c021839f0732082c1a880e4802301642c6806306ae010c1cf839904160d4400880e5849a03ac1ba80e5077200bc5d6820707b6068c27a850102a30fac4e6946102a206d437e81e4836b0f5c4d7868482a313541728260802301241ab8043073e017c1ad83990416048c00880dd88ae1144251867307ca4fa416840118086012409183571aea01642c6839f00be0e641a8835b016a048c67980110a6a483a05ac4550646098c168405980920d5c021839f00be0e64105812306b623240e4805908aa115c1f280dd04b600442d782d105de038202cc04906ae0d6c5fa8043073e017c02384fd064e1eb441a87b10ec61ea438481c9119221740918351016a05441d080eb00b200bc172833f036905461cf84a30ce64fa421640b580920d6c46480b501bb01241ab835b17ea010c1cf805f008e13f419387ad106a1ec43b187a90e120724464885d06a20e840758059036a1a9c118923280b3503402c831520420ce482340599132404a024c35701ba0034069804306a20d6ca7c905320aa410c298839f0106012497d84ef00b2085c32187a90d361dbc5d6821f021903761ab804301ba07bc22b839f09461294091867327d20544172818682a3040c52783c102510376075802f00860d5c1cf839906ea08c417282ed095e115c19f81868087010c22b81512529010e06e8043041203ac01782e5056e085206ec04303ea115c009821301d60aec01782e515cd010e1a881dd05064d0c1ab800d0106010c03880e301a60c9c3d5870d057a040c0b48b25037e55c452c80dd26d90776176815108ae0bac25a81dd13ce06c4136c1051fe9085ea7c80592086085c80d4265a6860a0a10bc21720a614c497d83270f52452c1588ce684c7119c9e383e50a0e32aa12fc3b7005d096e254801084b3128c0424257843e00ba125c03b1bba01f2124c1030dbe0a0c5ac83b716360d9c6a7424796b200ba11ec10314ee0f0c0ae40f395ca07ec17f8a6a80130024079423980120a520e8c00903a100460048010831f00240c740b5801202d2015c0090055040e0048102846f0024a3642358012364a118c00904d908be00482488447002411c421d801208d210ac0090445084e004821c841f00246b94209801208520ffc009042507ee004820e83eb002410441ef801207fa0f5c0090ddd07a6004922e83c7002438241df80122a420e7c00916f506ae0048c0682270024089419f80122a920b9c009179904e60048c24824b00245db40f98012307a048c00917d501560048c18809f00245df404b80123042020c009172d00ee0048c26807300245d8402f8012073a012c00916f606841e18b7880470024275400b8012040c0b983c3167900260058039001214144c9823d05d2013a004c23d0072002c52880090dfe36d42e985a70b4a00bc70f8acb065204e4427825918a90026048804b008200e41cf897f073212bc23780410356002c2b68023004a16e40338dc91126067c32186f901f2015422783510e1e096c27e8009039200ec82e404b824a012a0cfc00b004a077a092c125087601544724125807202441cf8399008212bc1bd804f0a16169c0f780250046010465a8c9d249a2c5c1df81588123013c005861b0072142c0488041065207a4305880917ad024601c8329001615b45288041004a0e6c02581250df2142c0f4860b0b0220242f280911241049611b804b00720ca44ff8e132712185431d81fb024a012c01c89ff046e0ca470986150c7607ec005861905ba17d4020822f002601044cb8a9912d20aac22484da824b002c2b68a5108f2067ca89404b8016186c027400b847a00e400583990ae615bc011802518aa019c01781f4801715cc2b78039004600941aa834b06b208dc09282e92b420e4c62a884f0252096430a800b00262b1c52785fb0e35002e01c81250dfe15cc1aa82e9009656841c9884f046e315412c82790ade138430a84d907c612540cb81e3001609c42c241e3857a357a092c573009f078c01140418072008c01292e5008215cc092404180724b94118804f007215b402092e5004600942dc86f901f237246248ef9049607ac62d404f8072013c194824701f2142c30d81e91012))) (q (q (ReplayFast.packedGroup 6 0x18c5dd866d00a6117a031c17d0da211fc913405f805600741e18057995e030a029c3cb079a0cd45d5403397560bcca96402b803a006423589d90056030a00ec01908d600740ce801f00361bc404e817d042a05d446884a90dd601bc10e803311da05da019c01f02ea10f491b8811101a1fbc3fb81ae803b0064235801d00de00cc37d845709b2039a019c01d00de0064235821503fe0dd401984710346479a019c175091a05dc21e803300a60b5c0d0405382ea12340bb843d00660bac10e81b71992203c8db803f83ee4922019d2250185007600e817503fe121c336801908d6026c40687f7005a009c0bb877d10b6087416c81a0804f11542388335067a068c1e58027076900b606182bd02cd007600c846b13b230d406182e701b1006601f8019006605dc00e801f033a190c016843b28fa023403784971092066a01fc01901cd00ce00e8451005b00748e88052804b08cc09b401d803205d410a8643089200740378481004a0c941958329007e0674336947d006605dc31383cd005a105434787e90b862144373403383fe085419e8033245609a41e584150fca026a01fc17505ea08740a39240804b085400c8025007e0f540ce403f807e00640ba801d00de120422481ff0c8651f4046809b056205dc4088179067a1f9c63e933a807f00fc1b3802502ca006400e806f02ea112410a81cb038a1b9432183d50c320674336947d00ae170c2de85890b0e017c70d8f8507f64aa4001405f87fa19ec3fb880d0135015e336848121da1a3c1fe885f0f3219ea01fc3990429009600c8175003a01bc10a8643043a23fc40687f701a2051c0ba848103fe21b4230817707960cf499d81d0803b00640ff821506ea0e640ff821506ea02e40aa81750892190c192832b0652056c2888205045221ec10e847f0796067447f947d10221f9c20a40198c860f0c00c821503fe00941ba8155017200fc195832902b61444114887b117600745dd403f842a0db40ff401d803a0c3a012c019078600940ff833d07b6272a012c2c101860f0c00c8bab175e1b9432182a1079a00fca3e8bbb0dee0bd416d821d004a122406f85970b3e16f42df85e116ae44840c79126807f00641e1864305422eac5d7803f05ea02345dd403f80320f0c32182a11756189c5d786e5043a122401f8bbb00ae216c06f87fb0b7e50ea02bc3c300321b4201fc4890c4e1b943218687005a1864257957b1d5e0b5201ec02d0ff655ec426803c8033015c00f864300322e6c01f8b9101864744424843b0ef609cc04681b109362e4a00cc2c1003238f402b80c323a2233421d8111003e190c02f8bb5151a0414187405f803e017c1618af480bf190c187947d020a0234545401980ae007c1e08ba7171e2e7400c847f094a125c5448c73173d00661e086431092006202bccb300a70b040af403f805611ac02986ed0782007c5cd8b8f03621efc5498b910f3e1e7442688470c4e0f3ca3e843f007b170c326402b80a60f0400f955b08fe00ac5cd8b8f03621efc5498b910f3e1e8c09087410e9602140b88441007900ae015955b08fe014c376801f007e2a545da8105028e331201fc02b007e014e61a804d858211aa01fc3c1007e0b9c15e8a6a807f2a345cf8a93020a06543df879f0f4606245d487410e96110408a803d818e53da015c4972ab5007e174803f09e61a9c00f82f1007e129c08884f307564744015868701c6096401e82b501cd00f616080a1064a013406b803d008a3fc47d980f50eca3f5a01ec13d1dc203d401e8ed9016501367718ff3018e3d6a00fc01f007e0bc42538111075600ac18e80af01ea06b4026401f803e00fe22b82f10f2500ae00891d105e20044015810f122500de0408989130a04e422d805918420f0c0e186eb00be30a401f8aa725721244406880f0f2246dc4238037043e015c5f68bdf0f2e09dc337850d059a49242be892325ae1624349809701b608b43ba87730bf209bc6048789103e014c65b8a470a5e32c202bc03700be30a4040813900b230841e1803f154e4ae4409883f101e211c0f186eb05ba0b4c061861928fa23cc085830f01d2058c2638203002500de02f8c29010204e402c8c21078600fc55392b9102620fc40791b7101a46f424886eb038626244c28b5f0b3e029c4698e2d044a4d9c01b80950afa015c16382dd057203fc061405782722d7c2cf805f1852020402c8c21078600fc55392b9101a46f424888d3130a26247168037012a204c41f86eb26ce029c112857d02861624440805725961e445f6816f07d900fe02c803f02ae017c614808102720164610849f091a018c116836708ee0f2c04982ef08d5018e24f8c09254a1b2c12a405f80b23084040813900be018c55392a7094230241b393fb0c71018e178813900b2308437580810786030c031814102163912031c05f02720164610808110f62ecc1b38c09091e08b202fc03f00b32ff4023c04717da125c02c805f0282051423c8aa702fe0bbc0f8405f810206e40238bed061204e471e8c090b3a02a41e082fd00c62e2c95687cb024246dc609822b00be30a2031c05901020c246148e3d1812011c5f6845b1312261409c8367174a2a9c05483c10b3a06e433786df0926041434a947f0cea4cc42c385890bf21d143a4808f0f9220fc95f85ca80bf19d455340598d7e0c246148e3d1812) (ReplayFast.packedGroup 6 0x7617780088033005400c82dd0576002200cc10302b2239c4758b07003a0bc41778b23003229b200ecb070206056400a8009003a0bd4591866f0bfa496a00ec009160e00545368145190d005658a8013002a238458e801d1646026c40987370206056447388eb0026005402b844b00ee2b442468051160e19bc36f81b900ba469c58b8b59076e0d9c062405d8206056447588e700a22c1c00a816508960074591809b00ba004c02b880d00be0304032405f80a22c1c17e8159037204c41b7405d831605240a6820d00fe04aa02bc15902060f0c61a8b1c802b0144583801d164619bc47388eb02b2040c536814500322c7400a83c1162e1efc71e86751632035458d40158026040c0ac88eb11ce0144583801d164629b400c8b1d0df6051433786df05fa06e408284930cea0e1c2fc86030c661a543a287490fee20fc22b84d9022e0a0c58d85cb043e00542324019828a1b7c1e1849117be006200ec01302b2040c00f86f1163a0bd437583c314da038c00e8d851635014602882e116450146028805700ba2c5458e868302b2040c9529479162e0d9c225863880bb040c0ac8057163a0f0c36f805108b629b495c8491101a204c3e48737107e038c1248b17045a55cc6d48e2925b639242c487c10e1a4d2202bc01300a21bec22b84d91629014602e805105be040c0ac8b1d07861bac212880d0fee20443f78b1b0902112c0098a6d095e06bc02b910880bb040c0ac8051163a0f0c58d86eb084a203c8db82f105c600246978a6c80af115458c405180a20b7c53640519636007c591866d02061b7c0ac81b9028e25e4027c2dd0011013619e826480832d64071403f8e8e00e61728008804b276400f80388013002401282eb0185002601f8009004a030c4ec8d2a807f002400f80250186276401cc619030d009635b8009004a00fc37d845709b21e8c3cc879f0fde015c18582a90236003c0288b6d035e2dba012c0390dda009201cc04d00720102026c009003e013c3718025aaa2009201cc00900ae077c00f804f00ba00e424b955b009901763d1874b091608dc6844057809a30d4004403f857a2b9a016c0a90b3a1bb40df82fb0f461e6c3d087390fa220fc07683a92ae601cc29885890b0e4c042b1866b104e0a1c384862b06750096004802513b200b201ad4ef0ff50096004819b0e06007c0ce80e70d5e018200cc01901f61c4200cd1e1101e46dc0e081350202492200ac59b0afd002601280c3007e002400a92810031009601a802505d608cc53f405381fa508a01fc0250032123401f82ed00a500fe01f8019091a009400480c300ae148406c40578032002406182f50a42067201ac25705da095c00c8035091a0094029c2eb152900fe2258018806b087c0178025006a0bac06c40358012006437580150382478495b82eb14d5009601a8019091e002401f88d3004a06dc37580152b164adc2cf8813107e235440691bd10a614cc165844b091e234c0db958b10261cdc2648097107e1bac9b3880d237a478c2be808903aa167c40887e7020a015a01fc0530032123c0db8009002a562c40791b702ca00fc0d040538032123c16b805280af123c38884170636050a029c0190012005494080c2806b00d40298233018600640db8009002a123cac588190f4a2ee40618a930339014e1768019036e002400a848f2b1620643d29285018500d609b8acd00f6002400c848f050a04da019c0750149009600c81b700120054247958b102620fc0198167057e0f7c01280c2806700640048015091e014c22480350066155c2ff956280a7154c2cd942a806b00640db8009002a123cac58053101e211c0b280f101e60b5c5714033803206dc0048015091e562c01a805311b6235c2248813107e1cdc40687f70f9246f457a80572ac6154402e805f0b2620c4384916100662ba40318077159900ce0db86391c5203b496d8e4926e600cc3be4063817616d45ac95650eda2bb4575836710d9017e0048015131e1a9c889405d8032002437580150b3217242be85790af6478c31c8485159a2ba45ac8aec80af123c2fb8647105a50ac2cc918280a7190c69540358c861e4a019c5790cda19c48c1400980320024061803305ea0b840ef90db039d00ce02780190012299c061400980320b5c17682eb08960022015c3cd0841007600d88d08033015c16b8aef1a560bb45dd81850c6e05d409282eb151e00ac00a8b790cde051400e80a70031007600e92e0805706e40ba401d87b21cc200cc23316ad005601580150032004400e81ff03f637b477c401d8c5e085200cc02b03fe005405c8155076e017c00c846b003a34345ee801b01c2149c5798200803b007401583c3030a07ea00ac01908d6017c01581ff042a00741e183c106f20dd402987fb0ffa20043f7877f002a00cc00c846b003a0f041e1802b042a07fc1bc837500a620043fd87ef0ffa1dfc00a95652a722d5c0fd84f916e100ce17980691a1a005c5ee4015975e24f44a081ff087611540348bab024214b40dc83cd0d7600cc198934316ae214c02d81e7067201740a7814b07c21ef401a801480a700ac00e83c303fe08541ba8baf06ce00642358053013a11545dd8bab12a21a92029c01908d600741e1802b00be07fc10a8375175e0d9c185806312a200ac00e83c303fe08541ba8baf06ce0064235805f0616)) (q (ReplayFast.packedGroup 6 0x21c0458a52800700cc00d800f0002000c0118037007a02f401780f701c6044c038849f16b208bc08e859d2a0615442468e30807b00cc03d8000806f00cc01b8000804700cc0008023006f01ec03e4023805e006c00180230922003c02081eb045e32b40c5809e80470594071802f16b2008a001c02f0082000c019800100f6008e007822f297a006c0008113017a088408e859d1306008ca1540038066116c00d81eb001e00040b2807b01ee06a40d3811300fa0b7c0a982fd0cde038c5ac8003045e047439384d30b3a260c3849161101a540c14385890b0e39243e48555103634cc1d240338002006c019803d005e00dc0f5928d00822a7201ec033017a000401bc2b7003900ce071801b006601f46648813107e044c007816b000200bc5ac822f023a16744c188d50047044c2aa807d0b12087c66488110f1a06a4011815305ba0b4c00482450c0a042c108828080471e5c26d80230a1900ce007801b006608bc12382228067006c0f5928d001e05ac269881301c61cdc06680a70066302c5ac8b608067006c14181eb01c64a345ac81ab09220a12011c5f922e1006e007802302d603e40568017000200dc1178c050152011c0198c230de2006c178817d05c200245f482fd028a09d43a287c906de038c714811911a20cc46ac8c17066e303a019c03d0012003c0008023006e08bc0568c05015205ac9708733236e124c0828032808f05ac0568455181e01ec9708735002900f6135800f196900de0078cb5001e02b4000807b001e005c01185df05e2308c01b8547181d00de082849302d6005439f91b70067492416e8be88047003c55182ef1969005e007803d00020b0c0118047037a003c9fd945310261cdc4088741000200dc4c28989010200cc60d807b25c21204064819101460a1400b813e808f011c09c4023804601241e181288093003c01ec047184100862ce9152802f041c029400f801e007c01d802100aa19b408980e3000206e403d801708ae23843aa819f032e051c23a804b0f7e21d43dc81ab079602a43a68801080602640b9402181c6125caad8017801e008a008d29906ce097a007c0e3004238f401e86df00020b0c007806b0102115c4708755017a066402481091ba9003e02b80010042038c71e82c300f6004460d8457005e003c6de40118882000401e80210f7e038c71e82c30cda121c1e68475002e2a9c0e384a52aa6004479d941507a617aa00bce3d0f7e1bec22b955b00a244a489091010b86005c88f4057800200f401087bf01c638f416186df1826303437d845711c2556c3aa807b153e0664024805180a200bc2da83b70bc20e4c20d4051841610cc1ee823e809317d410d80090c161844129404785860002010c0210022114422b803d01c6000402380491802326c60940498586302402c8c1b078219b4243807b1e6211d42528aa6808f008422b81288043014401e80e30002008460089dd2aa62a7408e8643008e093c6014021804201440719553007a00042ce83c1017a02c42498049008e01ac33681470efa076440081052479012624980b10dbe156c313843f0bf619341fc885102a61e64938804900d5008602880e32aa600f40008045064a008405e811d0162167402b835d24a2232202bc55122a60e7c42184970f3249c4035402181c60004022832500a2554c01e86df00ae2a740d9802106be0d7436a8017073e125c60194150cda051c0bd8979246100860718001008a0c94141925100ba150401080b7088619ca02ed2510002011419283532a7e08ec2048d5480af038c0008045064a014401e80570662494426e805c80af1b7c1ae855101a215d2028c0e32aa600f40008057008e046c60d808118122a9c33683c10152122c0228051101501762ce8e292366454a023c3e9008d015e0718001007a1b7c02e8057092e017c90a812d068a01841be837b04ba0e7a02bc06b00ae300a030c49709b20e5435f832b0485017e071803d0dbe0004a808057056202fa02ec05d2a02017401e80e32aa62a74245814722e60f2c02f925e80bb00f400080e30dbe015c02e805f8fee215c055405d81c6554c05e803d0c861d341e5917303ad015e2ad83c1008a15d4028c32501a100f60718001003e01f40dc807b058630a437d845711c21d5426c8aa9032e307401e8c150882048423a8015079a1acc8c7403d803e01f43df8d591816092c0f940198bf6023200ac121020a110409f400180322c74000801516362c5424d801f0d5e0e7c0bf86bf05de22ec693401580322c74000801f1646005408180e32aa610ec22885fb011a2c62000ca6d162a00542268019163a017458c845100022c6c01e8057162e040c028801f164619b40ac80a910160a0c10f80150bf6190c886910f0b1227fc11a910b0aa6017c311857f2149017e00c8b1d0206005400f8b230bf600f40008b1b00ae2c5c2ce815903661b940a3866d12f2002402883f905ba2c1a02ec10300022c6c00c8b1d007a015c58b859d003e2c8c0c6801480af006458e8283003e2c8c3368051002a09943df83b706622c641b383cd087e22e201ec01500322c7400f8b230bf6000458d81030dca05641e08b170f7e2c643139271087e00f2000c019163a125c94f8019163a125c08181591c7a2c5c1e08051000209b2028c019163a007c5918051092629b2028c0150576) (q (ReplayFast.packedGroup 5 0x1bec22b955b09b211fc00a8017076e1efc1b38393034a003459d94f90882413a00bc64305ce1e8441f810311fa23e400b8b30802b040c0dd92870f461d2c3cf8741078200541738b30802b06ec1db87bf06ce069459d947b018e0052011ca7d020606ec94387a30e961bec22b80232ab5009e00081bb0362040c94387a30e96009c082924916120b74036402780362afa011c4d908fe00a45a3401f8006007400f88e102d1007e000801b019e057415a8009032a051416e813a803b006c00e801f000232bc00f8b4d000229dc16e88ad1619007e00081bb0206008c00f91ab250d008e000810316662ee200fc09b019d007600082b50039006e17882ed00120ad4000401984660042009c10302ba22a4452823d00ed00460098010802f00b40104013805e0adc01c4011805e2b4c0088adb13b2004c00f8adf020608646598ad915ae2b8400c4011805e05b408183c303821bac1758a69091e134440791b705ca002401882d7159d003e1198ade800f0af4000400380260b04000c0010896006a000c00300020bc415b80088007008c008801b03d6003c00b94bd000626ec26788130e6e000400380271551001e00b8003001e006c0f594bd1376133c4098737000200440118007004e2a82003c0230022006c0f5800f002e52f400189bb099e204c41f8737101a1fdc3e480010056067c45a803506ce00cc54e92db251a55cc6d48e2906d201e400340358cda294c0c592e0806752f4267819f256e0edc540402b803607ac0078017297a000c4dd84cf0046004440987370002009e03d828503b608e2011c01b03d6003c00b94bd000626ec267880f236e01f403580bd028e19d2008c01b03d6003c00b94bd000626ec267880d0fee08bc0f08023078601f4008806a8047003c117801703c2006c0f594bd000626ec267880d0fee00ec0088054802f000c00d8017001e008c117802b078600ec02a820f039a204440687e70fee009c02581e9078a1064027809080570e840f5811300fa01ac128866d0056049c2cf80f7099e20348de87f7004e02c40f683c508be497c42c818b044900ae035866d076e4d0cab28367066202c40f6896708be060c01a402382ca000c00d81eb001e0004015807d00d60944265880d0fee038c0118367292a0112011c66d252e0604011402b800600cc60e8037003655840008995007a302c132804d066200ac60a403daac2204c39b80a925c100ce000803700365584409883f0066059401e80a3008a2f24041403daac2204c39b92e0800f001c68f403782ca000c00d81eb0002044c01d8055041e07043368022806715642c485c68047011404180d31792) (ReplayFast.packedGroup 4 0x82b700020024172800680030014001800d0002006422582eb00250016001800d00020bac53b4003801a006c0b28b33001a006c0018b4d019e040c8f08819000a2c4c0a283c3121a24440e98001001e01dc02d813311a5001616b800080070034002801b02ca09f407781030dbe074c000844b246e041440791b72492000a002c00d0002040c00283c30466004400f80a7001a040c00283c303a60c042cf86750e8a46f41b78227023e04840f38aff27b6002a002c00d0002006c00a80170022007401080a71206074c08182d7161a271c002810508b90016053859f06021b7c03980230f021e5442f8005044e45d40b740238e96064c097924880430034000801f828a0b5c586401d82ca2cca00bc23300010056081803f00324ae4409883f0e6e20348de84910dbe167c02188d30992029c8f19367044e144c29993790ee2454438693230562158a006c001001a0bac012400d85ca0002001c2d70275000600e8003186a009c017801f003a000c000801b0046003408181bb250e1e8441f87a30f321e7c3f7879b0df61bb417d84572ab6136423f8a750cda09042ee8117002a0f0453883b70f7e0d9c9718a72802b040c01085cb14e21aec3df852d14e5003600d8001003a000c00f80270046040c0dd9287005e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31087 : (runProg 6 (evenMask 217) (s31087,get4 s31087 0) p31087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h12 h28 h38 h42 h76 h84 h86 h88 h94 h100 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7160,(R u1 Z3 1)⟩,⟨Z969,(R Z4772 u84 84),Z969,Z969⟩,⟨(R u42 Z2147 42),Z5726,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u42 Z2981 42),(R Z6544 u104 104),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u100 Z180 100),Z3998,Z7357,(R u100 Z180 100)⟩,⟨(R Z1313 u30 30),Z5091,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u42 Z2349 42),Z5864,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3164 127),Z6659,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4238 u84 84),(R Z7818 u104 104),(R u12 Z470 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5244 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6083 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z6772 u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4542,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1911,Z5534,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R Z6210 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z6995 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3771,(R Z7185 u82 82),(R u65 Z24 65)⟩,⟨Z1141,Z4820,Z1141,Z1141⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨Z3018,Z6568,Z3018,Z3018⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4042,(R (R Z7446 u85 85) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨(R u28 Z1396 28),Z5143,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2384,Z5960,Z2384,Z2384⟩,⟨Z3215,Z6686,Z3215,Z3215⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4340,(R Z7835 u118 118),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5266 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R Z6849 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z748 79),(R Z4616 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,Z5562,Z1977,Z1977⟩,⟨(R u63 Z2824 63),(R Z6232 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3617,(R Z7030 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R Z7256 u82 82),(R u1 Z41 1)⟩,⟨(R u88 Z1228 88),Z4856,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z5807 u38 38),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z354,Z4172,(R (R Z7616 u104 104) u118 118),Z354⟩,⟨(R u28 (R u12 Z1413 12) 28),Z5178,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6012,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3249 127),(R Z6711 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4407,Z618,Z618⟩,⟨(R u100 Z1798 100),(R Z5303 u84 84),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2623 113),Z6149,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z6874,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z4680,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2040,Z5586,Z2040,Z2040⟩,⟨Z2870,(R Z6312 u85 85),Z2870,Z2870⟩,⟨Z3663,Z7055,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7283 u82 82),(R u65 Z116 65)⟩,⟨Z1282,Z4896,Z1282,Z1282⟩,⟨Z2317,Z5830,Z2317,Z2317⟩,⟨(R Z3120 u92 92),(R Z6634 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4204 u84 84),Z7758,(R u1 Z423 1)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5222 u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2505 u104 104),(R Z6040 u70 70),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3267 63),Z6742,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4462,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5463,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R Z2670 u36 36),(R (R Z6174 u82 82) u85 85),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,(R Z6900 u70 70),Z3495,Z3495⟩⟩,⟨⟨(R Z887 u22 22),Z4726,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2128,Z5648,Z2128,Z2128⟩,⟨(R u113 Z2940 113),Z6411,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3697,Z7131,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3749,Z7166,(R u1 Z7 1)⟩,⟨(R u28 Z978 28),(R Z4778 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u42 Z2151 42),Z5730,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2992,Z6551,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z200 1),Z4006,(R Z7378 u104 104),(R u1 Z200 1)⟩,⟨(R u94 Z1333 94),Z5107,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u42 Z2355 42),Z5883,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3182,(R Z6667 u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R Z4246 u84 84),(R Z7823 u104 104),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5249 u38 38) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z6088 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6777 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4547,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,Z5539,Z1918,Z1918⟩,⟨Z2764,(R Z6215 u82 82),Z2764,Z2764⟩,⟨Z3559,(R Z7008 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R (R Z7199 u82 82) u85 85),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),Z4824,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2217,Z5752,Z2217,Z2217⟩,⟨(R u63 Z3025 63),(R Z6576 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4123 u84 84),(R (R Z7471 u85 85) u104 104),(R u15 Z309 15)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5147,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2394,Z5967,Z2394,Z2394⟩,⟨(R Z3224 u118 118),Z6692,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4356,Z7841,(R u79 Z555 79)⟩,⟨(R u100 Z1750 100),(R (R Z5281 u38 38) u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2570 113),Z6130,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,Z6858,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z754 79),Z4630,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,Z5572,Z2002,Z2002⟩,⟨(R u127 Z2840 127),Z6256,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3632,(R Z7037 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R (R Z7265 u82 82) u104 104),(R u1 Z45 1)⟩,⟨Z1241,(R Z4872 u38 38),Z1241,Z1241⟩,⟨(R u42 Z2254 42),(R Z5812 u38 38),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u28 Z3087 28),Z6611,(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R Z376 u24 24),Z4180,(R Z7632 u118 118),(R Z376 u24 24)⟩,⟨Z1464,Z5187,Z1464,Z1464⟩,⟨Z2454,Z6020,Z2454,Z2454⟩,⟨(R u127 Z3253 127),(R Z6715 u70 70),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4422,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u100 Z1846 100),(R Z5307 u84 84),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2634 113),Z6155,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3455,Z6878,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z792 79),Z4694,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5603,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R Z2883 u24 24),(R (R Z6324 u85 85) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3680,Z7063,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3883,(R Z7287 u82 82),(R u65 Z127 65)⟩,⟨Z1287,(R Z5058 u84 84),Z1287,Z1287⟩,⟨Z2327,Z5834,Z2327,Z2327⟩,⟨Z3124,(R Z6640 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u84 84),(R Z7766 u118 118),(R u65 Z440 65)⟩,⟨(R u94 Z1539 94),(R Z5227 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2514 49),(R Z6063 u70 70),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z6747,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,Z4482,Z689,Z689⟩,⟨Z1886,Z5510,Z1886,Z1886⟩,⟨(R u100 Z2679 100),(R Z6194 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3501,(R (R (R Z6910 u70 70) u82 82) u104 104),Z3501,Z3501⟩⟩,⟨⟨Z922,(R Z4751 u84 84),Z922,Z922⟩,⟨(R Z2134 u106 106),Z5659,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2952 113),Z6436,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3713,Z7136,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7172 u118 118),(R u1 Z12 1)⟩,⟨(R u28 Z985 28),(R Z4783 u84 84),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u42 Z2155 42),Z5740,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3006,Z6559,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z238 65),Z4018,Z7385,(R u65 Z238 65)⟩,⟨Z1356,Z5112,Z1356,Z1356⟩,⟨Z2364,Z5938,Z2364,Z2364⟩,⟨(R Z3199 u30 30),Z6674,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4251 u84 84),(R Z7827 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5256 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2541,(R (R Z6095 u70 70) u118 118),Z2541,Z2541⟩,⟨Z3323,(R Z6811 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z735 15),(R Z4590 u38 38),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z5553 u38 38),Z1923,Z1923⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6222 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3589,(R (R Z7018 u70 70) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,(R Z7226 u82 82),(R u65 Z32 65)⟩,⟨(R Z1181 u85 85),Z4836,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2236,(R Z5793 u38 38),Z2236,Z2236⟩,⟨(R u127 Z3045 127),Z6584,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R Z7485 u85 85),(R u79 Z335 79)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5161 u38 38),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨Z2398,Z5996,Z2398,Z2398⟩,⟨(R u63 Z3235 63),Z6699,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4366,Z7850,(R u28 (R u12 Z573 12) 28)⟩,⟨Z1765,(R Z5287 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6136,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3392,(R Z6865 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4637,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z2022,Z5578,Z2022,Z2022⟩,⟨(R u127 Z2849 127),Z6283,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3641,(R Z7045 u82 82),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3863,(R (R Z7274 u82 82) u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨Z1259,Z4878,Z1259,Z1259⟩,⟨(R u100 Z2273 100),(R Z5816 u38 38),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3100,Z6619,Z3100,Z3100⟩⟩,⟨⟨(R u88 Z385 88),Z4188,(R Z7749 u104 104),(R u88 Z385 88)⟩,⟨(R u94 Z1480 94),(R Z5211 u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2478,Z6028,Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z6726 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4438,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1853 100),(R Z5311 u84 84),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2647,Z6160,Z2647,Z2647⟩,⟨Z3462,(R Z6891 u70 70),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4710,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u42 Z2093 42),Z5607,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u88 Z2903 88),(R Z6336 u85 85),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3686,(R Z7079 u85 85),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z141,Z3954,(R (R Z7292 u82 82) u118 118),Z141⟩,⟨(R u28 Z1292 28),(R Z5065 u84 84),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2338,Z5854,Z2338,Z2338⟩,⟨(R u63 Z3136 63),(R (R Z6645 u104 104) u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4220 u38 38) u84 84),(R Z7778 u104 104),(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R Z5232 u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u49 Z2522 49),(R Z6068 u70 70),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3291 127),(R (R Z6757 u82 82) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4518 u38 38),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1894 u38 38),Z5517,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u100 Z2687 100),(R Z6199 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3519,(R (R Z6914 u70 70) u82 82),Z3519,Z3519⟩⟩,⟨⟨Z939,Z4760,Z939,Z939⟩,⟨(R u42 Z2139 42),Z5694,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2958 113),(R Z6443 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3721,(R Z7152 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z7179 u82 82),(R u65 Z20 65)⟩,⟨Z1038,Z4814,Z1038,Z1038⟩,⟨(R u42 Z2159 42),Z5744,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R Z3014 u106 106),(R Z6564 u118 118),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z268 u22 22),Z4030,Z7394,(R Z268 u22 22)⟩,⟨(R Z1390 u92 92),Z5125,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2377,(R Z5954 u70 70),Z2377,Z2377⟩,⟨(R Z3203 u30 30),Z6680,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z512,Z4322,(R Z7831 u104 104),Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5262 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6100 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6843,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z744 79),(R Z4606 u38 38),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z5557 u38 38),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2808 63),(R (R Z6227 u82 82) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,(R Z7023 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7252 u82 82),(R u1 Z37 1)⟩,⟨(R u88 Z1218 88),Z4851,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2241,(R Z5803 u38 38),Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6592,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4156 u38 38),Z7604,(R u79 Z344 79)⟩,⟨(R u28 Z1409 28),Z5166,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3240 63),(R Z6704 u118 118),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u12 Z580 12),Z4378,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R Z1788 u36 36),(R Z5291 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2609 49),(R Z6144 u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,Z6869,Z3397,Z3397⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4646,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z2028 u104 104),Z5582,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6290,Z2859,Z2859⟩,⟨Z3647,(R Z7049 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7278 u82 82),(R u1 Z92 1)⟩,⟨Z1265,Z4890,Z1265,Z1265⟩,⟨(R (R Z2291 u76 76) u106 106),Z5826,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3111,Z6627,Z3111,Z3111⟩⟩,⟨⟨(R u1 Z408 1),(R Z4198 u84 84),(R Z7753 u104 104),(R u1 Z408 1)⟩,⟨(R u94 Z1529 94),(R Z5217 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2501 u104 104),(R (R Z6034 u70 70) u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3263 127),Z6735,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4454,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1860 100),Z5429,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2660,Z6167,Z2660,Z2660⟩,⟨Z3488,(R Z6895 u70 70),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4718,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2109,Z5628,Z2109,Z2109⟩,⟨(R u49 Z2921 49),(R (R Z6344 u85 85) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3691,Z7101,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z153,(R Z3984 u84 84),(R Z7330 u118 118),Z153⟩,⟨(R u28 Z1302 28),(R Z5070 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2344,Z5858,Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6652 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4233 u84 84),(R Z7789 u118 118),Z459⟩,⟨Z1553,(R Z5236 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R Z6078 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z6761 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4524,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1901,Z5528,Z1901,Z1901⟩,⟨(R u49 Z2705 49),(R (R Z6205 u82 82) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3525,(R Z6929 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R Z964 u84 84),Z4766,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u42 Z2143 42),(R Z5721 u38 38),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u42 Z2971 42),Z6536,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3735,(R (R Z7156 u104 104) u118 118),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3742,Z7162,(R u1 Z4 1)⟩,⟨(R u28 Z972 28),(R Z4773 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u42 Z2148 42),Z5727,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2982 42),Z6546,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4000,Z7359,(R (R Z188 u76 76) u84 84)⟩,⟨(R u94 Z1320 94),(R Z5093 u38 38),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2351,Z5865,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6660,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4239 u84 84),(R Z7819 u104 104),(R u12 Z471 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5245 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6084 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),Z6774,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4544,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1912,Z5536,Z1912,Z1912⟩,⟨(R u113 Z2743 113),(R Z6211 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3543,(R (R Z6999 u70 70) u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3773,(R (R Z7186 u82 82) u118 118),(R u65 Z25 65)⟩,⟨Z1142,Z4821,Z1142,Z1142⟩,⟨Z2211,Z5749,Z2211,Z2211⟩,⟨(R u63 Z3019 63),Z6571,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R (R Z7461 u85 85) u104 104),(R u15 Z302 15)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5144,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2388,(R Z5962 u82 82),Z2388,Z2388⟩,⟨(R u94 Z3216 94),Z6687,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z531 15),Z4348,Z7836,(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5267 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6110 u85 85),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z6851,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4620 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1978,Z5563,Z1978,Z1978⟩,⟨(R u63 Z2826 63),(R Z6234 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3618,(R Z7031 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R (R Z7258 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4857,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2248,(R Z5808 u38 38),Z2248,Z2248⟩,⟨Z3071,(R Z6603 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z360,Z4174,(R Z7617 u104 104),Z360⟩,⟨(R u28 (R u12 Z1414 12) 28),Z5179,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z6712 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4409,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u100 Z1799 100),(R Z5304 u84 84),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2624 113),Z6150,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z6875,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z768 15),Z4684,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2050,Z5587,Z2050,Z2050⟩,⟨Z2871,(R Z6316 u85 85),Z2871,Z2871⟩,⟨Z3665,Z7058,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7284 u82 82),(R u65 Z117 65)⟩,⟨Z1283,Z4897,Z1283,Z1283⟩,⟨Z2318,Z5831,Z2318,Z2318⟩,⟨(R Z3121 u92 92),(R Z6635 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4206 u84 84),Z7760,(R u1 Z426 1)⟩,⟨(R u94 Z1536 94),(R Z5223 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2509 49),(R Z6050 u70 70),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z6743,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z669,Z4466,Z669,Z669⟩,⟨(R (R u100 Z1869 100) u104 104),Z5495,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R Z2671 u36 36),(R (R Z6176 u82 82) u85 85),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3496,(R (R Z6907 u70 70) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z888,Z4728,Z888,Z888⟩,⟨(R Z2130 u106 106),Z5650,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2943 113),Z6412,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3703,Z7132,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3756,Z7169,(R u1 Z8 1)⟩,⟨(R u28 Z979 28),(R Z4780 u84 84),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u42 Z2152 42),Z5731,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z2995,Z6552,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z201 1),Z4007,(R Z7380 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5109,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2358,Z5915,Z2358,Z2358⟩,⟨Z3188,(R Z6668 u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u42 Z478 42),(R Z4248 u84 84),(R Z7824 u104 104),(R u42 Z478 42)⟩,⟨Z1606,(R Z5250 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2537 113),(R Z6090 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3319,(R (R Z6786 u85 85) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4548,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,Z5540,Z1919,Z1919⟩,⟨(R Z2774 u38 38),(R Z6216 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3560,(R Z7015 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3795,(R Z7217 u82 82),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),Z4825,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2224,(R Z5790 u38 38),Z2224,Z2224⟩,⟨(R u63 Z3030 63),Z6579,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4124 u84 84),(R (R (R Z7472 u85 85) u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R u28 Z1401 28),(R Z5157 u38 38),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2395 u106 106),Z5968,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u63 Z3232 63),(R Z6695 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4358,Z7843,(R u79 Z556 79)⟩,⟨(R u100 Z1751 100),(R (R Z5282 u38 38) u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2575 113),Z6131,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3375,Z6862,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z755 79),Z4632,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2015,Z5573,Z2015,Z2015⟩,⟨(R u127 Z2841 127),Z6264,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3633,(R (R Z7038 u82 82) u85 85),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R Z7267 u82 82),(R u65 Z63 65)⟩,⟨Z1242,(R Z4873 u38 38),Z1242,Z1242⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z5813 u38 38),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R u28 Z3091 28),Z6612,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z377 u24 24),Z4182,(R Z7734 u104 104),(R Z377 u24 24)⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨Z2475,(R Z6023 u118 118),Z2475,Z2475⟩,⟨(R u127 Z3254 127),(R Z6721 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4424,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u100 Z1847 100),(R Z5308 u84 84),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2635 113),Z6156,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z6880,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z793 79),Z4696,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2083,Z5604,Z2083,Z2083⟩,⟨(R Z2884 u24 24),(R Z6328 u85 85),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3682,Z7065,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R Z7289 u82 82),(R u65 Z128 65)⟩,⟨Z1288,(R Z5059 u84 84),Z1288,Z1288⟩,⟨Z2328,Z5835,Z2328,Z2328⟩,⟨(R u63 Z3125 63),(R Z6642 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4211 u84 84),Z7767,(R u65 Z441 65)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z5229 u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2515 49),(R Z6064 u70 70),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R Z6748 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z693,Z4494,Z693,Z693⟩,⟨Z1887,(R Z5512 u38 38),Z1887,Z1887⟩,⟨(R u100 Z2681 100),(R Z6195 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3505,(R (R Z6911 u70 70) u82 82),Z3505,Z3505⟩⟩,⟨⟨Z924,Z4754,Z924,Z924⟩,⟨Z2135,Z5660,Z2135,Z2135⟩,⟨(R u113 Z2953 113),Z6438,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3716,(R Z7138 u104 104),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,(R (R Z7173 u82 82) u85 85),(R u1 Z16 1)⟩,⟨Z986,Z4799,Z986,Z986⟩,⟨(R u42 Z2156 42),Z5741,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3009,Z6560,Z3009,Z3009⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4020,Z7387,(R (R Z244 u70 70) u85 85)⟩,⟨Z1382,Z5113,Z1382,Z1382⟩,⟨(R u42 Z2367 42),Z5939,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R Z3200 u30 30),Z6675,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4314,(R (R Z7828 u104 104) u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1659,(R Z5257 u84 84),Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R Z4592 u38 38),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1955,(R Z5554 u38 38),Z1955,Z1955⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6223 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3591,(R (R Z7019 u70 70) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,(R Z7248 u82 82),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4838,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2237,(R Z5794 u38 38),Z2237,Z2237⟩,⟨(R u127 Z3049 127),Z6587,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R Z7590 u104 104),(R u79 Z340 79)⟩,⟨(R u28 Z1405 28),(R Z5162 u38 38),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2399 u106 106),Z5999,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3237 63),Z6700,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u12 Z574 12),Z4368,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1782,(R Z5288 u84 84),Z1782,Z1782⟩,⟨(R u49 Z2598 49),Z6139,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3393,(R Z6866 u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z760 15),Z4638,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2024 u104 104),Z5579,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),(R Z6286 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3642,(R (R Z7046 u82 82) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7275 u82 82) u104 104),Z88⟩,⟨Z1260,Z4879,Z1260,Z1260⟩,⟨Z2274,Z5823,Z2274,Z2274⟩,⟨Z3105,Z6620,Z3105,Z3105⟩⟩,⟨⟨(R u88 Z396 88),(R Z4194 u84 84),(R Z7750 u104 104),(R u88 Z396 88)⟩,⟨(R Z1499 u85 85),(R (R Z5213 u38 38) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2479,(R Z6030 u70 70),Z2479,Z2479⟩,⟨(R u127 Z3259 127),(R Z6727 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4440,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1854 100),(R Z5312 u84 84),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2652,(R Z6162 u118 118),Z2652,Z2652⟩,⟨Z3463,(R Z6892 u70 70),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4712,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,(R Z5621 u38 38),Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6338 u85 85),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3688,(R Z7081 u85 85),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3978,(R Z7304 u85 85),(R u12 Z146 12)⟩,⟨Z1296,(R Z5067 u84 84),Z1296,Z1296⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R (R Z6647 u104 104) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4222 u84 84),(R Z7779 u104 104),(R u65 Z450 65)⟩,⟨(R u94 Z1545 94),(R Z5233 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2524 49),(R Z6072 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),(R Z6758 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z697 u30 30),(R Z4519 u38 38),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1896 u38 38),Z5518,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u100 Z2690 100),(R Z6200 u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3521,(R (R (R Z6915 u70 70) u82 82) u118 118),Z3521,Z3521⟩⟩,⟨⟨Z940,Z4763,Z940,Z940⟩,⟨(R u42 Z2140 42),(R Z5717 u38 38),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z2961,(R Z6444 u118 118),Z2961,Z2961⟩,⟨Z3722,(R Z7153 u104 104),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R (R Z7181 u82 82) u104 104),(R u65 Z21 65)⟩,⟨(R Z1046 u22 22),Z4815,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2160 42),Z5745,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R Z3015 u106 106),Z6565,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4032,(R Z7395 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1392 u92 92),(R Z5139 u38 38),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2378,(R Z5955 u70 70),Z2378,Z2378⟩,⟨Z3209,(R Z6682 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4324,(R (R Z7832 u104 104) u118 118),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5263 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6103 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6844,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z745 79),(R Z4608 u38 38),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z5558 u38 38),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2811 63),(R (R Z6228 u82 82) u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,(R Z7026 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R Z7253 u82 82),(R u1 Z38 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4853,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2242,(R Z5804 u38 38),Z2242,Z2242⟩,⟨(R u127 Z3057 127),(R Z6595 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4158,(R Z7612 u104 104),(R u79 Z346 79)⟩,⟨(R u28 (R u12 Z1410 12) 28),Z5167,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6007,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6706,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4388 u38 38),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R Z1789 u36 36),(R Z5298 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6146,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,Z6870,Z3399,Z3399⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4648,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z2029,Z5583,Z2029,Z2029⟩,⟨Z2860,Z6292,Z2860,Z2860⟩,⟨Z3649,(R Z7050 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7279 u82 82),(R u1 Z102 1)⟩,⟨Z1271,Z4892,Z1271,Z1271⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3114,Z6628,Z3114,Z3114⟩⟩,⟨⟨(R u1 Z414 1),(R Z4199 u84 84),Z7754,(R u1 Z414 1)⟩,⟨(R u94 Z1530 94),(R Z5218 u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2502 u104 104),(R (R Z6035 u70 70) u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3264,Z6738,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z657 79),Z4456,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1864 100),(R Z5445 u38 38),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2665,Z6168,Z2665,Z2665⟩,⟨Z3489,(R Z6896 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4720,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2121,Z5630,Z2121,Z2121⟩,⟨(R u49 Z2927 49),(R Z6347 u85 85),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3692,Z7102,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3992,Z7331,(R u12 Z158 12)⟩,⟨(R u28 Z1303 28),(R Z5071 u84 84),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2345,Z5859,Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6654,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4234 u84 84),(R (R Z7801 u104 104) u118 118),(R u12 Z460 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5238 u38 38) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6079 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z710,Z4536,Z710,Z710⟩,⟨Z1905,Z5529,Z1905,Z1905⟩,⟨(R u49 Z2706 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,(R (R Z6964 u70 70) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R Z965 u84 84),(R Z4769 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u42 Z2144 42),(R Z5722 u38 38),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u42 Z2977 42),Z6539,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3737,(R Z7157 u104 104),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3746,Z7163,(R u1 Z5 1)⟩,⟨Z973,(R (R Z4775 u38 38) u84 84),Z973,Z973⟩,⟨(R u42 Z2149 42),Z5728,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u42 Z2984 42),Z6547,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z194,Z4002,Z7361,Z194⟩,⟨(R u94 Z1321 94),Z5102,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2352,Z5867,Z2352,Z2352⟩,⟨Z3175,Z6663,Z3175,Z3175⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z4240 u84 84),(R Z7820 u104 104),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5246 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R Z6086 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,Z6775,Z3316,Z3316⟩⟩,⟨⟨(R u15 Z728 15),Z4545,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1913,Z5537,Z1913,Z1913⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6212 u82 82),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3553,(R Z7000 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3774,(R Z7187 u82 82),(R u65 Z26 65)⟩,⟨(R Z1153 u24 24),Z4822,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u63 Z3023 63),Z6572,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4121 u84 84),(R (R Z7469 u85 85) u104 104),(R u15 Z305 15)⟩,⟨(R u28 Z1398 28),Z5145,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2389,(R Z5963 u82 82),Z2389,Z2389⟩,⟨(R u94 Z3219 94),Z6688,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z550 79),Z4350,Z7839,(R u79 Z550 79)⟩,⟨Z1712,(R (R Z5277 u38 38) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R Z6112 u85 85),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,Z6855,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z752 79),Z4626,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1998,Z5564,Z1998,Z1998⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3619,(R Z7033 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R Z7260 u82 82),(R u1 Z43 1)⟩,⟨Z1235,Z4858,Z1235,Z1235⟩,⟨(R u12 Z2249 12),(R Z5810 u38 38),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3085,Z6608,Z3085,Z3085⟩⟩,⟨⟨Z364,Z4176,Z7626,Z364⟩,⟨(R u28 Z1416 28),Z5183,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),(R Z6713 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4411,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1800 100),(R Z5305 u84 84),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),Z6151,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z6876 u118 118),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z786 79),Z4688,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5599 u38 38),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2881 u24 24),(R Z6320 u85 85),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3668,(R Z7061 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R (R Z7285 u82 82) u118 118),(R u65 Z118 65)⟩,⟨Z1285,Z4899,Z1285,Z1285⟩,⟨Z2319,Z5832,Z2319,Z2319⟩,⟨(R Z3122 u92 92),(R Z6636 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4208 u84 84),Z7762,(R u65 Z434 65)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R Z5224 u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u49 Z2510 49),(R Z6051 u70 70),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z6744,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R (R u100 Z1870 100) u104 104),Z5499,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R Z2673 u36 36),(R Z6182 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3498,(R (R Z6908 u70 70) u82 82),Z3498,Z3498⟩⟩,⟨⟨(R Z889 u22 22),Z4730,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2131 u106 106),(R Z5654 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2946 113),(R Z6423 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3708,Z7133,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R Z7170 u118 118),(R u1 Z9 1)⟩,⟨Z980,(R Z4781 u84 84),Z980,Z980⟩,⟨(R u42 Z2153 42),Z5738,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3002,Z6555,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z211 1),Z4008,(R (R Z7381 u104 104) u118 118),(R u1 Z211 1)⟩,⟨Z1341,Z5110,Z1341,Z1341⟩,⟨(R u42 Z2360 42),Z5931,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3194,Z6671,Z3194,Z3194⟩⟩,⟨⟨(R Z506 u76 76),(R Z4249 u84 84),(R (R Z7825 u104 104) u118 118),(R Z506 u76 76)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5254 u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2538 113),(R Z6091 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R Z6787 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z733 15),Z4550,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1920,Z5541,Z1920,Z1920⟩,⟨(R Z2775 u22 22),(R Z6219 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3566,(R (R Z7016 u70 70) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R (R Z7220 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),Z4827,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R Z5791 u38 38),Z2229,Z2229⟩,⟨(R u63 Z3036 63),Z6580,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4130,(R (R Z7473 u85 85) u104 104),(R u79 Z328 79)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5159 u38 38),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R Z2396 u106 106),Z5991,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3233 63),(R Z6696 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,Z7845,(R u79 Z557 79)⟩,⟨(R u100 Z1754 100),(R (R Z5283 u38 38) u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6132,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3378,(R Z6863 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),Z4634,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2016,Z5575,Z2016,Z2016⟩,⟨(R u127 Z2846 127),Z6276,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3635,(R Z7043 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R (R Z7272 u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z1256,(R Z4874 u38 38),Z1256,Z1256⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z5814 u38 38),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3092,Z6615,Z3092,Z3092⟩⟩,⟨⟨(R Z378 u24 24),Z4184,Z7736,(R Z378 u24 24)⟩,⟨(R Z1470 u30 30),(R Z5208 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2476,(R Z6024 u118 118),Z2476,Z2476⟩,⟨(R u127 Z3255 127),(R (R Z6724 u70 70) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4426,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1848 100),(R Z5309 u84 84),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2636 113),Z6158,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z6883 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z794 79),Z4700,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u42 Z2084 42),Z5605,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z2885 u24 24),(R Z6330 u85 85),(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3683,Z7067,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R (R Z7290 u82 82) u118 118),(R u65 Z129 65)⟩,⟨(R u28 Z1290 28),(R Z5062 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2329,Z5836,Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R Z6643 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4212 u84 84),(R Z7768 u118 118),(R u65 Z446 65)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5230 u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2518 49),(R Z6066 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3273 63),(R Z6751 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4502,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1892 u38 38),Z5515,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2684,(R Z6196 u82 82),Z2684,Z2684⟩,⟨Z3506,(R (R Z6912 u70 70) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z935,Z4757,Z935,Z935⟩,⟨(R u42 Z2137 42),Z5661,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2955 113),Z6439,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3718,Z7144,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7175 u82 82),(R u1 Z18 1)⟩,⟨(R u28 Z990 28),Z4802,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u42 Z2157 42),Z5742,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R Z3012 u106 106),(R Z6562 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z249,Z4026,Z7389,Z249⟩,⟨(R Z1388 u92 92),Z5114,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2372 u38 38),Z5943,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3201 u30 30),Z6676,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z510 u106 106),Z4318,(R Z7829 u104 104),(R Z510 u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5259 u38 38) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6098 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R Z6841 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z742 79),(R Z4600 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5555 u38 38),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6224 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3595,(R (R Z7021 u70 70) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3813,(R (R Z7250 u82 82) u104 104),Z35⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4847,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2238,(R Z5795 u38 38),Z2238,Z2238⟩,⟨(R u127 Z3050 127),Z6588,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4145,Z7592,(R u79 Z341 79)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5163 u38 38),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R Z2400 u106 106),Z6000,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3238 63),(R Z6702 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u28 (R u12 Z577 12) 28),Z4370,(R u28 (R u12 Z577 12) 28),(R u28 (R u12 Z577 12) 28)⟩,⟨(R Z1786 u36 36),(R Z5289 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2607 49),Z6140,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3394,(R (R Z6867 u104 104) u118 118),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z761 15),Z4640,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2025 u104 104),Z5580,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6287 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3644,(R Z7047 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R (R (R Z7276 u82 82) u104 104) u118 118),(R u1 Z90 1)⟩,⟨Z1262,Z4880,Z1262,Z1262⟩,⟨(R u100 Z2276 100),Z5824,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3108,(R Z6623 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4196 u84 84),(R Z7751 u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R u94 Z1527 94),(R Z5214 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2492,(R Z6031 u70 70),Z2492,Z2492⟩,⟨(R u127 Z3260 127),(R Z6728 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1858 100),Z5418,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2654,(R Z6163 u118 118),Z2654,Z2654⟩,⟨Z3465,(R Z6893 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4714,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2099,(R Z5622 u38 38),Z2099,Z2099⟩,⟨Z2912,(R Z6339 u85 85),Z2912,Z2912⟩,⟨Z3689,Z7097,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z147,Z3980,(R Z7325 u104 104),Z147⟩,⟨Z1297,(R Z5068 u84 84),Z1297,Z1297⟩,⟨Z2342,Z5856,Z2342,Z2342⟩,⟨(R u63 Z3139 63),(R (R Z6648 u104 104) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4224 u84 84),(R (R Z7780 u104 104) u118 118),(R u65 Z452 65)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5234 u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2525 113),(R (R Z6075 u70 70) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z6759 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4520 u38 38),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1899,Z5519,Z1899,Z1899⟩,⟨(R Z2695 u84 84),(R Z6203 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3522,(R Z6919 u70 70),Z3522,Z3522⟩⟩,⟨⟨Z941,Z4764,Z941,Z941⟩,⟨(R u42 Z2141 42),(R Z5719 u38 38),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2965,Z6448,Z2965,Z2965⟩,⟨Z3724,(R Z7154 u104 104),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R Z7183 u82 82),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R Z4817 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2189,Z5746,Z2189,Z2189⟩,⟨(R Z3016 u106 106),Z6566,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4034,Z7396,(R (R Z271 u22 22) u38 38)⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨Z2382,(R Z5956 u70 70),Z2382,Z2382⟩,⟨(R u94 Z3210 94),(R Z6683 u118 118),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4326,Z7833,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6104 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6846 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z746 79),(R Z4610 u38 38),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5560,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6230 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z7027 u70 70),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R Z7254 u82 82),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4854,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 Z2243 42),(R Z5805 u38 38),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3061 127),(R Z6596 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4160,(R Z7613 u104 104),Z349⟩,⟨(R u28 (R u12 Z1411 12) 28),Z5168,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6008,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3247 63),Z6707,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4405,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R u100 Z1796 100),(R Z5299 u84 84),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2621 113),Z6147,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R Z6872 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4676,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2038,Z5584,Z2038,Z2038⟩,⟨Z2862,(R Z6310 u85 85),Z2862,Z2862⟩,⟨Z3651,(R (R Z7051 u82 82) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3876,(R Z7280 u82 82),(R u1 Z104 1)⟩,⟨Z1273,Z4894,Z1273,Z1273⟩,⟨Z2300,Z5828,Z2300,Z2300⟩,⟨Z3118,(R Z6631 u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u1 Z415 1),(R Z4200 u84 84),Z7755,(R u1 Z415 1)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R Z5220 u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨Z2503,(R (R Z6036 u70 70) u82 82),Z2503,Z2503⟩,⟨(R u63 Z3265 63),Z6740,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4458,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5460,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2668 u36 36),(R Z6170 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,(R Z6897 u70 70),Z3491,Z3491⟩⟩,⟨⟨(R Z885 u22 22),Z4722,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z2122,Z5639,Z2122,Z2122⟩,⟨(R u49 Z2930 49),(R Z6348 u85 85),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3694,Z7106,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3993,(R Z7355 u104 104),(R Z164 u36 36)⟩,⟨(R u28 Z1304 28),(R Z5072 u84 84),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6655,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z4235 u84 84),(R Z7802 u104 104),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5239 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R Z6080 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R Z6764 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4538,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1906,Z5530,Z1906,Z1906⟩,⟨(R u49 Z2707 49),(R (R Z6207 u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,(R Z6970 u70 70),Z3539,Z3539⟩⟩,⟨⟨(R Z966 u84 84),(R Z4770 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u42 Z2145 42),(R Z5723 u38 38),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z2978,Z6540,Z2978,Z2978⟩,⟨Z3738,Z7158,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3747,(R Z7165 u118 118),(R u1 Z6 1)⟩,⟨Z974,(R Z4776 u84 84),Z974,Z974⟩,⟨(R u42 Z2150 42),Z5729,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2987,Z6548,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z199 1),Z4005,(R Z7363 u104 104),(R u1 Z199 1)⟩,⟨Z1324,Z5104,Z1324,Z1324⟩,⟨(R u42 Z2354 42),Z5869,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3177,Z6664,Z3177,Z3177⟩⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z4242 u84 84),(R Z7822 u104 104),(R u42 (R u12 Z474 12) 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5247 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6087 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z6776,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),Z4546,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1917,Z5538,Z1917,Z1917⟩,⟨Z2755,(R Z6214 u82 82),Z2755,Z2755⟩,⟨Z3555,(R (R Z7002 u70 70) u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3793,(R (R (R Z7195 u82 82) u85 85) u104 104),(R u65 Z27 65)⟩,⟨(R Z1154 u24 24),Z4823,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,Z5751,Z2214,Z2214⟩,⟨(R u63 Z3024 63),(R Z6575 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4122 u84 84),(R (R Z7470 u85 85) u104 104),(R u15 Z308 15)⟩,⟨(R u28 Z1399 28),Z5146,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2390,(R Z5964 u82 82),Z2390,Z2390⟩,⟨(R u94 Z3222 94),Z6691,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z551 79),Z4352,(R Z7840 u118 118),(R u79 Z551 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5279 u38 38) u84 84),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2569 113),Z6120,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z6856 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z753 79),Z4628,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2001,Z5565,Z2001,Z2001⟩,⟨(R u127 Z2837 127),Z6255,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3620,(R (R Z7034 u70 70) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R Z7262 u82 82),(R u1 Z44 1)⟩,⟨Z1236,(R Z4868 u38 38),Z1236,Z1236⟩,⟨(R u12 Z2252 12),(R Z5811 u38 38),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u28 Z3086 28),Z6610,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z366,Z4178,Z7631,Z366⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6019,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6714 u70 70) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4420,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z5306 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z6152,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z6877,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z788 79),Z4692,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5600,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2882 u24 24),(R (R Z6323 u85 85) u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3670,Z7062,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3882,(R Z7286 u82 82),(R u65 Z126 65)⟩,⟨Z1286,Z4901,Z1286,Z1286⟩,⟨Z2326,Z5833,Z2326,Z2326⟩,⟨(R Z3123 u92 92),(R Z6639 u104 104),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4209 u84 84),Z7765,(R u65 Z437 65)⟩,⟨(R u94 Z1538 94),(R (R Z5226 u38 38) u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2511 49),(R Z6062 u70 70),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z6746 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z676,Z4470,Z676,Z676⟩,⟨Z1871,Z5509,Z1871,Z1871⟩,⟨Z2678,(R Z6184 u82 82),Z2678,Z2678⟩,⟨Z3500,(R (R Z6909 u70 70) u82 82),Z3500,Z3500⟩⟩,⟨⟨Z917,Z4732,Z917,Z917⟩,⟨(R Z2133 u106 106),Z5655,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2947 113),Z6430,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3710,Z7134,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3759,Z7171,(R u1 Z11 1)⟩,⟨(R u28 Z984 28),(R Z4782 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u42 Z2154 42),Z5739,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3004,Z6556,Z3004,Z3004⟩⟩,⟨⟨(R u1 Z213 1),(R Z4016 u38 38),(R Z7382 u104 104),(R u1 Z213 1)⟩,⟨(R u28 Z1343 28),Z5111,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u42 Z2361 42),Z5935,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3198,Z6672,Z3198,Z3198⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4250 u84 84),(R Z7826 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5255 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2540 113),(R Z6092 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R Z6788 u85 85),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),Z4552,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1922,(R Z5551 u38 38),Z1922,Z1922⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6220 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3585,(R (R Z7017 u70 70) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,(R Z7222 u82 82),(R u65 Z31 65)⟩,⟨Z1174,(R Z4829 u38 38),Z1174,Z1174⟩,⟨Z2230,(R Z5792 u38 38),Z2230,Z2230⟩,⟨(R u63 Z3037 63),Z6583,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R (R Z7481 u85 85) u118 118),(R u79 Z331 79)⟩,⟨(R u28 Z1403 28),(R Z5160 u38 38),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2397 u106 106),Z5992,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3234 63),Z6697,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z567 12),Z4362,(R Z7848 u118 118),(R u12 Z567 12)⟩,⟨(R Z1763 u106 106),(R (R Z5284 u38 38) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2594,Z6135,Z2594,Z2594⟩,⟨Z3380,(R Z6864 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z758,Z4636,Z758,Z758⟩,⟨Z2019,Z5577,Z2019,Z2019⟩,⟨(R u127 Z2847 127),Z6280,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3639,(R Z7044 u82 82),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R (R Z7273 u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z1257,Z4877,Z1257,Z1257⟩,⟨(R u12 Z2261 12),(R Z5815 u38 38),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3099,Z6616,Z3099,Z3099⟩⟩,⟨⟨(R Z379 u24 24),Z4186,Z7743,(R Z379 u24 24)⟩,⟨(R Z1471 u30 30),(R Z5210 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2477,Z6027,Z2477,Z2477⟩,⟨(R u127 Z3257 127),(R Z6725 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4436 u38 38),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u100 Z1852 100),(R Z5310 u84 84),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2645,Z6159,Z2645,Z2645⟩,⟨Z3460,(R (R Z6884 u70 70) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z810 u76 76),Z4708,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u42 Z2089 42),Z5606,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u88 Z2892 88),(R Z6332 u85 85),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3684,(R Z7077 u85 85),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3950,(R Z7291 u82 82),(R u65 Z130 65)⟩,⟨(R u28 Z1291 28),(R (R Z5064 u38 38) u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2330,Z5853,Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R Z6644 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4218 u38 38) u84 84),(R Z7777 u104 104),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R Z5231 u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u49 Z2521 49),(R Z6067 u70 70),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3274 63),(R Z6754 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4517 u38 38),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1893 u38 38),Z5516,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u100 Z2685 100),(R Z6198 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3517,(R (R Z6913 u70 70) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z936,(R Z4759 u38 38),Z936,Z936⟩,⟨(R u42 Z2138 42),(R Z5677 u38 38),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2956 113),Z6440,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3719,(R Z7145 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R Z7178 u82 82),(R u65 Z19 65)⟩,⟨Z1037,Z4813,Z1037,Z1037⟩,⟨(R u42 Z2158 42),Z5743,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z3013,(R Z6563 u118 118),Z3013,Z3013⟩⟩,⟨⟨Z258,Z4028,Z7392,Z258⟩,⟨(R Z1389 u92 92),Z5116,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2376,Z5951,Z2376,Z2376⟩,⟨(R Z3202 u30 30),Z6679,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4320,(R (R Z7830 u104 104) u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5260 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6099 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z743 79),(R Z4604 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5556 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2806,(R (R Z6226 u82 82) u118 118),Z2806,Z2806⟩,⟨Z3596,(R Z7022 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,(R Z7251 u82 82),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4850 u38 38),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2240,(R Z5802 u38 38),Z2240,Z2240⟩,⟨(R u127 Z3051 127),Z6591,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4146,Z7596,(R u79 Z343 79)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5164 u38 38),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2401,(R Z6003 u104 104),Z2401,Z2401⟩,⟨(R u63 Z3239 63),(R Z6703 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4372,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1787 u36 36),(R Z5290 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2608 49),(R Z6143 u104 104),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3395,(R Z6868 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z762 15),Z4642,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),Z5581,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,(R Z6288 u118 118),Z2855,Z2855⟩,⟨Z3645,(R Z7048 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R (R Z7277 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z1264,Z4881,Z1264,Z1264⟩,⟨(R u100 Z2285 100),Z5825,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3109,(R Z6624 u118 118),Z3109,Z3109⟩⟩,⟨⟨Z406,(R Z4197 u84 84),(R (R Z7752 u104 104) u118 118),Z406⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z5216 u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2493,(R Z6032 u70 70),Z2493,Z2493⟩,⟨(R u127 Z3261 127),(R Z6731 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4452,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1859 100),Z5427,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2658,(R Z6164 u118 118),Z2658,Z2658⟩,⟨Z3467,(R (R Z6894 u70 70) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4716,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2102,Z5627,Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R Z6340 u85 85),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3690,(R Z7100 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z3982 u84 84),Z7329,(R u12 Z152 12)⟩,⟨Z1298,(R Z5069 u84 84),Z1298,Z1298⟩,⟨Z2343,Z5857,Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6651 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4232 u84 84),(R Z7781 u104 104),Z455⟩,⟨(R u94 Z1549 94),(R Z5235 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2526 113),(R (R Z6076 u70 70) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z6760 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z4522,Z704,Z704⟩,⟨Z1900,Z5521,Z1900,Z1900⟩,⟨Z2700,(R Z6204 u82 82),Z2700,Z2700⟩,⟨Z3524,(R (R Z6925 u70 70) u104 104),Z3524,Z3524⟩⟩,⟨⟨Z960,Z4765,Z960,Z960⟩,⟨(R u42 Z2142 42),(R Z5720 u38 38),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u42 Z2968 42),Z6535,(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3733,(R Z7155 u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z7184 u82 82),(R u65 Z23 65)⟩,⟨Z1129,Z4818,Z1129,Z1129⟩,⟨Z2191,Z5747,Z2191,Z2191⟩,⟨(R Z3017 u106 106),Z6567,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4038,(R Z7422 u85 85),(R (R Z272 u22 22) u38 38)⟩,⟨(R u28 Z1395 28),Z5142,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2383,Z5959,Z2383,Z2383⟩,⟨(R u94 Z3213 94),(R Z6684 u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4336 u38 38),Z7834,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5265 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6106,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,Z6847,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z4612 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5561,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z2815 63),(R Z6231 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,(R (R Z7029 u70 70) u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R (R Z7255 u82 82) u118 118),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4855,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2245 42),(R Z5806 u38 38),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3062 127),Z6599,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4168,(R Z7615 u104 104),Z353⟩,⟨(R u28 Z1412 28),Z5169,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6011,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3248 127),Z6708,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u12 Z587 12),Z4406,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u100 Z1797 100),(R Z5301 u84 84),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3433,Z6873,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z766 15),Z4678,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2039,Z5585,Z2039,Z2039⟩,⟨Z2865,(R Z6311 u85 85),Z2865,Z2865⟩,⟨Z3661,(R Z7052 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7282 u82 82),(R u65 Z115 65)⟩,⟨Z1274,Z4895,Z1274,Z1274⟩,⟨Z2316,Z5829,Z2316,Z2316⟩,⟨(R Z3119 u92 92),(R Z6632 u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4202 u84 84),Z7756,(R u1 Z420 1)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z5221 u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2504 u104 104),(R Z6038 u70 70),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3266 63),(R Z6741 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4460,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5462,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2669,(R Z6172 u82 82),Z2669,Z2669⟩,⟨Z3493,(R Z6898 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R Z886 u22 22),Z4724,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z2125,Z5643,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6410,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3696,(R Z7130 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3995,Z7356,(R u100 Z174 100)⟩,⟨Z1308,Z5088,Z1308,Z1308⟩,⟨Z2348,Z5863,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6656,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z465,(R Z4236 u84 84),(R Z7810 u118 118),Z465⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5243 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6082 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z6769,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4540,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1907,(R Z5533 u38 38),Z1907,Z1907⟩,⟨(R u49 Z2719 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R (R Z6994 u70 70) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R Z967 u84 84),(R Z4771 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u42 Z2146 42),(R Z5724 u38 38),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2979 42),(R Z6543 u104 104),(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3739,Z7159,Z3739,Z3739⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31087 ok31087)
