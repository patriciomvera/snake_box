import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s36085 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7453331363877431509012) (lf 57349)) (node (lf 221199) (lf 123156241973344) (lf 221199) (lf 221199)) (node (lf 43435608825863) (lf 963872580610506804) (lf 43435608825863) (lf 43435608825863)) (node (lf 13282196226605860028488) (lf 105014501244966) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1122313) (lf 3490139) (lf 7453367401470543560740) (lf 1122313)) (node (lf 1908903) (lf 1135030259721961488) (lf 1908903) (lf 1908903)) (node (lf 13893165199) (lf 113262180548666) (lf 13893165199) (lf 13893165199)) (node (lf 16309182643) (lf 1062957271447494724) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 109964249595920) (lf 8117414167024857743410) (lf 5570453523)) (node (lf 1089973376418857106) (lf 138548666662936) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5973286937) (lf 136354072559706) (lf 5973286937) (lf 5973286937)) (node (lf 70926889492573) (lf 6936723444023752441864) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 101715631349909) (lf 119857706909748) (lf 8560235113882099269700) (lf 101715631349909)) (node (lf 94905178124558541550665754) (lf 9150548916650155622428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 909832137485139980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211529) (lf 6936723446222775697420) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3473729) (lf 8560199058696801173524) (lf 1204359)) (node (lf 1564815) (lf 85765396856848) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 1008916274136809524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 3309923) (lf 8560280132286187012132) (lf 900803497552822404)) (node (lf 10994520702000933650442) (lf 963853888912736280) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 63228026216531) (lf 15033172032) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 990907379560972370) (lf 7986667575) (lf 7986667575))) (node (node (lf 3556974613) (lf 900827138058944536) (lf 7305757431078695960632) (lf 3556974613)) (node (lf 1499191) (lf 1116978477548290076) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 105014367084580) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056891) (lf 7305739390291907379208) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 963877535123947578) (lf 1044956066809086040) (lf 6107389979)) (node (lf 33539064504349) (lf 963870381587218478) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 828743701672427540) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 8560181039900245147660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 8117315080136474017828) (lf 4630618117)) (node (lf 1335331) (lf 4295393296) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1135030259721961524) (lf 13490512069) (lf 13490512069)) (node (lf 16980484331) (lf 101160975851576) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 3482023) (lf 8707709970787567370278) (lf 13624369291)) (node (lf 1941669) (lf 7379517368183718068248) (lf 1941669) (lf 1941669)) (node (lf 6241853509) (lf 113263120072776) (lf 6241853509) (lf 6241853509)) (node (lf 13872528070710259417144) (lf 6051162634893771505672) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175955) (lf 89620667170844) (lf 8560199078488010473528) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 837755296893321244) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369947) (lf 882780300131205128) (lf 8389369947) (lf 8389369947)) (node (lf 2056383) (lf 7453367386077380771848) (lf 2056383) (lf 2056383))) (node (node (lf 33537050976269) (lf 138546787123235) (lf 33537050976269) (lf 33537050976269)) (node (lf 532543) (lf 927851479636181038) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1044916484390510612) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 8707601874500905631764) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3342675) (lf 6936804524210208047140) (lf 1543577607)) (node (lf 1876133) (lf 136347495432208) (lf 1876133) (lf 1876133)) (node (lf 120410416439435) (lf 12214730806) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 990896933999181884) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 3359103) (lf 7305793452179133595690) (lf 3154239495)) (node (lf 63225610018867) (lf 1008889885857677336) (lf 63225610018867) (lf 63225610018867)) (node (lf 1108007568553853078) (lf 9150566955237920948296) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8255332443) (lf 7748299118475156291592) (lf 8255332443) (lf 8255332443))) (node (node (lf 48929945346057) (lf 138546786975779) (lf 909830484728037436) (lf 48929945346057)) (node (lf 11511308765289750364184) (lf 1134992876326354972) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138553499295900) (lf 666609717040283660) (lf 138553499295900) (lf 138553499295900)) (node (lf 8657838145) (lf 6789068428839538032652) (lf 8657838145) (lf 8657838145))) (node (node (lf 121506840682637) (lf 15033172003) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 1008926169741606958) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 105014367027236) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 6936777493816350752788) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 155655) (lf 3277113) (lf 8560136008302017871892) (lf 155655)) (node (lf 778255) (lf 1135030264486920288) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 109955995140148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899593) (lf 1062940778773078054) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9739988966106397196292) (lf 3342685) (lf 8560172045895129923620) (lf 9739988966106397196292)) (node (lf 1515685) (lf 6715317487938654404632) (lf 1515685) (lf 1515685)) (node (lf 15101190345) (lf 963872582355566650) (lf 15101190345) (lf 15101190345)) (node (lf 138555110080740) (lf 945864779774967878) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 14161191059) (lf 119857706909712) (lf 882803389405626418) (lf 14161191059)) (node (lf 31339638579221) (lf 9298122867041077215256) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769369) (lf 138553498501216) (lf 66526963769369) (lf 66526963769369)) (node (lf 14020102025499227422780) (lf 7231889363602151653384) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 720660063086346376) (lf 7516741684) (lf 1062957271447437380) (lf 720660063086346376)) (node (lf 138001394393267) (lf 9150593952646429409308) (lf 138001394393267) (lf 138001394393267)) (node (lf 827459) (lf 105012756414476) (lf 827459) (lf 827459)) (node (lf 3326217) (lf 6936804511016068513804) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335435) (lf 3178821) (lf 8707809040083765051412) (lf 1335435)) (node (lf 4362346525) (lf 1008892084880637968) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 14630469684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885787659) (lf 3309929) (lf 7231925408891845099558) (lf 2885787659)) (node (lf 15772115115) (lf 1134990677302951960) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 1008919572671742016) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 1062964968028889170) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657349) (lf 13087473688) (lf 8560136028093227171896) (lf 86321931657349)) (node (lf 65424767508503) (lf 85766202359836) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003407855819) (lf 860268901815189512) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 8117396129536604045320) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 109962102112320) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311925) (lf 102258876825646) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990891) (lf 882786897200971796) (lf 1990891) (lf 1990891)) (node (lf 3522841) (lf 6125057704176870785044) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 7305676355290286866468) (lf 9463472261)) (node (lf 417827) (lf 138546787024912) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 900819985864589366) (lf 15638012101) (lf 15638012101)) (node (lf 7584211051) (lf 990896933730746424) (lf 7584211051) (lf 7584211051))) (node (node (lf 15944059559947) (lf 3375481) (lf 8560172046994641551398) (lf 15944059559947)) (node (lf 12684927117) (lf 819738702581776408) (lf 12684927117) (lf 12684927117)) (node (lf 1531274456747098132) (lf 13422690376) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 13872528070709319761976) (lf 7231754255613330292744) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10268893331) (lf 10940022812) (lf 1044936275599753272) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 8264979100320919928860) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 909801897895477256) (lf 6510321693) (lf 6510321693)) (node (lf 1958079) (lf 8560172030501967134728) (lf 1958079) (lf 1958079))) (node (node (lf 85835946946058649289785356) (lf 927851479636181059) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 14362001454) (lf 1564859) (lf 1564859)) (node (lf 1941733) (lf 860280998322323492) (lf 1941733) (lf 1941733)) (node (lf 3309861) (lf 7305658332095684329492) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3539285) (lf 828752497295687716) (lf 2617434119)) (node (lf 56628003266567) (lf 1117002666804314128) (lf 56628003266567) (lf 56628003266567)) (node (lf 1053955576127045770) (lf 1116992771199991862) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986896947) (lf 891820484734795844) (lf 7986896947) (lf 7986896947))) (node (node (lf 113259295359110) (lf 3473791) (lf 8560172049193664806954) (lf 113259295359110)) (node (lf 63225878437907) (lf 109961363914776) (lf 63225878437907) (lf 63225878437907)) (node (lf 8120901719) (lf 117661569302606) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 8707529810309797806088) (lf 16980599019) (lf 16980599019))) (node (node (lf 48930482233353) (lf 102265520603188) (lf 8707809062073997606972) (lf 48930482233353)) (node (lf 16711622839) (lf 8265042150715703230492) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 747674510333100044) (lf 778319) (lf 778319)) (node (lf 141304157634784) (lf 8559955859918876213260) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 121508719730837) (lf 917539) (lf 121508719730837) (lf 121508719730837)) (node (lf 1613893) (lf 1135043453861691438) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1044940127917113380) (lf 16040911015) (lf 16040911015)) (node (lf 3457327) (lf 801722103438393364) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548883) (lf 3506491) (lf 7748515297854340235284) (lf 548883)) (node (lf 1319055) (lf 83565970915344) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 123151745286196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425608) (lf 882798991828877354) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205143287027277828) (lf 3440993) (lf 8560181053094384680996) (lf 9740205143287027277828)) (node (lf 15637717129) (lf 85772107743256) (lf 15637717129) (lf 15637717129)) (node (lf 15034073288) (lf 963880277192015936) (lf 15034073288) (lf 15034073288)) (node (lf 16913465572) (lf 1044943978019749958) (lf 16913465572) (lf 16913465572))) (node (node (lf 14161240211) (lf 138549404860432) (lf 891810588660383794) (lf 14161240211)) (node (lf 33538930286629) (lf 9298167903037351002136) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 8265123247394833252438) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598973) (lf 7231925392399170682888) (lf 16980598973) (lf 16980598973))) (node (node (lf 828750302635262088) (lf 138546787147828) (lf 945864779305205830) (lf 828750302635262088)) (node (lf 9224227824150620029098) (lf 102258474123310) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942147) (lf 1044940126306500620) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 7748479264659274694668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8560280123490093989908) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 3490037776) (lf 6509830169) (lf 6509830169)) (node (lf 40136939708425) (lf 16912449588) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 1044940128856637490) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3244397) (lf 6936804525309719674918) (lf 5033517067)) (node (lf 1548459) (lf 900803493190074392) (lf 1548459) (lf 1548459)) (node (lf 1089990970752647314) (lf 1008926169741606976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781943) (lf 127550328922200) (lf 16577781943) (lf 16577781943))) (node (node (lf 83572884127876) (lf 1008913529116033048) (lf 7748515317645549535288) (lf 83572884127876)) (node (lf 93694038668630720082395158) (lf 1008892084880834588) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191345281055680184474) (lf 860278797419986952) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 909407) (lf 7305757404690416893960) (lf 909407) (lf 909407))) (node (node (lf 12550627467) (lf 1335360) (lf 12550627467) (lf 12550627467)) (node (lf 11658900734477227950108) (lf 113254932676654) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990819) (lf 909808494965243924) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 6936714443421567451156) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074117765) (lf 3440975) (lf 6789203550022498926628) (lf 11074117765)) (node (lf 1466531) (lf 1135009369000722448) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 100063074844726) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 1062950674377728056) (lf 7449927727) (lf 7449927727))) (node (node (lf 1206980094170578948) (lf 3506553) (lf 1044926379995103270) (lf 1206980094170578948)) (node (lf 61026049810471) (lf 102264782405656) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038939215151126) (lf 8043708267617806041160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018041) (lf 6051198663690790535176) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159251) (lf 1008895937198424092) (lf 7748515319844572790844) (lf 12282159251)) (node (lf 66524279136309) (lf 900805692213428252) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218715) (lf 74773166751752) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067569) (lf 909801897425715208) (lf 8658067569) (lf 8658067569))) (node (node (lf 86322065875085) (lf 1008916280780783688) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 16643981358) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15369543845) (lf 882810541331480612) (lf 15369543845) (lf 15369543845)) (node (lf 3227943) (lf 8560036929110215540756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 7305757420083579682852) (lf 11208302727)) (node (lf 12282290311) (lf 15033171984) (lf 12282290311) (lf 12282290311)) (node (lf 61028197556295) (lf 963872580610555962) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023667) (lf 945863680263340100) (lf 2023667) (lf 2023667))) (node (node (lf 1224996691971784716) (lf 1335363) (lf 7305739413381651562546) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 8265042148516679974936) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348761) (lf 136353267253326) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315707) (lf 7305649318299359805448) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210772) (lf 109962102112308) (lf 8560280145480326545468) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 117658213859356) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 860288693293219852) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 6936714439023520940044) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939732) (lf 1008923975214694486) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125907571875973) (lf 12214255668) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870068535266164902) (lf 860285396503117862) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195187) (lf 7305739396888977145876) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8707745989688981749780) (lf 1204357)) (node (lf 1564827) (lf 10200743952) (lf 1564827) (lf 1564827)) (node (lf 127008023060679) (lf 13422362676) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 105014769680426) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268778629) (lf 3539297) (lf 8560235096289913225252) (lf 10268778629)) (node (lf 1044936279761125512) (lf 9297861658262689251352) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7718232147) (lf 1135017065582231616) (lf 7718232147) (lf 7718232147)) (node (lf 8121147479) (lf 1044946177043005514) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 107212584681496) (lf 990889780731117618) (lf 29139004465171)) (node (lf 11363464596172608782372) (lf 85766202310684) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 104576584825608357357961242) (lf 1117010363386036310) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980484317) (lf 8560090965708674318344) (lf 16980484317) (lf 16980484317))) (node (node (lf 3959660571) (lf 100066497790006) (lf 1044946171204403274) (lf 3959660571)) (node (lf 1548349) (lf 7516618798) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 738671709124853780) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 882782498684698636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 7305658340891777351716) (lf 2483101701)) (node (lf 10805813401) (lf 136347495284752) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745221) (lf 117655261069364) (lf 57730333745221) (lf 57730333745221)) (node (lf 1639371844329750628) (lf 882806688410271800) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624254603) (lf 3375473) (lf 7305757421183091310630) (lf 13624254603)) (node (lf 15906349227) (lf 83570400329752) (lf 15906349227) (lf 15906349227)) (node (lf 5973368853) (lf 1135030259721961536) (lf 5973368853) (lf 5973368853)) (node (lf 66528440295513) (lf 1044956066809110620) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1677910035) (lf 1116976278525206552) (lf 8707746009480191049784) (lf 1677910035)) (node (lf 101717107957911) (lf 819740898383806492) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810525) (lf 860288693024784392) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 8117414143935113560072) (lf 2105583) (lf 2105583))) (node (node (lf 1286173) (lf 119857706909760) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 7516717102) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047258181) (lf 105013293285396) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 7748371182666264117268) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221798021) (lf 3162451) (lf 801730899531415588) (lf 13221798021)) (node (lf 1315106069256880132) (lf 117653516058640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12175328513094792527882) (lf 8265042165009354391606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407344877774) (lf 909830485197799484) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 85771370446980) (lf 3375485) (lf 7231952432688632627242) (lf 85771370446980)) (node (lf 11142328850567594819598) (lf 900803493190172696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 8265105225299742343240) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615731) (lf 6936642379230459625480) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429905047) (lf 1335342) (lf 8707746011679214305340) (lf 14429905047)) (node (lf 35737953542169) (lf 981870486714056732) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499295962) (lf 1044909887320743944) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658034785) (lf 1062924286098604040) (lf 8658034785) (lf 8658034785))) (node (node (lf 121508719730843) (lf 13825065027) (lf 121508719730843) (lf 121508719730843)) (node (lf 565315) (lf 1008923970718318638) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 909832139095752740) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7231889370199221420052) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3293529) (lf 8117414159328276348964) (lf 11208417415)) (node (lf 12416508069) (lf 1008923970718318608) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 1135009369000771642) (lf 13893198023) (lf 13893198023)) (node (lf 16577880275) (lf 990899676537126980) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 4496719888) (lf 7231970451485188653106) (lf 3422724115)) (node (lf 133603213598867) (lf 119856968712216) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510288969) (lf 14362214486) (lf 6510288969) (lf 6510288969)) (node (lf 9298289549712696230074) (lf 8560027915313891016712) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84122774184073) (lf 548916) (lf 8707755023276515573828) (lf 84122774184073)) (node (lf 67624059232299) (lf 136349911810076) (lf 67624059232299) (lf 67624059232299)) (node (lf 12987084341976450695200) (lf 882810539720867852) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 8117306059743079727116) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 1117010368419266646) (lf 270359) (lf 270359)) (node (lf 125357547602052) (lf 1135007169977434164) (lf 125357547602052) (lf 125357547602052)) (node (lf 66528037642313) (lf 882796792805621798) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375413) (lf 8560117993903508357140) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 7748479269057321205780) (lf 90117)) (node (lf 778267) (lf 123158389456992) (lf 778267) (lf 778267)) (node (lf 56630687899719) (lf 1008908577555300404) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 990896932522786854) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13745036271623) (lf 3178845) (lf 7748515306650433257508) (lf 13745036271623)) (node (lf 12416508041) (lf 138546787516432) (lf 12416508041) (lf 12416508041)) (node (lf 16040714383) (lf 117660227125306) (lf 16040714383) (lf 16040714383)) (node (lf 16980582643) (lf 909835989198389318) (lf 16980582643) (lf 16980582643))) (node (node (lf 10134659219) (lf 1335312) (lf 8560136024794692288562) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 8265105198911463276568) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901657) (lf 138553095848026) (lf 8120901657) (lf 8120901657)) (node (lf 68726792364093) (lf 7231871349203642138632) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 101715094446217) (lf 123156241842228) (lf 8707809066472044118084) (lf 101715094446217)) (node (lf 94905178124558541550600218) (lf 8265123215508996046876) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 909804096918732812) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 7231871351402665394188) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335431) (lf 3506497) (lf 945837291514511380) (lf 1335431)) (node (lf 8191210140627507527822) (lf 85766202163216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 1135017065582231604) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 882803389875388466) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3342691) (lf 8707908128071660404772) (lf 1138699)) (node (lf 10994736874783047434250) (lf 1008889885857529880) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63227757748243) (lf 917568) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 990907373118521426) (lf 16712130803) (lf 16712130803))) (node (node (lf 3557007381) (lf 10200834072) (lf 7748479288848530505784) (lf 3557007381)) (node (lf 31339772796967) (lf 1134992876326207516) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 107764958093380) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056887) (lf 7453313342881852227592) (lf 1056887) (lf 1056887))) (node (node (lf 85232590957988797898440714) (lf 1008908582051905594) (lf 1062977062656868440) (lf 85232590957988797898440714)) (node (lf 68723570860085) (lf 1008906378532012078) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990887) (lf 860290892853379092) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 990868890010189836) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 8560036937906308562980) (lf 2483200005)) (node (lf 303139) (lf 426000) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 138546787516468) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980484325) (lf 105015709204536) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624500363) (lf 3506545) (lf 7748515307749944885286) (lf 13624500363)) (node (lf 1548429) (lf 100065759117336) (lf 1548429) (lf 1548429)) (node (lf 6241853461) (lf 117661166649416) (lf 6241853461) (lf 6241853461)) (node (lf 13872528070710259286072) (lf 6567671468958578475016) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5838659603) (lf 85766403784732) (lf 945857082723811384) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 7379535384781250838556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 891817738707189768) (lf 6241869853) (lf 6241869853)) (node (lf 2023663) (lf 7748515291257270468616) (lf 2023663) (lf 2023663))) (node (node (lf 51129237020685) (lf 138549404860480) (lf 51129237020685) (lf 51129237020685)) (node (lf 516155) (lf 963880277192015918) (lf 516155) (lf 516155)) (node (lf 15906709733) (lf 1062954525352886292) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 6567788569145960087572) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 7231952429390097743908) (lf 2617319431)) (node (lf 1368103) (lf 138546787123216) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 136351656640566) (lf 129206509461643) (lf 129206509461643)) (node (lf 1657395039200723048) (lf 1044940129527726140) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301985295) (lf 3383707) (lf 7453367404769078444074) (lf 5301985295)) (node (lf 32439150206995) (lf 83570400428056) (lf 32439150206995) (lf 32439150206995)) (node (lf 9076798001593970114710) (lf 9150593976835685220424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 666607517547266056) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759285257) (lf 138546787147822) (lf 8560199080687033729084) (lf 31337759285257)) (node (lf 11511308769138242404376) (lf 109961632350236) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 794719) (lf 860277698176778252) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 6936642381429482881036) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719763613) (lf 15033720928) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 1117015860944044078) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 90166329540644) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 7231925398996240449556) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 286727) (lf 3326265) (lf 8707709960891962720276) (lf 286727)) (node (lf 86441664369572614215221262) (lf 136350381572208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 524340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016101) (lf 860285396771553322) (lf 16712016101) (lf 16712016101))) (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 8707745998485074772004) (lf 79791760533807327459983364)) (node (lf 1351817) (lf 6862891440528599253016) (lf 1351817) (lf 1351817)) (node (lf 15034073288) (lf 9298167921729048674362) (lf 15034073288) (lf 15034073288)) (node (lf 16913465586) (lf 108864469663814) (lf 16913465586) (lf 16913465586))) (node (node (lf 12013723795) (lf 123156241842192) (lf 8117450195821876772914) (lf 12013723795)) (node (lf 33538661834789) (lf 8265123213309972791320) (lf 33538661834789) (lf 33538661834789)) (node (lf 66526426767385) (lf 16643981424) (lf 66526426767385) (lf 66526426767385)) (node (lf 114852675792889672121417788) (lf 7453250292487068925960) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302635278484) (lf 13087146036) (lf 8560280149878373056580) (lf 828750302635278484)) (node (lf 102816351084699) (lf 9298167905236374257692) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 76972190007308) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 7231952416195958210572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597579) (lf 3195205) (lf 990873288056700948) (lf 1597579)) (node (lf 6509830173) (lf 85769423388688) (lf 6509830173) (lf 6509830173)) (node (lf 1646665) (lf 15033172020) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 105015306551346) (lf 16846250187) (lf 16846250187))) (node (node (lf 5033271307) (lf 3342697) (lf 7305712385186817523750) (lf 5033271307)) (node (lf 15771984011) (lf 819738698689445912) (lf 15771984011) (lf 15771984011)) (node (lf 1089990970954113218) (lf 1008923970718318656) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880279) (lf 120959097602136) (lf 16577880279) (lf 16577880279))) (node (node (lf 702645114753925252) (lf 963859940656201752) (lf 8707709980683172020280) (lf 702645114753925252)) (node (lf 30239992635415) (lf 900805692213329948) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 666607518017028104) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 8560117987306438590472) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 109955995164736) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311901) (lf 12482723886) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925315) (lf 891817739512496148) (lf 1925315) (lf 1925315)) (node (lf 3244315) (lf 6272631656766815633428) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 7453250307880231714852) (lf 10000343173)) (node (lf 1351843) (lf 100059853537296) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 12214337590) (lf 13490495625) (lf 13490495625)) (node (lf 7584211047) (lf 990893079467360312) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559941) (lf 3424633) (lf 8707745999584586399782) (lf 15944059559941)) (node (lf 15906349197) (lf 9150404799263056248856) (lf 15906349197) (lf 15906349197)) (node (lf 1531274456746983444) (lf 136352864600136) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16712130793) (lf 630578720528236552) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268893319) (lf 10469531676) (lf 1062950674377670712) (lf 10268893319)) (node (lf 1515577) (lf 837755300114546716) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 945860934235734024) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 8707745983091911983112) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127537679366701088780) (lf 963880284506996808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 14630469678) (lf 1564855) (lf 1564855)) (node (lf 15906676933) (lf 860285396368900132) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 7748380189865518874644) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 8560118002699601379364) (lf 4765048839)) (node (lf 10846928735012479320070) (lf 13825064976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173196812426) (lf 9298276005921082507318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 909834889686761540) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3506559) (lf 1044928579018358826) (lf 9346855575561)) (node (lf 92484965266054652776169490) (lf 7600959361861928157208) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5973401625) (lf 119860592590926) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 6789140484234552836104) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846089) (lf 102259078152244) (lf 990895278289256508) (lf 48932092846089)) (node (lf 136901614297241) (lf 9150485866255372320796) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843423) (lf 860280996711710732) (lf 1843423) (lf 1843423)) (node (lf 3162371) (lf 6125057699778824273932) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730829) (lf 1335408) (lf 121508719730829) (lf 121508719730829)) (node (lf 6778593349) (lf 837769590141796404) (lf 6778593349) (lf 6778593349)) (node (lf 16577781959) (lf 1062954526426628132) (lf 16577781959) (lf 16577781959)) (node (lf 3506479) (lf 8560090972305744085012) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178813) (lf 882786896731209748) (lf 77978150488493595035746308)) (node (lf 1564833) (lf 83566373568528) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 7516717108) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 891817740988891178) (lf 1925227) (lf 1925227))) (node (node (lf 10268778631) (lf 3473761) (lf 909817290588504100) (lf 10268778631)) (node (lf 1515657) (lf 8264843990133075312664) (lf 1515657) (lf 1515657)) (node (lf 1835208) (lf 981894675969933376) (lf 1835208) (lf 1835208)) (node (lf 2023543) (lf 1044943972181205062) (lf 2023543) (lf 2023543))) (node (node (lf 14161436819) (lf 83566373658648) (lf 8560181060790966075442) (lf 14161436819)) (node (lf 33538930286613) (lf 1116976278525575192) (lf 33538930286613) (lf 33538930286613)) (node (lf 67626206978123) (lf 1008923971792142422) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249050861) (lf 7305712368694143107080) (lf 17249050861) (lf 17249050861))) (node (node (lf 1269787) (lf 900827140072210486) (lf 990900775847395398) (lf 1269787)) (node (lf 9224227824150620029082) (lf 4295393326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942115) (lf 1044912086343999500) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 846753701665669132) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3342661) (lf 8707908119275567382548) (lf 1089541)) (node (lf 4362346513) (lf 4295344144) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745223) (lf 1008919572671742004) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 860290895269298232) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3309933) (lf 7231952430489609371686) (lf 9597722763)) (node (lf 1400973) (lf 10200973336) (lf 1400973) (lf 1400973)) (node (lf 8929206034056095482002) (lf 1135026961187029056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577650871) (lf 129755190755416) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 89620399128600) (lf 882806687940509752) (lf 85771907383428)) (node (lf 93696104730989123407855638) (lf 85769423585308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 860280996443275272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 7453331357280361742344) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111115) (lf 548928) (lf 14698111115) (lf 14698111115)) (node (lf 11658900736126696718364) (lf 117653516058670) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8929278100447367282850) (lf 945860935041040404) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7231862348601457147924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 6936777502612443775012) (lf 13221601413)) (node (lf 1351717) (lf 109955995140112) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 1116992771199598646) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 882810542942093372) (lf 7449731119) (lf 7449731119))) (node (node (lf 1206980094371930116) (lf 3539321) (lf 7231925411090868355114) (lf 1206980094371930116)) (node (lf 11142112669538808283150) (lf 837753101091291160) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 103367511432038939215052822) (lf 8265069196502723313736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712016057) (lf 6124985639985762959368) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 882808886963765308) (lf 14429642899)) (node (lf 35737953558553) (lf 10469507100) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890977949) (lf 990896930509520904) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067553) (lf 945830694444744712) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186389) (lf 109964249923656) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 16912449582) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 882795693293994020) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 8707610881700160389140) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 7453331372673524531236) (lf 13355786375)) (node (lf 15503646887) (lf 917520) (lf 15503646887) (lf 15503646887)) (node (lf 43435743043599) (lf 1008908577555349562) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056435) (lf 107764958036036) (lf 2056435) (lf 2056435))) (node (node (lf 1224996691971784712) (lf 113260637044803) (lf 7748461271151486107698) (lf 1224996691971784712)) (node (lf 92487031319406406267060242) (lf 9150485864056349065240) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 66526426882121) (lf 138552290541646) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250203) (lf 7748371176069194350600) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252196339615170568) (lf 109964249595956) (lf 8707908141265799938108) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 119857237147676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 828739303625916428) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7231862344203410636812) (lf 3227907) (lf 3227907))) (node (node (lf 8117414157133615939724) (lf 1008923977362178134) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125357748953282) (lf 1008906378532012084) (lf 125357748953282) (lf 125357748953282)) (node (lf 1908841) (lf 860288695038050342) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 7748461254658811691028) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 891794095985967124) (lf 1335429)) (node (lf 1826971) (lf 1008889885857349648) (lf 1826971) (lf 1826971)) (node (lf 118210990497927) (lf 927851479636181044) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266859) (lf 93464864423978) (lf 8255266859) (lf 8255266859))) (node (node (lf 110511187370117) (lf 3162467) (lf 990882084149723172) (lf 110511187370117)) (node (lf 1400875) (lf 83566373748760) (lf 1400875) (lf 1400875)) (node (lf 5839151123) (lf 13825065024) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 1062960569982378058) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946329107) (lf 83567178965016) (lf 1044932977064869938) (lf 1946329107)) (node (lf 11363464596172608782356) (lf 10469359644) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104576584825608357357895706) (lf 9150593986731289870426) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980484285) (lf 8707664918298619166728) (lf 16980484285) (lf 16980484285))) (node (node (lf 6107144219) (lf 102265520652346) (lf 1044950569250914386) (lf 6107144219)) (node (lf 35738222026805) (lf 138546787024942) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990885) (lf 860278798225293332) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 8117450174931155845132) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 7453232293481722200100) (lf 4630585349)) (node (lf 15100813469) (lf 138546786975760) (lf 15100813469) (lf 15100813469)) (node (lf 48933166948361) (lf 1008926169741606964) (lf 48933166948361) (lf 48933166948361)) (node (lf 1639378441600868458) (lf 891817741928415288) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 11476787339) (lf 3408241) (lf 7748479278952925855782) (lf 11476787339)) (node (lf 15906201741) (lf 1116976278525083672) (lf 15906201741) (lf 15906201741)) (node (lf 6241804357) (lf 136347495825472) (lf 6241804357) (lf 6241804357)) (node (lf 66528440295481) (lf 1062970465587028060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1677910023) (lf 89620667072540) (lf 891813887195267128) (lf 1677910023)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 860290892048072712) (lf 6510321755) (lf 6510321755)) (node (lf 2105535) (lf 8560136001704948105224) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 123156241842240) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091037) (lf 136347495432238) (lf 16980091037) (lf 16980091037)) (node (lf 7047258149) (lf 81370236518420) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 738671708655091732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7231862348606289805445) (lf 3195219) (lf 8117369123332002562084) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 119852807749648) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12175328519691862294538) (lf 9150485880549023481910) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129856946281) (lf 945860937725395004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1171471) (lf 3391869) (lf 828755795830571050) (lf 1171471)) (node (lf 1466419) (lf 10201071640) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 9150548940839411433544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615723) (lf 7231790284410349322248) (lf 8389615723) (lf 8389615723))) (node (node (lf 7896026202252887867526) (lf 548910) (lf 891816086218522684) (lf 7896026202252887867526)) (node (lf 66524816023605) (lf 1008892084880932892) (lf 66524816023605) (lf 66524816023605)) (node (lf 123160135155868) (lf 1062954524547579912) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658034753) (lf 8707908112678497615880) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (node (lf 581699) (lf 117655261069358) (lf 581699) (lf 581699)) (node (lf 7986798663) (lf 909817291058266148) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3342681) (lf 8560136017098110894116) (lf 13355901063)) (node (lf 15637733541) (lf 1117010363385823248) (lf 15637733541) (lf 15637733541)) (node (lf 16040714443) (lf 109963645616186) (lf 16040714443) (lf 16040714443)) (node (lf 16577880243) (lf 1044942878508122180) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 100066497314832) (lf 7305757427780161077298) (lf 5570207763)) (node (lf 837769598262853778) (lf 123155503644696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8120967257) (lf 136353804124246) (lf 8120967257) (lf 8120967257)) (node (lf 2072701) (lf 8707601867903835865096) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462613) (lf 1597492) (lf 909834882774548548) (lf 101715094462613)) (node (lf 32439015923739) (lf 138548935098396) (lf 32439015923739) (lf 32439015923739)) (node (lf 12987084341976450662432) (lf 882782499154460684) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326211) (lf 8560027917512914272268) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 102258876825652) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040712) (lf 891817740720455718) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391797) (lf 8707691946493453205524) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3178809) (lf 846758099712180244) (lf 155653)) (node (lf 188431) (lf 1117015863829921888) (lf 188431) (lf 188431)) (node (lf 47833655336967) (lf 102262098051124) (lf 47833655336967) (lf 47833655336967)) (node (lf 16712016103) (lf 1044940128051331110) (lf 16712016103) (lf 16712016103))) (node (node (lf 13745036271621) (lf 3277149) (lf 882795692824231972) (lf 13745036271621)) (node (lf 15637880999) (lf 702645107840745496) (lf 15637880999) (lf 15637880999)) (node (lf 131405532717255) (lf 123157785346106) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980582629) (lf 909835982755938374) (lf 16980582629) (lf 16980582629))) (node (node (lf 10403094675) (lf 1597456) (lf 8707709977384637136946) (lf 10403094675)) (node (lf 33538930286643) (lf 963853890657894424) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769417) (lf 15033303136) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020102025499227553884) (lf 747672310840082440) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 101715631349897) (lf 123158389325876) (lf 990899676335767620) (lf 101715631349897)) (node (lf 103916399648939) (lf 9298140883638609985564) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 945860934504169484) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 6936777489418304241676) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597575) (lf 3522881) (lf 8117513229723985657876) (lf 1597575)) (node (lf 2214830105) (lf 900805692213133328) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 13825065012) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3178857) (lf 7231889380094826070054) (lf 1006739467)) (node (lf 10994736881380117200906) (lf 83570400280600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 16643981376) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130791) (lf 1044950575089516626) (lf 16712130791) (lf 16712130791))) (node (node (lf 83417800140907063963435012) (lf 10939990040) (lf 846777890921480248) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 819740897712701468) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 860264503768612872) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 7748461248061741924360) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 102265521045562) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 1116992771199516718) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892547) (lf 846758100181942292) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 1044912086343942156) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 8707610890496253411364) (lf 4630683653)) (node (lf 319523) (lf 123151745187856) (lf 319523) (lf 319523)) (node (lf 15638012103) (lf 837769590544482358) (lf 15638012103) (lf 15638012103)) (node (lf 138554371817700) (lf 101161445818424) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7453250302387237781643) (lf 3539313) (lf 882796792335859750) (lf 7453250302387237781643)) (node (lf 1941693) (lf 7896026202248525037592) (lf 1941693) (lf 1941693)) (node (lf 5973254165) (lf 119860189937736) (lf 5973254165) (lf 5973254165)) (node (lf 13872496543862660726840) (lf 6789032397843495747592) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691175943) (lf 900827138327379996) (lf 8117513249515194957880) (lf 3691175943)) (node (lf 9076653869361651925142) (lf 102265050841116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718605853) (lf 891787499385962504) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 882780299661443080) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569877) (lf 138546787147840) (lf 51131384569877) (lf 51131384569877)) (node (lf 516151) (lf 1008916274136809518) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 1062930883168428052) (lf 1908965) (lf 1908965)) (node (lf 3227941) (lf 6936723450620822208532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 7305739405685070168100) (lf 4764803079)) (node (lf 30239724199943) (lf 13422362640) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173398212802) (lf 9150548930943806783542) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 1062952873400983612) (lf 1990771) (lf 1990771))) (node (node (lf 13892706443) (lf 3408255) (lf 7748515309948968140842) (lf 13892706443)) (node (lf 63225878454323) (lf 1116976278525181976) (lf 63225878454323) (lf 63225878454323)) (node (lf 6510288983) (lf 9298167929425630068808) (lf 6510288983) (lf 6510288983)) (node (lf 8255135803) (lf 8117233999950018412552) (lf 8255135803) (lf 8255135803))) (node (node (lf 48929945329673) (lf 100066497314868) (lf 945859281747066940) (lf 48929945329673)) (node (lf 11511308769138242387992) (lf 7896107269240841109532) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 778331) (lf 738667311078342668) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7231790286609372577804) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 15033172035) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663171) (lf 1135030259721961518) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 990896932388569124) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 7305712375291212873748) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 7305793440084505690132) (lf 548871)) (node (lf 1319067) (lf 136352529055856) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 117653516058676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 860288695306485802) (lf 15638241481) (lf 15638241481))) (node (node (lf 9740205138888510980100) (lf 3375457) (lf 891802892078989348) (lf 9740205138888510980100)) (node (lf 1908901) (lf 702645109048705048) (lf 1908901) (lf 1908901)) (node (lf 1687752) (lf 13422362688) (lf 1687752) (lf 1687752)) (node (lf 16644980964) (lf 108858027212870) (lf 16644980964) (lf 16644980964))) (node (node (lf 14161207443) (lf 123158389325840) (lf 8560172053591711318066) (lf 14161207443)) (node (lf 33538661834773) (lf 1008889886931681304) (lf 33538661834773) (lf 33538661834773)) (node (lf 103972048137830297584074776) (lf 16912449648) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980599021) (lf 765686709349597192) (lf 16980599021) (lf 16980599021))) (node (node (lf 828746454143238280) (lf 138546787024931) (lf 8707908145663846449220) (lf 828746454143238280)) (node (lf 138001260109995) (lf 9298275991627431346204) (lf 138001260109995) (lf 138001260109995)) (node (lf 942183) (lf 990896930777956364) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 828739303156154380) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1044916484390453268) (lf 1335443)) (node (lf 2214797329) (lf 1116978477548142608) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964805) (lf 917556) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 97862910935090) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885902347) (lf 3178861) (lf 801731999043043366) (lf 2885902347)) (node (lf 1053944578863022218) (lf 837753097467363352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 981902380672499858) (lf 1117010363385823296) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880247) (lf 120952655151192) (lf 16577880247) (lf 16577880247))) (node (node (lf 702645114753925252) (lf 963877532842246168) (lf 7305793459875714990136) (lf 702645114753925252)) (node (lf 65424633258023) (lf 10469408796) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855771) (lf 860277697908342792) (lf 138003407855771) (lf 138003407855771)) (node (lf 1007711) (lf 8707691939896383438856) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 109964249595968) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 109955995140142) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 891794096455729172) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 6567779561946705330196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 765702102512386084) (lf 13221568645)) (node (lf 1368227) (lf 1116992771199516688) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 963870381587300406) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 1044940129259290680) (lf 7584211023) (lf 7584211023))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 891803991590617126) (lf 1206973497100812292)) (node (lf 1062952877562298508) (lf 9297978751853001097240) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1761367) (lf 138551887888456) (lf 1761367) (lf 1761367)) (node (lf 16712130745) (lf 8117197971152999383048) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282175639) (lf 13087506460) (lf 8707908139066776682552) (lf 12282175639)) (node (lf 35737953558581) (lf 9150422815860589019164) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389369885) (lf 945830694914506760) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 891787498916200456) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 981894683016511560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806208975238779568160) (lf 15033172014) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876165) (lf 860288694903832612) (lf 1876165) (lf 1876165)) (node (lf 3162407) (lf 747678907909849108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 8707691955289546227748) (lf 9597689991)) (node (lf 10847144907794593103878) (lf 14362001424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 900822184887844922) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 909834883244310596) (lf 8255332403) (lf 8255332403))) (node (node (lf 18143082815497) (lf 3539327) (lf 6936804531906789441586) (lf 18143082815497)) (node (lf 92487031319406406334308386) (lf 7896107267041817853976) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332287348809) (lf 123159127523406) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980598971) (lf 6936714436824497684488) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 10939269172) (lf 1044938474623008828) (lf 84626873552489231146975240)) (node (lf 16711622809) (lf 9298059818845317169180) (lf 16711622809) (lf 16711622809)) (node (lf 1827035) (lf 765688908842614796) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 6567779557548658819084) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 917571) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4899512325) (lf 100059853537332) (lf 4899512325) (lf 4899512325)) (node (lf 16577781927) (lf 1062939679261450276) (lf 16577781927) (lf 16577781927)) (node (lf 3522863) (lf 6936804515414115024916) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3244349) (lf 8117450179329202356244) (lf 1106053)) (node (lf 1269911) (lf 819738698689216528) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 136347495432244) (lf 127007486189767) (lf 127007486189767)) (node (lf 8255283307) (lf 909832139498405930) (lf 8255283307) (lf 8255283307))) (node (node (lf 110511187370119) (lf 3490145) (lf 945846087607533604) (lf 110511187370119)) (node (lf 1908921) (lf 702645112269930520) (lf 1908921) (lf 1908921)) (node (lf 1728595) (lf 1008916274136809536) (lf 1728595) (lf 1728595)) (node (lf 8121147507) (lf 111063492919370) (lf 8121147507) (lf 8121147507))) (node (node (lf 1220629) (lf 89620398637080) (lf 945853784188928050) (lf 1220629)) (node (lf 31339638464533) (lf 85765397004316) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398212635) (lf 9150593984532266614870) (lf 51133398212635) (lf 51133398212635)) (node (lf 17249050845) (lf 7748434226463977652232) (lf 17249050845) (lf 17249050845))) (node (node (lf 1946378259) (lf 12215148598) (lf 1044943972181147718) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 426030) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 8560136003903971360780) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3162439) (lf 6936723459416915230756) (lf 872488965)) (node (lf 6509830161) (lf 376848) (lf 6509830161) (lf 6509830161)) (node (lf 48933166964745) (lf 113257214492724) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930667) (lf 882806686598291512) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403029131) (lf 3342701) (lf 828753596807315494) (lf 10403029131)) (node (lf 1941675) (lf 963853888912785432) (lf 1941675) (lf 1941675)) (node (lf 6241853523) (lf 123152819290176) (lf 6241853523) (lf 6241853523)) (node (lf 9150697582724241866934) (lf 129749620613208) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85772108734596) (lf 1116976278524944408) (lf 8117450199120411656248) (lf 85772108734596)) (node (lf 93696104730989123407757334) (lf 1134992876326256668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 860285394489851912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 7748479262460251439112) (lf 2105595) (lf 2105595))) (node (node (lf 14698373275) (lf 1597504) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 119852807749678) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 7305649324896429572116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3490127) (lf 7231925407792333471780) (lf 11074183301)) (node (lf 1315079680977813508) (lf 524304) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12175328519692063694914) (lf 1135007169977516086) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 882808887433527356) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246859) (lf 3187075) (lf 8560090984400371990570) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 9150422813661565763608) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 135804116164807) (lf 927851481917931592) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315186360) (lf 6567707497755597504520) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12282159239) (lf 89620667564060) (lf 8117450201319434911804) (lf 12282159239)) (node (lf 66524816023607) (lf 927827290380304412) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 990866691188293640) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 990866690986934280) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572230805) (lf 1117002671837872200) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705568800) (lf 1008919572671741998) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 891817740586237988) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 6789167512429386874900) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 7748479277853414228004) (lf 11208351879)) (node (lf 1035927981061849222) (lf 16643981328) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879339945998) (lf 102262098100282) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990867) (lf 107758515585092) (lf 1990867) (lf 1990867))) (node (node (lf 1224996691971768328) (lf 89620666875920) (lf 828760193877082162) (lf 1224996691971768328)) (node (lf 102816619585683) (lf 113259898847256) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106505241) (lf 119861129461846) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 738665111585325064) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210760) (lf 426019) (lf 891820484265033796) (lf 84628054252200188107210760)) (node (lf 67624059232307) (lf 123155772080156) (lf 67624059232307) (lf 67624059232307)) (node (lf 12986944728738600517664) (lf 860290892316508172) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3285391) (lf 7305649320498383061004) (lf 3285391) (lf 3285391))) (node (node (lf 8117414155484147122316) (lf 117658683834454) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 109964384813188) (lf 100063074762804) (lf 109964384813188) (lf 109964384813188)) (node (lf 66528037642343) (lf 860290894061338662) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277107) (lf 828743701202665492) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 8560181044298291658772) (lf 1597573)) (node (lf 1237135) (lf 83570400100368) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 963880277192015924) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 1044940128319766570) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490004101) (lf 3195235) (lf 1044925280483475492) (lf 13490004101)) (node (lf 32438747488267) (lf 83567179055128) (lf 32438747488267) (lf 32438747488267)) (node (lf 6107586579) (lf 14362001472) (lf 6107586579) (lf 6107586579)) (node (lf 7986896983) (lf 115461539430482) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004497941) (lf 89620398735384) (lf 8560280139982768406578) (lf 29139004497941)) (node (lf 11363464594523139899412) (lf 1008892084880785436) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 121510733439179) (lf 9298167939321234718810) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980353213) (lf 6936804508817045258248) (lf 16980353213) (lf 16980353213))) (node (node (lf 3959644179) (lf 900827140340645946) (lf 1062964968028831826) (lf 3959644179)) (node (lf 35738222026781) (lf 100059853537326) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 860280997248581652) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 8560172032700990390284) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 7748380198661611896868) (lf 1409392645)) (node (lf 15100813465) (lf 100059182432272) (lf 15100813465) (lf 15100813465)) (node (lf 57729259970569) (lf 119854284357684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1639378441399517284) (lf 909832140437930040) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 13624270987) (lf 3441009) (lf 846767995316830246) (lf 13624270987)) (node (lf 1548453) (lf 1134990677303001112) (lf 1548453) (lf 1548453)) (node (lf 6241804309) (lf 138546787516480) (lf 6241804309) (lf 6241804309)) (node (lf 66527500640313) (lf 1062977068226936936) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 8560181064089500958776) (lf 3691192343)) (node (lf 135801968418983) (lf 7896026204447548293148) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 846751503112175624) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 8707709954294892953608) (lf 2056439) (lf 2056439))) (node (node (lf 33537051025421) (lf 10939662400) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198940) (lf 138546787123246) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 990873288258060308) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 8117306064141126238228) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3227987) (lf 8560090981101837107236) (lf 1105927)) (node (lf 10773348927598900822020) (lf 123151745286160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 113261912113206) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 105015977639996) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154255887) (lf 3416479) (lf 8560118005998136262698) (lf 3154255887)) (node (lf 32439284441139) (lf 963853888912883736) (lf 32439284441139) (lf 32439284441139)) (node (lf 999917328870719638) (lf 9298122893429356281928) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615707) (lf 7305577260705321746440) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 1597486) (lf 8117459208518689669180) (lf 1253401)) (node (lf 66524279119897) (lf 85769423683612) (lf 66524279119897) (lf 66524279119897)) (node (lf 1135030266232520860) (lf 1062924286098661384) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 6051198665889813790732) (lf 8657969249) (lf 8657969249))) (node (node (lf 103914654638229) (lf 14631067738) (lf 103914654638229) (lf 103914654638229)) (node (lf 614467) (lf 1117010363385823278) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 945860936114782244) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 765693306419363860) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 8707709969688055742500) (lf 13356032135)) (node (lf 1515687) (lf 1135024762163740688) (lf 1515687) (lf 1515687)) (node (lf 13893197967) (lf 8265042167208377647162) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 1044942872669577284) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422740499) (lf 102265520603152) (lf 7748479285549995622450) (lf 3422740499)) (node (lf 1089973376620322978) (lf 10201464856) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 6510288921) (lf 138552827412566) (lf 6510288921) (lf 6510288921)) (node (lf 68727732019293) (lf 6567788562548890320904) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 101715094462601) (lf 113260637044788) (lf 945863679793578052) (lf 101715094462601)) (node (lf 67623924949035) (lf 8265105201110486532124) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821469) (lf 891817738975625228) (lf 17248821469) (lf 17248821469)) (node (lf 3350935) (lf 8707601870102859120652) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 119857707090010) (lf 778273) (lf 778273)) (node (lf 47834058006599) (lf 900822184887795764) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757368004680) (lf 909832139229970470) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424565) (lf 7231970434992514236436) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90119) (lf 3211577) (lf 8117414150532183326740) (lf 90119)) (node (lf 778263) (lf 1117015865977405536) (lf 778263) (lf 778263)) (node (lf 47834057990151) (lf 1135009369000722484) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257865) (lf 1062954526560845862) (lf 15638257865) (lf 15638257865))) (node (node (lf 40133852274697) (lf 3293533) (lf 8117450188125295378468) (lf 40133852274697)) (node (lf 15637733513) (lf 702645108243398680) (lf 15637733513) (lf 15637733513)) (node (lf 8781650092016033906830) (lf 138550948364346) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110080740) (lf 945864786217418822) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 12013707411) (lf 113260637044752) (lf 7305793456577180106802) (lf 12013707411)) (node (lf 31339638579237) (lf 9150548914451132366872) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287234073) (lf 136354475212896) (lf 53332287234073) (lf 53332287234073)) (node (lf 14020102025499227553852) (lf 6789167505832317108232) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 6789122479188201341064) (lf 10939662388) (lf 1044942872669519940) (lf 6789122479188201341064)) (node (lf 103916399648923) (lf 1008892085954936860) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 945832893937762316) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 7231925394598193938444) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1204363) (lf 3547567) (lf 8560235087493820203028) (lf 1204363)) (node (lf 2214830097) (lf 10469212176) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 14362001460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 909832140035276850) (lf 16040943819) (lf 16040943819))) (node (node (lf 1812045835) (lf 3211625) (lf 6936777503711955402790) (lf 1812045835)) (node (lf 12550758539) (lf 1116976278525034520) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 16912449600) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 1044950569250971730) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 10201096216) (lf 8117414170323392626744) (lf 86321931657363)) (node (lf 65424767508519) (lf 837755296490618908) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139035) (lf 630578720997998600) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056863) (lf 828737104132898824) (lf 1056863) (lf 1056863))) (node (node (lf 10537361547) (lf 109955995140131) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 1135007169977434158) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 882810540257738772) (lf 1892515) (lf 1892515)) (node (lf 3490073) (lf 8707908114877520871436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 6789167521225479897124) (lf 4630814725)) (node (lf 352291) (lf 7516618768) (lf 352291) (lf 352291)) (node (lf 13490512009) (lf 9150422830154240180278) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 122607895248952) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3252619) (lf 8117450189224807006246) (lf 1155085)) (node (lf 1941645) (lf 8264961083723387158552) (lf 1941645) (lf 1941645)) (node (lf 6241689621) (lf 123158724870216) (lf 6241689621) (lf 6241689621)) (node (lf 113643749955258445145505848) (lf 6936606350433440595976) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 10469269532) (lf 990893079266000952) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 7896044218846057807900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 909832137216704520) (lf 8389402717) (lf 8389402717)) (node (lf 1958111) (lf 8117450172732132589576) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569869) (lf 13423108168) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 13825065006) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 860278799299035172) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 7231871355800711905300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 7748461263454904713252) (lf 2617368583)) (node (lf 56628540203047) (lf 963880277192015888) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 9150593966940080570422) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896979) (lf 891820491177246788) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 3441023) (lf 882798991359115306) (lf 13892706439)) (node (lf 32439284424723) (lf 1134990677303099416) (lf 32439284424723) (lf 32439284424723)) (node (lf 5973401673) (lf 9298276015816687157320) (lf 5973401673) (lf 5973401673)) (node (lf 16980599027) (lf 8559955857719852957704) (lf 16980599027) (lf 16980599027))) (node (node (lf 48932092846101) (lf 100060054863924) (lf 8560235109484052758588) (lf 48932092846101)) (node (lf 12416639129) (lf 8043681221830785957916) (lf 12416639129) (lf 12416639129)) (node (lf 778327) (lf 860278797688422412) (lf 778327) (lf 778327)) (node (lf 17249018081) (lf 666609716570521612) (lf 17249018081) (lf 17249018081))) (node (node (lf 121506572181645) (lf 15033983072) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 138546787516462) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 990882084351082532) (lf 16040911047) (lf 16040911047)) (node (lf 3440943) (lf 7748434233061047418900) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 7453367392674450538516) (lf 155659)) (node (lf 1319063) (lf 702645106632753168) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 119852807749684) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712016073) (lf 882810541734133802) (lf 16712016073) (lf 16712016073))) (node (node (lf 9740205143286557491204) (lf 3408225) (lf 8117459195324550135844) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 7379400274593406222360) (lf 12416491657) (lf 12416491657)) (node (lf 1835214) (lf 927851479636181056) (lf 1835214) (lf 1835214)) (node (lf 16913416420) (lf 990900776048754758) (lf 16913416420) (lf 16913416420))) (node (node (lf 12013756563) (lf 10939662352) (lf 8707746006181656166450) (lf 12013756563)) (node (lf 29140480991253) (lf 9150593950447406153752) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 6936777487219280986120) (lf 16980599005) (lf 16980599005))) (node (node (lf 828750302635278472) (lf 138549404860468) (lf 909835982286176326) (lf 828750302635278472)) (node (lf 7010609527555859234970) (lf 100059182432302) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 942187) (lf 990868890211549196) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1062930883168370708) (lf 1597587)) (node (lf 4362346521) (lf 1134992876326060048) (lf 4362346521) (lf 4362346521)) (node (lf 57729259987013) (lf 16643981364) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 990896933328093234) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033385995) (lf 3195245) (lf 8560090982201348735014) (lf 5033385995)) (node (lf 1400997) (lf 83567179104280) (lf 1400997) (lf 1400997)) (node (lf 1089988771729391762) (lf 1135024762163740736) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781975) (lf 127556167467096) (lf 16577781975) (lf 16577781975))) (node (node (lf 85772108734610) (lf 1008895936929988632) (lf 7453367412465659838520) (lf 85772108734610)) (node (lf 65424633159703) (lf 963856087936040988) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 738665112055087112) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 7231970428395444469768) (lf 974959) (lf 974959))) (node (node (lf 14698111123) (lf 524323) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696767516) (lf 524334) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990851) (lf 909832138022010900) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 6789140490831622602772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 8560054952304818077732) (lf 10000375941)) (node (lf 1400995) (lf 102258876825616) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 1008906378532094006) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584210991) (lf 1062954527768805432) (lf 7584210991) (lf 7584210991))) (node (node (lf 1206980094371930122) (lf 3473785) (lf 945847187119161382) (lf 1206980094371930122)) (node (lf 25841409253391) (lf 837753097870065688) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106587207) (lf 7896134315027861192776) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018089) (lf 8559919828922833928200) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429659287) (lf 963877533110681628) (lf 7305793462074738245692) (lf 14429659287)) (node (lf 31339772813337) (lf 9297996768450533867548) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492374438441861148) (lf 105012487979016) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067577) (lf 8560181037701221892104) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280076) (lf 1008916278633300040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 917550) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876133) (lf 860290893927120932) (lf 1876133) (lf 1876133)) (node (lf 3211559) (lf 8117315071340380995604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 7231970443788607258660) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 14630469648) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1695823) (lf 12482773050) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 945863686705791044) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224988445433233416) (lf 10939293712) (lf 7231952437086679138354) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 8043681219631762702360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526963769431) (lf 13825343566) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315739) (lf 7231862342004387381256) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054144109948558278664) (lf 4496818228) (lf 1062952873400926268) (lf 84628054144109948558278664)) (node (lf 136351858475160) (lf 113260167282716) (lf 136351858475160) (lf 136351858475160)) (node (lf 1827031) (lf 860285394758287372) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 6789140486433576091660) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 16644595832) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953940559313576148996) (lf 900819985864507444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 860280998456541222) (lf 15503777959) (lf 15503777959)) (node (lf 3162419) (lf 7231952420594004721684) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 8560172037099036901396) (lf 1138821)) (node (lf 1269903) (lf 83567178874896) (lf 1269903) (lf 1269903)) (node (lf 113812943986823) (lf 138546787123252) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 945860936517435434) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004103) (lf 3514795) (lf 8117513238520078680100) (lf 13490004103)) (node (lf 1908873) (lf 9150287705672744402968) (lf 1908873) (lf 1908873)) (node (lf 6107619411) (lf 1117002666804314176) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 111057050468426) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893651) (lf 83567380430872) (lf 8560235103986494619698) (lf 1677893651)) (node (lf 33538661720085) (lf 819740897712652316) (lf 33538661720085) (lf 33538661720085)) (node (lf 67626072694811) (lf 9298167937122211463254) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249050813) (lf 801715506368626696) (lf 17249050813) (lf 17249050813))) (node (node (lf 1946378251) (lf 13087719478) (lf 1062958370959065158) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 123151745187886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892581) (lf 860277698713649172) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 7305793435686459179020) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 7231871364596804927524) (lf 1409359877)) (node (lf 6510092321) (lf 123151745138704) (lf 6510092321) (lf 6510092321)) (node (lf 57729259986953) (lf 1008923970718318644) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 882810542673657912) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476770955) (lf 3285391) (lf 7231970444888118886438) (lf 11476770955)) (node (lf 11476967565) (lf 1008889885857579032) (lf 11476967565) (lf 11476967565)) (node (lf 5973368901) (lf 1117015860944044096) (lf 5973368901) (lf 5973368901)) (node (lf 2039929) (lf 1044956072647655516) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1116982327987077144) (lf 8560172056890246201400) (lf 1237015)) (node (lf 101717107957927) (lf 6863008536317934354460) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956382669815962) (lf 801715506838388744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 846751502642413576) (lf 2105591) (lf 2105591))) (node (node (lf 8043618171440365453450) (lf 117658683621440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 123151745286190) (lf 16980091067) (lf 16980091067)) (node (lf 7315726437) (lf 81369766551572) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 7453223277486374420500) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3539279) (lf 7305712384087305895972) (lf 13221666949)) (node (lf 1315106070263537698) (lf 113254932676624) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12175256455500754599946) (lf 109963377180726) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 891816086688284732) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3219847) (lf 6936804527508742930474) (lf 10537246853)) (node (lf 11142328850567594852366) (lf 9297996766251510611992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 8043744296414825070664) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056315) (lf 6789068426640514777096) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 109964249595950) (lf 8560172059089269456956) (lf 14429642887)) (node (lf 66524279136281) (lf 963856087936139292) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218653) (lf 1044940126038065160) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034801) (lf 1044909887320686600) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 13825064995) (lf 121506572230797) (lf 121506572230797)) (node (lf 1597507) (lf 1135020364117164078) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 891802892548751396) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 6936741465019331723284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 846766895805202468) (lf 13355835527)) (node (lf 1368229) (lf 16912449552) (lf 1368229) (lf 1368229)) (node (lf 12322920488879339913230) (lf 1116994970222854202) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1990835) (lf 990899682979577924) (lf 1990835) (lf 1990835))) (node (node (lf 1204243) (lf 10939170832) (lf 8560118010396182773810) (lf 1204243)) (node (lf 133603213631667) (lf 117657945423896) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882073) (lf 123159664394326) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 8117306057544056471560) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107194376) (lf 1335348) (lf 8560181070686570725444) (lf 84628054252200188107194376)) (node (lf 33539064422427) (lf 10469900316) (lf 33539064422427) (lf 33539064422427)) (node (lf 106390194929471084095537184) (lf 846753702135431180) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293443) (lf 738667310608580620) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615890572) (lf 1117010366271782998) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026930679425286276) (lf 1116992771199516724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 882810541465698342) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326259) (lf 8117396136133673811988) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1138823) (lf 3440961) (lf 909808494495481876) (lf 1138823)) (node (lf 1564823) (lf 1116976278524854288) (lf 1564823) (lf 1564823)) (node (lf 118211393151111) (lf 981894675969933364) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040960235) (lf 860288695843356722) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490135177) (lf 3228003) (lf 1062939679261392932) (lf 13490135177)) (node (lf 58827831894059) (lf 10200924184) (lf 58827831894059) (lf 58827831894059)) (node (lf 7718199315) (lf 14630469696) (lf 7718199315) (lf 7718199315)) (node (lf 7986896951) (lf 115455096979538) (lf 7986896951) (lf 7986896951))) (node (node (lf 1946361877) (lf 83567380529176) (lf 7231970454783723536440) (lf 1946361877)) (node (lf 11363464596172608667668) (lf 85769423536156) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 138003542139091) (lf 1117015860944175200) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445872513899808129212) (lf 7231952413996934955016) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107127827) (lf 12483584058) (lf 8560280157574954451026) (lf 6107127827)) (node (lf 68723839311931) (lf 12214255662) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876131) (lf 860285395295158292) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 891789697939456012) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 747687704002871332) (lf 2483134469)) (node (lf 123156108116120) (lf 102258474123280) (lf 123156108116120) (lf 123156108116120)) (node (lf 57730333745161) (lf 123152819290164) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639378441600868452) (lf 945860937456959544) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476885643) (lf 3457393) (lf 8560136018197622521894) (lf 11476885643)) (node (lf 1351821) (lf 819738699360550936) (lf 1351821) (lf 1351821)) (node (lf 5570600981) (lf 1135043453861691456) (lf 5570600981) (lf 5570600981)) (node (lf 13872528070710259417176) (lf 5460866824533992112136) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 5838675991) (lf 85766202220572) (lf 909828285704781880) (lf 5838675991)) (node (lf 135801968418967) (lf 9297978754052024352796) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 882810539452432392) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056431) (lf 7305793433487435923464) (lf 2056431) (lf 2056431))) (node (node (lf 18143888187405) (lf 136350381572160) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 13422362670) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 1044940126843371540) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 8560027921910960783380) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3277139) (lf 8707664933691781955620) (lf 1006706695)) (node (lf 1351813) (lf 7516717072) (lf 1351813) (lf 1351813)) (node (lf 129207314800843) (lf 123157516910646) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 103360469073980) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301739535) (lf 3539325) (lf 8560136020396645777450) (lf 5301739535)) (node (lf 30240126951443) (lf 981868287690801176) (lf 30240126951443) (lf 30240126951443)) (node (lf 1108007568553951382) (lf 8265123239698251857992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 7453151213295266594824) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759301641) (lf 123158389325870) (lf 8560181066288524214332) (lf 31337759301641)) (node (lf 66524816023577) (lf 1116978477548437532) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944732) (lf 860268902083624972) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 6124985642184786214924) (lf 8657969217) (lf 8657969217))) (node (node (lf 121506840682645) (lf 14631329882) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 1135024762163740718) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 945846088077295652) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 8560054943508725055508) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7305793448880598712356) (lf 7305658333200028598407)) (node (lf 1368201) (lf 1117015860944044048) (lf 1368201) (lf 1368201)) (node (lf 16040714439) (lf 9298059835337991585850) (lf 16040714439) (lf 16040714439)) (node (lf 16846315699) (lf 1062957277017636932) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 10939269136) (lf 846774592386596914) (lf 5570256915)) (node (lf 1089971177395601554) (lf 136349643374616) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901705) (lf 123159932829786) (lf 8120901705) (lf 8120901705)) (node (lf 68727732019261) (lf 6789149491433807593480) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88520954912905) (lf 117660831105076) (lf 8117513256112264724548) (lf 88520954912905)) (node (lf 67623924883483) (lf 963856089681149980) (lf 67623924883483) (lf 67623924883483)) (node (lf 15101304993) (lf 891789698409218060) (lf 15101304993) (lf 15101304993)) (node (lf 3178761) (lf 6567788564747913576460) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 1135026963804553306) (lf 221207) (lf 221207)) (node (lf 56630151028807) (lf 12482723892) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044872) (lf 945860936248999974) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3506485) (lf 7305757411287486660628) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p36085 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3844abb95764aa2955c5b90bf94aa612380a905494a9e227847f085146568ca9187086e45d28cac43d0862465260ac50b19b12fde27b84f109ea338a55dd1fb0f152aae5658aab15762fb41af8bf695770d4c1ab8c1495572b2c55d8aab06aa2aba952c05502554a8e39e87350da94a863a88708a53f053c26f529d879219cc33b8396a3db0f7430e91ed252d4a6e106821503114a661e486730cee0e4294bc24701620a92418c88b10614a561068215031d1e8644587a0a5271c7434552918b42168c37c528f824607323eec4fb0aed1e6611a875d0ac6193c1e380dd06e2223444988e311821edc3f288e10f3222fc94682d901e203cc33086630536176403180a9006a18642db82a50fc21f7444588c70eee227c3e880130b2a09bc0a0869f04161ccc0c986d707294a3632783c701ba0b5a45dc8db11ba22ea945c75507a14a262b1875d0af146c606a91b100ea00c2943c5bf0c32091c054825d05464a168fd87c0a50749a43b1874aa50305ac0b28fee8fdf23543f741918b661a0c322418d831a083c0c84333878a0cca93fc7811055495e1e09256a4fb00ec1f7527b8172119a93cc1ab034e119a93bc81b24eb238c3f25273911e1ebe46e87aea4e3053c0c7526f8eba158c326847724db198c935d203109949a637486e70b65499e3138658a4cb02e423452638c5611a423280290dde16ca930c6eb0aaa1c7a28dc19b0a35497e3278662a4bb02e4235525b8ac608dc92b857924b3208c44ac8971129495e11b83d4a4ab1b940d08380a4a715b41e486f70e954946340811305fd07de33885b30d4a1a320fac1f5041a07da91bc595246e18f212dc5bb04b5493e2ef806b081d49368dd924b811a49263e1878191ae1e02912c04901b1096612c9224a48f041c922c04f03ca04ca921c1b90a1e1bec2af524188de123291fc76d0f8948f643588e30f4548ee41a8828a47316742cb8447084948de45688d5113548d613f90b484af090c12b425d848600fc12e52338c2e18e2917c6190c71488611c818a91630fbc31e8779905a1db646388b084b316d42e785cd20d244cc1ec804704b21db43e4877910620fba3b6c5cf20d217348998047245d096691085cf20d217348998047048617248a585b50b3a165c215842f087a44ec7938073084a11e489f86170eda0962910c5cf20d21734899804707b216d491983ef08564882919c5cf20d2173489980470b6a48c6418877910831f248dd476d8f921de441885cf20d21734899804707b216d43b68ff510820fba723c1e71c87013c06c48418b9a44cc2e291490b3e16742cb8e431c8e10ac217843d22763c9c039842500961204018920902fe02823b6c7c90ef220c43e0876d1082173c83485cd2266011c1ec85c5229216d42ce859b0b2e390c7239231227e0fbc25f842b085e10f48a1913b1e4e01cc212842709ae11bc240845908aa02ac2878f8d0962012408880a101b208e411152318b9a44cc2ce859908d612fc26391470a3a450a917c5b5237548b613b90b4a4571acc0ac8344a44348ac910913ea45748ac7218e470082011401d8f8d1fea3c9c90dc0b5243548ae1ec85b50b2e028c015801f0b9217142e7914b229241a430b842f227610942378459245321043b687c12375489e121825ca443488489d842f244b17148a452218b2e00ac00f9220a447210446a8828a44311e4212521f908223543e0521d851641a290dc01f002e02cc050921982fe05e411152178cfe1bdc18052158d66056426f52138456082c2bb87b711c622323cfc7c7116e1e7a908c84111aa1e2a907c6cb0d9e1d2a905c7a7112e234209ac6eb0a6504be09a8019025d18fe1f2920a8c7718fc2c2863aa41b185c31e520b8c5e030c2345209820a040c11151fd8bfa1f368fe87cc87eb0f841fa51b183a2076c06a82230206093406c803103a246c28e3d1cf031d46c60ed91b08faf09448e3477d8efa1f5a903c7d5107b222c41e51e78c7a1f668f387d8a40b1ccc33188e12407238c45c520191aa210241ac76d106947fe1f085d107f147f646a88a4a097186430b904aa3f723543ec51f981b247de0138132a3eb20dc42151ef8c3247ba871c14f0445202e3be880a90bf186430b90e28eeb1dd442f48a78bae10323b8c771114d1fd63ba87f4906f1dc441b485d908a231c42e51f387c20fda8f8c3e107f147be456863ca3db116442487e0a3d718f48f4c84123cf235445651e58ea2198a3e7c8d70f9d478e1f085cd07f14786083813290931de442451df8f9e235c3ed51dd91aa1f32402c7cd11aa20123f9c7f323b7231c3ee51d9821204ca8ebc89323ab23043cc51d382a6055c01851d182aa054401851cf8296052401851cd8dd606ac29951cb81ba03ca1e9c3c107a5314e05d82ac8d23041c17f468b8d22166c3454acb9596314c1ae8351157d314e5658c53069e2b92565c35b069a0d6456551c9a39212d42609130a39344cc25d9142a38f041c33b82fea38b083c10a81f2a3872bfc68384f119f5470611c814d031d46fe108821703e546f6217843d08723d328ddc24304b146e612685a305ee09d28dbc73b0e6a0a9c1ca51b58a22277a8d9c075236301e411151af86ce05340c651ad809e04ca8d5c4b7098240928d4d1a7235200d401c8f5ca353469c768803f1d7d469e01b803d00863b028d2c23707a1) (ReplayFast.packedGroup 6 0x1d7c1e9532d8ce21a32995c79b10454ca63b083d2a64f22543f553258ec20f4c92c8578a647037c23a5321a3aa03ca98fc8bf0cc54c763758534a63720944625319a62215ea98bc7a710454c5624b8518a62715e4988c89511854c3e8d280f2a61b21343ca52d38ca60b6295bc6dd0a314ad610e818ea5174c2493ed1d701e5498e41887baa4b71f8c3de524d827e05c2909c06d00de088a8f6c7770f7546c610588a0a34b1e7446248ed88261382475c0df01e523a608986810601239e00a802102651e661e4879891cb013c8d848e387ca4b4a0c8c5c9032123762b1921291630f6445847dd89f61f723bec2450ef9236e21b92b691af00e492648d58782496a0d0c5650341233605891ec87f30f941fc48c7878e4ad2460c3c12515229e1ec927c8a37159428d489787b6229a12dc24304b5222e1f2926285d709241754255848609521eac3c107a90b5e1e382d6854b091c15242a3848e0a8a22ec3dd08b9220611991ca8af3158c2bc440987b61022207c3db081d0cd61e2833484df0914137426d848a09b2135c24504d50b661e382d885a70f1c169445987ba1162198c3c506610b561e382d48543091c15042f384920bca178c24905e10bb612482ec904f0f048d243d187820f421e7c3c1079d0f361e083cc87df0f641f7440b87b6102a206c3db081910461ed8410894b0f7c25244758ad211d23dbc8270f6d209641388248fdb209c3f647a9904e1ea23cec8270f39082e44b820a8f67225c3d94855912e215240cc89711011e6e44b879a8f4f225c3d340139032004a3e5c8190f951e4e40c87928f1320643c447f790321fda3bbc88b0eed221e445888690f3222c43c479191161e4245fc8c1117d214e46088528fd323043f44867919a219a3fec8cd0ff921be466886e916f237446d487f91ba21fa432c8dd10c9203e46e880e8ff723743fd489d91c622723bdc8e30ef521f6471887c90d7238c435484d91c62132406c8e3101920064718800910b22dc4424877916e21da40bc8b7102d202645b88088347231c0d14845918e211240ac8c710291e3e463878e900f235c40347bf91aa1efa3b5c8d50ed5216646a88588e6723a439948e191da1cca451c8e50e6522864758732913f239c399489d91c21cca2cac89f0b29226e44e85948f7f226c2ca47bd914616523ddc8a10b29082e3de820a8f731eec10547b78f7e082a3d5c7b904151dee3db820a83471eac0d140138ef6004a3bbc77700251dce3b980128edf1dbc009476b8ed6004a985c05723e10e061e1838087070f0c1c145198aca1462268c56709a1134e2b384d288ef15a423b445787ba115a22dc3dd08b511561ee84548aef158c2bb45758ac615d28d5c4c523554bd62b692f4a5db08dc97652e387924b8a1fbc3e107ed04d62b68134a59715ac96552cf87c24b3a964c3e125914a7e2b7929ea57b0f2495e52c587ce4b12984c2352511495e3b09256a52f187494b527987ca49e293dc3e524f549761f2925ca60f16fc12e523980e648e290bc251242d49561e19254a4cb0f94932524f87b6493a8e6c5552399121e2b884868a5f15b429743f387c20fca236c3e508d9119e1f2846688cb0f94232469184a21a421a1c3cb06850d1e1e5834686930f2c1a444ab87ce12aa1cbc3c9072d0e461e48390871f0f241c74275849a09d2629c24f18a50bee12882fa85ff094417f44b387ce12ca256c3e70959109e1f1842689c715bc27144e18ade138226fc56f09bd0d061e58340868b0f2c1a2430384a20c0a17ec25105f90c061288300855b093c156442987c610a2212c3e3084910861f1842088470f8c211446987ca11a2235c3e508d512c61f384b089b715bc26d44dd8ade13722c0c56b0b0114de2b685368a6715b429945318ada14c229ac56d0a694bc61f192f0a5df0dac97752158ade4852928c25124a148ae1e5922aa60b015c8f153038b8a1a22980c1e9025d4bfe44887a5919a1e9297ec5a30d1121c644b88709007233440152fb835207b297cc2bf03d94bde11e818ea5eb06cc09a52f380e201f422752f180fa17bc21452ef87961aa40a68344a5db158c3b08576a36f06c48db52738ec213f42a4811f1dca49cc97544af87ce12ba975c229073a4ba60cc81cca5cf1d6427d85491dca4b961158899039a1ed641387b48343068437284970a314b8e3768390a5774aec8418fb3097a421a970c4fb09d232aa2bdc5630af50fde02683f6a5bf140c27d84e916054b768c3902d098e468296dc3cb029a0d023eec5630eb21f7435f92d99122232e46688ca9dcb158c11585490aed3b3696c8ecd038a071c75f4ecd9dca070476652d99db23b1c0e18f38895f1a0425752d7834e03540f644af822612ba96ac5491a0d4b4e227847908514b462b5823d0eca1602967c05307f10e4e1e48392a59b083410a8186a59708f42c047e390321f8a964c05907f14b1e9608239042a07c2962c109096117b62f684bb096a42122f6d0950982420a2f4c5ed0bd21d2a177c24905dd4b0e25c84bf1e894b0611c8186a57f0f9c08484aea57b1bb41c952bba5763ee425d8fbca577131c25f9096a5730f9c25752b78bae01942fe808f240722a43c3c88b0f0d1f9690187e4a56b037416c477d8bba19a4196859504de1df4451439587920e52959c3c90dda0e52958c1a903e54abe2ab8492a55b)) (q (ReplayFast.packedGroup 6 0x1cec1b991e71ace079c701871f0e06321a8f3c0a901a1381659a8dc7043e084c0978e0506da063c1b6873b0e8a0a4436a4e05966a371c02a8133004e51c42e783cb07924fa46f8868b0d1a16a41568def1c0e186437d8b351b8e0afc6b3828d057a38146fa85b723ce51daa38cb350582371aa29cb351b8e514c6fb878b23f62cd46e3947128f70afc6b354719bea0f2c1e493e91be251dca388deea8f31bec347547786e651d630c92a8a8e32cd41578dc69bef2cd415e8dc6966b51646f88b35061e0c1c1858d9b1be637d46fb836d0da638142dd812f03ca359c01f91bb1bfe38063c787c49bff0f240dc81e51ace034405180a9015637bc6fecdfd0c5e0ab26fbd4591be22cd41858df5060e37cc1878d9b07960dbc0c18d31007237dc3e491bb0b7e51dc7034df7a8b237c459a830f1b360c1c6f983cb06de060c69880391c021e1c4188dff1bee1704a3a4dffa8b237c459a830f1b360c1c6f983cb06de060c698803902ba015c2e6947123e52cd66ff8295166951de38d868aa8eb10ec1f754738cea4eca59ace050b762cd46fb804704b61f2441883ef08723802a36c1e7235937ee38c868a966b37fca36946b085638142dd8dff079600e412d87c90f861e1c3b88b350d6e0dbc0ae8dfa966b10ac2fe85d7166951c62158dfb811e019459ac4411bf52c9e5948b27073e2cd2a37c6b706dd51b61498d30a8d717341f9545d886e175ca28c065081d37fe129945d1bfe37dca288299013e4ef2a28c21f04265144a34c09f031d51462e3821f04265142a32c42f0bae4aaa6ffcdff28b951862f284269bff38046f99461185e1af470285c50d1a19d425b8dfea8c3087c109818f0e761d1414b86d4a8bb37cc10f83cb0e8a2aaca30860f0c0a517470094651bee10ec2168d311bf601cc21384df098a366c0259467821204c2a32c3cb1556183ca31c5c507e551861e58df31556517e39d87450da951761e5945b97de2ac41a98c08a8b30f241e594578cee0bf2a2ac1b90779514e1608e06a8a347cca288057030d51462e383f6a89f19d4962544d8c9e1982a10c4f72841512e1e186df11395126a248c09073e2ff2a24c3a3075231b2a23c75f26a708cc9a95445904a2382a21c4a909c519ee33f867aa883010c12a543f847a053c2c0943d8e6e1382a1dc69909e61afaa1cc5f327ba113a9c7c0e3271d50de0a78188a86b10e49555433811e4924913543182e21e94448857aa85f06d437b8532a85b1d9ca12542ba6560f52a14c1990dbe0e02a13c3b72565509611d8580a75f08d49d75423846a15eaa10c13f0d321342407c80f1145507e3e587bca83b193433047b1917e1ec260ac69b06692fde5fb8b0f15e213cc5814bf797ee305468a541789f613e45795415a82a505aa0dc5070a0a2a5a0e2c1c5038e3d9aa0ac507282950660ac84e2a82f505c66d850915d9505e27784f115e5505628284ed160d504e34c86c2a82306940f6540f8a12470a086c111021a088aa06c44b2779502e36e85412541502611783a90eaa0d641e85407879206a4111540583520e529d4c08727514f8e0a393e2a7934f241f753a187724e82994c2372651500e0d492bca8030d3452653ff8cee1a329fec233251a1d7c9fdd27510360f52947c19b0a864a3a9fcd1d701e14e969d280f0a7e34fc40d782faa7ef018c13753f5810e05d29f8d25127e20bf29f9d3db03994fc633f8532a42f1cf490b8344a7df012c05053ed82a20d02429c85311254fae16e9254a7d3041c17d53e782b213829f2c14f09c14f8e3508332a7c3008409553df8f6e215a9eec08101e54c3698680f2a7b71ecc40853d98c9e098c46347ab8f4a1eaa9ebc0630bb247b29ead34d0e114f4e0a788eca7a30b6c1a253cf8ee2226a9c2c47708ea175c9c2845a86331ff418c53cd833a0e029e5c79310654d7615280630eee1f8208cc11926b94f262fe93c78ee220aa9e2c7410e3d4f0e37a82a907294f06025921300614efe071829b27194ef602683f4a7771e9440f83d4a77305340c553b78356154c0f953b58b3216a434653ad854e4eb29d9c5c50d194ec63d98822a75f037c07853ad85ea00c29d5c1a5034e00c29d4c13d02e94e9e33a92bea74b47543dc484f90fe213a9d1c8b70e094e860d492b2a73f1734346539d87f611da9cdc7370e7a1c7a9ccc63d272f1e4c45a5395855a0b329c9c7650dda1c7a9c8c6ab0e954e3e32984748cf719ec3a5538d8ca60b5a9c5c5fd27131dc43e15387904622542bd538590921eea9c1c04101a14e0631682aca6ff1bd41ca537d8dd6154438f537b8ed61f04913534587564d129bcc0dd01e14dde3a98578a6c30eac9b050e38ade438a385c3d30e164dd645b881ca6e704a40938030a6e3021c079536f846e4c9298cd3190cc14d463279350a6db014c1fa53518ebe4d429b5c7a50f2d4da63e58832a6cf49d43ca5365a3a20d1a9b1c0e308ed4d86114854b26494d7e37b8536a6bb06540e644d38d42051c269535b916e1c229acc14d06894c8e3269322a6af037c23b84370cc54d5606e935387a64cac0785351a6624d3e98d8660a69b1ed446f534b842208740c45349829a0d1a9a3c5cb07e54d163aa83d2a68706ac29a53418c9a11d299fc5ef084d4cf62df933ba60e4ce691f863ca66f06d437b8534a66b047c0e653338e861382998c229265f) (q (ReplayFast.packedGroup 6 0x4aaa757d487115538be2e48e2e9d171c643224e6787920f2c08383029c9304fca098e29a41605c2454d44d0fca231a15cc5c90e321a1a141c8a90e761d147248e6705721b546e8821f04260a0c7148188857322a472482b91ba252446ea8de9085e3a2c1418e291a5a365c6f0844f02ca2ac2745c8a91c92517c733c2b9185e17246e88de91cce365c7148dcd0d7a3782733c4bf0d1a19d46ee4e6180ca023a724c8a9057252447338e6111520ae4a488e49098a3a2a724ce49294a17241e58d5700e209d42d184c70d1e1c6475b4e499c9213147574e918086058ca194e6191520ae4a4893cb2946020474884311c9236fc10f874509c2113c7578c1d099e4e9c7524e498862019402385c90796398491387190f921f0c3c38771011e51940ae86b706de1a3455586751c9212ec71f4e91808e0ae4a488e91087a51baa51d4912956529ca5154ab84fe355aa53d3cb294b10bc023946fa94e489a9e5d4911ccf399c73d94ab0bae0f2c01c843700ca489c3e487c30f0e1dc404785fd02ba1adc555836f1c6d39862eb85c9086e489c3e187710bfa1adc717c6451c4b16a434442b9a96a0ae46e88e2106160c3c1838e531b4e38dc2e4871b1cc1373e0ae946e857352447128dd5296a372c6f4842f057237347148d97061a0b146e74e298b92378473087190982379215cc3c906120c146cb8dcf0e360ef40dc81e50572358c6e4804107de4f2c8f34e259c4a0c2c2e48e29058a38ba730c3cb0d1e1a2c2d1827506da396e00a8021026138be72e84b70d1e19d472d4e298e361c6473084c11cb93896a5a94911c4a38c402391bb0b921f0c3b894650d6e1a3434586750e3238a425d8e2e915322a4a5794911c4a52c4a5a8dcb008e46eca52827f1a6952d61e483cb05fa0bec2d194b3804209d2a58c3c90796515c7104e2587920f2ca2b8e24a95f0f241e594571c61526625f8dbe915352444548e7b1d2237a4023827f1aae10c4a4c54ad82660eec34754a9816e0ab2a50c0a9019922a645494a1295252ae13f8d3ea953011ca48827f1a8610bc91854a78f9220c41f754a384fe350aa50c8a904fe34b2454d4911152399ca508dd4a46348c41f754a1887a011ca4cd4a3237522a61df94a11ba234846f5949911523762a4cc03b0bae10dc03283db0492185c1f78829106620ac41a87bf0f125262454c03b1a42175c21b806507b609241df949d1b921864a5388a90f7617ec2fe866f0cda19a43ab865b114221c41f78829106620d43c4840f2842023aa53c03b0bae10dc032883d0f0e103c04784eb1bc1529621b94a38f9220c445354a18bae10dc0328039294246ec3e087c90f8620d43c38771081e023c2fe84f71ce55286a508437114d528601c9230a93f1f2c8dd549d8792526e31780c3055952663b88897081e19bc3368669011e17ec2fe864d28421d5c43888a0809b173402653cfa79e17f2a07c6190f7d470e8e18cf7281e2bdaa4bc30f04b5525630e84589d073a0c63152c9807200dc6cb524989d2236a8e1c4cd238613bc27b8afa9d0f16842344e8386a60d5c6524e2784ea00548f8404d809a2cd270bc5bb2716096a70ac39d26dd384e92491ba9b6715a4071820a9b5f20dc3b74d7d942a0d5450b4d47906a225a026d491043e0f241e58745259247c41f98015002e00640198057009a014c13a85a10b46174c30382ad1a8e11a423784e1257235f46c48d5f097236126bec745043e138495c83c907960c0c6be83db1b5e36fc6948d971b3a367c6d985bb00ca090c0548101292646ea6d7c3db25720f241e583031c2a02a46d78d351a5a0c3c7094e15a572386425c8e169c270f6c21580a904aa36bc3e08d4f1a9620d426784089afb36ac74584b91d0d351e1e483cb0606087c3a28d7d1a8e0f740558e271c2a36bc7488e131baa38942dd82470c3a46ec27087c125721efc3378e869c2b0f741e483cb0606087c3a28d2d1a66355c69a82430c3a16ec27091bb25721f0470a8d4a9c4f0f741e483cb0606087c3a28dbf1b2e36746cf85bb0486187427091bb25721f046d98e158cde1efa6d7c06507920f2c181842b1b5e37246e5824701f237843b581650efe023a6d7c06507920f2c18182431b5e20d43b5840f01f603e426692b91c5136be3e0944123760c3c2dd8e309a8f36bc7418e151a8e376471383db048e02a4032830f01f2524ca204d7d9b22357c6be8d6f1b0234946b18d6b07b6092418780f900ca02c412d94938eee1f22a48c3cb291f17bc03e8274a91b16fc913923f2419522e0509489803e0362a43c7cb04ad52169d881cca90705ac0475481815651fe3e4947d8f220342a3dc4790c7d51c62eb8408a8a7147492e52f980e6109a703c0b10c3a116a702c0ab01a1380e00c802701b137fe22583f69bfb005c1564df78b9a4b3a6fac073014137ce22483f29be319d43434def87920f2c6e3c1130d020c0a6cdc6230c89359e70080cc8fe7000c00282a50fe60bc2698ccbb06ae314216ac64f05aa1fb44704b359ace2cd46e3828b1a6200d4a3d4d679ace366c6fb8df51bde2cd46e3821f0792084c10c828b051234c40c38df302c62abc556839d25f22a1a6f7c3c907960c34a2b8df0980f0e746034d6787960f249f48df1166a371ca2994711c0a06e46ff8e031bde0adc6b380d1014602ac6fe4e039bea06e470387410792) (ReplayFast.packedGroup 6 0x640f080d8ab9b06ac29955cb8b4a167430855c980f6108aae3c215041e07baae2c61f0b8616caae1c5e70849570603b8222ab7f09c41a355bdab7a3fa41858fbaab7b0c5c1869058ab770f3493b88c685d701347268e1d1c620dcc19182ea9c27384c0444d819b0235e2adcc67b060124b61178170925724ac49685b2ab3308a4119822f141d2816277959893ef27dc2788a04ab6f048454b55b3ab6656d6091811f155d56ce546812116512b7e56e8adf204a2a32ad8cef51e2e0c2c79b55af97c6037453f5025892e150c81255ad87360e7459855ab87360e7459755a985ba0c6aad3c62f0186155423553578c9a037c41188210f36215445f935701e5569632a85b2ab4703749fc930891ab1d8446a55a181be193423b559f81821494235559d8456073aacdc35506a62c3aaccc7592825565e33b8688ab2b0c54913559383ce04baac8c6b7252547fe02c91feab1f00e4a8f48abaada22aaac6c043062e489aac5c03900c65626709808eab0f47743bf55858f1220faac1c05323e5560635b868caaff091c2db940e8f7b040433787bcaafb071c06853c7a78e4aaaa1ac439286a4f1c1f7557b837204caabcc5c90e36552a095c107025555de21e88a6aaeb060c097557383725542ab8c1830261521e21e9486aadf17642fd556d8b76527aab5c67729bd55a621c83eea5db08dc3b083d524b24bb2aabd55707dd553e2e880592a9d559e38e868eaacb2de429f8d06a7bf2dac29f8ce28a2b4f7c23a45138a2a144c8d855638ad615c42475561807e46ea12ec5bb04b9557e33b955d820e0c02aadc06b0bbe1032aacd2d90d8d555e419879301a1555637d83bcaaa719dc18055518df61572aa7c44123e555360838130aa4719dc0839522aa9719dc347538d81c64e32aa4c22b2a8f4c442bc55458f1e1e0aaa1c75f0c9a08ccaa0d31f07a954fe3ae930926234c4433153eb819a1e3c3b9480f8dca203c9f5553d8ebe0f3a98fd31f104154ee9ba8708aa73384c0485537820e4a92a9ac109095954ce3118464aa6301cc21145578eca155ca12552f8dee06d41ca470b8eaa1b74385533f80fa4cfaa96d2d90d8554ae1b38346aa534f1c2fd5527887216e4a67552580d609b2a6ac0ab29a919ae335866f070121063c88840aa470ed418055218dd614baa8fc5bb237554763118468aa3718bc235551988de542aa8bc0ab0199029e1ef80ff014e1daaa8ac55903561582a89c5590ac254460d58536aa1f4904a85550d8bb2018c1364385870a0c02a85c0ab0c2e1162a84c5d7086e019420655078bb24fdaa82c5d7086e17f2745ce8b2375540e3e7876eaa030cdc17f52858c3246ec94292a8a8331acca0c54ff8b32165c23c842529f3007c23451eb8156185c8f58458902b489c1d888150f89532601f80391d911fce080830b05e253e491342eb8fe6161c12b87c123f61fbc17547f385da1fcc3fa87c704a91f7e021837301f20a943ef91fb0fea1f041788d8d8b0e489a6c0cd6f1b020c2c6c64d819b0236366ba8d851b1a13046c44e8b8f9e1f0a6c2c3c903d2368a6c0c5c1008e489c3e488311b0236241f784ff087230bc3698d909b03011c2e092270f8247ec3f78d81299248048ee804d1ae20c8ca8082ef0b1e1634332866f04de361400394fe8c4b17243128e8aaa0301340078009020209bc6c2858b0cea53fe962850f08b536061b992971b02362426084b71b1a3614a7ec67529f7147496242eb85da0bac2c7800f054953b62858b889b3f170402392269abf367c6af94eca9f31fbc3e054ed858635e26afcd9f0586357aa75c5c1008e46ea6d1c71d0779367e6cf8e531b46131472e54df8e3217243474d9f9b3e35e46afcd5f098a36226cfcdf528b2367c6d394591c4203e4021830b1a46013412283c9077e0f2c1598e0f06e625ac5c88bfb17d60b3c195826528821f043b58a3f015a53aaa6bc32306c151e60b2808e9b3f51e46cf84c51c5551e618594ed28f213141598e18a8f317040238d9d29ae537c6e186130b3216a491387c50eda51e431e54ed86160dcc1e48bfe91a720944694df59ba237d46cb84c51bc137d66e88d631bc2013c25b84c11bba379408494ec8fef01246fa47bd85e21fdc3de54f78eb61b0ca7ac8d3104a0f52a79c75b07a938962cc8e24a9e30f241e58beb17da0e7459254ef821251b2a76c1e7026553ae11993a4a9d3111430854e78b46166c308548b8092522aa72c5c30c21538e30c863d074a4a5aa70c3cb0fad537e1e494a8a9bb01341318298a9b7018c04754d98032008405054d787921894a5454d58a22116aa69c43d07dd48fe91f8638a9a310dc73054cf8d7a17f2a66c0392375532e30c86171c3a527474c4d259a4a00ec01a8d789a4b34fc0208d24a99335aca4e8d80a98f175c2fd54c5a72e4832a61d1f508b15306a3b94bf8fc21e448f354bd80864b2469454bb8cea4ae2a46c70329192cd61b98e0e809b2cd4140804ca973011c01d8d2ca96f19d42d954b598920d5c64b54af8b520ab2a55cdcb1bde3772a53c1e701b1529605480ab1c1e527473554a38d6e1842026cb3504ee0132a48c83d0f75496e30e925b252d521e01d883310561e243b8808f06ae4aaaa37c789011d0a0e3c38e60809b01341419433a86616ec2dc8dd0a86739ec2e08de8850701341418b34a79716843224eb7887a)))) (q (q (ReplayFast.packedGroup 6 0x35f61ad8355171d2e961a68ba4949b2934b068a60949b29341ad835514792936a008c2e882301ac2084a49949235f41af8357149529265308a1f06a62932517ca2f07520eac5104a2f945e0e9c524407f883e01fab63c47f27c95b1630b9236acff140cb3f4bdd89e22f72b61c50909ee2f62b60c7030761522600a9488ad7f0d74604564b8e7e1d0cb2556bda27645242179132ad770e8463b56b9874231b288ed03121420c3c88e56b7808e010c80956b58eb60f42b59c1090259346668c96b52d662c32b5ac50909ee344ab59c4ef16095ac633b82fead5f2d2c6098c7507422d72b56c7590eb632d2adbc1232b6d5aae01a80371ecd5aa603288d6ac632b241aa8ae29a6358c46984e918b7e3a42b53c06500c64332b52c237045608c454656a3a30a3d5421891929dfb3bf47ac5611ac224272b50d6a1087210fc79756a1a2ae10ec79d4cbf875a32fab4fd16d22a610f479b569d95da13a45794b078a0213fc2738b06ad3718a415656998b8a5992b05d60b18255a5e2f38420ad1f165cb4756958eb608bc7245415951a0eb45734cb396c214fc65947fb8ff620725fbd41517ed1c8eb2b8722969f0e6c1d383a9169d5a4e570822516b55a461af835b15615a161ad8c5aad075a0c2749684a54f4a9c2f3844e978714142778bc2ad1f166432c55f58b7a57d25c6c3a707522e325a6c3a707362d32b46cb1507562e6a5a5cb4b16660e746024b4b874e0e6c5a5568b874e0ea459149ad8c4e11a24a2c9ad128a0e9c4b95689816a02cc1115687802a005c074568589ce325ab41ccad09fe3242b40ca9302462adab3fc4fd0a02338ab3ec43d1d9559ee013812ca53b4a74344567386ae59cab3cc24f04a226e43e6899aacd759ac3d156778336082a956c6dd0a8a066c9565675abde1b12b39c74f044a140c08f86c2ace30e9c947566f90aa208ab36c10728d959ae0cd877aac1f168c2d48658a69b047c11783ab0a9a230440f88230f4a1eccb0752ad839a4d3495646c3827a1a6c361566986b230bab23c54d2c8d1ef612487bcaccf09341288342a5b34b64362560fac1e05c2a14d44b0dbe0e9446c8708914721fc45153f38a9a50a41d2819927e559962f08610ab4b195cad256638ffa0c6ab30c549023e15d497fd2ff02dd40a681484b72031597e9f295e9239950c609e8231069e50c2b2ec04f0259596e1b687390e865952b2cc4df09b6055c212565787ce0f8c26d56558c1e1b52b29c05f01195946848843121111c8e8e984e08d9319d434646c58d921c8c362564f835607bab26c22b144558be270962f09b5592e29b821509c55926090811f1629591e384934d039958ee46588b72c750c6618c881e9c5315549a146c39c521b0a407c565101d59163ac857aac87009c01080e8ac8305641a4563f828e1342b1ec11f02422cca407c3c5101d4b969728578ac771c1c39486c2ac7304740b85637907a5492b1ac7530a8e15dab19c49709a158c61af835318d158be0a984b0ac5b404c80d842f205958ae10a83488edf1e043b756298a6a14bc0d792b8ac4f4c5c49656258eba15eab11c13d02e158862a88534a32b200c19a4f57a32a3d5ab0fc43d086e41fab0ec5d71c2d54e601c9538ac37104c32c47ab8f5605c2208c5df082158660da81ad0961492e01c958f086e0194925520b82ea482c361561782b20d1ab0ac047246154962ef9524ac273f3418790acac2340b4187911aac0f043cb035179821a12c2420c03f10825282067c03f1082033a78dcee9061e3c6a77ecefd22f210d48c44efd886210ec8cb4ee7861e3bf20bbc1771dcd487e90f845a83f3010c8dd4177861e3c620b9c17703f205ca973c19925cd583e0ff81cc800300041f74d199a3e2c4c2788d18ac1b292c1a88a40ac172b8c1ae8cbaaab31d64aac56099a1613bc67c51bda37a2c4c27e8d1ea4ff2b9427e8cb68f9b06d41cb4091a4fe02422fdc5d92a1a1f342fd51bd8a0613ec5864f579eae46f47a241a383461dcab03c3870601505e27e9416aa5b1d64a96857aac0b048418f56038e9e1b0ab00c69b027a46c2affc7870fc120f63ea883d249d57f6afe95ff1dde10b477855ff886a10ec83f55ed802e57b2afecef5210a10c484655fb806e3bbaa18c11d286157e609081708dc31b8422d55598a0a55642bd55f78f1e1f42069c69b0d8d033e0698003019d57d601d808d2be749fc45355f1a5b215eaaf7c8cb117957b600f80a0abd7042c17f55e980e61092a94d52907dd579e46486c291cb09344724e138072384a3dec3df0f7950d62dc94348fe719bc3f947df861a1f7a92dc3dd24b5392627b8e48916316f4458441b8d56106aaddc2332b753606a2c8d80abcb02a4abe5569808255a2454c64f11513a4618a8e90a75308b49d4535584664d52ae2c5e12b89568e11a95a2ab2b010caca55e38bb2549a906c5bd241936ce1e38db2a6f308cc9bc5325846a4c92af0c5c12bc156fe0aa95beaa570534a9554c9808e5322a21c6ab288550a61d29428a97b094ca5e534584524d129dbc23b276d473611e9270904f1d84413456d8ada4732af0c04707dd55de2dc9576abbf02a430c82a2abbb147423555db80aa57660f48132883716c42d791d30062106c27055d7a41204ca9f3c6b327cd57562f085e30e95535e18394d6aba71a6c19955d18af2214c23b55cf804e) (ReplayFast.packedGroup 6 0x1bdc1c948df91be20941e9533587564cd2476c6a711d94f562e48644a66b15349ea9334af9b17348f9801b0b655f2e2b285671cda39c46bd8101094a2174bd557bd87ca1724bde57c9af0a19d4338821f09bd06be0d78030a7634ec41e856b380965acabe3c21d09c55f1610b8536a6bf06d49af57c38dde1bcc2d957c1803600b4096567b802e59eabdfc5e30d5616ca22bc5690aca115abdec6230b655eee02097ab24460fbabdcc5690aca02c430e845caf6f0a2c6e957b5858a3952bd9c7cb2e395ec630c933888af20e441a88451052115c00183eeaf5715a42b297aaaf5f02e401857ad906a102a22ac5690aca185c22a54718ad2159ca3857ab8156115abd4c10900615e9e41a945caf4b019420557a3a3f602b4152819d0ed50226ba983d3045e0222bd0c66f05dd5e7e35e843f0c0112b629084b1095a1aac9f2579d8c2e116abcdc03501195e663e5958ea90f17640318829290e47749fb57978d061a14ad2579587961aa43a557938dfe1982a8dc0c32a35594603e9794a36746cc13a4f9f9f323e7c2178fa4ac3f5e4cb0f9650af2b17bc21257939df23bbc2178ef0af231abc270578f8cf60bf2bc6cf171e2610b4788578b8cfa19e43a557898d561d2c33e84e2a4ab0b7492a5787844a089c50c57858ce619c43a5577384665dcabc1c5cf0d1d5e063768396a5a7038c96956fd8ec25bf291ec11f09d605c491e84d0aeff0734bbec7af103a0f32b7ec2372df91a8e35286a30b655dee3af8881234a497a9fac3d5040a207c3d293f4a75308cc1a993bb27515de632788c6ad931904b64542b846650aabbbc36b269150aea1580f2aeeb0b7c19957738d3253da9fac22d27e94c5e98b9704aee31bac373873d0d0a58bc20c9268aedf1d74a1154f58eb20d6ca7a8a0488c31184243576d8eae508c4488893119622fc35f976b8e5e198abb4c4d700f6109abb3c6a709c1014e02985c723e55a5e21096972ecb17ac3a55763abaa184263fd44918fd5d8694d81eeaebf172c8f945d18ba247cabaec7670b015cee13e973aaeb708ccb9356758bf259d4b3f57598aae1a2ababc64f2cfd5d561b391c0aea708cc1e94e01ae3a38048f355ef8bf2193caf7943a98ff32641cd8c7eaea308cc3af935707a51f9632782d90fca59fe3ab967eae9f50ac078574d829a061a3cfc043244e1e7c092574b852e0a540c35749a31612f48c057478cea12aaba2c5a30c215d0e2fc86c6ae831934b93573f81be511aaf7d5ef0cc55b961288149029a5b92a9dc05707e950261d487552a765022b9ec62b08c95a763ab969cae7709fc0c353878eb608dc92b8505270d5ce69c6938f2e6f21543f5534f8ebe4d3c1e754938486018ca498254aa931d74aa449f787c627dab9ac75d0ea632f2b99d5ef0d7d55a62dc9568a1471704851571f83ce5c7ab69c22d2da55ab63ab96acac431bacb1053638ca64d8a12dc03904b55c762df95609c531bac71456178d66585aa21c1532885500e1dc9402ae1b16fc91445138aca144a28ac5690a290b561e382d4a54f5ba49534cdbae3a338c2728cdaaacb5c34b1252ff88fe570a4fbc5e70b6527c611892fe926f5594680492f925e27dc49b492fae6624bc27b89f0ae671424277892aae635a6c166571d89f65c72b97c62708c95cb603995c28bc3178432c572b88264f9ab94c5cb07ed2b4e1ce8ad2adeb5bd4b824b0589ca2c12b81d3132e0632da989c75d26261982b92d7252e095a862f3847f0cb15a7eb50969eadeb4c6cb7a5727a65e5c9698d96eca92b02c4a4a5723a5ea54728f6c06b23d940e6031806520714da66cf93692bc1428e2de85b921455c862dd85bf0b824632b8fc04f2d655c762748cd8ae37018c709571999b213ac57855478eba551ab8bc5bf0b6e4272b8acfbb02c641a2933c48524cd5836809816322650246453803b01211a06340960cae27010c76d57118b7e489ab87c5c110814e6630c80a927320332b63cae90a06332ab2ccb072cb15a4eb639692ae1b1d74988531f8ebe4c7c99846c386ae1b0ab85d70b1a0d5bfe117835f2e0949fe93f85032dfd5a4eb529692ae17140c57d570989fa2a42362c75b0d8a0f52b83c10d09595a76b1285f9262159fe2fc8662acb35a7428184eb19b5586e3a185e72cb25a5aacdc237045e24ba8bcd59b2c360d7c56347478e921d1c8bc5417a82e59fc57884ff161d5c163af83d4ae0732ac27b8ae0ae031704b0a56ff89f62b82b7ed38724ad5beeb3f941715c15be63ae9318adef08dc3b0857b24b24ca2b7ac75f0cbd5bce0b28fecade31d7c32f96efa6364cbab76c75f0cc15bae5b48509151d5ba61f183e1089d5b1eb52822f04522a4ab0dd59b18cd4f6e3a196c6a51f179cb0d5255874249549ed928eadcf1d6427795f114095b9617f85af239d5b8e10a821d018a473aae9c62708f611920ffd5d303fe0e02b70c3a318dd5b7ea0486c591a61b12b6eca63075a2902b6dc06b04dd31d61d48c74a66b153499a56d9841e1602b6bc41309c52d861d083a316c15b562a9934297ab037c06e8bd4a55b0eb495656d3845e089451156d18c3e19125acc53d16b15b3e7f690ed061e4182b66c2370af55b2e0d483b5072531d61d18c74ad93190c2d956bfad7e2b62b06c11309615006a008a1f943e29841ae8a16943f0d641ad8a1ea80330bc520835f1425)) (q (ReplayFast.packedGroup 6 0xaec70c83730fe63a74a52c6750d1d524e6f08d4f1c56397418580470b8209a475983e90df61c647558d891abe0aec9138e190f8e0dcc40b87f307623a740dc810923593aae7558de11a9e38ac18580470b821d0410c92270976131c3e48e9d1b721e44a2795e50a6a527470c547d856a3862a20c2c51d654eee2e18644a6770b1472e4d4f9bde3a741e4955f1a9d09a61e482691c5637bcaaf8e9d1a9f12fc6dc426984d24eec6a791fb0f8216f4023933b244d353e1348d4f27770afc6f04d4f84d2031c6a78e190b7a0fa412980471abe4cec91387c7102e4eec0dc81e503ce397475583732d814eee6a78e190b7a011c99d92270f8a1db413480c707d2094c6af804f2776483474a80b901b14eee37d93bb1cba0dcc38187f3252e3aac74e94fd1d294eee1e483bca67709a406383e904a6357c6a78e19008e16f41e4830b1cba07941de86fb06eb5ec48dd42699a9e386430c85bd07b201346c4804101524eec6f083750372479c3c5879123f61f24a3a95df04d2489a1bacd4f1c3236249dd8de12882397405480410c3216f41ec804d07920dd48fd94752bbe09a4aaa933a84d3091417282e30f7e09a43b54375879222b41ba5441a8ee0c2c8fd87c1260d4eee6c480411a9e386410f8213277606e415e8e5d038236e4097828b0512063a9ddd4c1057a39726a7cd4f0082011c6c482b71bc1353e1588e5d0792526c74a85bd1a9e0acc6c493bb055e37829ddc0ab0c2e0c2c983933b0f821f24900879108b6034428783a5289e1fcc74e4d4f856239741e4949b1d2a0fa46dc80f9061a353c06382b71abd353e2de83d9009a09146c480ab038203443c587910ed61f2403192271a9e0a2c6f053918ade4e42988c59b0c894c3626c8428a50f500c1c986f10d1d07ee6988b1281eb012cbd440ef81de07ec07a46c78eae207c41088cb117e5dac3634e7f878a04f43db48658426087c0c445778aee132c432888e9cf7037c98695a09cef165c2d1868e83ff0e8c0ff4e738d521b52737c5070af539ae3278e538eba4c44bb74e378a3e12aa710c9b5136200c2494c929124a00c270bce172cd22bfa70bc35b06be2aca707c1731ba308bc9dd4da782025e826d1c5bb04ad360656d8c4b069e302a6bcc6050c1616ca69fcd811ac5348e2e085bb226d2cd68999143097e3fd251fca3f19f613ac57f4a3f89d2140c57b49898b5a167c322496f8b421664308496b86b60ea418d49678d520d1247cc6a9269119a69d581ec84db027c0c640fdaa0609b2008ce211ba201341228d2307920efc1e594b1002203f4729830b17222fac5fd896b06460cb419582651c6e0a5414994331a7e28fc6028257007208cc06e97050c9e4ff43af87c11046206c105889d0c365e8a07ec0111c42374415882c3058a383c6bc8e7f011351d48fd87c12e390046a588e211ba20f240448d79007e00441858e5305620b147078e7f0b7e5c743e487c50f221db407e8375877a1becb1d40fd8562383c7108dd1007e06e48f3408985660b0c59a4011a96238846e883c900220dcc707949b056a0acc7358e7f1af2185c2df9307294a4cec3e483a528f9004600883cb077e01346918e211ba252c407e8e37048a394c15882c3058a383c6bc8e7f06fa529498392870f821f24168878706ea0cb4132876b12de0a541498e7b1a7e262432e944501110dd67108dd1058635e4a52804d0796259cbf4401187960efc0268d231c423744a5880fd1c6e23e4122801105ce0ba45c783751ca60ac416182c51c1e35e473f829f0b7e4c1c3e087bf0bb20a5473d4375a962040473783cb05ce2fb41e48373073e53c47078bf9293638a4a2740fd864609545c78bed0f8247743f78a3d17ea08cc06e864f0ebe19a41778009033a03f4137820b0f6e177441188e106ea5d4a334c0dd04661634371866904de1ccc44e88e100d2368a47cd4b11c42374402682451a460efc1e58da71abe03e4a5288f91c6e0c8ca208b8f17da259c3e0876b0fde01a40338a3d17ea0bbc119864f0ebe1b8c334889d0e6623846d1c81b0fd21edcba9837705ad23e6a588da701f238846af8dd1079223e470b86d3286639cc3cf84c30372070473b8da31ca5385ea588da701f238846af8dd1043e084c1e5836f2e9650cc3cf81c10386394c9498e7691f338846af94a52962369c07c8dd1009a0f2c0ae836f052a0a4c35b8e7b1a7e1764a498e17010e23e2bf4d493052634fa710d4591c4201341448e3706460f241e582bd2fd2394c1828beaafd30af41578b35966a394a91fc03d038203428cec5bf247e5c728c1d2090096575c09881d5243140a6814902f231212fc8ce5029a052131425c9182afcf08bc1198a1aac77186431e45d1848e02a43b5405980b217428f6c24523d95856267945c91831d541ad88c1103e58ec40e53898b8210ecb0a48d98b76563c9c4950483ff0d4416e869b0dbe1d3c0ff87f911922364ad4960309861c22bf2c23d031507fe400880d03fd4966bb792592e095f8e0d5823b0aa607c2b35c541034121fe35384da90db21fc4364171acd605c2bf0c5e508415f7e33a929e8367154409a41af836606babd7c0492f5d5f760a797db84720622becd7c32f7a14d2bebc68124295ad638493752d695f56be185b308be14d2be9c56716e1573633986752b995f3e0da935f095e5f3abe8c1b52f9f) (q (ReplayFast.packedGroup 6 0x51b4b5149938b7e0f8401c8431218a3a2cb6d497387c20f8c4808f57121a0a04ae589051e99255e12183d701565c74b86979d0f8212743b54905805e0094015801d132e3864494808712092486a439576920324341f083e307ce25cc4ab89cd1e8a42144c9941913960f841f19175136a2404490918711b226761ad977292430f8414a8281124244ca4c9c3e112e616bc017899305fe442418782dd202628344ce49cd921a255c4b985af005e0f841f283e72e02424c84a89d513260bfc82c82dd139a2674288909b140641dcaf9d8032bb300bc00e95d894072834ade49d5921a255c1f19701211a27544e98973140626d41ac892106b60a04c1d909c9407255c83483e7212a12fc5014a0d8b5e00bc2ce801d0d1e500c09949d5921a25cc2d7802f0b3a0f941f38f531ea227544c982ff2b623c5c16e89cd0a22559c7aa49d59dea2834793890d12e6275478b830f1405275648683e307ce50644e58f530b5e00bc180837113a928361f38f53121a25cc2d7802f07c60c1c78b82ff060250641b889cb13ab125c4e649d38076011c77a495792e60f841448277057a0afc16089d3136a24044ab875f01ba24847c69133141a00d4a15492186b20d341ad8921132638644ea4a0d87ca452c89f91250c2e0ea44584a0386960f8c1f3941906d20d9c4e589d5136a5a54490498b8b7a229a4c2d5f3011d24364da83e307c2113c486898b130a0d2c97b814d0c1e265c1aa89ee93170f8c1f0844f0c1e00bc012802b003a2614494835f13dd26161f183e1089e0a54146895f88562576899970120d124364da83e307c2113c4868a030ec25b3444c882524ae183c506835b131524361f183e1089e2434307982c921b0f8c1f0844f0be62574486983d136a183c503895f0c9e198c46288252e0a0d6c4c2583d846626d24aec75d12ba5b344da495d8eba0f8c1f0844f0be6224c45f86630c9e2572b6dc5df2db560ee2dc88dab0730374c1bc23501e160d606380f0b0675e0c16653f9846a4fe42bc58318b5e1674347582f846a4c4ab74c60f2dd127361f283e7133a4d7c4e6582db05a281c3ae8a0cb05b1d5c3ac8a02b0570f941f39520b0531934b7c484f8a9a151c4a9451ba682213c28d58278246591ab4ed16722e212ec8ab45058a0a5a72c12c3e307ce608e0a784dcb04308f4bae581f8d4e595ac0ec215041e07c28cfd19f097e40c2c0dc3e709f2140427f84e71262281cba189f2b0330da44b35817aaa623a40878134b02b19f425553b986d64ee2a03c239280d301e1d58b26969f2c9c5a78c06ac9f08e4b2758138a9a2dd2c08c4792a39603e1da92fab01b1204b43580b8bd61acc97c5809a43207bac03c22b0a7e4b92a5bc5eb0d4e4be220cc3e3083252dcb60461f8c3e18843a5563dac7a2a540918ab8b00b1aa4bfbc7630da9044e089921495932b24bfb8353069e304ac01d085212a12fc7dd4d1389fa344abf9d7f3210d60060a996c0afff19d425857fd8e861ce436a50a3ae42428c84585b721115fee34186850b655fe657383a3159d5fde55c834d15c531e61d68c7895932fd4564835918a15fd638e9782afe75fcc7dd909b021217b2bf9c4b70982425c0848fbcafe317ac3538428afdf012cab8505d9f7e0c3482e57ed808a0fba254c3e30832054c26f84a90b655fae2dc85d92a515fa633a97bcaf530354b3d57a18e32366abbbc71927a95dae474922aae87053cb60c6a709bd5916115853f0af11c1611a96448cbf1c1445d865eac831accb2053c7887a4f1cabb56778a3a1a02a5fd4bf28e955f62ec94cea907018ca41555580ca0f7c41a876b09465172a81c5ef04fa48ac13a54ff8afe124aa78c4792b9152c623c9650a927526c1588392a8fb5e2c2585469817a11f42335441ab0a398299dc5232e7947cea7f847923e6005400b8e8708494c6623c8424a3d300648f14eb38b9a1a3a141c2830f913aae33a8e9d8a3a12c26f0c0df04520f042b497052a86208cb3b8de09cbb08f40a6836728d1386635497769bc3208445f882310aa1e6c3af8233283a193406f85b708ea03c430b80c90c7a47a4bce4db98a922352279c69909e65d0a6c4c39d26612d061a997248fb318f43ec92968e8316642d4868e84d309a472e87411681171e2e38df28e8336e470c80a91d3a37843a0803f28fe362274ac5cd1c5710ac1f94d899d3a37846c4971d1d6536e613482b11cb93626134933a8e8309a472e944104d239743a08b41858636223a0ce9d1bc216fc1e482691cba06e41de87410df61fce31e97b311691d061e486190c2e3864a4d8e9484d309a4008821304320e643f98db916821d040e08df71b112d066fb81ec8e8338ac5a083990e820f2439d8213162a2ca475585810e3e2cc431982370ec25abc32793189d5738ac5a087f31b720e641348011079237dc38c8d891d6600f474e8de1059a4c1ca4d87c91d2a1e447024e9d84d247fc0084e2b8fe636e418694591c552d063f98db9073209a400883c9042608646fb8d8903da0704593cb27169e2d845a04d4f8bb24f3a3f9c269260a0042178c0ab2af909a61348eb3058209a475982c51bc2353c71580470b8209a47598e5d29263aaca3e830b244e1f043f791fb01520dcc15287f3252e163c74e8e9505e219d428e80f70961524ea498de11a9e38ac72e82691d66172402385c11b12) (ReplayFast.packedGroup 6 0x63c14386d490c3114c43084e513cd240627284eb12612186c1885571299114e22984e90fe3127c4ed4453893e114c3f881b910c224044da4861805e0f8400e8861120a04cc7fe47f1837200bc00e87f1136a0e9c486813309d6139c48c826d1289243661784eb06da24623f8c45303721fc4482c02f003a0f9c43084b70266400a480c3a712fd23e60cd980690c30f841f387f5897213148a847f187c20f8c1f391510eeb133c8a74585a90a5d4a252c50312610096017802500560074494449fb04a00bc012802b003a24a4c0f850313dd126e36e87550e111266055861d0549114e2d7859d2acd086e10d874a880712f4263917c88031aa41a143e586460f946d343ffa3ba5b6a1f2c7f10f9e5b6a058c901051602c219bc1a9071d095e8ad842f22d902c619b842b1202009400e80a10b5e1674058836d0d1902c619b80b107c20f8c48696bc816302c4480801d066e10ac01280a0816302c41f18337121a100402385c107ca095c480827f23761f1c404815d069616bc2ce83e307ce1a1c35b88f907fe10bc8c890cd097e535c80d87d722210ffe8cd90d1097e535c81687d722350f9648083e307ca25ea12bc3ff0df602c419b890107c6095c201920d116a1f2c2028297080110161888d9e880724041f19197085e0a5c8d142578e32095a200d08d085e42721ffc0b104ae0cdc48083e30e3a456c217829722d90ff60f580d887af159c2b284a48163095c48083d707c20f8c1f283e722ea45ec8be90850fea02c424e83fd1f320ffc3e9806b12090ffe2d783e10b7e537c8c443fd8806101412b40b18806095c1f09085005e12641f08337210a02c48c4840304ae1fd41eb83e322ea0f948bd83e722fa0ffc30b802f07fa02ac22943ff8c2e16fc0078005093e489c1f687c107fe480422e40b18806095c1f090850fea00bc00e80b1080210147cc803f0936161491387c90f2203440dc89db304a04b224dc3e1210a095c20184051f3200fc05887f507ce45f41f2917b07c645d419b83d707fa0404ab59108880b00ac00e94a68803095c20180b107c242143fa83e722fa0f948bd83e322ea0cdc01783d7080a126c20083fd093300fc229d46d1f3110061f083e522f60f5c2c2861d0fa6114a1fec243093210041fe80130ed621843e089568933090c22e84991096211c20287cb0eea255e6c684a481630f841f280b122f51266009884b08b9100e19b825707c20f8c8ba83e522f60f9c8be90850fea5adc2d7859d07ae0f841f3868d29be607c814897f080612641f647f587c21fd48099831062e1c748a947f5920200bc1f0801d026257640c19153062244ca058c0b10156114a3e9c243007e02ac9bd4453932e3e621f6c2430b7e185ca0f922684af0cdc1f0895707da42141f383e122fa0f8c8ba801d0856009448080a1097a404c0c191c9139a442418382570b76461c14390c508a60c8c3e987f51b4d095e1f383e122fa10ac012801d1202028425e9013139a44240c182572391273648081830b3a4ffc3eb827f11f1095e1f383e122fa0f8c8ba80250b4a0c1c12b87c123ba1fbc2298da7218a0c8413a49978576439a229c06b0bbe09bc19083230fae44221f6c01d066e10ac01289010142255c1f083e307ce17b425d84c707d60fb48c8902308a646ec21787c12336477414390cf00d6177c137832106461f5c88a497ba31e10bc14b919892af0cdc1f083e3230a464c217890d234112866038b4e866f0cdc250894d12f616bc017859d07c200741f381330d1e048c38e8511a056404c25d902289430eecc1843378a220cdc1f091532bc220b43b685af0b3a1a3c1f3916507ca45841f091530df648348b7871922d660ac8da433792f60cdc288831106160c5cb80890107c2007489991092026060c095445392020f9c8a1818320450cde2888901005e0f8400e83e508a60cdc8bd95e110661f2c6cf8311062e44fcab8901e88a7240401783e1003a0f9c8be95e110661f2c6cf8311062e450cab89022866f14444bd82430b5e00bc1eb83e107c60f941f38311062e255c80995bd1fea406c2e095e106020bfc414883126be506419b883513be276c7e684a10bbe556c22987ba92af00bc00e81310b5e16741f2982513b61a3c24b8e2913bd1446288904d132e273483b83e7212a0f9484983e1210a00bc2d5801d13a63ddc0558957247e0344abd8fba92af1e2c3c9920110660fbc2c294d512ae426a4e9c511056641324e6c3e1210a01041598f76932f1444158904c932711bc248451187ce0f9484983e10b5e00bc28887e1252e0dc4180905906e641dc2f695f3213514461f290930c3a02c41f3909507c2421401785ab1062212422d85112136255c1f78041300651b47bb49738bda426a4abc5bd0b72427c84e87192775243614b8900920b09fc86249018b5e00bc1f083e312023d5c14a8281120a0c84486913b219a0c8c17f9110921b241419083e107c624047ab8281052a16bc017890d086244cc862832305fe4422486c3e107c624047ab890506420a0414a85af005e3c9c782832305fe5e32482c3e307c224047ab890d0502572c48283e312020f844ab8efd0b5e0f9c7a28f530976537cb51495792e60f841f189011eae0a34afe8281052a00bc1f283e70b7e264c7a28f531ea23c9c78289d300d65b6c4ab91dd1d961f04aca84bb1dc6))))) (q (q (q (ReplayFast.packedGroup 6 0x5d4c1e6875b0696100450548f1826e04fc1a0836712650e0e8f6932e81c326c40e78da704a2093c971802d003603843198383134a2664099898705ba048c7f04383a6a22562070c9b101c2369c3d7838311e227f21c1c3831361242e11382e691e323c41138383133249544c348f19b4e094412792e3070626923d7c76526f90e0e11381cf05cf4cbc91f8958839f09441278da725c60b9c0e7899a85cf0e7417342cf86163f0a070c2cf12820384128824f1b4e4b8c4cd82e7874225b2167c0e104a2093c6d392e3059e24f41cd893a859f09441278da725c603841ce81cf874e25a2070c1cf132a038414ec251049e369c971899e81c32564128824d059e429c16e80e10c9e261a070c9b104a2093416790a705ce0e0c4ac829d13c6092c014824f00360cac06e80e10f5e036416647af849a092c81a8241058e3e0401f88f127d50cae994927705b10b3e1c18959053a278c48e82cf065626c43d7932910460944125905312b2099448e8563078e0904105813d02820c94876890b058e3e1414a8293007e440c787958f0f8223c43b5490b84a2092c82991050b7e093c16680c70ec20a4c78793531c250cae4ac82cf05a2158c1e3837b12160caa48ec23704562502485c7610eba26f20e7c9e3039e1ebe128824f1b4e4b8c4cf81991291073e0e7931712b1073e0e7863312b226c411b87af125e25523d7c95926a227aa0e7d19b0ac6094412696411b4e25641e3824b049e0b3406381cf0a724e6c1a483432a5604dc1a591990ef6206c4649329136e28144df41cf9216073c4a0932511e9073e2b18251049a59044ac83c70456073c3bd87af026e20741a0932906ce26dc09f891c92171eb440d959d121524be327972692174ca44a0438393460e0c4dd895112b2242c500928d24ee36221c1c9a312b2092c127838311fe25044de80dd044e1d7494687eb24ea1e6c45c80f1125e51321c1c9590496093c11b838311ea255406e864f251a1fac93a879b117203c449796ec870725641ce81992652206c93a880d07061cac16b931781ba240a4d1c251049e369c9718959127a268c4cd822b11fa03744d2864f251a1fac8f688950f364ca498481c701e148fe32791ed904222fc411879b12b2092c12796ed125e4de28dac3ad304d0e0636b86dd0dbe59e214fc381053e0e0a8cdc251049a0da42005199ab3626ec118891ca32f01048f351918332609a8c7c633059924be31980c705990a7e14f877c8b5b094412696410b62167c2d685a725b61004497517f829e5d9a68ec4fd12390cb6125824d1a390cae1be832b065a46c28bdc4fb2c694586119897aa1a3037ca1550cf8a924dba866c8ff11fa0e7447a504d8a8e4dba4a9c2330ebe254a77ed7c10b6200b495c8955126627d477e89fca04b5f042d8802d2572250448e89b71dfa26e280dc0df180d404611997049fe71cd4a124f5184665d020d0c86d034116be35085ae9dfb047c8124ecb84a2093c1db92e29d17151c9924da78b62167c3474d8d8a8a126a68ec36d0c1e0a624e5c1b51395305e60b84b709723fba60bd1431fe613148984c078eb650aa5a7c23109fa15ea506c11f02422cb2504c0b91c85281e6728b690a8a337a501d33f30164d224fdc4c7097e45124fcc5d90b7617f24f9c6a50be127be06c8e43009250da4f3c3a916f5277e158839693b7177c8f649d5807622c24e9c5430a9a152468e49d1874a305a4e6c22b0452089c52e49cb84a2093c37b8396936b08a411388fe934314dc29886eb0ac1265e00e821d01ca039c0c780f5031525ee3af954092a74d5cb82494f810e50aa4a2c22f262e24b2498c437225924ae790842f1e552406218843d22790f9e35083e6909f193c42748a3a4025252403c8070f85223e3b39654909f098c16c48278d520d1a0b8c56502e11fc601d898482e3047c0b846db8db61b6444d476f845a1b0a2d7c3e710da59aa2d5c42b092516760a184a58ede023a24fc69911460682229c22f2e090f9e24b963e81630d5492b401d803a02c21f1c23729e90f863ab95ee825b0ea41ad8826805f08d493e402b874a4ba2012d3a3111d00763f883e307ce007426e820f0056595c39b8581094900760158025025a608424f801d0b3a282200ec49f00560094096982108a6254c017801d305627ec2a183e08b3b00ac012812d3042114c017801d109e0f8609983e0893f1394012802b0b5e167424f89f3047a1604bae87650d0d0f8601583e107ce16968d59015097245fa229c12d004a00aca168931005650b427284e708a62742096c0250b4a139401585af0b3a13a40968a068b4b009401585af0b3a25144f9812da5a21a1a012c02b0b5e16742d585a51202009449589f3025a50b44bd412d804a253c2d585a50b3a16bc495802b005e0f8400e83e7025a047c8d5901512ff12d4808497b8a0627e2498c4531261255e11c81ed129b08540c5494589f627e2498d81b139524062b985af0b3a16ac2d2890109fa24aa252d81f304a1294503491986da09b2486c75f0cc51fc627287f090c350e4331402589d6009224fc5af0b3a16ac2d284fd09f613e449589f91396114e04f96e88057127c2298861129e60c429c855713e626d49b785ab0b4a16742d7855713e613f449584fb13f226d43b18239005e00ac00e897f07362684a0182ff2dca1aa41b589059c32) (ReplayFast.packedGroup 6 0x4f82484ca15069a285a095c04b013e04aa483c5c52a95240e025813291ff0d3c62748fd93be0ef247dd3df19c123de267924e91e7018c8cc48ef9c2e329456d835d181522d645a88ef19fd23c627284fd15ed23be2a08d08916b151c29d8d029033152429d8b728e1713ec772456b879215ac3b286ed21d9199e2a687088b5b0d74b6f45a78d4258fa2cfc4f90a022bea2b8d1f302a61372011c02312ed146e3c591e6865f563c01c87c10f921f0c8ee8787065b1dc4a8383210ccd0466bd8971c805b0d34ad440238b3e16c434680230232124a011c5b10b3e1a3c197832d01620eec765802d004600a400d894912523884939899e865f04644f1424181ba496208cc119091202c42d8859f0482559cc104241a336008c125824d0036028419782990d96146c120802d004600a400d8995069a388228dc0b10b62167cab3432f816216c42cf834b0d9a559c120c5b10b3e1a3c00d81190ece1604109820f041a50942b880b112b200b401180290e221d2c23f847b2ece588477e90251206271c494875f01ba253a0e4c227255904666d3811912da252208cc95913d6193c08c851b120e23f40e489110ea206644ac80e30ad202c41cc8251049a26d447f83d31046206c6d99275289604dc16c8693065e0d2447d41c9833223bc0dc89590c9e02c41cc82510496090437d89b511fe23dc478931f0ebe4d441e981230b6e208c40d87b310aa49d40e4938f26c64e3430e85d7273248dc01f82e51f59146e4ac80dd13d6193c058839904a2008c125824d0b4e146c37d85ad263e1d7cbad94472ea617cc2db80cb1046206c3cd927511024a3416c808100c61864b1d85d9053222b445988b5115e47ec8ee87870f961dc4954826f2e3a0c84333842b2ea210dc212897d05ba415a333c5fd1b9e023a2d6c02d004600a400d8e208a3704640dc83bd01610e0609e813f0c0104660dc89eb01620e6408c83811d9624ec4c789c30ebe5d4c41187b301c10e0605883b71221046608c86fb037224ea08cc9eb0ea2272c1b889590c9e02c41cc83c7136a0464483890911fe15a4071819b0dba151438583d30a3618dc411881b1032215493a889d256e4d8c9c685db0b5904664e581190a8a277208cc75113960dc40588399023226e41c0819b304d16b633385ac8233256406e87510c9e02c41cc82412eb6511cba986350192032c411881b0f661e6c42a92750232220494682d900c64aa43f0877707b65684479498f93963b2c4ff4981873241324b6c3bb016124ee49d898f01620e641de896d13961d549a28981103a1b742a2935a9f4310b47d0530f93760622986c5c50d1d182603d95c08c07182430185b28e0f1d441ad870726ea54f28b0c35b22c14b3611c92cd03d917a6ab185e8a5cb039c018528b840a05d28c8c6df23214a0e06b80d5136d49a638e867524b7586495e5259846a4a2a91fc5c50cea1b4c34651f389b64f9c35582fea3db08440369270881b524420651d382420d64275813f2c4e0f328e8c0f301e2019401a80ab011e551406851cf845a021c987967ea38f0eec0fa483d80ae519a300c83d2db517fe01d945d00ca20fc41a8789114a023c28194648b0718042c185fea33300dca3c50ed8bce5d920d0c1a107cd007600e97faa19b0074b6440f5803a03d26bcc01d1af13f8600e97cc9faf0074bec4fc3803a5eba7c2c01d2fa93de600e97c29cdf0074bdf41af803a06ba334c01d0cd138de00e93aa9c270074bb846a3803a1a8a6d2c01d26c9363600e97969b1300748e34d1d803a5b8a5b0c01d2759282e00e95a4940b0074ae24a01803a4dca4fec01d2781239600e88e493eb00749414191803a06420fbc01d03ed26fe00e9268937b00748e849bb803a473a4dbc01d23a500c600e80308b6700742d949b18bf250ea4d4c4fd2bf1269609a83bc934701047bc421b8432086a485c4fd1215266e11983d493330eac6c6490d8c9e24321fec04907f9261e1188e6e930701f4a8144f38eae13ca2b7c56f2f9125c611b925892d30504bba49658ec25b324aac5eb2619254633e8e36928316ecaca493d846e5f9a499c7612e69247622091f2922b0f14b00490f84564b92485c2252cc123d61ae96048b5b091c92d438387362d82070c2292ce102c648180e1016227aa173c02d003604c2058c23301620b9a070c0e11b4e23d44de429da4ea231a058c0b101c2155c6d340b19216256414e839b130623dc4c382370706193c8f69705069616b44b2835301622454617832d09f225c2485c9bd1b4e23fc07088f58aae26ec1c188f509f613e44df89a9065b027c19648f59a3a26ea1c1c23512b2193c06e824b049e5dbcb7c88930c664754c1a82cc853f0d7c28496fc839f13a4bb940e181c223d40e7895912aa193c4a082330705073e128824f1b4e4b8c070893d12760e6c4a040e181c209441278da725c623f448788ff1b12206c4ac875f219a193c0e7819911de092c47b812311e20a7c7f08fb105260c1cb6748f1805a006c099429f901a25641e38251049609341278fd71b4a3f847e28fb120123b641be85bb00c60a7c44e41cf839e2564070890f0c9e17cc98f88fe839f0384128824f1b4e4b8c86640e192b226c40e7822701ba369c128824f25c60f1c12680e12c82242c4d289f50332159c478877b10362472478c251049a590447889f4923b)) (q (ReplayFast.packedGroup 6 0x599c4de56618dee0ef265fd661049a0d025afccbf16bd5d8e60883ad16b55d6e5c58cb9074e3102b5ac74f2d693696b338da4ad0b0d64579559bab360d34b42575186b60d4462557459a0e30ac1ad8ca0aa8b10d489651798d56136a563d1792a8923fe47f9745156e0d34563574586a60d645f94ac1a8b60d341ac8ac0ae83064c0e542f981620be41ca55ad821e088a5a4cb492b5a30441d08c72ab5b56b41d38c0296932d6cad68b4898af30646658c7b199a07fc62b5735ab7a5aee8029077061e43fa62ccc5919c945761d08c4498f35aec61742f985520be41c949d193a22fea1c1c38318f13ce68ae8f38ae4f2d346565719936e137ab8ac0bf055945768b8907911b24572907c10d241d5c362a3854916f500963a980250af15c1e35397f6a7234e443a548c187522302b79c6a30e1a1d2a1c4c38905f95ba60608466adcb147c2ac52d984520f52385c75925b21c2ab71cee527655b7e39f871e9cdf1cf473745e9809a17a2b66d0ed2c090fb61ee83eca3a708bc8e956c9835e14c2b5bc215018a26f2b51c395035a507c1c84d3f9a7e357a40cc81919fe150c5ba51b3a3665e442d95571a92255c4b4bc0471edd5a560228f5cad131abc2f8567d8792088ab3cc0b100392d9e0278db2940f281c5b3854916d92e1629d8b84ace3168421452fd8b2e4bf2b24d6491b1152d64dd803113d6062a85cc06500c642e2976cc2b25da302a4edc3db13b5152e6638ccd16c6152c663936f1919316e62d8af315820d5456c4e838d4e056a62dd4b506a60d7c62d4c6398c63a0ab35c22d145159863588344a6b31ac49ac54438d620d22254c4d50e95106e20d84a92885595e55196c317c55926027818c950b59245428123153559562e2871120ad57661cb86f12bb158fe5af8b2906a22ce2089c113245558d63a2821f09c139be3188e6eac631bc41cb56298e7a58a25acc54b16b158a631886b08f9b042ca0f46f78dee1f32af9c6a504e931f6304842898b331f462c95f31841589ebb59214ac0b18242135601804e03a2afccee50d1a165c35a54b3a9660bfa255d629095554b62dd879ea3471ac43a54f599eb2462421e91a2a8fb1d8c70b4571a4a215c247fcc1111fe2b829c8d3910d5e16ca83fd47d196d3e8634d83512a5928f65208a1306a628f27cbcfa11f2e10cc7ce4fa188723e82655ccab20fe10cc8444cab887210b484849b9937213f42758caaab0f561c0475545989e551465b55f383fe338aaf7cc95010e2b82af0c231142d576637a85b29dd340cc80c843d1dd1318e63183571895575e11c81eeabab43b421246b18d621ab42d955cb8d362b12315c62b0e955716281960293e327c44c355c18d9a1b443a552138472484aadcd09d210a10bc84655a59dea427421e908482e7140c0908172ab3b42147dd84c72135566e6248351192d55161ab8ae0aa8355140b59540ab2b02ec074557b847207b2ab8c041292155aeab591570866453aab5c42d0872457aab1d1ab22d6131c8024f0d887a3c327d2cfa52cfa3e62aa2ced902ce3cdaaa0c163200954a678e96f3224926864d0855aaa07085c10881f0a9eb07840eb8222a9b708e487142f985f216caa53c7131dc9529677285b2a92316e4a944185a0f610f4776417d830a05f411154878de20e4aa3fce3704453e9e083803094431734a524a0f9442284c0918a0e9443047c0908a209efb3e9c7be85b71ef53e9e2dd85bf1f4d2aee55d94a0a80f3de4a03522193764882a3ec351189d51e60d78532a8db03140185465855218c21ffc32107fd34c6a3f825483f734c4b1881faa88f209c1a385e30c21487e30b921ea877030405e8da6870f0e1c1c582cca83f19ec17f54078c5611b2296c52d04354fae381863a8fb318643ec53e19ef214d287ac30f062a43d25b3c54b0a7a2d9a0d8c1b1035a00c28adcf370862456a9d5c04f02f205fc81293ab01b2074456e4c6386a60d7c63153df8796053411153c186d61aa430797f6a7630394248490586da1d9c11e86a9029a24129d6c45f0de65f1424353ab804640940278a0101b14e8e3b285510b014e6626a851f0a421d2c30492fea6fb08f40a7818a80f301e403a82228967143c259537b804e04c29b9cdb326cb0744111532d89c25d9c996535b89be4a7c0a98130a6af02fc111535386da063298bc46908ce18ac29952b78d4e1b52956c44709c149ce93992ad02d605947d752ad9dd6059c7685273ae2a3bd290dd7450d0d1826ab18608a1db558c8765219aac65e3a909d5633011187eab1861ea41f558ca3e5209aac6501a8c1d563230547ceab19706a367558cbc4519baac656e282bd5632ec54096ab196889dfb558cbc54ee5aac65e12765d5632d2d3886ab191b29c2f558cbca4db3aac6575a6d3d56324312dceab195d48cf7558c33d410daac604324fed56313f92b76ab1921291cb558c47249f5aac627d250ad563241d27feab1921a93d7558c904474baac61d2a111d5630445277e08f89dd8a061b0a4e5c229073a4ec497549c784520e9cbbe80e0938708e4ae3818a93732b842728adc936b4164191903e933f558c3048424800b003c00280cc870b19dc1c248a391461f024cac5df0f7d263e3e18771298d25f627d84e9186d25deb8c896d89ca13f457649598c0e16ca4a4c5a30d1924eeac288f6925300e4a6d4911802a) (q (ReplayFast.packedGroup 6 0x6ac2984541971615045c1587db0fa113ac3fc73d0e864e42c3ec415091d61ee34882ff02920622c3bd8770d0161e60fa92b12ab91f3634887cd031161dea9788e8a40f481cb6d58758e7a1d0c3a29390b0e743b42d9454ba892152ac38cb9317760d7454e47798ef218e2c26c3050622372a8cdd19b2599604e7bc8536930b00ec03189848443085c11096ccaea33234665835b18315c36b8698131a1157c66338c2f18220d545f9559b8eb257c43ac86bea0ff117c2ad4cad847a5d32632cc65069a32b24cfc6090446267c072803098cf41fc1a6835b18cd53e63589348a6af32345328ccb1986267460c52c186aa2fc28cdc0d701aa26ec9604befab362fba7d2cca52ea2302a767c0bb26ad2fbe6178bef06aa3022498c107233524264848a3c8843108421185a129f124ae7d2892b1d9e10e4764492b887610fc7ce49019262240449555458a0213fc57f40e7aa8a3c9c0739132a8b71a94c264ac1a8b62b0456c834f18915b7623e8222ad7f37341858e1ea4fb021c11a927d130d18b61c6862cad23189c92e407f82ae01fab42d6bf2d225a1461740e7886244ea03fc0e700fd28be51796dd14455afeb5f8c96926344dc4988f1e8ef31de41f7532b93364cac9bc56b7843a5adac36d86d161f61c45878ae0b0e30d741ac8cb6b0df5014a97973cb0db30bc608835f156d2c3e1ad8b0eb0d7089c50d570b8076011c7754ac5869a2b12b2ecaf526c62a7a875d70b09fa13ec57f50e79c065972786d0eb1e1a439a6d2c0d701aa369253dcee5260529e653d8a7909d229fac1ac2a90b655516c1a95451e3d456e8ad9152b0d300542134a7b89f6139453d497d92fa30bac33cc2f09f6140c55b4807a23e5c04830436586ca201c91357dfb076285237cc4892fe118b631686f8a367053c9c891b30e865f7c4fb586580ae36cac31c43f1e7d618638895f90e95617e38e8560b0bb1794243585b802e04cac2cc24f3061087e109821f031d615e30c919ca56b084495a5855a6160632c29d06926d244cac28cb730b65613e1919108b09b1a9c213584b9dea10dc84658498e9643b435a58478d620d0ac22c5b90b7a4532c21c03b008a3b5a301c603308318a43168a14a4d7507493595a0b07f4bc4227583d8826123ac18c6cf0d9660c2c1dc6730e1e4c32c1ac43b085a3c82c18c9f51dca4c32b7cc64f2df160b6ad68300adc30bfc9289800a3575c141ea96ad1a3d2e164e9854717093106b708ca69807300c1cf8c40990f0e6c1d48c8696db2db464c83ad16a1445607c80fb222944668099085061e44224bfd11920560c3c84d45a5a3561694261897eb03f1b44772981eaac7558c8a9582b877a32e42ae517d897a45f2279c8cb09e551266668c8d07562d8a5b6c3a9074e2db2948d291084d14f664c8c950a7a324a65cc6f705625f4263fcc73074632e2611d44918fe308a9fdc75b27f64e32584c4e509fa2c2268bcd1709d62c42c13cc9d15b613dc6524cf199e233a427b8af4b04b048c0908a9093cf279c6058b2d075630c2c0fc6f92b81433686685e72de55efe32097be93cf279c65383ad16a5279e1d389e691e323c467b84eb15f5606e881907aaf173ec4262906ea5234a4487651a38e261c348d141e3842a5e2a0ecc1e303b2088ac04c1af0a6d5f0605881e52f8112b63508497095958a63a19628b00f00c4ad6c10b2b5956e64f58130995732acadc57fb8ece1d943454e738ece39cab5ed13d2d7943de7fc906b061e43da278cc3f157213c461c538b8b764e2c8dd57e78c4e1192aeec7110d1d3a76aee85a91d3959f6b588677021e042cb3e82fcafb3189c2354cf995fa33e427b8d0aafab1d7c86857cd803a1572236ceab0a3a009c3a0846caf931a3c315d60f1dc9189e313862a95775ffcb6049ad894e5b02445c9ad111527e630c8aba915722ac4fc53d58e824f529e5c35f2cd14cce2cb93caa3674ccc8d957c596aa4e3c58c513daf8a44dc216913caf8b10cc21c912caf5f011cbd74e8788f23a1caf457c38422121a8d1c3cb2345433634190cc9117222c3a557bf8c865bcaa57c9ad08d2119c37995c09f473e8c0e0902a9a270e2ca578302960b344c5828b0c9a2713ac68957b18a92151c5b6569580825a52bd7c03f00863d92bd1c1a92e295e5e27084db02a63aaa4edc61913b55bce3b196f2af2b0a9c01851a1842607b28c9d1a1230a10bc8c95791a30a4da484d51798d0e37c48bc578f96ee34341d58ca2a62316a49884a75943229d427b8a6ca207440c18b830b1fd5440e881830f20115e3682a8fb3061a41ba86ad0d5061e3f7abc5c20f03d9277e11289dea3230e8c8c8499d89d22672333c3ad0ccd26a611889a8932f08444cb57898e9e27725a0c22f168119a60588668895b089425647cd843e1f320b9c35d02e55e162df963a93631d5c4d843898cfe0e229d6c65527592556225972880f701ec4aa577d8a3a166423580270b3612c2bbac09d012e555601180308bd3098c2f44585844e16120b8c22502e1106620c97668cbf1d4432f40fd848a03f299ac75526691f4e1ee87d2a50f06a494345938b2655525a0c64f168148f612397a2895b04fc91e4111822212b2bb0c2392ec12d861288b6085f306b417c577184724b5c910576b9f8e0c3c8545763a5c23292badd75b2ec60ea41d58b3092db13e44b65765868a) (ReplayFast.packedGroup 6 0x6b60d68c7e95a70d3c62a42f9804e0be4156497f8d7a50d22b7c4b71f7113be6158547186106b683c9101060e449a0d0c2c709de084c2e5829305820ad49ea8641035a1a3494c85cb0d1a19d49ff802303ee4f54386930512e607d41a586330882136c2b7836f31564a6c299881903425fe44bf49f389f613a45be41a192fa06822b7d3d5069618cc01183cb06ce468cc508647091258acb499890835b13bc10993d50c820b1c149829504fa0b0415a836906da06b42e591f100325ac401181910d6e005c9ea930512e607d41a58633085611044f986470e923634a57848f2cae0834107931d08325d1c5a08ad32d763ce4c0d84c30add2b4eade8ad32b662b7c2758b57074231c24b9c71927a915be7ff8fb11db23f142ef8065065f16ec19744ef8ade112c2b785cb05820b1c15a86332caa37ec717930503ea19043899305031a1a348f885a30cea19dc00a84ef04ea56aa277d37b197e085410781350b0220648e1897f18fa13ba2e1c2f5180115beb2a85c9058218cc21580231bf638bc320870d0e262d7c2f98281052e170c33a8677308e15bcc55821f2366529c323968912e629e4b04976304665bc4b7a8311060a17b482d5689985e290c616897d2eda30aa2b7c42b155615ba5afd6551c5e1c4c2e482c10856008c5af8299013e23bc2b7c95d0d1a43ac51f856f0912583a5afc7130e1a19042e4826304fe01340fb8b5e99070e946414eaf8b763abc2fe497392e65c04c5956558c1e5ff4a2f80232f7e4f527e1d4891f8557e631f986e9a276134b5f40bf817e344a743c4471d0d195e32b9688935b1d9c95b415382a626b27d3c2511f4d4dce39b95f88837166c20d440d87b6103208cc5bf023139be3a18e6ea66b1c5cb2a49f18a0e27c290dc04f26e53f5e2e2921a8e0f0ea438345ff886617fa5c2c5c91fad1c2e11793348c9713ec3854541970a1502324c6490c961efa4acc6ab2589170e2e18958a36f085c95e4d31807e34c217dc10705f531f6617986d28024d3c8db82352df10bee348988505f519a611d866890cb219463e44d989b2088a63ed29b089e50dc63e58cf85fe0bf408792b2b19b09f4b2058cbaaba1a440a6920891cb098c02688e4b1934b94247534fa69e30bac63cc3118160e7c5ff409b813661d604a803098cb1cdcc3a4b8b89ca31920d0c1a111aa2e2c1198a44ac9b08d4b2658c59c0646b2c61d2f304e913be2779146b1830d0c1a098bf8e6e5b62c5ec2ff05f20bf2c2ac44f091210a2b91c44b30a95c0e02a8db2ab57112414c537ba6f648aa9a7d87106be2a6a8dbcc1306be2ae268cd5ad05f532269a3821296832acc5f88c0b172a2d046164b27964e30ba5bfc72b269d272e2a189ca95a75c8c56984eb16fe0e746444c0f834e0312606c4fb09d233da277d6931a3213bc32797232e0530068db803097f73004ad58c0c83432fec6078bed03423032c5dc44127cd340e2a18d02aad70dbc90a8bf684af55ac12b9152a93f00fca4f520b8d3604f490558b987920beac5bc1af302562d6039844725fd62ce84291090616454ac58d017061e4432b61c5e725f158ae8de962b24fd3f0e0118e031f85595e3b187190b012f762178f1295a72b4c54a44efacae2f742778aa697bb595cb618bdcb15f01dc07450578e1a1c4c82b562b927a5c92b04d6091a091ac635882f72c564af2c56c82520212b4e5698ae28a131cac98944ef89de142455058ab8e324b42b30d6610abd58064738db32c0204ca254cefd09515c560f992b12e290a861b982a0b15300ec0228ed0b14f4c4499985c92f7a5b4424358a581aa035c01858a381aa035c11c8a01261d6286389989f8c561a32604cbfd18120e74595589da67e4854a4755f7abee479ac4cce2528860dbac3ec217042207b2c1fc481089d547605e951caff361f4bb149bd991604c44de810706912d7ec4c844e964f2e345af4ad7891260fa4e8d7f907360ea456b438393a22c9c250838293a312844e88b26b137193c4505891b1225bf4b928d0498d731ac3a552e581ca4b92c4cc61f2d421d2ac4bcc0b16a60e846374b4387362d0a0d6d2e3284e06b4b58589594161232c3ec8d5169261f2c49cc8d074e2d8ac48cca3175e5be46504b8badfa30fc5c58b96b0fb34145e6935116e943362d2956284370e6c6424213843643349ea86d1058a02c438c848d1b1a5efc10985810925433610d86d10da60a4c9ea844f0b920b1405886410e32007486682130b0261f210dc5c927fe37ec13e868b0d1a1c4c338821b09261604107823d06920dba10dc5c90d1a19d4338868b0e261c3432082951bf60a4c16282c1058e10ac22796a1294e086c109801103e604d42c088192e023792b91d5992e495b76b9195329a2b13fc2738d14ad131074b4456cd802209a421d84391aad2546acf96dc8443254411096cd0a4247cac47d88b0311623627e8ab2b117077c0ea8222b11332341d48ccca6f761dc90a4c8b802e4dea635c5e90cb112a6962851f0952322a623cc6b074a311aa36c417090211e4a365887adfa2d4ac42c67f280960564de8348a2ab1bacc0a4c8b9dfa4afa63fd07926d2455229dcc290a7630aa601cc0318fe0ea41cd8c8ab1070854b605879847261e2c40c14f09be61fe39b987eac3348548e14c039806304233ed52f0d020e441c7867d2c312e2e32797249707)))) (q (q (ReplayFast.packedGroup 6 0x263a8dec37128a946962dd843723430194aac4dfd905a369605491db0f1e1db4a3a80d1074a58ea68fd3912dd132d6474964099632c340d0893d077632d48a591330b7a347c6d28f8d196207d49d391449b4b24f45868cb5226606848a585570df60afc159906921b6011c30c85ab1161347e0d18259077602c4b838d1f03465c1c49e9133229616f412c83bb1f1a32c49cd91c50d92137a68fc0d701aa32de9da868d03ee19d4b8c4cb58346155c65a97f70d4e23c265ac55721d532c637d81b918d244fcad394f721b531a6055920d272e4e0a628d25d05992c365868aab0ec6155c47f81a107761a143418c510b421ba438f98bd0a72500c6344c7388f2113a634cd8123924dbc559839b15a131465868aab03460eec34280b103ee5fda627d34f30e20d6c1ac8aa6961b068cc0288ee958f5cdc9b14a7fa64e4a3253cc4df01624a0c0f14a498ade600a49ec93d14372d7c9a3493d927a1734c49493d87764c140fa91ff059a17348f88017016261f4a3595a7127a155c247493d8b9a11042438a0b2d3619dca0141df8cee632caa641a3851a0eec95781a103be068c8e291c72736183c14a8281068e1f5ca0193b52e29077e1dd81a10346227c957860f0b8a1a349da8677280637f40ef489f851a0b320efd2af0b8a1c540d183bb0162181c4df81a10aae0a340ef41fb8b7a555a0efd1e30c1e17143468671276a14e4303842b0be60b3414d8295052e0a0417c966703f6077c0989271043e1d2c323889f14f25d8cb04953f2be24ff45e6489f92ba57c45268fa52a7e1f766348c2c83f71a3433886750856078c8d092cd313e2aacb6b91c312b9068e14a82bf077606840d1939b050236940fd85c5255e183c215855731262aac875895c8d8b03c4c1b8cb283f70eec95780d501ae027c0588239052a36220d1c0d501ae0eec05881e703c2068c4dd974a83470acc9d08281052a155429c80c7255e183c2f9855703461a4c6d287dd14fe1f7449e872f03f6227c50d8ac70a061b1244fd53f113d07ee8de81fb0d89227e52484fb0d891f7639787dd0d36292c627953f18a11f765308cbb2a7e32da0d1c557034649fc3ee8a61177632ec7358cb68fbb5ab43ee86bf176e32c46398cb511960f1c32785650dca227a0d1c557127a29fc3ee8a1b0a06068a50dca1b15462c348d2937894ff155c49e8a7f2cd22bfa53fcd1f2b5e29fc5f180f1234b46944865669acd22352c55c93d07a91f7679c87dca55f5afc3b181a1077617140588605137e4abc38f58a18d0635e20d0c3bb0aae068424951a184324682c28c7150e1e3b94c28589381ae47c2360c75b0d815c560fa82cd2e2a0ab411c8c8ab12329545d78ca5194603fc56d54a59292173ca5251d38e3e25242e789be94db290c5368a1923a62952c30c2bf05315bfe2b3856519e901fe03f848ca90300fca409560a9ef53dc8cb5635a3ce53de9cb963aa95f4be4a57456fa9ee13142b754f7a10612e47d953f1a4a250bc9f85321888e124a98ac19b26293a0e70b8e82a39f136cb1a874b0a3e483a4d4c6c72021145e449820526410dfe09e834f1351068e1af94f682eb618434540ff81ba193c8e740ad86be1d5c34c84f70c9e037411683c7027e159cb7f93fd103e208c40d87a510de082c44e8175284202b428b80ff06fe020c04281a2b10b13ac7fa58738d52223a9fac22d010e142c3ad835f27ea50aac37d8130abd61ae88d830b22d961362ab812eaccf599c1a186770b655bbe30c82a494f7285453d55578082555ab4ad7af2d292b16b77890c956b2b1455a570f802235c46e6970f1c1947261a9835917e145168e49135228a12dc8a356df8e725b7ac25d461295d03be8eb80eea63317942229318b0930434755581b8aa65092b75c74b06764862ac4c3bd0abe4d7c31f86f69a2b024c94a4cdb99b613e468a5559807256224c9c9932a153d3e21d8f4e99132d7c6444f4f885a3d3a8b5ce431c8e5092848cef121223be25b5d6eb16d53e8e9b1973727190d26b148348838b45ac0e28fa2a2d740147c981c322d5499e39795588bcf179c9335091886a4242316c67b0c5a1d2a35ac5d904dd19e626a85eb0cf21ad2bfcca0103152e2eaf8897d09f62e2a10dd6fd04355fc614a818c982f1ca43604b35982e2cd23f9c5bf0fe55efebfb868eadeb4c343878a14ade3512495e8c08add343b4213562b887610e477c4c0998122d0eb1583a716855afea7393b2ad77018c78e56b9b1263062b49c0ab2f395a263868713309159c6126807d00613fde89a89fb1fed030606084689293165c4a4565796d25bdc5a8490f8a92243ab2ac677319d58aeb5c8b50a78b1cec9e24c69869a0d6c634505da2064174c0d480f8d360e8440755e18a4a5ba2ad5d5ab1e11572e777843f211156b600f9670ab5710fc87449a5a85e2692a57d33f0531507e60988d5187d1b1e2fc86c69de3612c21f84331de14dee11195ad017d468e10a83bd072e093c15389ba926f15cc49b4f39927a3ce2659c93d196608b452e5127844a61aa880d7f1122207543044c87a4a60cecbe84c41990e3102659c93d1e722b825accb5919653ee634c95ca8ae34f9c2b84f39846a5782713d2d3118e29aa63fd8b9283d31f630f987298e356645464c01897a44c25bece2731852d7e16281a0812b02549874b57842a4af256fc5e904e9) (q (ReplayFast.packedGroup 6 0x34c4043931f157d00ae91795df28ea465cb1d854d0ea200ac3d8925e86fb170402391bb0f921e443e091fb1c160464a3a93f3232d0b4600882a32e020b146928d5a85470a5c45d828d29c2372c008985d1ac6010469083990be60f6402687491a5a1e3403180ed05620b146e48deb052a02a42de86191b9a1df41918bf51b0a37941be82d123be0a8a1bec3cb043e2b22168c04d05a209141e483bf07962b14622837d05c648143b5870123dd2fd61e58b8f17da2b145fa478d85620a34020804d1a5a3724a5082950f1a37343c092af04d122ee45d828d052e0a54008804d1b2e34b46e6806302c60b146f585bd0fe2349621d826891770b14008828d1abe617414b8d25073217cc45d82b11b3922ee2e095610f8a1db43e487910f8247ec1ec804d232e22ec6ad8dc300c6046c2e848bbb0ae577ca3a97850c9e1b7c3a8854d0cc622ec9504d9daa6e3672c2ec0c704320a346af585996e61b5296cc75f25b160c633b8eb2b00f10fc8cc5805817211e406c848b2fc6119a932c47924c9600e2de87d8b0031474a8d5537802213141344fdb8c2e3f6a4cac3db132946568ca87e6a54b4a94a9b810312cd0b6632782d8aefb04741d3831ea7a30c7c18e834b27a1305e3908c16aacf175c21985fc8c3f16cc4df861f0e3d47c633b95669d3b5df48f8801700323a72afcc10723c204c4aae81e92bf24b94c6551a182ca46828efd1df04d55f7ec00921505fd5ad6145818ca9ff380ca5d94ff13df053c81289eead2b15f438a8560ac97079cc6253738e864dca20dc5a90835486e10c921aa88b02c4a2245458b7e1512ab6c5bd24654abe01d92aea62b150c98a4d859b0a55b29d5c219275527fe10c89fe98ff1d0c63f5127888e592a586c34b16193ce61f4969488c303942304cb3996615cc79c410f8456449a05fc10f017d4d960ed821926c9593611b964ca357565cc4c49bda4ae46aa358c5c5306116c62d886b085cf0b9c4de56a39312629a3bcc5bd0ef158861e496a2a6e71d149b9441b8b62106a288c5a50a2157ce2e29858aadb5f7c9494c419882631a903d2072ab54d467b797011f1521b628c886d284147663b386d51ce657ca8e2c4512c4146e636e96b48e670f143a7869b0e65198602b91d88c8746e42d9827305fd18ce5af8643191a3324ab68b630c664d445df46438c86084c1cc8c8d19921d7c31996b90aae32c4663823714ca0b1c5df82390c9e198498988c30a7203743cd91c501e602040c746438c860fcabf7c31126d1109626f84dd0bd61092be3c09f2fb5338e2df81652b151d6667187590eb63252671cce30ec2325a686d7c70ebe1d5468657c799461d4465347dd8fba328abd3cc5305995bc695197fd0c61514ea29851d0b5251a425895cf0219592e23c95e8aadb155c249521f852e5fc22a2c0ab2e3a487c30b94810a8a1fcaa67c29326f9517eab6884a9c9310fcabe9203290537ce38181c72c69235e35e816b11b51dbe03280392ab246ec46b88d9131e08b43e087571c925e9a137c0392a3e1f0c3b885bb0bb210f475b826f0a06562a137c5d900c600e4a8f87c123ba09bc3e187710f921e1c2dd843d1d6e0234ab7958b0eae1dba2e5c5cb1be536be0328daf28b94f36b259511090e1cf4be352f1a5e20d0a9e2d66530ba18421a0c155068147e6c1f8492865b20a4419882b23ba1e241964ea1887616f43f84df5b0060e3a6a9d39b2dbe27d210cc2bf279a47e410c86d32d7d08669e691f91aa60b0c10c4d5383065364bf7421984d254ec00880c71bea17041e587d7009a0864b6684c1096e3a840ae958b1aa634ec0f396f0a3f3013ca67945f05860b1c9e281e723f14f169e2868aa99f0a5c10f97a91c8e5ea49e6873b0926509472153cda60a031c215804d002237d42e08269098212dc750815d013e562c6a594ef1aa53a86027959328ce3a828feccb10d15161e21f858d0b0e533a371d1fd2a0d0ba637182e92799600e1e4820d042e06a4b81574b84e653e2b9bc0552abe173caa691e100f24ffa82bc5c920ad504601198a2813708e4011957b2822026c94d41a58472008c0f881f5253602d40d2804930e95c6614b818c80f308e403c836d2e2a062a7f3c56f062a0c1c7f184b71fcd5c5611c8023076a603c96b80d713755656bed814b0472008cc51980e80f30db403c51bf999a32341d48c1880f304a409381a9079208e403c86f12b2a369c05983b5237d5656aca91c1076a0beaacac239079206a40938129054e1bc601189fd1b1101e60d481e900f21bc43eb83928de30f2439f92a30de25bd217dc1a905f60e3a03cc129024e06a41e48239004638648e093df00f24b94aca828725465012b79d2e509211786c20985908fe178226cc4d90e955aeeb5d90b0adaf0c2c9b45669affa5bca6b3c03f1ace5c72a4ec251293a030cc035629807e22aaa22c1b1256531fe39b833b18fd1b9627f89a8893f624464643c38786150c3728565093d0d563af83c106aa1a6ca229010968b13ec4b8439db12e0e745a2839b16590e761ce83a717fd5826063829b059955ce98387c90f221f04900803f0c2e02ac22d933d01a2143cab955afb0fe136aa7bcccd191a0ea49b45403842208740c553978012020c3cf534fad6e58a41a3532793064cfa957c43b29054a0e0329198a4ff21c410580a709a1263e2dd958f086e) (ReplayFast.packedGroup 6 0x24c2001c373061616fc38186190762204c40b91fb0f8e0a9400192268f6b0c5c02188148f1b4784c3c954c8e77456c371c6e3086a10b479746e3a29e10ec79846518e763ff432885c7201119463be8fb10e763ff4328900b0f1a3b6437190070f7a3d8cb8e85450f821ed48008835123a3ffc92095088f7b1df47d8878d1db200e439d87bd1ff91b8e3be8fb10f1a3b6401c873b1ffa1b8c7b187bdaa3e1ed49b646e38e763ff43be8fb10f1a3b64328900b2e3a1f0441a92010f6a543c80286e320011ed63e187710f921e1c3e088350efa3ec43c68ed90072194480585bf0e763ff422090050e023ffa3c6c73b281a3ff23bec73b23fe3ff239dc73b1db20a2c3be8fb1008e194480585bd24611df639d8ed90efa0a5c804477d8872401239dc78d0efa1cec7d8478da0121df41468fb08efb4e248024773800a5b8a3a4c4312d511d16ae9847b0aa2122a39dc28904ee3fb44908fc48e035174a6884f72a091b8e48e8e9d1ffe585480146518ca240241608fb10dc63b64ac787c910622d7c9a395771ff91b8e328900905823ec42dd82c71ec600fc149827f23763fb47e287c30ee225547fe95e32009194614b82c10b963ff41638f391f6217041098fed1db246ec3e4878705023f1495790048b1b0c4418283131f59061e049818687972af41d58a8687930f241e58bed07562fe21e5c3ad074e31521e4cb39164a0ea459f43bfa2a65c0483b432f878e626a191c5d90dc506c6049809903610bbe3da88688227044cb3842ed8156185c9eb42d1807210fc45542699ba224b2026cb6b283653b45494005809a51ac002404d96be00148ff800508821124225842b04d200141689305009a0bb475e8d5719c636fa176d4bd009a1764a8f938b0f821f2441a878705da13dc9278d4311e636aa176d4bd2a3e1f0441a804d0bb24e2c2dd958b1a8613a492742d184d201346f48deb1a5a37542db806305a2365c96481652332236c3bf883509d25172168d305000909aebc396d318e1087e1d08a4e8433024c04c80308057170402091bb0f921f143b687910f8247ec420826b232d00460dc9196800b001401582d11aae0a2c0088d5f04323642008c005043e00ac1688d57051650cc6f48011008254dc6df94e1052638c472683071b3e1f043e487c523f61e443b682ed1d7a0ac470e884104d6479a168c02b05a20bbc1498d2d000a0044b66970085df0b4432842ed858a087a175c5b927910b4615e821e8057087c15e82d100220014a19821f00560204177804d087a176403183cb278e373c3f842a38bb20a86031832e80570134031803b07b237a415080ed05620b14ab08e1d1d7a1f043e487c5015247ec2e887910eda034408d802a85430ac44208e1c843f0044002821f05460ad41758213058e0ad46e68e4d1c1a38cc6b880472a3e1f048fd88350fde2d7c1508def1c7e12dc13442a18152013470f8d1306e60a8424c82a51c7a163c176848d04ca11bc23c8e3b085e225a175c2a3000a50cc00883bf1cc637a402391bb0f821fbc1758005002237bc75294e129310bae1888e1d0696013471882eb06460dcc2c782ec877f0a8c00882d1009a176402083be85df0014a6e42a38582087e002801107b2013412282ef043e398c75e8d570b7a00ec03182a3057e0abca2c8d911c3a38c405494c11b4a06e40e087731b7e03dc02a8132854700441518de8843f0bbc0028011009a098c10f829900220014177821f0b7201341e583c92d9a0dbcb80815d130a34b21e4c011297201342ec86b7286a09a210fd45905120abc15f804d07920f2c10f8d751ade35ac3808d70843f0abc2dc858d0e76087c69c473b809a0f241e589211a6634ec69a8701860a0dcc1918bea8b1b01346ad89211c9d0bbe145829300220014a1982d10792031c166949b05de19446f48e631d3216346df465180220b44020804d0bb209a421c897f2e0237322c6c1c129010bbe020804d05260bbc727858d1d790bbe1498041009a0bbc7318e330b1b17641dfc97f04d10bbe1e4955f0526344c020804d04d20efc2ec82ef12fe387a1dfc2690e761d1436a8d13009a0f241e594cb1bd23a647268e31267a5b5ca4083230df613fc62342ef809a176402083d9048a0efc6ec80ab0c2e0bbc1f788b12aae20a41d292010f7e1ef4bce86651bba143c96243bfadae0bbe21c826885a334fc10c8d5e843f01040269577124220b41448e331b4a3832002c28d052a0014008804d0796373414b8d2d05a209a410f92af08761dfc62d883523ba11146ea96db11ee0c8ca5542d1800a0a5c69682951b9a00441e5860f05a2349456042d1852e0a5410f4005852a17141688011000a013414b8d3b1a7210143e087c723ba202417797010856539c30885e51a865b6c1918d351bde399c6a584bf1a510bbe00886b705de5c021bec6232eed0bbe134804d079254dc2808d2929ae557c69a42d180220a8e9c48268801f244498c400580220a8c2e0804711760a54146829723761f143b687c90f221f048fd82d129c204541cc985d0be60ac410f8d3f001e00146999197294209ae113802a800b00442e0804723761f24b8087c50eda1e443e087ef23ba47ec0028e0d2e1e03b4015400f8b82011c8dd87c90f22382c1be9197044e5282002c04d00c60f2c183832327ee09ac2c5858d0ca24674177800f000a))) (q (ReplayFast.packedGroup 6 0x5f1c0a4409b829208e412792d70135093e0a4855716be08e416683d103aa027c3ba89c3003e38c40a784890afa1a2c73b862b049e61524e1c129029208e40118d8914020a544acc609089d1dd609491e286cb5fec2c041fbaaf6069c04d41f792321a2a0a4c1fb052607ec0a480e50919052624681fb013225644e181fb047224b40c58149004600c410a80d52af60ac411c81fb12b2270c496818b0292008c01885570eea15f4bac80790aa63b3c6d993d501aa347423182152af60e640a68d190d6e028c69681b902ba07dc14b90a314d232ac59f97af18aa46ec1b287c90f2234340688a4326aa2e52648d00d0866405a534cc1914cf2cd45248fe7060e43d47f441f780460a4413081f70da9270e0118015003e052c6e6922092b307ec04981fb047212344ac80e5004624b40c589c30292012406a8030925b008c09481791259039611c8023043a01b407297f892b30a4c0fd47bd80460264049892c8eeb4ef40fd46e380461204039892c89cf08e4011941101aa035c30481d1261d0f9e1f38f5683f707ec1e8d8212eb107ee2a981fb029e3bf44ac41fb8f7a07eca3583d1031a139c14a83e787ce10e47a743d184720f44011812903d237648e08c911b110f9e1f3843508663d221f3d86322ed0f4664b953b03aa07a40fd87bd0aae08e473b8d5b18821b8a0fdc3d106da330c1e8855700f21d9c3de82390aa63d8c0dc8023031a063c09481e703d254ec0a58c23137636cc05193d503f612dc3ba41fba2d245440fd8f9087a31ef41f385530a72155cbaa8bef07a213a466e8a67183a335c11983a923710f466178ce114d2339c1d482330eaa0f449ba849a8f7b1ef464bc18d06da5d623dec7bd0aae04a40f381e92a76325c64cc36d0d15325e2ab82390372008c6c480a30d1601e461191531f264f540fd916e8f7b155c11c87bd03aa325c73b8d5a992f1ef4a9d81e90e7637640118239025236248e085571882324615382fa8f7b139ca3597f11ead139ebed814b0afa154c2ab95951b650f9ea3585570aa6139c3de97dd031a0d2cbed814d07ce052c11c857d192201e46d986d31ead324694d85afa5fa3f5c6ad8f5687cf324464c8c9318920f9c2d786a110d631b446480792c06325a3dec2390aae154c27381270252079ca9d8dd91d9e1ef48e081e9191a2dac39d8fa500f231023dec18f0296008c2be84211b661ef468e4dd9824e04a4011823902f63b646ec4fb18c12108a7b1d535269634b2273c5531ec6139c0a7895989c2608c4ac97dc89cf139c1b696829ec7154c2ab82391ec65a0c3b380791b6601cc0a580771bb13d8e273855305263bf60a7802304725f6c6ec81270252075403b92e5133e10942d192c49dcb121c24644e79d9e32342738c9c9db34b942464ecf8aa6008c11c814f24e24df409381291a6247b49728425258a168c355965e9483053c956927090cb1224222844710c9087e511821f14813b2e02496489d7b35e49514ea5a59e113a74cc2d924ee4b62733c5bf267246ea4f7c6e90e224e5230fd39b0be2187a141c27f13dd096e12d8039050527bea9580a0800b00144f74e63800a53fa727c00530b1187e002861e9c9b0014a29417d800a05f22f0c0050bc1136600284d89c7f0014adc46f1800a1bc271ec0052cd1354e0028d529c77001482b4e33800a50ea718c0051d9d388600294a482eb00140ba4e1f800a614268fc0051a3d387600295ae94f7001453d4e0d800a5baa705c0052dd137be00298489bd70014c4f4de9800a61925b3c00516cd379600297029bbb0014b44462d800a18b26ecc005311d375600296f49a33001468c4dd1800a440263ec00518f9373e002937a844300141104c6b800a31aa254c00509513736002988a9b970014c404dc9800a58024a8c00512a1370e00296909b7f0014a7a499f800a267a6d9c005252136ae00291b29b4f0014c0f46b1800a1ac26cec0053059365e00295f29b230014c204d75800a5f620ecc00503b1222e002888a8c4f00143134d71800a5f9a315c0050c5535be002920e9ad700149c84d63800a52d26afc0052669356e00296049aaf0014aea4d4b800a57026a1c005294d34fe00294da9a7700149cc4609800a182269cc00521d934d600292189a6700149094d31800a460a696c00523e534a600290249a4b00147724d21800a3b2a689c0051c41338e0028db296e700148714b03800a369a56ec00516e519ee002867a821b001408649fd800a27f250ac00515b927d600289f493d7001450a49d3800a27aa3a5c0050e95088e002822292ef25dc28084e71605180e88f9125096e448a127c005049e180a2a0c9d30a8131c695c8c5b800a583c77e4c55860e0c547f58fe3085e3f92623c307062a3faa1bac5bf06e931160028ecf05592fe6116937097eb633c9714bed802e47da5f5c04b23c12dae11e842b04b23c9c0c6818f239a4c2c0a59133087a10c48a4946122752cfe00287670856024c14b92a3135a51acb7496bc957f0894b114abd8a0a17e49334a93844e08a452a495595660d345614931a3923602496c005047251fa490c005031a0264a5a49118372047cc128ab291e7006417a976491b70014be4442188f2108245dc3712551225e37d91bc90835a345c9481580465dc2409cc0b185a3094bea8a428f7b093cbca43b1800a1cdc39e8743072a) (q (ReplayFast.packedGroup 6 0x4404032811b107e20e43c4884501160324bd580130486376a12dc449088217346ff811123fe46a417181c31d5a379c6aa8e8f1d720594091825a85c734ac6dd8dad1b8236642dd88d70edd0a462448d0e8053044414885650ace158c6b4802905c60bc423c848105ca374c12580550b9e0f5c66f8cd9083e1074c5b810909ae373409943d780aa15fc6f2809b1c7d0bc62b48cc085cb0a446b484791cda36cc4b98e8085c704441788029052235a41718e811ba616fc73c81150ad207f4393971d0a8a1f043e48e6d110e11e4a588b651392323c5e08cd51bf239541e98ac50562207cb1485d9183638443fe835b2afe35c4172831a85e304441488d691cf200a41718e8105160a3415e82af1a8239f472a8e11006a16dc6f942e3852235a46b0803f052235a473c82e31cda11e424642e3af56212c3c982f12f6900a60888291005235a42238d411cea3ffc088958f1ba60b8c1608e8085c700d42db9006805335a43e087c523f6480442c86251cda11e46b6846d1ba6173ca3d8e1100520b8cbd08e8085c75cdc71180a92dde51dc17282e31caa0f5c8068e70805335a4a3d8e11088e350401a8fff00523a042db8da5200911b66b487c12402189473684791ada21648fd947b1c2231f4236947506fa3a02236c3712abe388c18582e505c639541eb871d08da39c263ecd690f8248043128e6d28f638440548fff088e35042dd87c90f2247ec3e2803500523a0430c96ef1cce36948f383710df6515472a402988f21724c088d9b2a6600a497a870d0e264e9c33a84d518f935b62b48c249ad31104a9d42918522349e9828e6896cb15942b181c70e06153a148d305052217146b2883f0f962d947408d271cda188c6cd97770e1a1c6c38980b115ba5fa4bde96dd08f6350a6b2c41122023f125b2d30510f70a348044291a60a15a473e85d728e220fc41a87890f9622941488e810b6e21ec6a080352b1e374c13b82891cc217f46fc8e3906ae481a148c291260a39f4a388d2716ca39b26b0c2c11ba5349e41c88452f552d9631185c90ace366cbbb870d0e361c4c73c80b11caa071c249848d0aae11ec6b58b6485234c1443a829110f739f4a38883f0f9616dc145900090eb4c1422746258ad2542c148cb5f1d0104468a78d6102224c146bd42858df61a2a088c2851afe04446c5914f1ac215a42b184c1096e363c6c393a7289e135c0978dcd0aa60a42142cd8b229e35843128839108a130425b8d8f050a361a312cd8b085a10446ec94711ad239bc69341119b1604442608d8e8223362c088843908763d8a088cd8b022221d49008625096e361a312d14f1ac20a1633a94fb1b061154bdc8d950c4a35b2088c2851b2604446bf914f1ac205746c585690ace158c28684b70d6e1af46c38d73274e513c26b81810a421a2c1118551052312046764285822235fc0ae8d8b0ace158c2e284450bca0a1443d94a30a190a160888d7f02ba1f2c1488d2700761f2c3c48445229e3584047805d00c64bfc6b48d8504f60a146bb8d65080a35ca148c1111afe453c6b08183316a0a446b98d851aca10146bb411182ba362c21691691a4e044443a8835082251c46b48e6f850e364a088d14f1ac205748b48d27030635cc0bf804b1b1610b41fd80230ace158c28684b70d6e1af46c38d93274e19d408481110b8a4f945b994fb05721bc405d8e6ea2d3362c216803b288237628adc66f02020f5a8a8c6231c764eea8a7d14f1af651aca0685c723fe10ac2208d27234e364c6bf8d8b28e20594ac294d0a29f13146c551239fae4eec310c62113d534a606c817b030234a2880c5690ace5e92036c06f00da4d92876ce6d0c2e11727fec0b9016e3ff2871cd2b1b62115c6ec5057a7565c7a812ce4d1d2d403608495daa01715a42b28cc519d610b423c8e88a0135c746e944118ad2159c2085007851238e472482771bf1401615e8e54a00720d44529566a00355846e94fff8882111473e4ddb9bb6379c74e8dde9f233e447674ffd9c223f9ebdc8e6c9f8b37e41438d409f2348eca384f639b260a5c6934f57a7564df27a7c42f28e13bf6245933b0afa355a76cc0411d9d0c0e33283029d9f16f41f74dd98ad2159c0328431081536ce2b4950b2f66212a6b8c03f25091466426887d08ee1cac28c4d19a53e4f9411e87671a766082673c5630e4e15946508c9f1a322b6c11e93a319ce329a68cc5691936158c6508489191a07f410382090e4e339c653855716a6047c2808a5502df021c5fc936b02dd339e2b48c9b0ac632842448c8d0aca327c0fe8207041229546738adb3122021c5fc87670f2e606c3d28b53023e14040b74ce78ac63284396820303fa026c5a991b5181533868ca88c699bb226c32788370ee251442fe926d26c5325e5af82a9059931562268492902b4eac06b8814967f3c7cb808eea94d306ac11c814f16e6254424093cc9387540c3de479f85865f8a1b2c3150f3d07b615882b32f4607b20fbc289059905261608298812b005400f8094813705242ab81f7013608e40f48364849f4044b3795a0813705245af82390046026c04f826104be1dd415f930b049e4edc2448289031e0abc44f8d1d089e01ec6b847758472008c96b930e849f026c0a4809f04720afc14492950afa07ca04dc09b01aa093cbfd916a87a308ccba7424f8046026c06b80d51376) (ReplayFast.packedGroup 6 0x53f400983e908f250641dc825d2dfe10aca7e84792832148c22f852508fa11ec2bf857d0aa225449ef8e1702aa4fbc58385ae87730ee4a7e84792832159c2b1848919ed02f62b3856304a21f5c33b955f0c4602f4a7e95f9002e0ee431284790912506467b46879d5212dc75a4625abc211a431f859923e24dfa1dcd4fd0ad2159c1dc9215199d0ee6a7e85650ace158c23e84792832335c66c85250afe154c9ef812e817b1f5caaf86230aca159c1dc80bd285e210c3128cd687731f5caaf83b9002e19dc34392bf0d661e343a2878d10b315a42b18cec8f1b1f5c33b955f0d0e5cac95f46878aca159c2b1942f108611e424488588773557c33b91e10f1a55341dc80790d15188e215801307d2188c3434859a8323442421c5690aca159c90a8d0e8d0f557c3eb8687017b210c00b80bd03bf077c8f048438cee1f5c95f86b302b2210c23c84e09087122c3a2c4692ff6189a343c5690aca50bcb7f8ceb0c4b11e4a0c4623885619dc3eb825129fa57e4025854f07ce4854210454fa61a4ecc3a28dd485cb1b3c986983b15ba0072147c0072f59096e0888013008210bc7c841919bc6030674b8db31d69004e06085cd1c56004a060c0130856044412d8e79018239f42e282811bf2064473697ab1096210c3c98837082239a42f2828d0c22374c2f0803f05ca38441478e80832339e40c8854f058a3a022a7c54f004612122a7c2811bf2179473484110a9e20fa242c5c50856184436786cb052e39d43138d41086a16cc3588e690cea1214b0d4191885602c472a81911d022d94444854f8f9621ea0c8c5c50c4645446cd86cf03221c3456e428fabca5ed2060c25b1cf2004c21581111cea10fc2198d411cd2153c1478dd3007e189474080c11cda046c0dc81c32aea36a2060c62308f26044060951d02fa57b2312c28f1ba662d41728479224e48e42d1971d0f92221c5b28e550d1a1a3c3888d4a8a9f004c73a84331cd210fc6a085f304b604442a78883111248043e586251d025c74bdb4625b16a01cc73c842b0b921a1c38d87130e1a02c42468e0b0e96347c23c84d50c2639b4a6a8e708a9f004c73a843f1a8210cc734854f04b639e40888e8116ca3954312912710b21c4438b8d388c4b04443128e8090b339dc893454f802639d421f8d41086639a42f9825b0a9e044241dd4b70da9153e73c85650ac61a1c37d871b1caa071c2a7468788564ccc717883b25f1096e009842b04b63a042e487192da24ccc1098e750d0e39f421f84331a8239a497c8dfb107726b424946878e32448a236c47900e63bf212dc01304b611b2312c2e52f6d11b6215848c85cb36cc7364291851a39f212dc0130856124c12d801302220a442a8846d1cda36cc6e982e50cca19d433b97cb1c450b9617297f51ca911b62a88e750afa11e423d85231cd229ec2198e7c85cb15a4736950b10961f2cbc18dd3007e16fc913811b075a47aa148ce750afa004c2b2855f0e1e0a44b7f93db0e961a9c27f8d008523004c2b2802884b710ac249809b0aa6159473a80298a022be2009c111002600a46d4825b05220b942368e75037200f42b2856319fe12e4738811b0a3a39b2236c013005236a473c82f1898639d2172c1110052004c12d82910ad2159424481ef19d50a466d48569052212245b781231ad90a462b18b750386070473c985f1ca9096e2b3825b198507be2a981ab047607ba12dc25b0052004c6d48b630246306212dc029002636a42b2856304b60a441728cdf0aaa1a2c2b1917f15e2048461042e58aca154c04d8aef0242307a148c5690aca39d4148857f0afa154c668847f090212e46b78e708523158c663425b8ac6331c0148565047607bc0d58cc4802700a42b485650ace158c2e6801304b614e417282f10522337c6698cd9139e57340d58f85141607bc20e97c2852314e4ae3844105210bc600995c70ad215942b3823b03de06aca35844109125094a1e8d0e85cb004c29c82e5047607bc93c848928d50b96009891d0a72571c148c5cd265a09762b3856319ed096e01480130b9a159c2b1825b28d6478c220801700360974148893d05c633dc244855308cd0b8e70e887f1c490a462b285670ac60a4438e8e290aae078c26e8d10852315a42b2856705c61a1c71286731c3a544ca88829085c715a42b2856710fe0b8c148855885c706ac73b981284bb478c00c97ff0aaa288212dc0131b7a471c5108ea309723ab208dd7ab24223812009c01328d6112422085cd1bfe47fc8d482e308921104088825d02360b9412d8e8d1d26395c0b285bb062e55649cb953884b70444880883f0f960bc4758825b1cbd0bc6880883f0f124a0a172d1ff0882375c6f1910100ca0594a37883e823747fc22085cd0ace158c08d8dd71bc612e488081650986377c41d8de710ee1c7428686b71be1046e22082e5107e440474684c302363a3a172c44908821e24bcc8e9325063ac212ed1ff089211042e68dff1aa235646978d4528e220fc3e5825b1a7a046c2618d5484b70c5c12e411b8b9a1c748f8856114421224ac44013822251ac22484410b9a37fc12d91ff23520b8c0e080131ab234bc6a28d3d28e247c441f8d370f962d7c18793071ab9004e0e085cd00263ac46f18e8d1cbe51c48f8883f1c5a1f2ca4b4013838214e425c80131d12395c33a871d1d65004e0b284b907b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c014c4bf097636ecb258eac8027004c01482090182046c0c8857f040e00a40098db5098a3a7a104c209097e36ea104c4b70025081e28e94691bdd080e1a9894e8237004c08d8203098e3ab2101c11b005236ea08dc02903fa004a060c0290026030408d81fd898a13046de411b818200a400981119d5a131c6dd40c18052004c08d80c11b763a5c08884bf1d3d044608897ab240220a40c885510afa147c10181fd1d61080e28f8521032200a46dd81ef0afa15fc00985b92aee5fb46a8842b085e28547468e0b316a08220fec1110b8a29ecb688eb51b660a346f140c18322046c2a8857d0052004c08880c12f5648044149569098a12dc0fe8db50b8a147c53d96d1022200a46e28db3051a366208dc11100260104101811b018300a40608012840706e4101871d0abd080e0dc855f0df61c640c88029002604442b4856519d6122466283eb040607046d891eb1b89080e2b48e6523d639620c8c5650ac633fc10181910052159c2b1820719ee124c12d851d0a3e129c2b085630ace33dc2b48ced0826278c12e8afb27ca1d0c24392e501324d2a12ec5630ad233b42b38cf72e56317c4f1872713be341c6c6860f1a965c1a12dc5670ac633dc2b48ced08261c9ca0c8c5f30462bec43f89df1a0d082628f84d52d2a1d2a103c56303222dd2101c1910052044400980410e62159c2b18493091e10ac5af8cf716ea3414673841304063b3c4178885041236f46d68b65040d0826088873103860704747820784b64c7a101c029022237140e18eba83fb00a40098dc1098a3ac20c8c48f0052004c1f487310aca07f410487270ace158c0c881f5073233fc67b964f15f629c467383d3104620843cd88bf17f2331c20988611a0906460c881ab96be124a0c8c4930aca158c67f848f085614e40dc801302221cc439685670ac615540c88cf71a0a342420981ab1d36197c2dc97ba8357044400980410ad2159c2de8ecf2f7620a4aab828f1d090646247842b037200a40888013008215a42b384790a3a16bc2de8ecf105220d4aab8007081636b425f8e88818336c42628e96817b5a7cb804029832219d495f8533005202f42b4856319da081c99b80c1263a38a410a8203073a06aa101c675257e1d0c23f84e08357085c2b4856319da121c26a84130a5a331c3b187171a0e13fc72f40c18052158c29980bd040e4cdc64281150e5a080c0fe87271a120e940c886752f06081c01485630ad233b495f8533017a4d0c39f80c10a9e121a060c1910cea4afc08480290ad2158c67689e30a6606ac12e8207017a004c1f48111083a107c20993e1170a331c9f785c50b3e0304ad242078052158c2b48ced032219d495f82070ac2153c6e6855309ae5a8a2a9c1910cea4afc08480290ad2158c67689e30a661484103856104ba07a4bc180bd1b9a135c0ac84870fae5f4464597308a9f087424097670d15097669f812925c9081e0c885330a3e00a42b189e30ad233b40848675257e02f438c87150e3a38a4103874b09521a9c35984870fae4b9492d8055276a5e9a103c74308fe4f9409741918a6600a405e8115022209742a781910e321c3c29b82150ac6278c2b48ced2d821374683841f082606bc6638055040d064608a80bd005214cc2b1854f13c615a4676825d0222544c2b086730de64f34bc18a69083a104c57d85b3198e14042e481908a9f4d7c2b18c850e5a080c0fe87272a422e0c68483a5874a2dd2299c5650ac600a467f439790ba456a014c5690aca0e5c67583970052026c11e872d0ad2080c0fe872727462dbc67991b518490f5e71882cc872f0e5c2448029017a026c11e93a307ae1a2c26dc6a71a310f5e08a872d040607f43938567274e5f4c67e935f1906591a1cbc489005208f405e8111289e5bfcba19823253e120439b85811bf60f5c2b28cc51a02081e27f8190805302f42b485650052122467582070ad215946758af50e5a080c2a8855319e6136c5b740298e5a15941018029198a2ba41cb85530aa22d8c26d8ccc872f00a42b28397198900a608a8029072e154c09744db8e16339a1cbc0bd040f04bc7f996d4805315940fe820704122be4014816f14dd02f61cb80bd2ff6136c965812e89b702f41cb97fb28491366473809b1cb51186bfd845f0d166084a12812e88bf155c968812e877339142608e4a872f158c1cb856919d90e5e23c839704ba158c9f38c5e872f11e423e847b04ba045400983e90ac60ee4a2785290a56118422f89e309b60e5c35389eb0e46012c26c44db8ac6278c12e93e5160631942e284d998e60f9c66343978ac6341c0fe8727072e2bea1dcc479017a097408a856503fa1c9c2b184db10fe1374c11873d042a14cc68d89dd16150df626d98bf09b905562e487130c8902f6a7e80bd08f611e40aa848909b20df41dc44d98afa349426c8e8d04b6153c75844d9802615f425b900b1d12148c2a8825b14f63a9a1dcd4fd0b5d05562b3856319ee02f423c815529fa04540fe87270ac621fcc118afb18be341c1cbd0eb0d8502f62b4856319da045405e94fd072e0ee431f979710fe137433882b9252608741eb82cc872f0ee499d95e110b215fc2be839728d2574c26c4397abc218fc99d83970e5a15a410181fd0e4e154c2a88b6f190233cc1d2c3a52c8d16be343801282ab53f40aa9215077315a42b38ce882ab) (ReplayFast.packedGroup 6 0x3504011811b009200c408a828b05260a5c6e98e391cfa25043e092011ffa4884912403780fe00c4009803700a239f42e285e50322374c08886d31c720c5416385e100463a0470897110f82082490084851fcd064603f829100a300c40fe807f022a004c21f82131ba6014416485cf03a20644c028e6c842710fcac7820980fe00c425c8e710cea059401b81fd0ad215942b385630f821f24900878710f224a4047850d1bf2001c26186b7296239e473682b908ba185c74041fd80fe00c400985690aca10ac2238fff1a8200dc0b281fd0b3217242e78e811ba6563c3e087c924021e1c0479265000e43b20fec07f085600c42238d41097239c47ff801303a20644736847924f614742618e7883a300c425c8e710cea05942b3856303a2211a0c8c1fd03223a020fec031097239c433a81650ad215942b385630c2e117400398070f0a074643b95810a1901fe0e8801280630004009803100fe36a46d681d18b9a0556220958280ff00c4009807f02aa076c0e880b9016e59ec0bf8181057e35a47fe8dd31a8238e47368e11109600e43f187cb252e09541b883072abe388a0e8c01303b6390a0aac03100fe004c0aa802303fa08240e886091401082601881550026390c0fec013016602d49ef8b730fae4e9c6fb8ffd1ce20e5c711415582aa439c009415580fe004c02781e728ce35a473884b51cf101fe0008d26806301fc0aa8013021200c40fe81db235900c600980230212013c00080b3006201dc2608e471d1d07f600981fd042a486a0fec0130cea4afc011804f04462dccbd489b682ab01fc0aa8d2b087608245af8dc503fa14e4165825c84130554695843b00fe004c14382bb0412505c0fe97dd1cc508260aa8d2b0876082412d82bb000236b403f85690aca084c66881fd0afe15f469d4213800236b41f484791b62084c6e282cb9316488c22a42bb8ace330a143c1551a5610ec104825b057600046d685690aca158c6698cdf08fe0a1c6a542bb82aa34ac21d820904b61b4403f80130aca159c15d8cd73036380ca5d42bb82aa34ac21d820904b61b440008dad00fe15a42b282bb19a207f42bf8d3a85770554695843b0412096c0008dad0aca11fc6a58cc5050f01fc28f81fc84b7370469585670ac606346d0816b0d7a2bb457889ad15e508260aa8d2b0876008c0008dad0ad215942e285e5088a5fc414a8da102d62bbc5758f7908fe27ac088415582aa0a5c6e04155802600046d6811b00e6111c024802300fe159c2b1843903fa398c71b809b19b2122c2408d3e80ff01fc25b8db48237111c3fb41118b8a1794a74406d80da4fba060c2bf002501fe00984b70982592c75140018ace03040aa82090576000474f8d4d0bfe3a9a000c67502aa0aec08d83fb07ce082403f81110a72537c12d8287051e000475a425b80fe04440aa811b07f60aec22782091b8216e41d24111841207f4088407f82aa046c1fd82bb0cea113c00992bf05965f0403f97a9002501fe084804f04b601fc01842cb8212513c33a92bf07f6004c8bf93e500461cdc39e86af248a46b4a77868b03a22e1438f42bb82aa004c17882bb1b820304753820905964eacb8f84c11d710bc610482cb0576030400982f11b6a4eac26095931d450bc61048f4f106a22942eb82cb2a4e0a4c15d820900260ee482b8da085970aec009804901823a7c6dd93ab28cd0aee10481550182004c1438e9f1d6210bc7a78839098e211414780012f720ade75a82bb1c350a1e262820982aa046c06080131ce239f473a843328e220fc41c87cb108a3ff41048e471c9a36a473697b91c220a1c6a083fd05760adc72a8dd321465632143c11b002639d40aa8e7d086651c441c88451ffa08247238da9107e1e2403298068413046c73a81551cfa10cc0608e710cea0fec00985631cf2082422784c3032236a402792bf289e04242b88131248a4f9c0a7943f2ece1384be8939b18b1082608d8e7502aa39f42199471107221140098ffd018239c40119225041236a403680f48413046c178420784121c6c10380b1140908264c49333050d081e71d870d13d5055610386750026102c10482cb0162281414385a10bc64ccc0aa870d0e950a1e50285c529ca18842d9420984123ad408d8e81040e10146ae82871c120fac2084405823608247408eb5080a081a205c2070412046c2268b5f1d6a357474084059bb20fae41f87cb07d613146e243eb8cea1714009804f021248fc15f94ad1ca237b42028e64840f0824060820684130a5c104425d802636c47268dbc8413082408d801307d639d46a08065220220fc41c8789108a3ff42058e791c8e0972205c11b0026440441c88451ffa20fc3c48e75018239c400984c3051a36a412d8dd3247e37e401c94831c710fae10480c10002102c6a884c107d5102e10485bd1bb220d441488a687d7004c6a68d551c9a35221d2c20900263934871971f03ce398a147c013204a3ab212ed1991b51096e08488e51c85082608d82091cea10d46a04209886210b46a840018ad2159c2de845508ae480420588290001081e00982c71d51064616380128237173496780128183004c6fb811b018239d208dc0c1002612d425c811b0322456c9828e792cda388a0c8c85b106e030498284111bf20644a388d651cf9064621a84331a820a1c73e411b802637dc6d440c1896e)) (q (ReplayFast.packedGroup 6 0xd6c59645338ac647340408b77144e14cc2b28b6e8ac72ddc513834b0ac6159624486e516c5158e5138b770696404441188550f3608f4119814f16de037cad085332a86254c1fd808116c650e4c1186610311154e5138b770d4e45fc1fd853b047a2c6c2a7864f01ba2dbc246855308ed14ee5ba853b11322094513875f2ea60e741cc894712961e6458d453b829e289c8bf83fb16ea158c5b788ed0a762d8a2b1c2330ebe037c32695a124d649bcae888570be62094808975306961c0cb838b7a8aa7290442b834b3159153e4828b3b165a0d342448b6316ee289c808882310421e6c45f8b1b11022434040843f06da2daa29dc4f912c914ce11980df21a223ac60387250f2a2de4426939d22fd14b6106894c8a43303467d84e51a0d147e257961724a1147608f81231561139e27392c31e8613147a9450d823e048459544e79db63b8c25b8ee089c32d7c166440580aa173cbc18405026503be0778704894f21fc33a962e890b113c2e68ea488bb189c932445788ae10ec21c8f5a88af463421f8f4a884b58acae5441faa8a5b1a208c017003e38cc050440b8e963de46ba415788424c6423c80150042055c24595e10afe267a201c04f1a52439a036d3ab00da522a1b2c0392e250cfe06b805a85fb1a0493442f58236005c00f80271c625114aa94251823a0e9c328421b804e0bd415640e98d1a1aa41b480e92f7d046e10d8677076e0c04085802105fa23a490a825102361d0c1b2834705260cfa1b2c27f067f03a4953411b857a0b0c33b83b70602009c17e88e9242a1c74c0b955f04a21c5c38d87111c2e38349da846b04da28fc477811a84a319dc38b871104a20cfc342840b312a385a19fc40b0cee1c7420893ff095e173c2e685c50b6a107c12a833d067e0cec38b8711076e557c18080f70042382c161842502ba062c11e8cdb04b20d9422a84030a2111568c2970121350d966558f9f232658b40e18364884b536414c441f84361d0c20886770e2e1c449ff85c5076e0c0400c80211c164d5c14183e6882348541db88e888170edca2b421b8cee0edc8f48300823741a48a3914b1f1a151489f40e98c1e4eca03ac3bb083e32c42ab83fd00ea23a433b82fd083e586403a80e90e1e107c20885cd11d215b42ab834b023623a4aaf821a823714ec08d40e9883e10442e6807507fa0d2c33b88e905fa557c2ab80e90e3e07d43a680c7081648548e1821baac6086c288812115b5102ec33840a81d310442e285cd0b9e01d4149867705fa0c040a880270b32155c0748dbf272903a6010802723f203a220fc67700ea0bf418081512abe08e41b3818a80eb4e840d48075084a0d9c3eb841e884b01d41fe834b0aae4e8414d842488675caca0b442fa8f6113a212d0eb084a29546508ca313662ebc4d78ca50f321c12212d6fd179a29c49fe8d0480eb06a49d084110b9e1714658867704a208e420f8107319604a405d8fa713fa01d414c441f856655ea20ed1d72edd10461fe93fe8817302cb7e8a4526562e5a202c68d07fb06841dd81d08557478c00c94ba8427005400f80210de2396a0eac9b911fe0d642728ab483a307441fe81d5042632c4c3e87bd259907560e881d5196208e41578055051a0a2c1fe80b10d0a155cbfb8d89256a1a8c6078463091d07561fe81d101621a1465882cd0472049c09484050d464e6c15581d50de110160e881a32fed0ff60e886830d0a0ff40f3939b03465efa1fec1d107fa02c48cd8cb087fb074440a8cb083a309f4058855703a21c3c6a58d8d091d074634186850aae0744247432fa58e60744e1400180020cba1f5c0010e650d5600083548773000493f43a5800246c21cbc0010f550cb6000920485e3000473f42d580022452165c00128510b26000944a8577000416a42b980024e9215bc0010f71082e000820a852300043bd428f80021eda143c00111c1097600088a084b7000444e42558e2e1c443a5421383c61c74ae342099b1a352a0fed25d1aea1b349da41d18ec6068c1dd80230aae5b7c30f8493082a354a0c8cfa72ec9055603185d9065901be03793ee82374bb4c468c2a81835ec4672854d16d101fe2128422806305ec0c0921a80533d147aa84c71dc5004e2e28d250b65000603f8001005204440aa803101823ab401486cf023627ac38786cb002600042f285c500463de4b7f855f03ce07ac53c41558062030475680290d9e046c4f5870f000215a42b296e50a3e15fc6b7848119d5046e01880c11d5a0004014844525fe11fc03b848b2fc2586c2bf86751a761d1a060c031002603041638eb48183000401880290bca171400980c1052e0a342f08d511bc6386c01d86191cce12ec26387031d3e36ec72f81092489030600081110051000600080311d1900a601880011d1a03040188de3005200c4722807f023600c40098eb1087a4da418a8307062236ec71692471cbd00a603f811b0062004c758815500523a7a0aac0810062004c0aa8dbb009e0424a3384e72359055621e8031098e0a3c1658c891d69046e0188d5100fe046c2dc80c10062378c02392290062004c0008e8d006e3a5cbdc8455056d046e0188eb080ff00c473a85cd006200040098e8d02aa39d2028c0230236111c0248050806f02e47434031806213140008013006e37dc73440519376489404d86e3091500de03f8013006e) (q (ReplayFast.packedGroup 6 0x436c6d29124828f03f48a590692b1e1f24418946b131644ca0a1c27720d103f607e808d245903f650d9133087a2572046c5f30102098c14c808d01fa0b048a5408d84c617cc040808d0292452a046c2630be6020404698611f19023604680eb01da051a046c035227e11cc0318143011a0b543bf40fd8c2e03f20a3c0350b6e018c720913f08e6051c16a877f0f8220a4452808f2b1e3b3c8349133123a44ec1c082af298e436c32d83db006a16dc2ec8063048a02a430c93d70b2a10348ed8515033a51d216ad13f08e6176441a91dd2a1a0b54899891d22760f6ca84957f2e710b561ec97012afe41a415790da828f00d4720858f028e44ccbf5865b05a9051e89f85b700c6247489d81470cb655bc2fd88a50ca6351a0a3d13f123a44ec72081470f82189a0a3c5910b1e00d4031883523ba5424a2e86b52a1a5ce40a3923d0a2911ce21b843d227624748994143806a44fc031808d2bea1dfc899883523ba2474a86913b2a125ce49c780a910a221bc0a140fd87ba16dc2ec8063048a390423985950f76226c3c788450eda20c43e786392aee1ad432d91330c8a3e3401a80ab01fa542c70287772a2e5e7406f8477044e066c0a0828f10ad11ce2db84a30cb618e445988af10621dc4abb956f226610dc239913a8947390416a913308e6191489d80fd1f1911ce13185f30102553c14c42d58bb210f49e3847113a903f62db8245086e390401a80ab01fa17fc071865305aa11cc45288ad2a0a11c431e44738cca01941ed883524021dac2c9945d2f3a03dc8a184cd096511c634a86d90e9e096caf342d5815600d42db82450bae019421b83db132a16549eb889b279e48dc3bf878b108a1f3c3a794d12f363814bce86b5045a065436e82d48287019441a91dd0b2651742d386b481fb02ac2ff847108e600d412285d700ca0f6c2db85fb2a1a58dc07e865d0faa1f448ee87cf02861e1c3c888490eda229444d94d12f363814bce863d2a0a1a74251822d032a1b74289886c8c8b09649674627ab1e47fc83441dd9fee27ec60041d383a60774111462595b62bf450c973f15e9188e02398a8808b011402195fa823b23bc409811d15b62bfc50c901b15e91886555836f0ac5178e8fa979c8bbb08cc56245b9985a302c5628b94886b01ac21a893b233116be26693a680ff120403f43c38eae0f0a2cfc043062e52322cccadd1a72113a2b4c09f2529159e173836e8acb16fca4045638aca3fbc2b38ff90ad23fec2d78ed723fe3ebc2dd85628ad315947f7856923fe3eba2b4c5671ff216dc2b28fef281a3b5c2b1c56328d5159e2b285c71fdd15962cf85671ff616bcc218ed71ff210f42cc85651f5d159e2b498431dae167c7fc843d1d9e20cc3e585671ff2547c7d745678ace0afc7b0459f851a3ebc2b486211dad15a62cf856888db111c23645678ace178c2ee45679ff2159c2dc45e38c4616e62dc85e28c4710ec7fa45b980820a347fc85b90ac918869c48ff48ac710ac22484410ac516e621e85b88bff530ca8445e3ae023eba2eec2971dad16e61458ed68b5f2d7c14b8ff92e523fbc2b397291fde18cc14582c51f5e53dc7f6459f85163ebc2ccc5672e0115b601185970b425d2a2b4c2971ff1159e21c8ff48acb0b0415e82bf055e3fec7f68f611faa16f46fe8ece8ac73fc43b78ff88aa7400cb0a453b84aa4bf2009c6cb0c4e004a28ec0410076011c760450d8a1a14745474533a45610a42f592f08a1704fcb19435f83424e6a1a0c70f0e2a1d2a195c27106810b7e112835d2c7102be5a980af05be2dc427482df16e20cac0579773144d0cae5a98563015d0b7e0578b5305be0d7c2a98a9085bf02bc16f8b6306562dd49c38b5286572d4c057853315220d7c3ad822f07aa0b7c5b1850b0d8e2dda16fc0af05be2dd45a98565053e2a4216fcb530aca5664057875b15220d7c1ea8821117e208c42a8a2709122dbc06f84cd128e252c5bb82df0c9a50749a095432b420f4430b85f50bee0feca2e80ab27ce20e441b8b3b108a226c3708354815f02bc29d970906560db45bc453b86560d2cc4380ae865714ec1958a91015e2d4c2b396fc8a7702bcb84832b96ee02bc5bc8a270a761aa470c8b5304c62c6c32780dd0656231c93a88b913ce24343b185f30da914ee5a98b3b0a760d34596453b96f22ddc05785730a762dc451384e512e10cc69b388ea85bf289c5bb875f21a22dba057cb7716f22dd45a9875f0a9e2a444a3894b144e15a45b1856d06960da42298b3b103e208c410813d1006215445f80af27c60ccc19885dd0d3e12245b7954326465684a0e90d10c2e58dc2db8cdc815f2de45ba854f15222ddc5a9856d0696114c4118855103e1e941b48b3b027a2cb4513856916c608bc1e0894712960b7c2cc8a0d09d605b4042848916de037caa193232b42082c0578dae8b330d2c5a9854f152228344a2456d96f22ddc513856916c6183c2a78a9116a61d9c95b8e7316e22cec1a98a91025e2834c4245698ad2153c5488b530ebe0da42b645698ad22c6a2b6cb3b0a024ea22b4c54f1522021c5a9875f01ba5deca1585f306a639cc59d456786b22cb22a7cb530a9e01ee1b6848d013e223c48c860f25ee4c1403d844e8aa7154c2b18b788acb2d4c2b2855316f115965a985630eb6289c11983d5104622542998b7509f6508a299c5330ac7) (ReplayFast.packedGroup 6 0x156c12f805716be10ac345944f27364a7c22ac52108a9182e5e88baf06b62e522fdd3b52729172e65c833d27a65f3c38a847b24a5169ea8d82cc8b2b612c1f345318a62056c345453187320b8c0ad834b00960edc1dd812f029a4bdc241c115015e5d14241854926de5d12241cca525ce31ba171c34b0096097c14c801504ea25240adc34b0096015c08a825f003200542d3815b053212cc2ca97fd254609d4249848f1c2e5cac2158c73089e1d34a5d95130a6222d422a851d025202bc4f382e326de29c468483b919fd0b8e65088f9193d056e2d3834b0502056c483840082b7183c249848d0c1618142d3834b0ece006c00c8017002a1b2c3588741261a102cb5084830cea0b8c2e5812f02b63734a1245cb8096006c094929530de60822d3c34b0096097c00d80150b961ba42d3860f091a19544f545cb8b966284bfb45cb8e7a1a8c30585a7853212ccbfe947d04e914c6298852f042a485a2cbcd81126225522cad1d90531164e8f388972c75153e943812e8a3b60f4478449da7fa2e52235d6871b91102e23d840a889b0aa41c840e5806603948f18178861305ec0c0822282f31474a648eef006a3dca072c1790912008c149849d00661364050851301ca265cc108217090611f42408beb0b221654c04855f0e3a4af424e953b0a9e0e7412b8309019629920bcc29302f2165ca6c844d2546112c24e8103021200840138023006604bc2c783fd0b2611f42358dcd28f1164e01998092a2622d42c94597852612740bc8109020a0084011803316060394241847d281a16549519809134220642c94595804612aa2c9c5931f3600fc8434593808e268a2c8c4ab254505e624e80330b2101be0bc806e8b23008c9728131026605e43de458f825e0ff43a0451381422c0c4968105026512ce2cb85a30d4a5efa255c6050d61128e33a84aa893b128c79c849d277a46a2251cf39093a112c8d4449daf5e3dcc01e8fb28937244432843b984660ee224cc0af025e24443be44738e96365c9514113ac2e044c391445d827e251222ccc5b09610436b21810c881b1194ad68466880b11c43df43f787ba067a1dcc75511be126a1c0c63f0c5e2542184c2971f2a3dc41848381277a0a5c7ca8f8f1f1253ac3e187712a4e3e4a1c0c5d904fe3e02184c44b08565c047c742ed8ca25b3c18a830920a50b560498d628573005c7654259831a02c44ab80492441081e33b811b0d1d067e01a85b705d9067608486750809055e15b87e905ad05260fa8ecd015d051ea01967c828704bc286856281fb04bcad98562811b59344e68b5a80231e64bb7400f811a10ac0078f27091a0a5c12c800f1e4e10ac1fb913301fa11bc8a496bd08f244fc0a1914b058e0ad41628f8d21b64494a4a88cd10960dc43c980110739050e0078f27051641a430b945f08b2542c05180511f19023604691330286003c79381470292170490e4149891211bc07e83ef105220d49008149227e525486d82b50566452ca878f8c828f023489980fd0286003c793848d16be1134223914b308a452489d8147033a0fbc2eb865b0c2e20cc458879302ae436c15782b30562614c7c69125075a38120abd13301fa0fbc41587711052185c45883d91c82055cabf419d8286023489981470b7a03f41f7882d0eda20ac3b88829106a0f640078f271c8244fc0a4848d0c7e113422390db229244ec12386192c76175c32d87bf02af11c42fe4149801e3c9c23784792276556c91a41478b7a03f41f7882d0eda3324917956d21b644fc244863e81fb010402380fc8287003c793828b001e3c9c62a932104b237fcb5e895c81fb3e3415f9068811b003c79382591bfd014e10394e70d064c42007c00f011a452407e8053011a4524007828d20d244cc2e080fd004653340a187c10862480489d85e5028e12340ab846f227e525415990da828f03f412c808d229244cc007828d028610c489d85e50c2241a42e094cd0f8248048a39145098e19d42b185e10d9e1b2c96290db08ba143c703913e828702348a4828d12b903f60469149051a257c04685c72291003e0078b5f011a45240078281216a03f483485cb226653ac3e087c923f620d43c88143227610c4920955a8287172c89982c5224a0ad486d8f8d04b2465c0a381b9227e12641b8839c801f02348a485c7229644cc1ec80fd20d2090c7c68035011a452412c971d12ba1f043e487c5085610c4900876d050244ec85a8063001e03ac0a3913f0c2e02ac2a2956d241a542c22d87770c9a47940cf8142828f1794308802308f24c642f3801f280e27aa0a1c49d0a3222e2007c0fd20d23e348a5971d0f921e442df8035011a4524b8d951702ba44fc2e391330e92033c08f913b0372003c2b140fd811a0a348a4408d9c82023485a80fd2296051c0ce865d0292110489d82b91f1a050c01a80650486563c92588d9234a1f0407580ed106a517434c813f07722344a0942b9828e0524220913b00ca0f6c07e914b1c82031c15f82b320d2436c01c958f2496469430c87c1045a20d491e950928ba037c09f82b8833b06740a4d133028e10ac0a4895c833b051c04690b5088244ec4c78142828f03f48a5808d216a09640a38437087a11cc89d9133227e5944ac1846f1f1a542c01a945f0285051e0a3814900b244ca0a4c0fd229616dc01d9577105a0afc15782bd1f1a)))) (q (q (ReplayFast.packedGroup 6 0xdccc0140d7806208e40c4877501ae078a018c0310252049c109817b0136373401198c88063084c64483f904260db40938129013608e401181a7319200c20d3d2b103e6069c14485fa87f30eec64c8213847219c433d84b300f2557c977868f0252026c011867f252a36240c792710532084c06a8261055e34741fc88e309251a56609839f18091a3e6898d1504e91a1e1ad96fc8cf719ec345467f8136027c011809314024ec4496467b824e04a404d80230cf6027c04996f3125919ee8e0867b0ce2026c11c9295042649c466d800f17de19fcc25893d07cd19fe02c83e71292109a33dc671252a19ec49e844f057e049c094809b00460abca36848e8cf719c414c893d291e113a338c1a30c8619a6307868a8cbf003c52695f1090639ac3ee4645949a57c424187dd0c9e54fa321c09b092518e621c800e8c4f357c7eb458f8b1e4ed2312c6f528c9142e275850a8c3b16fc91741878296061a30dc6a51c9d0c0e2d4830288371aac20d444d8dea11322f0c1a100e90d9602383648b87009c47945b18b9a1b222b6c3670ad9166e31585b2871f50140d4867f071d093612686428497092c8e944d38cf61f32263c5c50bc112ee1258e2089373a0c3a544999a863772245c0b10b8510962e28e1e86ab37549d943038b3616c2177c4252b490b9e1739031202e12ec81342e7ae92131c8cf41d190e200020a9c2ef09910386057854d1a0502de05b8b0115b607440708a19016e2c0456d8e8b15f5038605b8b01041202bc56d9345103a22dc41188550f360eacbc38a1905ce038457e87511246249c0a98af50c4a19347a888eb2b424c7c06586371cc2175c3c086db0e110b9e05b8b010412153405742a585b632e20bec17d015d082656d8a190372038457e80b716021d441198a9f01ba2acc1d4975310461e6c42a815315ea59748e8932282a703842448ae881c32b6c50c823315fa02dc5808a9f01c2074456240e194322a7c06e8adb04662bf407080f323aa2084104932e81c3054c57e85f915fe02042cb8a9f02a60d2c57e8a1915b602dc58087510d5256fc10493550b96031c12f82bd04ee03841738668841302dc58081d187522aca0a9cafd14322b6c05b8b010ea2404440f8823103a2084437879b116e22fc54f88812eae497c21f8aff001e2a7c1448adb04662bf421580b716021d9c1b48ac315660ea4562940b086e10f421f8af909a62bdcc0d815328d604bcb589118816702bc09780b2816f2b6c05b8cb11432038657e80af15660e9c9988821117e206c93a88230f361d7c54f864f118e497c44082630be6020414c82bd093102de070836f1432038457f8adb15fa0d2c05b8557015e4b6440d9275103e1ff455983a71222267418d8af705b659049ec8a9e81c302dc55982a515d22b6c1a58afd1432254c57a8557015e4b6441187b3124a038457c86eb041102de56d834b15f6495c41088bf10461e6c44a8afd12ca0c0c05783bb0342286454f81d11102243421f80b686072b6c57d834b1b710a961fe80af156604bc48882a50ca20e9c56d42a5854a0edc56842a5854a0ff457e8afb0eba02bc0cc8ab312220e8448742a5943202bc0cc876315fa2acc09789110742194438e84890b022b6c57a820d0ebe5d4c2c288230a86215457c91c5264505f6097849a816f193c56d8aff02fa0c8405b9161156505f632780dd15b608cc1e08aff0eb6248c4938aab158640449fe942b07a20d54411881b0152186c01a9275118e099404784a50efe050491e820a816f193c06e875b0d7a17d4808942b07a2206c01a9275118e018cac393f6816b05942b140b39222158a050c4790916578499d857f0afa18246ab40499f860a5c1638049281a489405b829304a6428c8a0914d226e4374a7580af0f821f148fd876d0586538c8944049854a10aca0685bb0be601249128e032912028403680a3016e02cc05a817d0ac65af4007804303f210e43e0912f21b247ec30e929706e20b1c89c82c304fe447c24990b3062e1f7c7ab85d907da43bc5018302854b50342dd9225016e02cc05a82a52756027c0be856303f21f048fd860d225e436494b82c306e2302488f42a5a81a4894af68b5f016e028c14982c30b76094c0579701100e44bc86c913910be0e741b882a50fb247ec1d687c11b45183600784c50ac5182e7cb8f9e885f037421745dd8f324c22217ce6b2ede17cc217888c8b970374119875f2ea62b1440d85f3085f49d4427829882b7193c3ca879b24ea230c0ad82d885c7582c9e58ab906b62c4a0adc263053217cc331401b82b6006c09488ee8037006c1718281069604bc217934925b61ab4aae442f85c617cc0ad8a4d090610bc1cc87dd0bba3e92217c25f02b6006c0278017085e2fbc5af85fa8037056c00d83b70d15120e2418d7d174a30ba241cb9d17260d445dd401b85c60a040ad834b009e097c00d80af025e182c549842f2ea2138464b860d053653e47d287dd149a1d7c946927510360f4c1d392c1185d10be0ad82e308565afa171c34b00960b8c21784830a63053497b448382b623ba217c15b11de14c4171834b0096097c14c815b009e0064094814d0c4e485c21785610e320b3424182a919720cf438a8c6b0b96124a217c6270a62012c12f815b00ae013c24984e1090610bc99b448382520e74241462782b614c424981291032) (q (ReplayFast.packedGroup 6 0x4c04a3998c106fa2aac00787370345047614a8281023a585c00980b7052e011c14a8c63001e02d402941a3808e189a08ec047023a1124313411d851a011c2e293ff00260a5c1408295040e49cc23981a31abe1c74118842b091263049e597010c4202bc08e9281001d11ce023868a84630a540098297051a081c93980470b8a4ffc6af842b2e02609c88c8c0a840f0a3402385c527fe0e64009829705020a542f98473040e2a745728ae3078e08c407387570c9e124419688bd0cea232c9818c170e3a12aec608aaa89230a3402385c527fe0a545334207840e50045088a1d2a7a4c6c4864207846612442e58c4f1542081c553449185c62c4c11886c088e72abc5098a9b0b962ae222cc20b0fd60b62118c69306863ee2103c6990d8107b6acb8e250e6505461838fe8808f183c14b84910462011c0f686050502004c14a85c51592054410384008463004c2c784590046183ca9d81ed0c0a0a0414686b50d961b3c00982950b8a35e4b338c8b0cea2b24118914526020b3222cc023051a1ad400985c51b220ac41598d7919164e5433b854e808f0a5402341ed8046183c2e284ab03da19d4c4a41ed83da008c25586050502183c3658013052a171424694630caa599c2cb8b3483db008c0f6860505020a3430786b50d961b3c00982950b8a54ec645858f1af2599c33a8231059a4c042cb91448463183c8b5849283db008c30286cb0d9e004c14a85c508e636446bc8677056207b40978c8b250e5a6a0f6c2b1004636446bc86770cea628414a86050d9e1b2c239864709220a0414682970c1e17142f98459098e16a40f692870476308c1188c028b530a545179449010e14040298f052b6219122b3c573092515766c689f48923004c05b41518d960a542e281511591109606e899b07a216a440d4151a88e1004b33821502a236449bf955285f30c147f441ad92da25da09ad681023e04845984047808e02d40074013851a0a54b8c8297084a181400980230d61004e009813508fe1232009c013084a45fc9d385c5026a0be414086051c321f5c14a9295004600c415995d92a760b0c504848d3026363439585410aba0e0c39d81ac8027109409a8605052a004a212c1350b8a00c417c8023052a25bcb3282971fae4ad421292d1092228249e242f98b8a04d417c85e5052a184414b818d0062159cba188e73095159e14a85c505f204d42f28611052e06341408e190fae1ad40189295004619d4a2793a71af2159c3788d9111fa0b3217cc2952e3204d417c864b0e625a62325c13505f2192c4b786e913d5192e17c813500461094968849285f30a5c14a9295006204d41408fd71c32192c39f87d711fa0e4c30286b50b8a227c6c882ad05f2616a325c295052e3f5c30280138d9e4ad401180131dc904d622481348c8b3c5c7a983e51e99181e85e90b7096e42ea09ac1350cd2183c3a2803100460a542e285f328e6191435a82970c0e26fc9ff93b5257a4d646e5864b113e0be4c2d93948c974ad40188b67047a197c4be8b8b0bf6180c1d38b490c9631e2322c74500620a5432241358e8a00c414a81350c8b4a540828902826b0a5430785c527fe0a0496d92930cd21c5c96594730be604d43229144826b183c3a280310cd24a4ca3981350e2e4b2c40c47478d12521c1c14745852a09b2360c6c111a653ca39bca7519f2609caa1848919e107760ee85628e67611c55545c7846608a45154045808a3eca266cedb061e3c42221d7fb1bd5039e32787570cc5014e0078053008e110c79093050ac62d7c796842b05020a3477f8eeb0b7e07e43e08835249e23dc26682ab1e49014e023842b0e65011e2e3804701ce1cca023c7370b8e3c7c0298f2d0b7a1794263828d1e0e1234775846f08f2011c8dd88a31e451cde2e3828d0222039c59f4733851a2cfa398c023314212ac32a848c800b08f4002472d876e4e4a12acd8d04a91cae2af98208e4f0a5c07346f186da5c1c30786f083f700c40fd4517846a261c28b89f08e4b04bcb1e8562846308c428395648e431c8439586628e4709541de4661907a00c4330470b8bb20baa384d2f508d1043e08796a52cd51c1601889568de704bc50785628de30db48bf974307fa5c1c33a86850956282cb9695c311ce0632377c3b725791b96244807a8dc700c4bb046e180625f7236dc23d286d02ee05d80c3090d1b4e4738ce30266042403f46c9a5f24a546ad443188622f7478c4431886210f488946c380624d4a12cc03104724b5c12c46b596be014a357c5cf2a951aae38e967d23451a560188902872f04f41cb468f8416204233fc0dd044e4d141d5867b9046172c3cd93dc8b5349d4b0482d68413026c10442f78b520bdc1564671830208fa2fdc9f3171213945c045678dde1bcc75e4459aa8254a21fcd1c3001d03be063808101dd0d5e1ab920a85e70bcc18e410d821a11620f8c031047207c21b9c8c726ba0b5a102c90b040a49621afd3150e52142a0e5c0312335054e0a981ca83e70254a0841e5806224620edc09b1941013e13e81e506be124c307848f03b600c40278e3f260a0a4cc1f41e581aa07940f38031009e0dbc018954d03e61a2a1afc1e703b600c4027942d0b021cdc2b3421398ea1a520f9c0b106be09f4c0a41a7891e5cac2494129a2ae42dc1518f2e812b008c04a41279f823eac3288fad1f6e) (ReplayFast.packedGroup 6 0x10ac98285cd23c6194400c80b1062a0c3c78e8f0f0cee54049ff8f010d6e22aa058c0bd1e5e110479880b1091210ac2bf83d91d8e3bb401f801301ea16dc983961d0f821f243e286b724021e443b684731e6602ac30b979d1c0a490c31e40b19dda02f47978f3707b23b1c00980f50926123c215844108de3cc42eb80b1260e55cc3e08f33106a3a7420484cf1e6902c605e8f2f260a19442e680b1062a0c3c78e8f0f0d624ffa39bc0bd23fe3cba05ecf37017a3bb425b84c50ca2067479a4649815638140dc845b8c2e20a441692010eda116c906850f2aa1161e8f080312a9902f600983e901790f661ec8df71e5d0f6679b801301ea0afc1648eec85e7131432842c988725c02005c3d924c63b62004c5b70be60fa4b4f8ed910561dc4b8080091e3a3cdc776957d04ee3c02004c5f307d25a7c0ae818d2e0216dc3f88063001240d41f4819d0c0d002613b818d0be605741f4969f2e02010476c88330f12398439b85b70fe20174004800b012220ac3b8880b10521fbc1ec8115077e41c42c386bd12fe5e7c2f782750c92162c2ea865d06420d8c1b097531162207c40d87fd05920bca39bc27720c110de0e58cb0886310c48869107086e3c420e7cccb14ca073c6614655825e1952399c4eb24991cc600989ac8d3f0a9418d42ada76a1a2c95e82ac8cdb004c14c4397878a0e5a199c13d0d3e096c33683328bff16dc01a8e488bc75314a8b43f7848a0fda202c635080913060f38048865f00c419744498892286c83e4449a8d641dca068eed089203d42db8df71ee200d4220907111ae41842f184c120e9178e13e9077281a3bb481a8435260a1942260d40d1dda112407a8df71ee21104838803520ee16dc2608e9d20e602ac30b85ff08de123c2be857f0e620434a2e850f0bc51cc607a84eb2491130683c84c120ee198425a9074898341e483b84c30ca103d6399873101ea13048ab47318e6e1cc207ac7550e8a031c39b912919120a2407a47558e6e44a46449173051241ec2df8651281a3ceca35842b088245b48d0915e8e8b1d147ca47338e6e1cca3a2c7451bee455a3a2c7450e6e44a43a4c04f08051cde39b9157056a1d1632884c522d91cdea35873716be45ca39bd40d1e7611048af806508560ad43288e9123fe41ea15ac2b51e761cdc3a2917304ee42fc031874922ae45b40b58ea08e9347fc39b474585821cde15a873707d21306b4f84c0856b0a2c15a940d22ae1304215806c856b50348ab82b501e91cce14991288b83059432844c1ae0241ea15ad16d056a13048b842b5a0f617047ca95610f8248048b682b50e3217246cd91631c0e12dc287944f22cd0ad615a90de81eb3e5408a907b22e61ccc3a290df01864c148ab97012d3e095c058846d00e603d4b4e4745822a00ac39bd30522ad1cceb8e87c50eda1f243c887c1240216fc01f91630a8a02ac30b95171c0a542c919863d2f3a089c0cd864d039a1ec48f24731851244a2393c11b0d151c6eb1681c323250776a5d81dc85ab026411e82d48e0f1de42c5949089774ed425d467b8466037433d4157878e055a377c4fb2ded1b2e36e819b074b037414383a50fda0c94463458d8062593a176c2ed0b1a158c18b830d20a10b1e15a82c7058a414c620833713cd0b1e5af82c71eda124c2ab80af0e321c6c82d81c720a519ee33d975282770db409d86cb12311b3e95a8ce28d971b2c02b813b03ca338a365c13b013e4ad2358c6931b1a60c2349c6cd0da217341a08d250e8239dc2d9466986da04ec32fc5cd2e4504eea9d93bd031904e609c813b0eed12beb0b84af27da4ae2284ccfd263a33d2012c509004919562868650870f0e1c111464b877a0e0c3284645ad162102313c3392cf9188621580a107cd184638383a916fd180650680b68b8b3414b7e8ca2818b4ec406245bd96225bdc57345afadf260a45d845a98c9a193c5eb454f9612345a28bc0e916f9131e35384a68937328c5e78cef1a1608bc9fd4491802639ca239d3b50d164e8c2324467a676578423395d328d2088c00f80270935110e778909121390fe62f0868a87cb021c28b437d804e041c08286ef27290c0639a88fc85ef0bdcc1a8300868703440dc839c8543176421f82a0860b4c8c429930884630ef41c18256840f1c9cb5e41a3a7de05fc0258183004638cc23e8d62823b1d2c2f38534822304445948a8706a62c92088c111151a0d34544411186b20d3c59c404781f21292009c5c5008e004c08e80b102221a349da86751c39004e10381a30b8a011c00991c30912110a103c1a308921ad4215811d052e011c08885c505020a54007828d077e08c4b538207210a423484f85bd060a49cc3f84305a07e4ffc82c89b5060a0f9430085af2129081e2e280470502044414b81a308561ad42248295001e0a3408e83bf0462081c3e091dd068645d486293ff309e5b6a1a1c1a30856112414a800f051a0474bf783be84633d14b808ef4840f0c4401c8d9f2e2246220d1c0472d7d047602382950502068cb0b8013023a2aac007411d8026011c08e90ea8347047400980472386011c0d1811d0732004c65982072dee61b2103c11d0026011cc3680470b8a4ffc14082950be6081c65d95650c9e2eea103d59b0d261a6434d83431899068e08e804700260a541fc411d808e17149ff81110502004c14a85f3023a))) (q (ReplayFast.packedGroup 6 0x1cdc0748c25055215445ca8c2d01ba0f1c3a18539185208145fc8c19111e1e2c226834b095a2fc2102c19b044a047c3cb879510de219c426887d05221324ad0835f026e12541fd84e3184d03a6112802d0a7203a461f8b990aea0f1c06e889323aa304c36280f3283e1d840de815f11b903a6342868305521cdc01683fd0c8e1c7435b8225023e14e437d80e90eba552498982050aee0f944ea858b278d03a6112811f0a7230cc5cb8bd518222d241e380e90f2a206c43188b926f203cc5fc970509965bb40de80c91db2057c22d851481d349d4426886b10fa4a34ad0829b07f654bc33e8bf5187650641af8c36805b1a0c34282a90e6e0ff437d87cb102a00b427e8501166230fc6198c21148a03a460888ff17e604f46f0402d8f962054387871d0a720ff45098913122e2ae455b8a9b26121e640168328902b02dc27587cb089b154415487430e3a1a0c34283fd184e0e74b1782fd0eb65f7c22647cb902a0e9c3e58551016e13ac15487430e3a1a0c1fe839d193a0bf426f97df16ad1f2e40a83a1074e0ff4135871d0a721f2c4158ae28f9720541d389b907fa1a0c34282a90e3a13f42808b49192a03a45fa96e10c5249a43ad87ca90572b8450b8a9d1236247c567875d0de120561fe80ae9023633c17f95eb2c86373a154c6850e1e1d8c38e82a9102111ae08f846b2b69145e1f991ff0a2e19b2405c20d042a085c0c58d312529201e2158e0b04ad1bc63cc85788553385c3a5962105521a8a016c80b07fa042c3b184f9100e00b41cc8c0907360e9c38f93c1166e14e41a688d4805b201c272880b07fa1d8411b810b0ec60f4c9b7881f0a72152426187fd0e3e046c97786f1168e00b459e480b87fa202c27e8807102a4dbc2a480ae902b0e6c1d38a8a90170ff4b7b96fd10160e6c1d38359151520461fe839c90170ff4403839d2ded201e1fe84e5100e2fec8678b2e900f0ff427e86f108d72a1c55685491c29105e20b844e842308442354187a806061a3f7c4492f151f7eaf78a5c830b0614311455d8d0a15723c5c36930e51e0608d965483ef32240fb4077843a01da0d2c03103491c4e01887808de7201c3a040238776008a002c09b00091ad614a80528c8700c4b8a41a183424982163c2c720bd043e0ae810e8a3b1474249419f848a067a0b7c22d02dd164638689ee8817102c4454187830e1fba289c73f0b2101fe025851280ef01dc03f44338866470a172c2e5276519061ac977c8c675cdc6fa41138d66044a2e4c42b0c85116652283a915011076018818c86532b3c54683a1155d0c9e1e3832706521162201c41d306d02364e6964d0806023224cc49714b111fea0086f283573e6484291872c524312085cb5f268e4f5432085c919121ad43ef81ab091a042c38c87130b02083c65f847f25a22aacb5e863288ff1c3438985c908fe1e2c24c410b8582202cb588815050206ac40a8021101632248ec81071912042c5af8811031a0064baf925115562cd240ac1071912042c5af866d102332240d597e529b1202e0d58c890d6a39cc2e493fe87970f2c325402f805e5dba37ad4170f56336a312ca3d12120d641a78a4a8c47112483743cb941e04d4ad98a8512ca224cb7b96fd23aa0c4c44081630795187e33995dc8c3719cc37a85b28c2721d40c6455b878e037414744b1813e124a1aac55924ba201c2ad42b9874231ea0fec5510eca0ae405c81fc85730ae42ab948b26da380c8d694890eca1bec03a870f052a596470582bf05660f9c022850d205e10dc80942b985721c3c34286831a961cdc24642b98e3a1c3c2ab948b26da52243b2861b003a0ae424686830d0a1dac2ae835528b60f9a15cc5570caa1234604876b0c49036605c925d1b8603649da86cd0d520ae45608142894f512432a442592b26152201c23314510e46b6f861e86cb193c21240458c460d94022426f9f9a09bc8164075858601d41c885e11c0619dc17f82b32a5e5f5a1c8c6ed05660e4203ac075101600143b282c319121ebc1448e032aa6100c37d829304fa59041b786cd0d0a1a0c2538df709625b04107858106821d6c3098c89149240a41b28e6690170a541498493307a121203ac3fd009e01d41b782932fb901d664480753199201e1fe93b4886f5c0482588b08047008c21b425580460952349c0230d250b5601182d485ef008c17b41ed804607b22aec0230ab9086601182188de3008c378459b8046166a089c02302250ae601182b88b23008c2c8440b8046102a3fbc02331490b9601182e48c3f008c30f41cb8046072a3f7c023124106c601181b08fc7008ca2147df804638f23e7c023196d1f36011934e8f97008c70e434980460d223ddc0232d911ee601191aa8f6f008c6e547b18046604a3d5c0231b551e3601197cc8f17008c6b547898046358a3c2c0232d6d1e0601192208efb008c987477b8046265a20cc02308310076011801c8eeb008c7c241af804606ba3b7c0231c251a8e01186a28ed7008c6c6475b804627da3aac0231b111d160118d1c8e6f008c505471b804626fa358c023137516ce01185b28c7b4fc42a0460b947e003a239c71b0c1510b6b168c91085a10e480e43d988722fba05ec10900961a54a3340b1817a3cbc0588a1b1e7902c61ec80b1017a3cbc982814881631cdc05e8f2f28d60f647638eed007e02f4797801301ea) (q (ReplayFast.packedGroup 6 0xba4b774197815e152465040059816026c0578153193a00140a78489193608f49d18c9f1526397404f8c4b25ee1b6c92a8c6f076e07dca278baf053613749c683fb158d054e52a84891936037c04d80af047a4e8c64f819b25a214e42158a9302ba26bc4d984971816043c0918ca509d21a640a984c901960324431886910d614643ce84d1080e1674475417d836a027c11e809b0db608445b9410f8dca2d7c0578c0b0246295411389af136604bc05b817d193a13ac09f902f1b6e328c307902d0b6e197432d84891936037c3c58c4b0b2e043c350839702e21e8c3d3825d032e200442683330c2a4e120bec17d015e302c091857f09121a9c3b381a52ece08748e7801d0e8239dc32c41a58d4e04bc3b3801d0e82192c2af928f24a505f6057817d1816048c52a822708561d9c35b84892eba4b2c6518c9b041e04bc05b902b09d63274bb3873107f611042228e7b202a40c4042870b04fa3f3a0bec54d003a329a088c01d273d03961da97d081c723f41c940a385860692016c72f12f500ae1498ee2803b004c0be811101c600b4341868507fa1d8c0729821003a1c44376870d254600ac3b79155014611040d640a3873a4332015c6eb0e1a1bb4388873d07e600aca4d8dc3059900ae38690a3008a1bb4388822518120bbc8dd87c90f221ba401594a9270224ac0518342805708941a586fb00550896b4f86548057011485196af18120bbc8dd87c50eda00ac10fca0f2b662a14102c75f06c900ae7748e672f0a3f6a00ec10b005a1d8c38f82b1005a03943b18581041a0074107821f08825d9c155848923c6005c98b871f02361a140158e7304fa0d22015c02d01ca1d8c2c0820d041e5d9c15591e3002e4c5cc1083fd0c0200b407287630b02083cbb3802d01ca1d8c2c0820d07fa509c1559521022205f407182c323520e64c10826b0df602bc2cb80b7049207742758509138e327200ec02d01ca087c215811102fa038c3b1871f07fa0b0c8d498210d6e1bec2278599003a0894bfe827d0bce18a4057891104aa00ac2ec820484ab3f4c21b8fc6849316e46148bff185a302c5a0865d139508963a58d4b0d4e2b5c336421f805a1d8c38f80e50b02083408d817d0222038c3418685091a0fcc3b582551a961a9435386a30eea0ac4318974708f2299c1f38c18805740cc7ef90171f7e00ac7b4420585d64e2c7d940e581ca123a0eed02f1f760dd47ee40e58ed6042c071802d0d061a143b180e50e3e352c3a586a303ba0ac4b788c73092507766a584b30a2d03960858111005a1a0c34287630dda4a8c072813503ba560c2c841dd8e361c4420a81ad84fa0e4209ac01723c503960be80e326a64a8c342871b0dda1c443b5817d0222038c01683fd0ec60da413e8d350cae03948aa81ad25760b9c28884e7219a56f488a8a0f026a1434043846b2a5905f61fe812f06da144c08880e307fa04bc1b6866d005a042c47387630e3e046c9778ade822300b43b182bd02161c7c14492a281c7004c14980e281cb1c44016842b0ede455486685a514921444ade979126d245f2071c02d02161a0c34297bf27360b0ca0680e3013e0ff434186852f7e1aa42cb80b281c71a1434197bf0d525c1c951802d07fa038c2499821025e53640ee94bb0b4a2b042398110805b05f43418685040a0394215802d0e1e1c741fe87630d6e087c17296790eb603d42e98599090a47fc334812f089246a49c5421f8d061a14102873701ca1c741fe85a10c52087c14a81f7259e01d4a449855091d087e00997fc840b039438786850ec6385c3a589eb0d4a2df4342871901ca1c3c6a589eb0ec61d2c35386a302fa19b48ff844f040a31cc24785510819081615796f082fb039401683fd0e3a027c0be40e5805a1c3c38c871d0d061a141fe876328d612343b5874b1a9627ac35386a301ea03a432a82050516038c07294030926121c23182d481cb1adc05e964b04fe039430388ab0e16188a102cd4b13d651ac3a586a701d219543519353256a239c95f964b1c16124c9d68487047a546c6f282cc81d3201c12b80732d3d038e3b18d392bd252dc2ae402d805a1a0c34282a90e6e596c246402d81c61a1434182a90e6e1544b9780e9016e048401683fd025e1c6438e87630d6e081414a8369205e40b480f85b707ba185c246842b0afe204408697351fd2408c13c82490cde353c7e642058d061a1415480e30e6e1d0c447848c821f0d3c55f40e381c602dc1fe810f01d2048401686830d0a0aa439b86470e3a14e435b86fb040a0e9c1d0821f0aea224444687a510de219c426887d06fe132c2648495044a2ee45d48b9d17620c14ad0845107f64d7ca0c8bb506be2eca112c0dd078e15d444991d5111a49d446382d7306e2fe4079829b018e032c0de870b0522551c0af81f70e49087e07486fb07fa14e415486470d0a1a0c39b802d016e038c10283a7194108160878121040a2d6c58e8bd5170e0e6c1ac875f1c1e4ff4b9283d1010a52fa102c1210aea2244446889310ce21348ea84cb040a2d545ae85af2f8a31a49d740e3816e03a401686830d0a0aa439b86470a720ff40718a23145208161ac88d481c7043c09083a714ba297c10f8a3314ae1d742ba943101c622444468a4b2ba2219c42683fb099211d424a845126be506424c8a5a81d302dc1fe80af148600b434186850552) (ReplayFast.packedGroup 6 0x54ec29c811f09021b4c4e98309002e064c0db856b084e05045218c2d185e13fc4d4800482830d2c0698a93074e5dfa04ac01f028e05ec08a8c191992026c057834b047a054c0a0853925a24b2c24680950e6a05bc0da836718ad05be111847d0a69054e05780d325b2207c3fe8c19199606640cd8c7b198a4e8c66682a512d5051e1b6801e8283034c0578cc914ca5ae43af8584823f0a541f340e1860e10c204acccd14ca332c0e48cc4803f025404d8073091a4734a9d868b3042007c3954095847a01cc0c7814b256a473404d953b1bca025400e859526ad025600e96be80e701ccc1092d10d1501ce039828b0136060c481810b275602542af801d0e3a4ed41be4073830601cc40592ca80e7041410b8739091a01cc2438411043101ce0258073035e06c43b2874d0326045404d80e1015e034c1ce8a93290a0f4a04acb03047a285414b93a3091a068c3bd853725461a2a00fc01f012a4ad494a84870e7e4e9c29b4095847a4e8c686857d0a72045404d80af1526034c292852308f611f49ef8b0309a6279c1e988230f664bac04a88fd0e75025665c8c7a803f0254244801f084e047c3b3823d27464bf200fc11f0e6a1d3404d80af152608f40698015003e01cc30487550efa064c0da834b022a0e741ea88230f66073429c8421274e14ba04ac23d0136025421195c92a6200540108133031102560a08015047a0254010809b0265050608f8767047a4e8c97e8428823f08f49d1811f028e4bf411e92cb023e05042208152828f08f49658141088a111c33481471a72054e43284d90851051e334823d2746149c73b8424828334842938fb0823f08f4244811f013608f49d192cb091211e4110935f073a034c0a0834b039e0ef4a358fd725fa4be4b4f4141847a12249d192fd0d91047e1b6810f8d9217942f586d481a7028c0698557015e001464e8085194a043c27b813f023e21cc3d482df1815047e0428ca5000a327408780a301a61a64a108495023e06cc2858c9e823f08340028c9d021e021465280a301a61a6428593a3193d043e05b8005193a028c0698153191a02146528baf07c2328a069c68b010b001464e8085191a028c3c58c4b0d421d9c5d78ca301a601ec05b810f0aae606c6538d0d193e142c36e81d0821f0214646810f0145034e051808509123232042c0a3010a0db43b380d3022f181435286d481a72ebc05180851946193c52a801d1a1a001464e890518961a841e2809b015e2a4c334836d047a329c21586c9040e1b2c64f8c0b232231bc65c87d7028d02165d78a55000a327405b84f5027e03740694005814629540028085191a045c482801d06d202dc6868baf1946585c4d680dd052e09ec0ad8bf8822f021464680050d66295465281172a56098c5d780dd0fca328a08bc49f010b001405180851cba02da042c00501464f9c1fd84891936295404287ad109a56846514085822e028c0a08765000a4f9c04280af0d6614e42a18581193e0834375811c822f050408b8ca50a060214057811f02ba0014051921502de04bc815855105f905be0578a9318de0e7497441418d16045e051810f010b00140ac80a3010a1d9cb60981b0d026062042ca55014615cc0ed80b7045a155c65381b9000a0c84652874f1946127c24493e719360fec06f864d1cf611dc0428857109a1fb43ce88b901e2198c2fa8baf1c4e4e34afb93f6800b028c2b98c4b175e00140ed85570412050464684891936328c686816f155604f43298a55194a1a6c670822d194e03741e297890a0657141ab811708e2234446488cf0f36215412d88bf01e24e3c39083f7283905be5d780a3028232342448c9b000a08ec2ab87670d4e223cc0d810d098e18ac46d86f32fbe0fecb4793631b4e0ed442b83370fda4efa0a0cc4b01460014104813d14aa2ebc06e850101a705bc0908c0a800b328c0578c4b014605043b2801d000a329464f87570aa24b2c4ef80b6800b02bc0cd8141152629545d780dd18960f14051801d194a1d5c0b88005091232342fc97570fca13fc45e88c31196082c19280d282e30f1405b8aab027a140c0b84141815e29545d780dd1896028c0a08767032e05f40878c8c82fb02bc2af92cb02f9065e0578a55175e037462580a3021e323426d817d816e04f408f850102dd05065d7864f194e343462580a3194a1a6c0a08c9f0a9a59cc16580b718de051464685f92eae13fcb994145891205f20a0cc4b0d3634346538baf0c9e0f1405186dd065a0fac14385f923aa05040cb8c8c8283295406f83c5135e26cc549819b11d603c414782f1006a03240a28140800b028c002848c832f122464d41958c1e0db430940a3975e328405180b714aa26cc4d78ca309fa193c06e83c7046a589401796f91cd6100c44688990106021493a928d118e18640548139247a065428d413985e20a44a8381390fa9065606e81948147328c3278a5501ba328411a89af136605740519625005e5be47358403111a16dc2499275101a10ac10840a382ba328c3278a5501ba32843ae8235135e26cc0518081092610ac0d681970af24fe4a9f982f111a16dc93a880d04234a3446385d900c606920d6c0310dc206341b697628147328c52a8ca1048214e42588493032e028c3714195833206541b94141828212920d2c619015200d404784a50efe1e0c8fd87bf1b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a406585b70272069207cc22f07aa207c3d2928b285503de090835909d61172075c79f03dd036611c80310315030e07580c30aa2546c2ab857f00261c5438e81f7052649ec6fb84890c420362075c0f701861544a8d85570e3a1c6408481468187042406180f90e3a1c642aa95a706aa0b32061c0c30206123c23c80eb06821c7400e8125257903e60618109091e11e424980130e3a1c64149844f1bee04d407c939481871c7406182591961030e081871d0186042407b870f0e32524c0a340c3821203dc38e87190bc205040a3862f01860acc9ca4147859a3f0c33641418bc20424081848f08fa124c07b94270cda027c04e8097047e5272092c33b0ae24dca084c0eb0e2a0422081c1030e3a083410a83810e3203ac38a82cd0213007425d4103ab3e0854247847d1b7e03e683f848e81ef1c5438e80f9034203dc247847909260074075877302063f0c242410381ee124c38a801d01d612ec9da959f0e1e17a469283410e3a1384a49833d296503e607b8715003a03ac25d871d0e320d542d340f7803a4ed4075871509761c7438c85512a363142075c47b01d6574a076cc99025d03ae2a8848e81ab01540ce935a81a30ac47d540cf9a4a12ec00e9782819b19a494940c99a0e29c44ce8cf681734a4c9da87088157183401b40a5867618b2036ccb5242901aeb869343116901a6046858d1965019e7bf830f1ebd011e0b2804680a344dcb80906a807f41b401f95710b161de2024c08d083a32ca01fc0412d2d00de001829700a5000e05580530192042c89c90631a46090c00181b900923e2c01f80370ac607040e181bf223e0ac486c80a900a243bc07c830f260e1f043e487c524021e443b68069225e545ca85923300ce1f4c0358e7a80d344d4236912d07b61ddc03580ec80a302ac064906300a6042c89c8003037201247c58051226200dc2b181c1223e0ac486c8619038601a4954837111d101a689891350fc247ec42487c1260e0c3c87786812cee143c07540518156014c06490631a46042c89c8003037201247c580370ac607040dd81bf226e03ec028406781521f043e491fb24021e44aef950b019a194c19888c680a30f7c88f82b121b21864831803f048638d413f9561216602243e085d90f7e1744335806700d21a3a01bc0ab00a60324831810b2272000c0dc80491f16014401b913480a3418c0248f8b00a20ac486c806d2262042434a96b280db042c89c8619226e012c03690631a46090c1ef95610f821efc33791e121dd01b62ec80ec80a3418c085913900923e2c89b82cd04fe42cc2ec911f20c600fc0258903025e161c084810302fe43bc8988381061619bc1f6912e806f071c88f82b121b218642a687f2800702ac02980c9021644e48319137014a3e2c161911f00061304024856303c203540eb8043062e28540289711001e5af43fb912d0f9203dc2eb87a1024a140c75740038586447c15990d9021644e48318d23226a1c0c00190ef04fe42cc0678037017244b403685630f6a12f40fc837122621f041ff8dc680db041cbba806c819f447c89c91350e06418c897859f0fb2158c1b8955e814b02ac02980c9028244d40a382b1223e02ac064810b22721c0c831803f1a4644dcab080cf0f921f1c3e28791102e1db406893eb014a1974a1583b3075e0c5c18583710ac6557c8774147a0c600fc08591391c0243620a0c0c70216051c166800f20c600fc0859137028211b489e912d0bae56449c54147801e042c8318d23226e0504236863f300244f4896846f2262175c2678409293e20fa0a0d1390aca44ba076c27f216503aeb49912e81930a2c02940aba81a014e0558f1f00a6286c796405381563c7c02991ff1dd5014e0558f1f00a637dc762405381563c7c8f1971d0f921e440648f0701563c7c02b856300a600f4794405380a63cac06480eb2e3a1f0c3b885bf01563c7c2e6946b0e3a1104b91800f1e42559c35b91790c1503ae0638253231d03260558f1f056202c41598ec50192006402b85630382159479180eb1e523aac79284b9001d03ae29c8148819302ac8f18f1e807b070c01e91e6815702ac0858f2c815703b406483e9033a03ac05540c987d20322076cf25096e003a075c6b51e563c7c15f8eeb0592003a064c60d1e3d02ae775866d1d8a3c7cb80971d0f824804140842b120252c4b2895191e4502562fd83a1074e4b8463b408b83060d2c002844f09120fec055809514d629540028a730c9a00d404d80af0856057411497051046215423b80a500be022c3c1878f0199025605580350306001422783fb013602bc1a5842b01da032404a80d3049e0d2c0ae836d06ce050204ac0d3000a1224677809b015e02ac04a8b5f08560d2c808881b101a27644eb80eb02ba0d9c1448c5d21462f1c74c93fd04ce09940d2414193d227b46168d0b18c253cc34d881f100625a4252806100c63052055c005013602bc244842b012a060c1a5811501a62a4c40983a7079a207c41187fd0f661e6c0a08f41051202ac7778d670a8a03cc10081cc82830d2c08a9701063d025613e8183000a0a545af842b02ba0254b9081412e02562c865414196be10acb808f4a812b02541448efa812b02541449044812b018c14490a30fe2422a002c005028e1a2a002c095028e026c057801f02f60d2c0398115047a4b4424693a309b2) (ReplayFast.packedGroup 6 0x30ac0638c0b046e4a2444c88250002042c992901107320d2c5cd839f172201e454d8353171e1aa42e195bf0fee05241cc86a90696170cadf87f703524f0c15782a72aaa006c0f1834712ce09fc126805b07e2124a0a9c15300022c520abc1590002054c58a8c2b1816259444c8825046e14e42778c0b003a0eec61794f306960cbc5864001985600042a38153018e302c521815702b330ac27d8c2f003a13ba0abc0dd046e193c4b2802f1ca65be4201888d006a16dc93a96352519000606381531856302c11b88d526de00045214149871e60ca09cc34b03960a64a008625057e0522000d289111a49d444a88990c9e4c4caa3875d2b46090494688c7006a52fc1bb83790ab6000409c815f0d760d84402950682a730ac2a48153185e055c615822b018e4a240dc8c0b26de4d841cc801d145e26444c687990941055e0a98c2f003a30ac5cd93611815054e615854909f608ac0639289113220946059329073206e41ce8a4312ea25e40088b94829f104cc1140c79816053c55c8c2b0ec2291c0a98c4326c22ccc826823900620e6410986430352603c90481f1018e036c29c93f882a7054c0a78ab918561d84523823502ae0e640ac888d1126226493a91d5104a0f541a587dd0ada2e649bc8881018e02043828b4b252a291c5cc80dd284e4af49e1829b054e086c17b82d304c2098c3364159985e13ec4b241578dde30ba0a9c14f157230ac0a9936f0a8e00746214153803a310c1d5821300f22cca0a7cc2b0ec2291c11a815d029e30bc0a98c3909e215ec448888d11262264437927523aa5bf4412813f02ba1d84523823506962b245cc80dd26f22204ba9855b24fa031c0408399037a332400e8b330c1e310c1098a47173203740a48263118e0b4c397829b0a1654bc61e4153829e30bc0ae8c2b0ec2291c5a7888d24ea054c1a58ac92c2e05641318b9901ba4b4c93e8c3511da33220a9cc2b09fa5bf20a7c29f185503660a780d88297027c20e4149904e100414c811fae6e078a07fc64f04661d7c1e9892f158a206c2db83230539030e00e975b00f2300a05cce5b27dd02ce09280528117302c3af808b0926026c0028073015e0db49a9828b0cfd022e06e80b70116306493e8c2a8117302c3af80b701ba3064043820328560d2c2488bf0803f007c6174027847618cc97d401f816e03fc60c40198032009ca6c86b1003e062a015c0b30056047cb2581150aa214e42ab801d01861c743879305289e0a540cc8bed025e55d4473808b017248543eb80af0696034c549815303ee208c15687b32e81047e01580b30afe1d943879305023e00142b4809f0b3249c40098424823f613401540b98eca1664c2a402b802602e42ab8601003a02cc05c810b023e05240fe848d08de154437d841f205a40bc0158f670b6e5aac14481dd23d6546c80f411f823e052600e80b9029223bc2b141498aae180208fc0b30e3a02e400e8157016602e405b8557015e0d2c244855103ee034c14d825102e2127424d40fd843e58f205cc0b30e3a155c05980b923fe00742a887650e1e4ed44a480cf0b9e191cb5086590b661eac24486770516063494d811f257a03f405781230572194207eccc9185e2cac60e8c1f07862ff205cc01d0eca02e4a3593b512921734074c4890b3502e690f80b90eca02cc0a4809f0e1e00742bf855701fa062c405940326ae0534b3e80e9257a0e7207ec01d016615442ab834b01f90526a6780b9803a2524059857f0312052ca1b8551269634b494d93df031a042c851815d0aae109413a8147084e4af41f38c09016242e405895590ade41da059d2d1003a055c059810b003a1d9438f86e70d1a1734125845f27261ebc2ab8591004e5ffc05785a5038902ce16280b304fa00742ab80b302921d94965848908be0dbc2c0820f276a1c4408d96410fc617340b7846508d202e40138c7082df128c300851082934b44059845f0aae0dbc396806d0732596405b860126ae29b4043802a81fb02bc9ab80d3152605bc0a440b3a5a2007405980fd023612aa059c557016503f600e8765259603f42ab8aab016506662ab8005025d065eadb8c2e81fb1d94b6c80fd02360d1207ec6a904c60e642ab80fd032e11fc1358c4f05c6193c463927510364cbc069419788be08f4b9d40e181c2587a0c7c3072e02469488340fd831e173c1cc845f0d52155c2b1827f195a11fc39280fd0b962a120c7c6a90d5a1a320c3c43b226d05f63638a9482e3290c5378359138d05be0a989c7103e30b461784f3184d055e2ab80af1526034c70191ad016e2444477856302a60b0c40f82510f4a1ccc03a8c2682a753ccb828d0a829329bc67a8d01133a30a20a3c21d0c4d0506091890e8273193c06e83c7064e0e9209ac0c7037a138414d8156824b02040558037001e12dc145842b017a419c0409701006d0426061939a820700741c140bb8062575a03dc2d9118e594a039c36d047a1d9c666811700e64734364813b00260f9a039c23d00f601cc0c3407b847a1d9c08b802702061b2404c813b3042241404d8ccd0212062ca01807b052e4a8cbfe82310d5602ecb10410981362fb2081c4db029e2aea038c36b1c320534354818f277201c4025828281971d74b228893117e4754446880d24ea22640cd853f046a0f1c32780dd0ab60b64946983904825134a9f80610bb2)) (q (ReplayFast.packedGroup 6 0x2e414b800101560c1c18a827f01e64b6c06c8fe907b23f8a079c00101561c9c06f401981720a5c296800104a60074bfe92a3092608f404d87671ce6006469282ff11fa0bb205cd40d017209fc1498297000202ac18883150ca203ccb428acb085a585c97c980b2d8614ea079c001052602ac18883150ca20b0c183827f052e03cc20080d91fc63fa421c8ac08157020405540f3a9b20a5c149955306e209fcb5896170216000418883150ca20ac40799701085a12cc97c40f39eca40640448fd881bf0c4406f40e5959218940c388fe81b3094c62390f681af27fc1eb408b8ca20c3c8534073879a54f42e3402d8c9e0374c1782412b464c2431a8035111a49d416c82d700c64aa4aff808e804b003c0b280b2803f034c0398bd1004a00b4039801f27962f3c229881f11961ff43d2822f00020f0428188f502e657142d688c10486563c4ad872f0d2e17dc20287c0804b00940158bd2805b0094015800107522f4a00fc0b7003e02bc012802b17a62f3c3af801f004a00ac322800101160d6c1e7881d116e207c4018999146a2f2c0168bbf1cba2e7c0ff8bab028a2f2415293e2811701cc5e8402580e62f440008073179e0d6c5e68b4501b1007e05b809b0b562efc039809b004a007c1dd809f01ad007e00f8be4804b026c0008073179e00945f18a37005a2f1404f86e1035100b6119802c80e701cc045856680e7022c5df8bcd00e608245e78a350ebe021c0724073815e2f3c51a823301160074000968b265e208445f881d116e208c3cd87b3103e219c039875f0246199c2a681cd04021c840798bbf087e10f42654073803a2f94045801d199a28ec0398aa9010e2f3c3af80e58a0203e41ac8000811728d4072813d0a8e022c992413d827a00740728a35155213f40e18000827b00740728a3503ca191499285470a922c8a072c0e50dca2f32072c0b7179e28d40df801d00020d6409080f72022207c40e87fd116e071409e8be517b20ea4328831b281604bc16d8be101ca2eac0a582dd174504f651a8bcf00020d64808881f10061ff43d280f7024208cc0df801d0c1e1adc3c581c917be2e841d481c7027a03d418f872902da0b4419a41c98f161d9c51a8bcf00020d648088821117e208c42a881f1006206c09081bf003a183c3af83c1135a122446d85b52d1e352c36b81c712c625845d38bd70b525074ad093230666096c2ed96c4838f00041d494090ca214e4a16812e838b2f3c00080f702420d640df801d0ebe003c1348369026e04f45d38ba317420ea49a687670d4e5d9c26f8651162e50943a096a10951070e5e796f712e20ea41ac8aa8837f28d400e8399179e1d7cba9881d116e2f4c0e183b517561b7c9508539285a06fc0e18001076a2eac0f28bcf0ebe0e64ba9881f0ffa1e941198aa306b2048439995a917b2052c5d141c383861b9400e81c317a62f3c3c58399173e00041a683bd0ebe5d4c40e88b728162f2c40f87fd150a1a7a0e1cbcd037f0e640df93252dee151c2a484fd003a2aa40f28b22837f260400e8a3a805b17e41ad802c82970da4b13401f803e00945f4401f81b200945de8be709f6007c000412d80020d7400740d99472000427d8687146500960128a39000228cc06c812d104622548bd40d9846e28ca012cbd101b20094552829f1771009601280d281b306fc11a80310296070c06c94032ede226441281c5038e120ca7941c7838a03645ce8fa1000107160188239029a1ef4ba641c3829608d41a585c900025b9c0e18bad1766027c37041c3846a1d4c1e094f312e22354308802d10361bf435c81c282972ee42e4800119920f8c04f86e117b503660a580d9178506fe0df8b21163e2c64012c3c1046a1d4c27d917b0a8e5bf4b7b80252eda223435d86ff0387196c12d41bfa6c2034a0ddc51303ca4a5447e41b3a60a063205ac16b016904fe05b80a31a1a0d64c558269104604fc44a896519ed06be217986c835b116452e40c981465bdc06441a9976e2f8c4ce8bd8834b16dc3f840e181c22402002c00509250106822903b1ed620cc3c980410c91068e1b38690834301642e693ff000216c49da95bd0f6e336a0ced5970e8d066e058843f01e900b601686c0833332bc2768ccc83132d7458c818781ba00ba0b8c30f1e2d05be53f976e82bf1824214415980a6061c007415781f612920a9c0f5087a016488f41499dbe10f481040ef88ae3d62073c43d087e446206fc3150ca1031e176800081170ea4000401f86b625c2000cc0b018e00040158c31185a007c00080df02ba022c2448c2481bf037c61780b7003e1b9400040df8d6e031a045c6b7003e0004045834b30e6165a045ca43003e10ac808954312ea25e406f80b6803f007c6178c2d000200ac521808b1729037e06f864d0ebe08cc1e08823103620843cd8855117e23ac23b941d0106175c31b8635279e17f436c88a504b620d434e840e803f00040158c31185a1d7c521801f2ea6207c41088cb117e30642fc967f0e5e13fc35f401f98320eac35b8a43185a08cc000802b27ea17e400f809b0c8a193c073977b12f622f4040834b119647344d88b2e803f290c616801f1535031e000807980561a2a000c1570002031c6158c0b046e4a2444c882502a601e461784fb14624c9480883990696313c0e580ef0e0901e603c8001146101e60a9801d02ae) (q (ReplayFast.packedGroup 6 0x1dc4380844100523f2418790aa801b3a54664839906960034249802b199a1d4400f864f0cc62314412953d01a50036006829504fa3a5406f8cc90032094c8d4839900960d2c000802904860a84a8f80670f821f243c3801f078e010c93a87e9103654f456c8a5302ca05a40b080dd01063f2c05382b6801b0a5413e8e9501be33241cc804b000200a400c825302ba0db41b3929b019a02ec064808d134a1d6400f864f001a447450388fb076e2b146248c9316a2203c636400d8c9e0d2c12185bb054254e4aac95bb001a324c5a880cb1929037e000802904a65844151961281b700a400c817681af00a400c81711dc503260158301259502ce014801901620c5c1858ed4815700a400c8edd061e3c4a050c01904a646a464480010052018c15189292b1643543bf85890ba23df2014c67700520444759407b832e58f450795b31352143203bc3bd285e150203ac02b0925016e2e080b08087193c03d402da7fe0074aa5402980521f5c014804306d20d9c05940298052010c14a827d00b6010c928802d0002017c18b97010155017e32887f522a612fc8b2405b805a00040148043052a09f4644834b0032094c19c8369235e4ed4345802b0bc208fc17a805f062e02ac02d82b300ea61dc8e1826f09cd016e644802d0032094c02d81f709264e54247841716c1017e07e86508053010c33b80c90032010c14a8001005a5a7c129831707ce3224077842b214601148dd87c1240200a492896b10a2201dc050967d2b9e15fc49589930292403a014c0431912094c14a90a3003200b4b4f804523761f0c3b887c50eda1f048ee8001062e0f9c077842b04fa0d2c00f832106760da48d7805f050a4ed4345863b1cce5a8401583410c9e162ca0b92dd005259d475b40c98fae068c1b480b2815700647e3901705463b6a02fc05f202d01fe00c812880bf3f1ca838eda8087017c00f802d00861f5c00c802d0396042c12980132146010c083866d11ca53248dd87c30ee21f1c40b87c90f0e0b3414d955f06e2098c08a800103720b6c138833d0156006c1fc8053001e01fc02886b709221b542c1938b19661d34327807b0baa1f9c93a82bb0ffa206c45c831b07aa5e4c1d7405f81921f5c00980c904a6006414c805f0a6204ba02fc0c904c60c84083801f025e46b40ae808d04a6042c851955f06e2000408a83c7005a0b6c00c94c9059a46ec14d87c70f86205c3b880d70622014c007807f00a25564a9c800d00be018416987eb24ea1e6c105881b01b61a2c4de86fb075e06f49a840db84861adc061858327161d742ee98370b1622a42a387f280ff01fc02940d784a6428c00c94c923761f0c3b887c7101202c407a969f2ab20efc02f82d30fce49d43fe881b06361af4bcf932f06c5032601680438002037c2b183170c1a447a016c043005a1f5a060d80d03a500b6016836906ce010c059c3f9025d00b6016872681131484064407f887e0562016c013005901be86c913901123e2a016c0430d6e00040858107022a0e6416d801904a60a64131955f0fae0e141b8832109220b0c00f83b5005a10ac097815d2e02094c8518019299246ec3e187710f8e20243e487870f8247ec03795392ab2001c03f85830c9e01ec07f87e706c6598a03fd18d2dde43a2016c2530216428c00e807f025e5c040ae80c1199a0064a6491bb0f8247ec35b802d00df3b240378f4a805b3324a9c80ff005a325203fc25300320a6485194c923761f0490091fb01de0f9c495807f296251d44c98f0b27123c32021c11b00861a2a03fc0ef125651d4ad58f0c808701fc13e82b1052a19dcabc80190d6e0da436896b128ae49441c496e100420dc46a592a71c160f9cb8082c304a6006402290a323761f048fd83e7012e06ac021947521c24394784855321d101fe161807f016503163988ad680ff10acb808019031a01fc05b40b3aaf20ac433b960702361a2c1298019008a004c85191bb0f8247ec336805b031a19dc05984931ce6515c56083710c1a436489c94751f1502ce1f3933f296226b4b7080c50225025e00c8f9d1d920a8c7c1407f80fe014c7a281671db501fe940960c80df51d4784404b8b6200745104043a0324634865804311550066149800100320204059806f01be0c44a068307012e012c05e80d700fe43fc25b90fc81af025c09581070fed012e00080810166037c025940d0856094c27080ab2e0201fa055d55f16c21f5a037c0190896006404f80ab00de000400c8081016609fc00f82e315965004b0b80dd2526024cc6080b9b0da470c01740ab80de006430786b70586000404080b3060e10ac13f80932e0244347c396292151024ea91812a80df0b0c00c8081016600040098315085609fc0379701202e1af4809406fae023d9480b96291f8d00669de80b900324eac037407f8002020401b8311060e43e2037c0b9003205fc037810b04a601c403f82cd01ae012c04982191f4e0414156407f8562094c05c801900e2012c13f818302164a4c03f868b0b0e5c0437d80aa80ff02f404981830062012c040813300fe1a2c2c393ed01b600ac8a28a4d0fba57c427c802e815700040408037060e3e1c887811921a501c614b817f030601bc085801d254601c43eb80ab059a035c0bf81830062012c04982190f121d0408280e318a502ae01888fd03620ef200cc2930032) (ReplayFast.packedGroup 6 0xd2c1c1942f088201bc00c854080c700f4144827d00020ac42e680630e3a552cb3040638882012c0378067005600741db836f00da470c031406780961734033806900ed01be0068ef72082426c7de9097086a423a034c5cd09121d9c46d40678f7208540334063801a60947dd403d801a000402585cd25364d4c144803d0892067401593ff276a5cd495e87b7012900f602585cd25364d4c0ae828904fa10ac16182b12526018c0338717001a46a4025842b088201bc237803d00d23bd2037c5cd1bd501a60068ed109723bca01ec00d2072023c3bf8783106a1e3ca84908f1f6a412401e8f7480cf4a741de4063801a46a477c8fbf2086413c7bd9099048a018c05483df02ad016e025868b00565862028ccc9144a08145a84043801a00e631182f320ed00a6006805b20ed0066006802b00523ddc00c80b6805302dc00c800d20ee3eec0e080ae8033016c069978f015e08141d58a76801b0004006803900fe00a400c8253002619b40348051060e5c04886403980fe00340008043021600e400c80b10622014a01cc08b04a600a406380190be60a642dd80392b1e1f043e487c3106a1e1c3b8870100ce0c2c18391210c06260c9d340678072094c00c85f30532563c3e088350f921e1c2dd87c30ee21c043e3880900d2007c01480c700ce0c4435e816b2f3e441487d95390cba19eca47832106c5019e01490f121de260c25b93a721e5010e129800d003217cc14c85bb00fe000401482c32992547c3e4883100d2010c029830707de3c42021c001001a01fc2f9825300320a64034810b05865324a8f87c50eda1f244188791056216ec02183070032532412988a726a2436403785932271010e000800d00fe17cc1298019053201a403382c32992547c3e187710f921e1c00f81150732098c01480830d6e007446c85832716010c2e987e70ffa0c6c04b98c303761aa4645801b2ec9025e0149327220e4e2488840838002003403f85f304a6006414c806900ce0b0ca64951f0f9220c415885bb00524a4c04b8083065648ac13993a70142113c56b88e30a66006c3c287bb307e074c45380d32e8a442c1ad8936814300042f9806900525a14993815d031d020ea47844f17dd01a6014801904a610ac99380e080cf000400680a104a600642f9829900fe0114a8f87c30ee21f243c387c1106a020c01483990b76007c073818d00ce02d43809539011e01a402e9327291e14cc4c1832109124b7c58280ff1371028604180290032014c18a8ed4812f534c877407f800200a4009800d00fe4c1406c408b8052003c188830721fd01fe00680010052006403f8053060e0c549828ed480ff4c14129800d0032004c14c958f0f861dc43e487870f8220d401c85bb0002020c033870100fd020e183830f0ac501fe014800100d21104993406980523f9418a90f080cf00a487a8151001d003613e829500020034034807f00ce1d240594067800200a412980670e924172033c00101061d24033800080ff0b0c034c00d04fa0a540008029003201a403f80b106163c4478b82c91e3101fe000802900fe03d4185910d2712446a03fc0010106022c1519389000200a403f830b2151020e01480192d3e10f421f830b221101a6006827d052a006404180a7014201a4b808f490032322404180a12992094c85180010052090c8dd97010f82025c7888f4b1e063d147a396290a8a1adc7a080bb1e7e12d47a1944f274e14ac294868b09aa1c5c08e4069852a09f40068083014e01a46448083014202ac00c94c904a6428c0008029048646ec9c487c1012e4434864918b231a018cac5854502ba02ec8bb80c9274e519c09784d7018103268c083df0202174415890e88177477441a83db2a4a556cb6d85df2e720b84a074069852a09f40068083014e0284b808295001a09f404180a701420a8c0558001012e118413e8c892196029c863802921520a5412990a3003253248dd87c50eda1f243c887c123f612d4861944f00d202ec15890a4817751d430e978523ce1b7c1bd865d236902ae0559701230d02aeb8082a32189028621580a0814f07a438e80ec8143118424940838002020c05097010002028406d843901ad028601480190999020e04180010052028415093893161028601493892ed5020e000802904a6584407380de801b09f414a800d260a020a018c4e509f65c9a006c2c3052a09f400680830b9a32240148253006204bc2c78c8b250e4e52018cc890052094c1b6818100624e7c9da8de917da19cc10b83932729022e000802901160a8cc35408b805242f418590ac8107000401482532e6a440c059843f00cf0a8c0148067062e0b3a033c029011500369828e95009609f464480010052006400680d70142019c04180a701565c7475f830f1d8502ae3e0883511ee110405540a780520064770830f1e29020e01480191e35019e000827d001a028414a80db01ae006412991a91d2a00a403388ab0d6e020a050c02900323b9c769408380961734949956b00561a243dc8673042a571c47e4067803200a494d80cd01760324249400d9d2a09f414a800d01be012c033844105623224000802921aa020c1878165222e42bc07d80a08107006412991a900523fac7b4902720663f4480e80a90cde04042df89da80cf006412991a9000216ec150951f0f821f243e188350f0e)))) (q (q (ReplayFast.packedGroup 6 0xcc00a8369051200741de82b1008a1bdcc1585410031005614480290066005c01583bd056200343b3802b05de110c1fa8e770e823f8402585cd002a186c33b96313106382a019c00d0512001400b834b0d1600aca0b807b1f7500a60068289000a005c01486b70a1a3f047df801d001a14341448cc90b6e0b0c1de8ccd1eba0dc4068863525521f6c3b8827d0bfa17647d44029801a005c144800506de09f4190850d1da23f047df8fa92a0e16dc3e8876d0d161becb1d80d0800b003400b802902f606040028e9505de0f9c02a86d2800b0db4144834b002e3324000800500520104046868b0eb206040ae827d003e014401990a300722d0c1d38a53134e26ac64a85490de100e600680b10c46261481a4033801a112402b8de91686161c8db4029800a005c00080330052003414482ee80530a24006834b002e00040028033253609f41b3801f00a200e401482b325661e045a187ef2e6900a609180288073003400b9449007100ce74a800d00b211245b6801d00420682002c017000a00ca016c00d005900ce1b6800d00660a2417780330512005c00684430d1617341fa87170e2225249da87ab30d101162b0863d003100ce1b680332526003413e8289058600a403484c3098a421a020c02b193100ce1b6800d0002005c14480330d160e642e687170e224ed437a8fbb0246595a019c02b047a04ec345402180563a54a244019801a426c77b843f2141005e149805b04fa006400b804f051210ac000834b058637dc227804500ce1adc00e806b091e104c01082db008200ca010c00d2e6a4174010978c80d71b44027823b091203ac0068289021a2922033c00d008a428c215836f00f2123c219802d9dea421401688a680b7006400b804f047207ca020c00d160a26e42a7875f31560ea418c4033801a016a016c00d213a3bd40aa903e802f003400b844f085600b413e80410d6e00cc14481790a3a016e84e903f0e164212019c00d00821adc13e802d002e113c00c842b069600ac11d8767091250b4c0d846700ce045472d8dd11cee513cc2a935b242a5b0406a80330fae04dc02d80d3016e343413484b721321c2c81e406780020a24031c029024202da020c02d003206e41a5836f00f2123c0d38433008100b600c81fb03ca4a4c371401788824c14033801900c609f40168017003a545424785591cee012c34985cd08f61ec200bc28903ea00748f18e770096173436886cd002e01bc30f840b00d5019e031827d005a122401587670c563aca016c00d051210ac1b78321317601e424791c308de00b2031c01903f603343714041814602dc2e296fd13ca27845388d0719ee02b400f403d87520e6c528402da07e481c8464029801a428c8d48ed11f523f047df8f5d1f66055476c401980321d2400c806700c600a40158671007a04bc0838c7f089e0d9cc3d92510b464a7c0fb80bf005a0c2201ec019025e0064014802b0ce2019c01e806304fa05ec0fb83811c620034000801d08560a248518179276a0574015939524d2016c1f78041130a56c425b8ef2807b0064097806d0032041c63f806300ce05ec0c0836730f649449f485a303ee4a7c1c58425007a373a036c019025e018c033801905120db4036802b27362fb49da842b272a5f44a27929f10321152036c36d00c6113c1fd8067051200041a581f7003e0a6c7d1806d082612244f3808880db007c0698a6b040a33ba033c019025e0034031844f005200ac1cc8019022a00041a58bed00ce041438b831f0ffe1ff442a881f00e601b41db81b680db0db49da819306ce0fec1cc81b5194a5ab400f96a126c61c8c0ba8679029e32a40a08b5480cf018c014802b003200f41844063a60a006202dc00d1dde422484590371ee6420c82a908107be19bc080819e805b60fc0af402981da0066144827d0002018c00c802900560074016836f00b600ac00e836f05120d2c159800d01fa019c7dd405b80da5cd2016c029003246bc01682b30f0100b6014801900c600b4144800105660034bc6801d0df60114227842b276a4994093843700860c34163402980c60a2402d802880cf61dcb0c4029816e279c0144021801a011438584c51f510066031802d04fa00640158021047e0074015844f051200040338677028e0bd403b983f315d01de1c38d9c80cf01dcb9a4021801a46bc0318019005a0a2401092511491008694d92bd073a010a00cc063005a113c144834b00b607dc033801f003208fc03f836900420e34a2b407f828e38941b787692d42311464380a480cf0034031802d05120004bc6905d00b609f4033407786de01b6b2091c280cf00341a5804508561a2c35b80fd0e163ea2031c02d089e0a2413e8063003a1c7408d806706de590400e802b238601a6006959c80cf0ac4006801d235e4ed494d811b05125e04b5087230cf22922010c67706de5ac4b708d4b00424a9a031c05b07321a2c000834b001a021405b80af00e61fec320405ba6a61a2a01ed83f091d00b66fb800d0512018c22485cd007a09f400081f700ce00b4b9a8069003a016c1b740698b9a00b41c1868b1cee1d0465c86d101d21e32033c01f00961734033801d06de110400692152dbe4e6c22491a90be201a464b83030b6501a6006802b0df60a6c00f8b492d5e526c8e1909f1eee05bc84997170bc5019e00684490096) (q (ReplayFast.packedGroup 6 0x454016801d199a2db40588033006218dc04887f1130a231c02e806500761f9c01c989d291e1ff42f7945b2ed201ea016c023003a0e64014802326a604540028049252a1b0c289801f002e000400388fd05b63324327866d00c2098c3fc87fd24ea207c463932f14a500a600b802300020014003827f013200b470c801b005608f4c10809b0316144ca018b6d0d56010a00bc023000a001c00b8767047a1cc4087813b00e60a5c0354017803e008c003800102160014014808104fe0a5c04c8e19003a000c016801704b2010c063808d018628bc1e483130cee472c1a6804700b65b848ea81990e06224c9bb4017800a500c2968023000e0b0c158803f047234cc3898d3f03b204ec00b8c0e807f008c002852d003a386428988fd24a2001c9de8074805b008c00393ab00e100a60119353260a00960098076804701e400dc0070925000e03186390005005ea788072800b322414a8004800f004c003802516be001400e801b0516000400b811500aa00fc2278e5b19165e0c016841b11e204fa00bc02516be001c00d82bf055e000401f80570046078c145801d000a144cbfe94050b9e5e0c3a086af019e19d420c89670ece09dc00b81d500be0c4c17c40178856005c4e8802880af00fc00d82af004a2d7c011801d000a001cbfe9783019e19d494c87670706192c3fa83ca807f47fc00dc02516be008c00e8005000e006c289809d00ae045405e812f007e322c3a0858702625b2c9ca806903ce01b202bc01b16be0014012827f0046031c02b851f00e9015e00e9830807f112c00dc02516be00740028007053200fc6458e771cb609d48ec86a90322015c00d844f0a3a003a01fc00116be008c00280c70cee0a64012801d000e144c037804300122744a028eb3089e4bcc19f8b61291d0026a0a83a9074e2a62003c02502ba1adc5af842b000a008c28981e500fe4c14003828b057e0abc94a839504ee040c01480b101ea00fc00485d900fa4aac90192ae80fb45642ff8f8e8013430485b80091f01001e012807f260a2d7c00297fd0a26008c04f81950cda001c03e948f25de385caaf801b091501fe5af800504d900965af8005004a47f45af802511de01fa041c28b23fe00a203fcb5f004a001405b812f002d0036006844280f700349e84077801a0bba03ac00d149101ce0068caa80df0034939406d801a5fca035c00d2bf901a600685ec80cf00348314063801a41aa030c00d0639016e0068fc080a300347b7404f801a4182023c00d1f750116006906c80830034823403b801a40d201cc00d20e100ce006907c806300343114025804a008c0028259006200e414582af057e063494a8277003e000401d80330082509c0228b4d18f258fa022c00106a20d6c8ae963e808300045938351079100ce3ee8a4d0002063421582b5016200fc35e8033194900fe7c99153001245ba01dd2db076254aa01cc023000a0964012826d318a15a4136825909c22fb4156801b23c100ce1a680fe8063001432f402980a603d4895911f2d760692012c001000a008c09281cb001e06340148007055e098412f82bf004a00cc5f6863316921f3c0184033a52a00ac97b848907061d14a97973d0729001e0068125089e007c029815d08564184835906d0532428c831948f2e160244abb87070fe214c406e88330c9e197400380610092056c3c980f1026a4e0a014c005024a06ca012cf8901ea44ac004911e8047008c0028125004a09fc04f8029012610042cb4029800a008c0928025013e09fc2258597001a100433b828b095e2922012c023000a049413f809f1556007cb0b8081024a027c03c940101ba02e41714023857a00a41db800500460ac4161802b003a00cc00f803915560094b1391c28073003437d842b00a641b48238f6f048e186405480351162418c220812f001a014c832806507b63dbc01a800f0ac6011c08d905080670014014801d0002008c15882c300561bec1cc815d031a00cc06980af2e8a0d6c96a936e80670034215805320da411c7b782470c3200d405488b120c6110402b866120ca161c83383db00ca414408084a480530af4014402d8df2223a014c68b000a00b4227829925e60314a4786a9006600a4645812f03220ed400d962711e2003a014c00d006600140144033801a0014345800105860ac40168299089e523c354801f04c605e41cc842b031a4ad420e81bb029a04541de81df27a20dc43fc927500360034835906d208e3dbc83189f92ef200fa016c005260a00340d98029a4e602da012c2e3035e500200cc00d00a641ac00790650aa6419a00bc0250ac50056006800f0ac612e4833400585260a2400280170051001600b8493002a005c00283fd0ece50b4c0d8539199a46fc5328c8d0772331200ac00d002e0054020800500020a2413e8079003e006485194171dea421401d802c803300346648449127a308c66683a9003100560198017001a0a2400a4033807200140198041285a4c040f5801705120004a35827d00c50106002809b0073005c2494033800a0eec34540058512005c0028029801a0056a3582ee800b0054014801d000a005c2534029802e01d40008017000a0054144827d005200340c282ef0b9a067410a87b880530d2c664865516da2d0c015801f00a20e9c00cca53134e26ac64a96fb00210056002812f0052) (ReplayFast.packedGroup 5 0xabc15f82c10016308c5b6802719660042005cccd19923e2407a912b21ae42c400791ff0bee18d412385d90d6e447c00586650d1100460038cc9199a1d4400f800300020abc15e8c23075254bc64a89ab14a6269c29e86f0801f0a2c0298f8901ea42c48ff80350e16447a006cac12d0a007400a400980060a3400082af057e0af41458005000e003c015800d00a6004c00880870012009c4e84011805628bc013803d14c60e8c527400d801e00ac006800304c209dc00281ec801f0034001828d00020af41458005000e32cc00880530026003c658801700321f7c5728abd15c500661d389bd009a05f454b40179966021c00b96fb025a298200bc3a7137a013451686c71455003e00780119966003400f800304ee000415e8005000e2aac1718023143e2c3cb0b864f010e14145fb8ae5126a24e400896f707362b52006c003051a000415782bf057a0a2c0028007003a00343988015002e014c0098019010e006c5318a8301ee29f200cc0090032274200dc3a3075228bc527801984760bec97d4017803a005c00c835915a50066573834d1599005e00b8625051602c404380b6802f0ea4069401584ee1abc200400d803a0034007c007000a000c15e828d00260a2c02980b7010e06b4283800e80270a2c0a98052801b02dc009800500060af40008277051a003414580870271004e0018001057a0a2c0588313000a09dc146801f001a00740098933016e27c42838137104e0392009c00304ee0afc15e800511fe1aa41a3811f0801003600e828b001a0054058819b002616f200aca2f2eb60024189893307c9003600e828b001a0054517808700110056145801d001a02dc009c08702c618949528650801b02c41d48a2f2eb600241d685070311000e00b8005000e006c01580030002004cb428019000e000c664801b00563334002810b002e004cb4280450c6e18d416182b100a2010400680672a76012c00a4013800e000400d802b0006005c00284911582004c00cd889009d004e003800500361cc400b800309222b04664802b199a042c0228637002618d416182b100a2003402040138ece045c35b8067006e004c04094af00960062006c0a91db2555c41481b923f622ec1de4003800a001c0128013001a001400b801b00560094003802904fe004c04080030b9a07b2014c01309224ef401640258036005c0028007004a020414b800300e623bc3b3883a801b0a64014800c805b0a64a47800c8053012cc4e402385c62c3c50f8acb01ba585c5fb802e802f008c0028029002e1d9c11e8491022e4a54689866c802f00a400380171992007c32780230002042c0ae86c326a6))) (q (ReplayFast.packedGroup 3 0x2e001828b057a001400481cb04be007c130828d04ee000415782bf0582002c015801d011a3a540068011002a319c3ee864f0a0a329200ad52b02121f32008c003057a007414580050012072c00082af06b62d34007d295284d003600182bd05165a7a005c00305160af400280090396007c146827700020abc003800b070654bc007800d047a01e48e680210ece043c1f3400d811a0034bad400f86b60d345c68e19079100364998a2f16b200341d68cbd13822714378400d96ba250c49f86f080170a3414580592d3d00260018005000e0024006800b1962050a005c007000a000c15e800100120034130828d04ee) (q (ReplayFast.packedGroup 2 0xa34004815d0396002c006808316da003c5a1400d8016000c14582bd000a00240e5825f04c209dc15782bf0582001c008800d003a00545f74011847a0a2c36796b4801b000c15e828b000a00240e580070a96002e001828b057a001400481cb051a001c005801309260a2c11e8079239a00843b3810f1201) (ReplayFast.packedGroup 0 0x60abc16082bd05160014003800104ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36085 : (runProg 6 (evenMask 217) (s36085,get4 s36085 0) p36085).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [30] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h38 h42 h84 h86 h88 h90 h102 h104 h106 h108 h122
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36085 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7120,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4710 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1772,(R Z5526 u90 90),Z1772,Z1772⟩,⟨(R Z2673 u20 20),(R Z6274 u108 108),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z141,Z3739,Z7249,Z141⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4900 u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5672 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2958 113),Z6563,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4012 u72 72),Z7584,(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R (R Z5028 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u42 Z2257 42),(R (R Z5809 u38 38) u102 102),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3191,Z6768,Z3191,Z3191⟩⟩,⟨⟨Z603,(R Z4402 u90 90),Z7756,Z603⟩,⟨Z1470,Z5181,Z1470,Z1470⟩,⟨(R Z2503 u108 108),Z6070,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3352,Z6921,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3617,Z7149,(R u65 Z25 65)⟩,⟨(R u79 Z754 79),(R (R Z4754 u72 72) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R Z5547 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3773,Z7287,(R Z189 u72 72)⟩,⟨(R Z1044 u22 22),(R Z4960 u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2095,(R (R (R Z5721 u38 38) u96 96) u102 102),Z2095,Z2095⟩,⟨(R u63 Z3037 63),Z6658,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u42 Z475 42),Z4084,Z7634,(R u42 Z475 42)⟩,⟨Z1341,(R Z5100 u87 87),Z1341,Z1341⟩,⟨Z2328,Z5887,Z2328,Z2328⟩,⟨(R u63 Z3232 63),Z6820,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4492,(R Z7843 u108 108),(R u15 Z634 15)⟩,⟨Z1506,(R Z5437 u87 87),Z1506,Z1506⟩,⟨(R u113 Z2530 113),Z6123,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,Z7006,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7184,(R u1 Z42 1)⟩,⟨Z811,(R (R (R Z4815 u72 72) u90 90) u96 96),Z811,Z811⟩,⟨(R u104 Z1845 104),(R Z5583 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u86 Z2788 86),(R Z6473 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3830,Z7351,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1115 86) 88),Z4981,(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨(R u42 Z2147 42),(R (R Z5753 u38 38) u102 102),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3093 u58 58),Z6714,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4146 u96 96),Z7664,(R u15 Z524 15)⟩,⟨Z1388,(R Z5127 u96 96),Z1388,Z1388⟩,⟨(R u42 Z2354 42),Z5991,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3256 127),Z6840,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z688,(R Z4549 u96 96),Z688,Z688⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5465 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6159,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z7051,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3706,Z7227,(R u1 Z90 1)⟩,⟨(R u86 (R u84 Z903 84) 86),(R (R Z4857 u72 72) u96 96),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1912,(R (R (R Z5622 u38 38) u102 102) u120 120),Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z6518,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),Z3880,Z7444,(R u15 Z317 15)⟩,⟨Z1239,(R Z5008 u96 96),Z1239,Z1239⟩,⟨(R Z2240 u108 108),Z5781,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3136 63),Z6742,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z574,(R Z4365 u87 87),(R Z7707 u108 108),Z574⟩,⟨(R Z1418 u20 20),(R Z5147 u96 96),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6031,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3274 63),Z6889,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z712,(R (R Z4605 u38 38) u102 102),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5499 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2621 113),(R Z6214 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,Z7096,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3585,Z7125,(R u1 Z9 1)⟩,⟨(R u15 Z739 15),Z4720,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R (R Z5532 u90 90) u96 96),Z1786,Z1786⟩,⟨Z2687,Z6287,Z2687,Z2687⟩⟩,⟨⟨(R Z162 u20 20),Z3749,Z7254,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1007 84) 88),Z4908,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2061 104),(R Z5695 u120 120),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u122 (R Z3013 u90 90) 122),Z6579,(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4030 u72 72),(R Z7592 u108 108),(R u65 Z441 65)⟩,⟨Z1291,Z5046,Z1291,Z1291⟩,⟨Z2261,(R (R Z5813 u38 38) u102 102),Z2261,Z2261⟩,⟨(R Z3200 u58 58),Z6783,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4411 u90 90) u120 120),(R Z7761 u108 108),(R Z613 u108 108)⟩,⟨Z1480,Z5188,Z1480,Z1480⟩,⟨(R u49 Z2512 49),(R Z6082 u108 108),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3359,Z6971,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,Z7161,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4764 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7322,(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),(R Z4965 u87 87),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,(R Z5728 u96 96),Z2125,Z2125⟩,⟨(R u127 Z3051 127),Z6667,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z496,(R (R Z4088 u38 38) u102 102),Z7640,Z496⟩,⟨Z1351,(R (R Z5104 u90 90) u96 96),Z1351,Z1351⟩,⟨Z2338,Z5958,Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z6825,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4514 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1513,(R (R Z5443 u87 87) u96 96),Z1513,Z1513⟩,⟨(R u113 Z2534 113),Z6131,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3439,Z7037,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,Z7193,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4825 u72 72) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1856 104),(R Z5598 u96 96),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2808 63),Z6478,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z249,Z3858,Z7359,Z249⟩,⟨(R u86 Z1119 86),(R Z4988 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R (R Z5758 u38 38) u102 102) u120 120),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R Z3097 u58 58),Z6721,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4154 u38 38) u102 102),(R Z7679 u108 108),(R u79 Z539 79)⟩,⟨Z1393,Z5134,Z1393,Z1393⟩,⟨(R u42 Z2361 42),Z5999,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3261 127),Z6845,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z692,Z4559,Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5475 u38 38) u87 87) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6174,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3495,Z7059,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3715,(R Z7233 u108 108),(R u1 Z102 1)⟩,⟨Z936,(R Z4866 u72 72),Z936,Z936⟩,⟨(R Z1920 u102 102),(R Z5650 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2927 49),Z6535,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3884,Z7450,(R (R Z349 u72 72) u87 87)⟩,⟨Z1254,(R (R Z5012 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u42 Z2245 42),(R (R Z5790 u38 38) u102 102),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3152 127),Z6746,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z583,(R Z4374 u90 90),Z7721,Z583⟩,⟨(R u84 Z1429 84),Z5153,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6039,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6898,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z716,(R (R (R Z4609 u38 38) u102 102) u120 120),Z716,Z716⟩,⟨Z1712,(R Z5508 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6222,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3540,(R Z7102 u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,Z7131,(R u1 Z16 1)⟩,⟨(R u79 Z744 79),(R (R Z4736 u72 72) u87 87),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z5538 u90 90) u96 96),Z1791,Z1791⟩,⟨(R Z2694 u120 120),Z6311,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R Z167 u20 20),Z3760,Z7262,(R Z167 u20 20)⟩,⟨(R u84 Z1012 84),(R (R Z4912 u38 38) u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z5711 u96 96),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u122 (R (R Z3017 u90 90) u106 106) 122),Z6590,(R u122 (R (R Z3017 u90 90) u106 106) 122),(R u122 (R (R Z3017 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4046 u72 72),(R Z7600 u108 108),(R u65 Z450 65)⟩,⟨Z1299,Z5053,Z1299,Z1299⟩,⟨Z2300,Z5853,Z2300,Z2300⟩,⟨(R u122 Z3210 122),Z6808,(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4419 u90 90),(R Z7782 u108 108),(R Z617 u108 108)⟩,⟨Z1495,(R (R Z5419 u87 87) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2521 49),Z6090,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,Z6986,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7167,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1822,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1822,Z1822⟩,⟨Z2750,Z6438,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3813,Z7332,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4969 u90 90),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2134 u106 106),(R Z5743 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3062 127),(R Z6679 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4108,Z7646,(R (R Z509 u90 90) u106 106)⟩,⟨Z1362,(R Z5111 u90 90),Z1362,Z1362⟩,⟨Z2343,Z5966,Z2343,Z2343⟩,⟨(R u63 Z3244 63),Z6830,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1525 u22 22),(R (R Z5456 u87 87) u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2538 113),Z6139,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,Z7042,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3683,Z7215,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4848 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R (R Z5605 u96 96) u120 120),Z1871,Z1871⟩,⟨(R u63 Z2824 63),Z6487,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3863,(R Z7389 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨Z1142,(R (R Z4993 u38 38) u102 102),Z1142,Z1142⟩,⟨Z2212,Z5763,Z2212,Z2212⟩,⟨(R u122 Z3110 122),Z6731,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4174,Z7691,(R u79 Z550 79)⟩,⟨Z1398,(R Z5138 u96 96),Z1398,Z1398⟩,⟨Z2377,(R Z6011 u108 108),Z2377,Z2377⟩,⟨(R u63 Z3266 63),(R Z6858 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z702,Z4576,Z702,Z702⟩,⟨Z1629,(R (R (R Z5479 u38 38) u87 87) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2577 113),Z6194,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3501,Z7065,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,Z7239,(R u65 Z117 65)⟩,⟨(R u84 Z951 84),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1989,(R Z5657 u96 96),Z1989,Z1989⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6547,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z3939 u38 38) u102 102),Z7569,(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,Z5017,Z1260,Z1260⟩,⟨Z2249,(R (R Z5794 u38 38) u102 102),Z2249,Z2249⟩,⟨(R u127 Z3163 127),Z6755,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z588,(R Z4382 u90 90),Z7727,Z588⟩,⟨Z1447,(R (R Z5159 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6054,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z6906,Z3320,Z3320⟩⟩,⟨⟨Z720,Z4678,Z720,Z720⟩,⟨Z1754,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1754,Z1754⟩,⟨Z2645,Z6242,Z2645,Z2645⟩,⟨Z3555,Z7109,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7135,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R (R (R Z4742 u38 38) u72 72) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1799,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2707 49),(R Z6330 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u84 Z181 84),Z3764,Z7280,(R u84 Z181 84)⟩,⟨(R u84 Z1020 84),Z4920,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u42 Z2086 42),(R Z5716 u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z3024 63),Z6618,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z465,(R Z4068 u90 90),(R Z7623 u108 108),Z465⟩,⟨(R Z1310 u58 58),(R (R Z5091 u87 87) u96 96),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2318,(R Z5860 u120 120),Z2318,Z2318⟩,⟨(R u122 Z3220 122),Z6815,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4458 u120 120),(R Z7809 u108 108),(R u15 Z621 15)⟩,⟨Z1500,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1500,Z1500⟩,⟨(R u113 Z2526 113),Z6103,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z6996 u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7179,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),(R (R Z4811 u72 72) u87 87),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1832,(R (R Z5574 u90 90) u120 120),Z1832,Z1832⟩,⟨(R (R Z2776 u22 22) u38 38),Z6455,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3826,Z7344,(R u65 Z227 65)⟩,⟨(R u86 Z1111 86),(R (R Z4976 u90 90) u120 120),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u42 Z2140 42),(R Z5749 u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3079,Z6691,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z513 15),Z4115,Z7650,(R u15 Z513 15)⟩,⟨Z1370,(R Z5116 u96 96),Z1370,Z1370⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨(R u127 Z3250 127),Z6835,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z671,(R Z4534 u96 96),Z671,Z671⟩,⟨Z1536,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1536,Z1536⟩,⟨(R u49 Z2544 49),(R Z6150 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,Z7047,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3697,(R Z7222 u108 108),(R u65 Z71 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R Z4853 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1894 u38 38),Z5613,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6503,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3873,Z7424,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1154 u24 24),(R Z5002 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,Z5775,Z2235,Z2235⟩,⟨(R u63 Z3125 63),Z6737,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4334 u38 38) u87 87) u102 102),Z7695,(R u79 Z557 79)⟩,⟨Z1406,(R Z5143 u96 96),Z1406,Z1406⟩,⟨(R (R Z2395 u102 102) u106 106),Z6019,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R Z6876 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z707,(R (R Z4591 u38 38) u102 102),Z707,Z707⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5495 u87 87),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z6202,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7072,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,Z7244,(R u65 Z128 65)⟩,⟨(R u84 Z998 84),(R Z4890 u72 72),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z2004 104),(R Z5662 u96 96),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2952 113),Z6555,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3995 u72 72) u90 90),Z7578,(R u1 Z414 1)⟩,⟨Z1280,(R (R Z5024 u38 38) u102 102),Z1280,Z1280⟩,⟨(R u42 Z2253 42),(R (R (R Z5804 u38 38) u102 102) u120 120),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3175,Z6761,Z3175,Z3175⟩⟩,⟨⟨Z593,(R (R (R Z4387 u38 38) u90 90) u102 102),Z7739,Z593⟩,⟨Z1456,(R (R Z5163 u38 38) u102 102),Z1456,Z1456⟩,⟨(R Z2478 u40 40),Z6062,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3326,Z6913,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4688,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5520 u90 90),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2664,Z6255,Z2664,Z2664⟩,⟨Z3563,Z7115,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,Z7122,(R u1 Z4 1)⟩,⟨(R u15 Z734 15),(R Z4712 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1773,(R Z5528 u90 90),Z1773,Z1773⟩,⟨Z2681,Z6278,Z2681,Z2681⟩⟩,⟨⟨Z146,Z3742,Z7251,Z146⟩,⟨(R u84 Z1004 84),(R (R Z4902 u72 72) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2013 104),(R (R Z5674 u38 38) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u122 Z2992 122),Z6570,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4014 u38 38) u72 72) u102 102),Z7585,(R u65 Z434 65)⟩,⟨Z1287,Z5043,Z1287,Z1287⟩,⟨(R u42 Z2258 42),(R (R Z5810 u38 38) u102 102),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3197,Z6769,Z3197,Z3197⟩⟩,⟨⟨Z605,(R Z4406 u90 90),Z7757,Z605⟩,⟨Z1471,Z5183,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6071,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3353,Z6922,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3618,(R Z7158 u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R (R Z4757 u72 72) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,(R Z5550 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6411,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z194,Z3774,Z7290,Z194⟩,⟨(R Z1046 u22 22),(R Z4962 u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2099,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2099,Z2099⟩,⟨(R u127 Z3045 127),Z6659,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4085 u38 38) u102 102),Z7637,(R u42 Z478 42)⟩,⟨Z1343,(R Z5101 u87 87),Z1343,Z1343⟩,⟨Z2329,Z5915,Z2329,Z2329⟩,⟨(R u63 Z3233 63),Z6821,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z643,Z4498,(R Z7846 u108 108),Z643⟩,⟨Z1507,(R Z5439 u87 87),Z1507,Z1507⟩,⟨(R u113 Z2531 113),Z6126,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3432,(R Z7027 u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7185,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1847,(R (R Z5585 u90 90) u120 120),Z1847,Z1847⟩,⟨(R u86 Z2797 86),(R Z6474 u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3831,Z7356,(R u65 Z239 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z4982 u38 38) u102 102),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2149 42),(R (R Z5755 u38 38) u102 102),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z3094 u58 58),Z6718,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4147 u96 96),(R Z7673 u108 108),(R u15 Z525 15)⟩,⟨Z1389,Z5128,Z1389,Z1389⟩,⟨(R u42 Z2355 42),Z5994,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3257 127),Z6842,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z689,(R Z4550 u96 96),Z689,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5467 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2568 113),Z6162,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,Z7055,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7228,(R u1 Z91 1)⟩,⟨Z917,(R (R Z4858 u72 72) u96 96),Z917,Z917⟩,⟨Z1913,(R (R Z5623 u38 38) u102 102),Z1913,Z1913⟩,⟨(R (R Z2884 u24 24) u40 40),Z6522,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3881,Z7445,(R u15 Z320 15)⟩,⟨Z1241,(R (R Z5009 u96 96) u120 120),Z1241,Z1241⟩,⟨Z2241,Z5784,Z2241,Z2241⟩,⟨(R u63 Z3137 63),(R Z6743 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z579,(R Z4367 u87 87),Z7709,Z579⟩,⟨(R Z1419 u20 20),(R (R Z5148 u38 38) u102 102),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6034,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z6890,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z713,(R (R Z4606 u38 38) u102 102),Z713,Z713⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5504 u87 87),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2622 113),(R Z6215 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,Z7097,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3587,Z7126,(R u1 Z10 1)⟩,⟨(R u15 Z741 15),(R Z4722 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z1787,Z1787⟩,⟨(R u84 Z2688 84),Z6298,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z163,Z3756,Z7255,Z163⟩,⟨(R u88 (R u84 Z1008 84) 88),Z4909,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5704,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u122 (R (R Z3014 u90 90) u106 106) 122),(R Z6582 u108 108),(R u122 (R (R Z3014 u90 90) u106 106) 122),(R u122 (R (R Z3014 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4034 u72 72),Z7593,(R u65 Z446 65)⟩,⟨Z1293,Z5047,Z1293,Z1293⟩,⟨Z2262,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2262,Z2262⟩,⟨Z3201,Z6785,Z3201,Z3201⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4412 u90 90) u120 120),Z7763,(R Z614 u108 108)⟩,⟨Z1490,Z5189,Z1490,Z1490⟩,⟨(R u49 Z2514 49),(R Z6083 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,Z6972,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R Z7163 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R (R Z4765 u72 72) u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1818,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6430 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3800,Z7323,(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),(R Z4966 u90 90),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2130 u106 106),(R Z5739 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3056 127),(R Z6674 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4098,Z7641,(R Z506 u90 90)⟩,⟨Z1355,(R Z5105 u90 90),Z1355,Z1355⟩,⟨Z2339,Z5959,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6826,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4515 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1516,(R (R (R Z5445 u38 38) u87 87) u102 102),Z1516,Z1516⟩,⟨(R u113 Z2535 113),Z6134,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3445,Z7038,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,Z7194,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4827 u72 72) u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1857 104),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2811 63),Z6479,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z258,Z3860,Z7360,Z258⟩,⟨(R u86 Z1122 86),Z4989,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z5759 u38 38) u102 102),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u122 Z3099 122),(R Z6726 u108 108),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4155 u38 38) u102 102),(R Z7680 u108 108),(R u79 Z543 79)⟩,⟨Z1394,(R Z5135 u120 120),Z1394,Z1394⟩,⟨Z2364,Z6006,Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z6846,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z693,Z4568,Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5476 u38 38) u87 87) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2573 113),Z6182,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3496,Z7062,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,Z7235,(R u1 Z104 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4868 u38 38) u72 72) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u102 102),Z5652,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2929 49),Z6538,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3885,(R Z7480 u108 108),Z354⟩,⟨Z1256,Z5013,Z1256,Z1256⟩,⟨(R u42 Z2246 42),(R (R Z5791 u38 38) u102 102),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3153 127),Z6752,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z585,(R Z4375 u90 90),(R Z7723 u108 108),Z585⟩,⟨Z1430,Z5155,Z1430,Z1430⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6042,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3317,Z6901,Z3317,Z3317⟩⟩,⟨⟨Z717,(R (R (R Z4610 u38 38) u102 102) u120 120),Z717,Z717⟩,⟨(R u42 Z1726 42),(R Z5509 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u113 Z2634 113),Z6226,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3542,Z7104,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3598,(R Z7132 u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z745 79),(R (R Z4737 u72 72) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1796,Z1796⟩,⟨Z2700,Z6314,Z2700,Z2700⟩⟩,⟨⟨(R u84 Z175 84),Z3761,(R Z7267 u108 108),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4917,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R Z5712 u96 96),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u72 72) u102 102) 104) u120 120)⟩,⟨Z3018,Z6591,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z452 65),(R Z4065 u90 90),Z7602,(R u65 Z452 65)⟩,⟨Z1300,(R Z5054 u120 120),Z1300,Z1300⟩,⟨Z2303,(R Z5857 u120 120),Z2303,Z2303⟩,⟨(R u122 Z3214 122),Z6809,(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨Z618,Z4432,(R Z7787 u108 108),Z618⟩,⟨Z1496,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1496,Z1496⟩,⟨(R u49 Z2522 49),Z6091,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,(R Z6987 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7170,Z35⟩,⟨(R u15 Z766 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1826,(R Z5562 u90 90),Z1826,Z1826⟩,⟨Z2753,Z6450,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3816,Z7333,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z4970 u38 38) u90 90) u102 102),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2135,(R Z5746 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3063 127),(R Z6682 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4110 u120 120),(R Z7647 u108 108),(R (R Z510 u90 90) u106 106)⟩,⟨Z1364,(R (R Z5112 u90 90) u120 120),Z1364,Z1364⟩,⟨Z2344,Z5970,Z2344,Z2344⟩,⟨(R u63 Z3247 63),Z6831,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1526 u22 22),(R (R Z5458 u87 87) u96 96),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2540 113),Z6146,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7043,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7216,(R u65 Z68 65)⟩,⟨Z864,(R (R Z4849 u72 72) u96 96),Z864,Z864⟩,⟨Z1885,(R Z5606 u96 96),Z1885,Z1885⟩,⟨(R u63 Z2826 63),Z6494,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3864,Z7413,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1150 u24 24),(R Z4999 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2214,Z5764,Z2214,Z2214⟩,⟨(R u122 Z3112 122),Z6732,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R Z7692 u108 108),(R u79 Z551 79)⟩,⟨Z1400,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1400,Z1400⟩,⟨Z2378,Z6014,Z2378,Z2378⟩,⟨(R u63 Z3267 63),(R Z6869 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z703,(R Z4580 u120 120),Z703,Z703⟩,⟨(R Z1630 u24 24),(R (R (R Z5480 u38 38) u87 87) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,Z6195,Z2594,Z2594⟩,⟨Z3503,Z7066,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,Z7240,(R u65 Z118 65)⟩,⟨(R u84 Z952 84),(R (R (R (R Z4873 u38 38) u72 72) u102 102) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1990,(R Z5659 u96 96),Z1990,Z1990⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6550 u108 108),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3943,Z7572,(R (R Z378 u24 24) u40 40)⟩,⟨Z1261,Z5019,Z1261,Z1261⟩,⟨Z2250,(R (R Z5795 u38 38) u102 102),Z2250,Z2250⟩,⟨(R u127 Z3164 127),Z6758,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z589,(R Z4384 u90 90),Z7730,Z589⟩,⟨Z1452,(R (R Z5160 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2454,Z6055,Z2454,Z2454⟩,⟨Z3321,Z6907,Z3321,Z3321⟩⟩,⟨⟨Z721,Z4680,Z721,Z721⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5517 u90 90),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2647,Z6246,Z2647,Z2647⟩,⟨Z3557,Z7112,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R Z7140 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R Z4747 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1800,(R Z5543 u90 90),Z1800,Z1800⟩,⟨(R u49 Z2718 49),(R Z6331 u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z182,Z3765,(R Z7283 u108 108),Z182⟩,⟨Z1023,(R (R Z4952 u87 87) u90 90),Z1023,Z1023⟩,⟨(R u42 Z2087 42),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3025 63),Z6623,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4077 u96 96),(R Z7624 u108 108),(R u42 Z466 42)⟩,⟨(R Z1311 u58 58),(R (R (R Z5093 u38 38) u87 87) u102 102),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2319,Z5864,Z2319,Z2319⟩,⟨(R u122 Z3221 122),Z6816,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4470 u96 96),(R Z7834 u108 108),(R u15 Z622 15)⟩,⟨Z1501,(R (R Z5430 u87 87) u90 90),Z1501,Z1501⟩,⟨(R u113 Z2527 113),Z6106,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z6997,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7180,(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R (R Z4812 u72 72) u87 87),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1833,(R Z5577 u90 90),Z1833,Z1833⟩,⟨(R (R Z2777 u22 22) u38 38),Z6458,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3827,Z7347,(R u65 Z232 65)⟩,⟨(R u86 Z1112 86),(R Z4977 u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2141 42),(R (R Z5750 u96 96) u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3080,Z6695,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z517 15),(R Z4134 u90 90),(R Z7655 u108 108),(R u15 Z517 15)⟩,⟨Z1371,(R (R Z5118 u38 38) u102 102),Z1371,Z1371⟩,⟨(R u42 Z2349 42),Z5986,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3252 127),Z6836,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,(R Z4538 u96 96),Z676,Z676⟩,⟨(R u86 Z1546 86),(R (R Z5462 u87 87) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2545 49),(R Z6151 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R Z7048 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z87,Z3699,Z7223,Z87⟩,⟨(R Z888 u20 20),(R (R Z4854 u72 72) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1896 u38 38),Z5615,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2860,Z6510,Z2860,Z2860⟩⟩,⟨⟨Z300,Z3874,(R Z7429 u108 108),Z300⟩,⟨Z1235,(R (R (R Z5003 u38 38) u96 96) u102 102),Z1235,Z1235⟩,⟨(R Z2236 u108 108),Z5777,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3126 63),Z6738,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z562,(R (R (R Z4335 u38 38) u87 87) u102 102),(R Z7700 u108 108),Z562⟩,⟨Z1407,(R Z5144 u96 96),Z1407,Z1407⟩,⟨(R (R Z2396 u102 102) u106 106),Z6022,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),Z6881,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,(R (R Z4600 u38 38) u102 102),Z708,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5496 u87 87) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2608 49),Z6203,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,Z7074,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,Z7245,(R u65 Z129 65)⟩,⟨(R u84 Z1000 84),(R Z4892 u72 72),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u104 Z2006 104),(R (R Z5663 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2953 113),Z6558,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3998 u72 72),Z7579,(R u1 Z415 1)⟩,⟨(R Z1282 u90 90),(R (R Z5025 u38 38) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2254 42),(R (R Z5805 u38 38) u102 102),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3177,Z6762,Z3177,Z3177⟩⟩,⟨⟨Z594,(R (R (R Z4388 u38 38) u90 90) u102 102),(R Z7743 u108 108),Z594⟩,⟨Z1464,(R (R Z5164 u38 38) u102 102),Z1464,Z1464⟩,⟨(R Z2479 u40 40),Z6063,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3327,Z6914,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5521 u90 90) u96 96),Z1765,Z1765⟩,⟨(R Z2670 u20 20),Z6258,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3564,Z7116,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3581,(R Z7123 u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z735 15),Z4714,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1774,(R (R Z5529 u90 90) u120 120),Z1774,Z1774⟩,⟨(R u84 Z2682 84),Z6282,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z152,Z3746,(R Z7252 u108 108),Z152⟩,⟨(R u84 Z1005 84),(R Z4906 u87 87),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2015,(R (R Z5676 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u122 Z3002 122),Z6571,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4016 u38 38) u72 72) u102 102),Z7586,(R u65 Z437 65)⟩,⟨Z1289,(R Z5044 u120 120),Z1289,Z1289⟩,⟨Z2259,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2259,Z2259⟩,⟨(R Z3198 u58 58),(R Z6774 u108 108),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z608,(R Z4408 u90 90),(R Z7759 u108 108),Z608⟩,⟨Z1478,Z5186,Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6078,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,Z6960,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,Z7159,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),(R Z4758 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,Z7297,(R u1 Z195 1)⟩,⟨(R Z1048 u22 22),(R (R Z4963 u87 87) u120 120),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,(R (R (R Z5723 u38 38) u96 96) u102 102),Z2109,Z2109⟩,⟨(R u127 Z3049 127),Z6662,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z480,(R (R Z4086 u38 38) u102 102),(R Z7638 u108 108),Z480⟩,⟨Z1349,(R Z5102 u90 90),Z1349,Z1349⟩,⟨Z2330,Z5954,Z2330,Z2330⟩,⟨(R u63 Z3234 63),Z6823,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4502 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z5441 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2532 113),Z6127,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R Z7028 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,Z7186,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4822 u72 72) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1850 104),(R Z5587 u96 96),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6475 u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z244,Z3832,(R Z7357 u108 108),Z244⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4985,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2151 42),(R (R Z5756 u38 38) u102 102),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R Z3095 u58 58),Z6719,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z529 15),Z4152,Z7674,(R u15 Z529 15)⟩,⟨Z1390,(R (R Z5129 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2358,Z5995,Z2358,Z2358⟩,⟨(R u127 Z3259 127),(R Z6843 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z690,(R Z4551 u96 96),Z690,Z690⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5469 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6163,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3491,Z7057,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7229,(R u1 Z92 1)⟩,⟨Z934,(R (R (R Z4859 u38 38) u72 72) u102 102),Z934,Z934⟩,⟨(R Z1918 u102 102),Z5641,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,Z6527,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z341 79),Z3882,Z7447,(R u79 Z341 79)⟩,⟨Z1242,(R Z5010 u96 96),Z1242,Z1242⟩,⟨(R u42 Z2243 42),Z5785,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3140 63),Z6744,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z580,(R Z4370 u90 90),(R Z7718 u108 108),Z580⟩,⟨(R Z1420 u20 20),Z5151,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6035,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z6891,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,(R (R Z4607 u38 38) u102 102),Z714,Z714⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5505 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2623 113),Z6218,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,Z7098,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,Z7128,(R u1 Z11 1)⟩,⟨(R u79 Z742 79),(R Z4724 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R (R Z5536 u90 90) u96 96),Z1788,Z1788⟩,⟨(R u84 Z2689 84),Z6302,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R Z164 u20 20),Z3758,(R Z7260 u108 108),(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4910 u96 96),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R (R Z5708 u38 38) u96 96) u102 102),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R (R Z3015 u90 90) u106 106) 122),(R Z6583 u108 108),(R u122 (R (R Z3015 u90 90) u106 106) 122),(R u122 (R (R Z3015 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4036 u72 72),Z7594,(R u65 Z447 65)⟩,⟨Z1294,(R Z5051 u120 120),Z1294,Z1294⟩,⟨Z2267,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2267,Z2267⟩,⟨(R u122 Z3208 122),(R Z6788 u108 108),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4417 u90 90),Z7766,(R Z615 u108 108)⟩,⟨Z1491,Z5192,Z1491,Z1491⟩,⟨(R u49 Z2515 49),Z6086,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,(R Z6977 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7164 u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R Z4766 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1820,(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),Z1820,Z1820⟩,⟨(R u113 Z2744 113),(R Z6431 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3810,(R Z7327 u108 108),(R u1 Z211 1)⟩,⟨(R Z1075 u87 87),(R Z4967 u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2131 u106 106),(R Z5741 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6675 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4100,Z7643,(R Z507 u106 106)⟩,⟨Z1356,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1356,Z1356⟩,⟨Z2340,Z5962,Z2340,Z2340⟩,⟨(R u63 Z3239 63),Z6827,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4516 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R (R Z5454 u87 87) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2536 113),Z6135,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,Z7040,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z7197 u108 108),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4836 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1863 104),(R Z5602 u96 96),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2814 63),Z6482,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3861,(R Z7365 u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1127 86),Z4990,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2189,(R (R Z5760 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u122 Z3101 122),Z6727,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4156 u38 38) u102 102),Z7685,(R u79 Z544 79)⟩,⟨Z1395,Z5136,Z1395,Z1395⟩,⟨(R u42 Z2367 42),Z6007,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3264,(R Z6851 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z694,Z4572,Z694,Z694⟩,⟨(R Z1627 u24 24),(R (R (R Z5477 u38 38) u87 87) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6186,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3498,(R Z7063 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,Z7236,(R u65 Z115 65)⟩,⟨(R Z940 u20 20),(R (R (R Z4870 u38 38) u72 72) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5653 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2930 49),Z6539,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z364,Z3886,Z7567,Z364⟩,⟨Z1257,Z5015,Z1257,Z1257⟩,⟨Z2247,(R (R Z5792 u38 38) u102 102),Z2247,Z2247⟩,⟨(R u127 Z3154 127),Z6753,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,(R (R Z4378 u90 90) u96 96),(R Z7724 u108 108),Z586⟩,⟨(R u84 Z1440 84),Z5156,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6043,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨Z718,(R (R (R Z4611 u38 38) u102 102) u120 120),Z718,Z718⟩,⟨(R u42 Z1727 42),(R (R Z5510 u90 90) u96 96),(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u113 Z2635 113),Z6227,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3543,Z7107,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3601,Z7133,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z4738 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,(R (R Z5540 u90 90) u96 96),Z1797,Z1797⟩,⟨(R u49 Z2705 49),Z6318,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z176,Z3762,(R Z7278 u108 108),Z176⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4918 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2083,(R Z5713 u96 96),Z2083,Z2083⟩,⟨(R u63 Z3019 63),(R Z6610 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z459,(R Z4066 u90 90),(R Z7618 u108 108),Z459⟩,⟨Z1302,(R (R Z5088 u87 87) u90 90),Z1302,Z1302⟩,⟨Z2304,Z5858,Z2304,Z2304⟩,⟨(R u122 Z3215 122),Z6812,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4434 u38 38) u102 102),(R Z7788 u108 108),(R u15 Z619 15)⟩,⟨Z1497,(R (R (R (R Z5422 u38 38) u87 87) u90 90) u102 102),Z1497,Z1497⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z6989,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7177,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),(R (R (R (R Z4804 u38 38) u72 72) u87 87) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1827,(R (R Z5563 u90 90) u120 120),Z1827,Z1827⟩,⟨Z2755,Z6453,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z225 65),Z3817,(R Z7338 u108 108),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4973 u90 90),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2137 42),(R (R Z5747 u96 96) u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3068,(R Z6683 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4113,Z7648,(R (R Z511 u90 90) u106 106)⟩,⟨Z1366,(R Z5114 u90 90),Z1366,Z1366⟩,⟨Z2345,Z5978,Z2345,Z2345⟩,⟨(R u127 Z3248 127),Z6833,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R (R Z5459 u87 87) u96 96),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2541,Z6147,Z2541,Z2541⟩,⟨Z3458,Z7044,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3686,Z7217,(R u65 Z69 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z1892 u38 38),(R Z5607 u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),Z6495,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3866,Z7420,(R u86 Z281 86)⟩,⟨(R Z1151 u24 24),Z5000,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2229,(R Z5765 u120 120),Z2229,Z2229⟩,⟨(R Z3122 u108 108),Z6735,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4178 u120 120),Z7693,(R u79 Z555 79)⟩,⟨Z1401,(R Z5140 u96 96),Z1401,Z1401⟩,⟨Z2384,Z6015,Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R Z6874 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z704,Z4584,Z704,Z704⟩,⟨(R Z1631 u24 24),(R Z5484 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),Z6198,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,Z7070,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,Z7242,(R u65 Z126 65)⟩,⟨(R Z969 u87 87),(R (R (R Z4874 u38 38) u72 72) u102 102),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2001 u40 40),(R (R Z5660 u96 96) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6551 u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3978 u72 72),(R Z7573 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1273,(R (R Z5021 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2251,(R (R Z5802 u38 38) u102 102),Z2251,Z2251⟩,⟨(R u127 Z3165 127),(R Z6759 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z590,(R (R (R Z4385 u38 38) u90 90) u102 102),(R Z7736 u108 108),Z590⟩,⟨Z1454,(R (R Z5161 u38 38) u102 102),Z1454,Z1454⟩,⟨(R Z2476 u40 40),Z6058,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3324,Z6908,Z3324,Z3324⟩⟩,⟨⟨Z722,(R Z4682 u120 120),Z722,Z722⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5518 u90 90) u120 120),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2652,Z6250,Z2652,Z2652⟩,⟨Z3559,(R Z7113 u108 108),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,Z7142,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R (R Z4748 u72 72) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z5545 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2719 49),Z6338,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3767,(R Z7284 u108 108),(R u84 Z183 84)⟩,⟨Z1037,(R (R Z4955 u87 87) u96 96),Z1037,Z1037⟩,⟨(R u42 Z2090 42),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u63 Z3030 63),(R Z6654 u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z471,(R Z4078 u96 96),Z7627,Z471⟩,⟨(R Z1313 u58 58),(R Z5098 u87 87),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2326,Z5865,Z2326,Z2326⟩,⟨(R u122 Z3222 122),Z6818,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z630 15),Z4476,(R Z7835 u108 108),(R u15 Z630 15)⟩,⟨Z1503,(R (R Z5432 u87 87) u96 96),Z1503,Z1503⟩,⟨(R u113 Z2528 113),Z6110,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z6998,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7182,(R u1 Z40 1)⟩,⟨(R u79 Z791 79),(R (R Z4813 u72 72) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1834,(R (R Z5578 u90 90) u120 120),Z1834,Z1834⟩,⟨(R (R Z2778 u22 22) u38 38),Z6462,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7348 u108 108),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4978 u90 90),(R u88 (R u86 Z1113 86) 88),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R u42 Z2143 42),(R (R Z5751 u96 96) u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3091,Z6702,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z518 15),Z4142,Z7657,(R u15 Z518 15)⟩,⟨Z1382,Z5121,Z1382,Z1382⟩,⟨Z2351,Z5987,Z2351,Z2351⟩,⟨(R u127 Z3253 127),Z6837,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z679,(R (R Z4542 u96 96) u120 120),Z679,Z679⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5463 u87 87) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2547 49),Z6155,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7049,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z7224,Z88⟩,⟨(R Z889 u22 22),(R (R Z4855 u72 72) u96 96),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1897,(R (R Z5617 u38 38) u102 102),Z1897,Z1897⟩,⟨Z2870,(R Z6514 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z308 15),Z3875,Z7431,(R u15 Z308 15)⟩,⟨Z1236,(R Z5006 u96 96),Z1236,Z1236⟩,⟨(R Z2237 u108 108),Z5778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3127 63),Z6739,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,(R (R (R Z4336 u38 38) u87 87) u102 102),Z7701,Z565⟩,⟨Z1410,(R (R Z5145 u96 96) u120 120),Z1410,Z1410⟩,⟨(R Z2397 u106 106),Z6023,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3272 63),Z6884,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z709,(R (R Z4602 u38 38) u102 102),Z709,Z709⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5497 u87 87),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),Z6210,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z7077 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7246,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4893 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2007 104),Z5668,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2955 113),Z6559,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4002 u72 72),Z7582,(R u1 Z420 1)⟩,⟨(R Z1283 u90 90),(R (R (R Z5026 u38 38) u102 102) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2255 42),(R (R Z5806 u38 38) u102 102),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3185,Z6766,Z3185,Z3185⟩⟩,⟨⟨Z599,(R Z4390 u90 90),(R Z7754 u108 108),Z599⟩,⟨Z1465,Z5179,Z1465,Z1465⟩,⟨(R u104 Z2494 104),Z6066,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3328,Z6915,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),(R Z4698 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1770,(R Z5522 u90 90),Z1770,Z1770⟩,⟨(R Z2671 u20 20),Z6262,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3566,Z7118,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3582,Z7124,(R u1 Z8 1)⟩,⟨(R u15 Z737 15),Z4716,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1783,(R Z5531 u90 90),Z1783,Z1783⟩,⟨(R u84 Z2683 84),Z6286,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z159,Z3747,Z7253,Z159⟩,⟨(R u84 Z1006 84),(R Z4907 u90 90),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2029,(R (R Z5679 u38 38) u102 102),Z2029,Z2029⟩,⟨(R u122 (R Z3012 u106 106) 122),Z6578,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4018 u72 72),Z7588,(R u65 Z440 65)⟩,⟨Z1290,Z5045,Z1290,Z1290⟩,⟨Z2260,(R (R Z5812 u38 38) u102 102),Z2260,Z2260⟩,⟨(R Z3199 u58 58),Z6781,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z612,(R (R Z4410 u90 90) u120 120),(R Z7760 u108 108),Z612⟩,⟨Z1479,(R Z5187 u120 120),Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6079,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6961,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,Z7160,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R (R (R Z4759 u38 38) u72 72) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6418,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,Z7321,(R u1 Z199 1)⟩,⟨(R u86 Z1057 86),(R Z4964 u87 87),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z6663,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R (R Z4087 u38 38) u102 102),Z7639,Z486⟩,⟨Z1350,(R Z5103 u90 90),Z1350,Z1350⟩,⟨Z2331,Z5955,Z2331,Z2331⟩,⟨(R u63 Z3235 63),(R Z6824 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4513 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,(R Z5442 u87 87),Z1512,Z1512⟩,⟨(R u113 Z2533 113),Z6130,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3437,Z7034,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7190,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4823 u72 72) u90 90) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1851 104),Z5596,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2806,(R Z6476 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z247,Z3854,Z7358,Z247⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4987,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2154 42),(R (R Z5757 u38 38) u102 102),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3096,Z6720,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4153 u38 38) u102 102),(R Z7678 u108 108),(R u15 Z531 15)⟩,⟨Z1392,Z5132,Z1392,Z1392⟩,⟨(R u42 Z2360 42),Z5998,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3260 127),Z6844,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z691,(R (R Z4554 u38 38) u102 102),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5473 u38 38) u87 87) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6170,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3493,Z7058,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,Z7232,(R u1 Z100 1)⟩,⟨Z935,(R Z4862 u72 72),Z935,Z935⟩,⟨(R Z1919 u102 102),Z5648,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2926 49),Z6534,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3883,(R Z7448 u108 108),(R u79 Z344 79)⟩,⟨Z1247,(R Z5011 u96 96),Z1247,Z1247⟩,⟨(R u42 Z2244 42),Z5788,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3151 127),Z6745,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z581,(R Z4371 u90 90),Z7720,Z581⟩,⟨(R u84 Z1428 84),Z5152,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6038,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3296 127),(R Z6896 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z715,(R (R Z4608 u38 38) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5507 u87 87) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6219,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3539,Z7101,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,Z7129,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4733 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z5537 u90 90) u96 96),Z1789,Z1789⟩,⟨(R u84 Z2693 84),Z6310,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R Z165 u20 20),Z3759,Z7261,(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),Z4911,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R Z5709 u96 96),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u120 120)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),Z6587,(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4038 u72 72) u120 120),Z7595,(R u65 Z449 65)⟩,⟨Z1296,Z5052,Z1296,Z1296⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u122 Z3209 122),Z6807,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4418 u90 90),(R Z7771 u108 108),(R Z616 u108 108)⟩,⟨Z1494,(R (R Z5418 u87 87) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2518 49),Z6087,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7165 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),(R Z4767 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1821,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6434,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3811,Z7329,(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z4968 u90 90) u96 96),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2133 u106 106),(R Z5742 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6678 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4106,Z7644,(R (R Z508 u90 90) u106 106)⟩,⟨Z1361,(R Z5109 u90 90),Z1361,Z1361⟩,⟨Z2342,Z5963,Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6829,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1524 u22 22),(R (R (R (R Z5455 u38 38) u87 87) u96 96) u102 102),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2537 113),Z6138,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,Z7041,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,Z7199,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4838 u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1868 u108 108),(R Z5604 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2815 63),Z6486,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3862,(R Z7383 u108 108),(R (R Z271 u22 22) u38 38)⟩,⟨Z1141,(R Z4991 u96 96),Z1141,Z1141⟩,⟨Z2191,Z5762,Z2191,Z2191⟩,⟨(R u122 Z3108 122),Z6728,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4168,Z7688,(R u79 Z545 79)⟩,⟨Z1397,Z5137,Z1397,Z1397⟩,⟨(R Z2372 u38 38),(R Z6010 u108 108),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3265 63),Z6853,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z695,Z4574,Z695,Z695⟩,⟨(R Z1628 u24 24),(R (R (R (R Z5478 u38 38) u87 87) u102 102) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6190,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3500,Z7064,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,Z7238,(R u65 Z116 65)⟩,⟨(R Z941 u20 20),(R (R (R Z4871 u38 38) u72 72) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1977,(R (R (R Z5654 u38 38) u96 96) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6546,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z3895 u72 72),Z7568,(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,Z5016,Z1259,Z1259⟩,⟨Z2248,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2248,Z2248⟩,⟨(R u127 Z3162 127),Z6754,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z587,(R (R Z4379 u90 90) u96 96),(R Z7725 u108 108),Z587⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5157 u38 38) u102 102),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6050,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨Z719,(R (R Z4616 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1735 u38 38),(R Z5511 u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),Z6234,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3553,Z7108,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,Z7134,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R (R Z4740 u72 72) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1798,(R (R Z5541 u90 90) u96 96),Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z6326,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3763,Z7279,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4919,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5715 u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3023 63),(R Z6611 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4067 u90 90),Z7620,(R u42 Z463 42)⟩,⟨Z1305,(R Z5089 u87 87),Z1305,Z1305⟩,⟨Z2314,Z5859,Z2314,Z2314⟩,⟨(R u122 Z3216 122),(R Z6813 u108 108),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4436 u38 38) u102 102),(R Z7789 u108 108),(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5427 u87 87) u90 90),Z1499,Z1499⟩,⟨(R u113 Z2525 113),Z6102,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,Z6992,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7178,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),(R (R Z4809 u72 72) u87 87),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1828,(R Z5573 u90 90),Z1828,Z1828⟩,⟨Z2764,Z6454,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z3823,Z7343,(R u65 Z226 65)⟩,⟨(R u86 Z1108 86),(R Z4975 u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u42 Z2138 42),(R Z5748 u96 96),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3071,Z6690,Z3071,Z3071⟩⟩,⟨⟨Z512,Z4114,Z7649,Z512⟩,⟨Z1369,Z5115,Z1369,Z1369⟩,⟨Z2347,Z5979,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R Z6834 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z669,(R Z4530 u96 96),Z669,Z669⟩,⟨(R u86 Z1535 86),(R (R Z5460 u87 87) u96 96),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2542 49),(R Z6149 u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z7045,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3688,Z7218,(R u65 Z70 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R Z4851 u72 72) u96 96),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1893 u38 38),(R (R Z5608 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),Z6499,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3868,Z7423,(R u86 Z290 86)⟩,⟨(R Z1153 u24 24),Z5001,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,Z5774,Z2230,Z2230⟩,⟨Z3124,Z6736,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),(R Z4332 u87 87),Z7694,(R u79 Z556 79)⟩,⟨Z1404,(R Z5142 u96 96),Z1404,Z1404⟩,⟨Z2390,Z6018,Z2390,Z2390⟩,⟨(R u63 Z3269 63),(R Z6875 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,(R (R Z4589 u38 38) u102 102),Z706,Z706⟩,⟨Z1659,(R Z5487 u87 87),Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z6199,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z7071,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,(R Z7243 u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5661 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6554,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨Z406,(R (R Z3994 u72 72) u90 90),Z7575,Z406⟩,⟨Z1274,(R (R Z5023 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2252,(R (R Z5803 u38 38) u102 102),Z2252,Z2252⟩,⟨(R u127 Z3166 127),Z6760,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z591,(R (R (R Z4386 u38 38) u90 90) u102 102),Z7738,Z591⟩,⟨Z1455,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1455,Z1455⟩,⟨Z2477,Z6059,Z2477,Z2477⟩,⟨Z3325,(R Z6912 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z723,Z4686,Z723,Z723⟩,⟨(R Z1762 u106 106),(R Z5519 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6254,Z2658,Z2658⟩,⟨Z3561,Z7114,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3616,(R Z7147 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4749 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1809,(R Z5546 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2727 113),Z6402,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3769,(R Z7285 u108 108),(R u84 Z187 84)⟩,⟨Z1038,(R (R (R Z4957 u38 38) u87 87) u102 102),Z1038,Z1038⟩,⟨(R u42 Z2093 42),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u63 Z3031 63),(R Z6655 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4079 u96 96),Z7633,(R u42 Z472 42)⟩,⟨(R Z1314 u58 58),(R (R Z5099 u87 87) u120 120),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2327,(R Z5869 u120 120),Z2327,Z2327⟩,⟨Z3227,Z6819,Z3227,Z3227⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4478 u38 38) u102 102),Z7837,(R u15 Z631 15)⟩,⟨Z1504,(R (R (R Z5434 u38 38) u87 87) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2529 113),Z6118,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7004 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7183 u108 108),(R u1 Z41 1)⟩,⟨(R (R Z810 u72 72) u96 96),(R (R Z4814 u72 72) u90 90),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z1838,(R (R Z5581 u90 90) u120 120),Z1838,Z1838⟩,⟨(R (R Z2779 u22 22) u38 38),Z6470,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3829,Z7350,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4980 u96 96),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨(R u42 Z2145 42),(R Z5752 u96 96),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3092 u58 58),Z6713,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4145 u96 96),(R Z7662 u108 108),(R u15 Z519 15)⟩,⟨Z1383,Z5126,Z1383,Z1383⟩,⟨Z2352,Z5990,Z2352,Z2352⟩,⟨(R u127 Z3254 127),Z6839,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z682,(R Z4546 u96 96),Z682,Z682⟩,⟨Z1553,(R (R (R Z5464 u38 38) u87 87) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2548 49),Z6158,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7050,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3703,Z7225,(R u1 Z89 1)⟩,⟨(R u86 (R u84 Z902 84) 86),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1911,(R (R Z5621 u38 38) u102 102),Z1911,Z1911⟩,⟨(R Z2881 u24 24),(R Z6515 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,Z7441,(R u15 Z309 15)⟩,⟨Z1238,(R Z5007 u96 96),Z1238,Z1238⟩,⟨(R Z2238 u108 108),Z5779,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3128 63),Z6740,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z573,(R Z4356 u87 87),Z7702,Z573⟩,⟨Z1413,(R Z5146 u96 96),Z1413,Z1413⟩,⟨(R (R Z2399 u102 102) u106 106),Z6030,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3273 63),Z6885,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z710,(R (R Z4604 u38 38) u102 102),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5498 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),Z6211,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,Z7079,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7248,Z139⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4899 u72 72),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2009 104),Z5671,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2956 113),Z6562,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4006 u72 72) u96 96),(R Z7583 u108 108),(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R (R Z5027 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u42 Z2256 42),(R (R Z5807 u38 38) u102 102),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3186,Z6767,Z3186,Z3186⟩⟩,⟨⟨Z602,(R Z4400 u90 90),Z7755,Z602⟩,⟨Z1467,(R Z5180 u120 120),Z1467,Z1467⟩,⟨(R u104 Z2495 104),Z6067,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),Z4706,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1771,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1771,Z1771⟩,⟨(R Z2672 u20 20),Z6270,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3569,Z7119,Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36085 ok36085)
