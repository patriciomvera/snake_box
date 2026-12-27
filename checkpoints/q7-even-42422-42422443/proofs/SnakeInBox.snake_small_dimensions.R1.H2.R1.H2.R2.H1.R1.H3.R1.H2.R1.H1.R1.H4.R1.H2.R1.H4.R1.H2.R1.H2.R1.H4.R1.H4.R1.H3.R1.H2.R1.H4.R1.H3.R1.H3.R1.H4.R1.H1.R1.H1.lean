import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s35481 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260741) (lf 990907375869984850) (lf 90117)) (node (lf 417827) (lf 107215269396544) (lf 9003056040948131495986) (lf 417827)) (node (lf 114912858300559) (lf 9150666020136072118318) (lf 114912858300559) (lf 114912858300559)) (node (lf 141303419314385) (lf 1044957719029415956) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13624270987) (lf 3441009) (lf 1044956066809085964) (lf 13624270987)) (node (lf 102816619585683) (lf 8855121781696298680336) (lf 127557308350568) (lf 102816619585683)) (node (lf 14430036119) (lf 9150449853951027707962) (lf 14430036119) (lf 14430036119)) (node (lf 16577781943) (lf 122607895986226) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004465157) (lf 878287699444989976) (lf 91262283989028) (lf 29139004465157)) (node (lf 12550824091) (lf 810731502253277208) (lf 12550824091) (lf 12550824091)) (node (lf 1585337444088922204) (lf 927853679867445324) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1007735) (lf 115462680338514) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 1135002774548742190) (lf 7748434242956652068902) (lf 14698111123)) (node (lf 98531217785703672605851654) (lf 7600923335263932383260) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161893) (lf 115461539823698) (lf 7584161893) (lf 7584161893)) (node (lf 3293461) (lf 120955406614564) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204363) (lf 3260747) (lf 1044916484389896204) (lf 1204363)) (node (lf 819750800901554310) (lf 10939531336) (lf 1044946176573243466) (lf 819750800901554310)) (node (lf 1080978823360118928) (lf 98962489540660) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880275) (lf 111057050353700) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 3506553) (lf 6567788569145960087572) (lf 3154239499)) (node (lf 12148170901) (lf 8043591143241168617488) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 1135012667535720512) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456441) (lf 13960208568) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910023) (lf 981891931351760920) (lf 127550328487972) (lf 1677910023)) (node (lf 16980123805) (lf 8855301930079440338968) (lf 16980123805) (lf 16980123805)) (node (lf 1876131) (lf 1117005965339394126) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1044956066809110620) (lf 2023663) (lf 2023663))) (node (node (lf 14832378013) (lf 1080962874132037667) (lf 9002920926362240368678) (lf 14832378013)) (node (lf 50033081294923) (lf 9150503880653881835548) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742795) (lf 105013292728332) (lf 7315742795) (lf 7315742795)) (node (lf 3490079) (lf 108860778528810) (lf 3490079) (lf 3490079)))) (node (node (node (lf 107762072748165) (lf 3359067) (lf 91266713174028) (lf 107762072748165)) (node (lf 61026049810471) (lf 1117005968225271886) (lf 909834884116725828) (lf 61026049810471)) (node (lf 14698569875) (lf 8855419039062914973748) (lf 14698569875) (lf 14698569875)) (node (lf 13724918087124272316468) (lf 860285396503117862) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1224996691971784716) (lf 89620667195420) (lf 8560090972305744085012) (lf 1224996691971784716)) (node (lf 101717107957911) (lf 9298023783451228373008) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 9150548936441364922432) (lf 68725987057755) (lf 68725987057755)) (node (lf 8389615675) (lf 945863686705791044) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261025489527685140) (lf 864776894657355804) (lf 127555697704996) (lf 1261025489527685140)) (node (lf 175930450911294) (lf 8043744270026546003992) (lf 175930450911294) (lf 175930450911294)) (node (lf 7852630117) (lf 9298276037806919712880) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 12349145100) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 981891933365026870) (lf 115461069619242) (lf 1564833)) (node (lf 8634004080183119200394) (lf 6715425586424339398702) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314408012) (lf 13959421964) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3359023) (lf 107764488667204) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 909834881834975244) (lf 13356032135)) (node (lf 1974417) (lf 136352529055840) (lf 9003056051943247773766) (lf 1974417)) (node (lf 1613973) (lf 9298023804341949300790) (lf 1613973) (lf 1613973)) (node (lf 2023543) (lf 105014501408806) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 864770297587589136) (lf 8560181044298291658772) (lf 5570453523)) (node (lf 136902151184567) (lf 7084252369413516525592) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766861) (lf 1117004865827602504) (lf 139103053766861) (lf 139103053766861)) (node (lf 70926889558125) (lf 990900776048754758) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 101715631349897) (lf 810743601377476654) (lf 134154378182692) (lf 101715631349897)) (node (lf 1613893) (lf 9150368772665060474908) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 122606687682598) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 891794099207192596) (lf 3326211) (lf 3326211))) (node (node (lf 2214797329) (lf 1116999922454822970) (lf 7453367409167124955186) (lf 2214797329)) (node (lf 121510062301387) (lf 9298023799943902789678) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 1004400583371014164) (lf 16040911055) (lf 16040911055)) (node (lf 3391803) (lf 909835985507401798) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 1044956068956667996) (lf 286739)) (node (lf 6778429477) (lf 1080971125838446656) (lf 945863686236028996) (lf 6778429477)) (node (lf 113813078204559) (lf 7084387492795500675124) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731804368) (lf 1099000914557960212) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 15944059559941) (lf 3539313) (lf 747678904554389524) (lf 15944059559941)) (node (lf 8929043885775664726162) (lf 7084252365015470014480) (lf 990907373990936658) (lf 8929043885775664726162)) (node (lf 16711868569) (lf 918836585008037946) (lf 16711868569) (lf 16711868569)) (node (lf 66528440393833) (lf 122609506598962) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182836929063844724740) (lf 878300893584719896) (lf 114360349671460) (lf 10182836929063844724740)) (node (lf 1126004372998078618) (lf 7084369463003828371480) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337444088922144) (lf 1080976068271931468) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974943) (lf 127557309030504) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 864790088797028387) (lf 9002812839971183280166) (lf 8043618171440365453450)) (node (lf 963883583311200390) (lf 8855301932278463594524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161865) (lf 120959097962588) (lf 7584161865) (lf 7584161865)) (node (lf 3424537) (lf 91268592255014) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3359055) (lf 12348325900) (lf 1597587)) (node (lf 8486322024707295297670) (lf 131952334995528) (lf 13960151148) (lf 8486322024707295297670)) (node (lf 1728595) (lf 7600977391653600460852) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 115455096930340) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3391869) (lf 7748380189865518874644) (lf 5301985295)) (node (lf 16443187381) (lf 9297969740255699828752) (lf 16443187381) (lf 16443187381)) (node (lf 138003542139035) (lf 918839883542921280) (lf 138003542139035) (lf 138003542139035)) (node (lf 141303956283577) (lf 127556168122472) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838659591) (lf 1116982327987077144) (lf 891810587452260388) (lf 5838659591)) (node (lf 1135012671697354908) (lf 963853888912949272) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892515) (lf 9298140915524447191126) (lf 1892515) (lf 1892515)) (node (lf 1958079) (lf 127556167499880) (lf 1958079) (lf 1958079))) (node (node (lf 270351) (lf 1135006073083625524) (lf 9002956955159259398182) (lf 270351)) (node (lf 99739700883462732043010058) (lf 8043744272225569259548) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943819) (lf 6375637004) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 120955406614570) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 101167015542796) (lf 2617434119)) (node (lf 11745419407) (lf 117658683703382) (lf 114362363510852) (lf 11745419407)) (node (lf 1728709) (lf 1116991671688233012) (lf 1728709) (lf 1728709)) (node (lf 16712114419) (lf 122607895887910) (lf 16712114419) (lf 16712114419))) (node (node (lf 114908697059465) (lf 13087014947) (lf 909828289731313684) (lf 114908697059465)) (node (lf 100617327796375) (lf 1134986279256653840) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 9150566950839874437184) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1004423676336767044) (lf 16980599027) (lf 16980599027))) (node (node (lf 153933775577110) (lf 89620667236380) (lf 990899676335603748) (lf 153933775577110)) (node (lf 17248559289) (lf 981868288093667352) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 127558314950719) (lf 7852564517) (lf 7852564517)) (node (lf 17249018097) (lf 13959757836) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564827) (lf 1080971125167358006) (lf 114362363183146) (lf 1564827)) (node (lf 51132458688581) (lf 7600869301964008489006) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211051) (lf 122610311200780) (lf 7584211051) (lf 7584211051)) (node (lf 3506479) (lf 115461070061650) (lf 3506479) (lf 3506479)))) (node (node (node (lf 684626317392527492) (lf 3260771) (lf 107759387836428) (lf 684626317392527492)) (node (lf 32439284441139) (lf 1117024662070427760) (lf 8117513259410799607882) (lf 32439284441139)) (node (lf 16443482261) (lf 918834385984782390) (lf 16443482261) (lf 16443482261)) (node (lf 8121147447) (lf 122607492284458) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 107212047974416) (lf 945870280889876500) (lf 14161191059)) (node (lf 136901614280857) (lf 8043483061248158040088) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832738461) (lf 1117005965339246664) (lf 14832738461) (lf 14832738461)) (node (lf 14020102025499227619420) (lf 108858899685446) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6789122479188201341064) (lf 878301994572759086) (lf 1044956066809085988) (lf 6789122479188201341064)) (node (lf 11953940561512599404548) (lf 7896017197248293535772) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 122607492988978) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 990873291009523732) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 918841539252813888) (lf 8560172053591711318066) (lf 6509830161)) (node (lf 990906280989769924) (lf 1135002771931070510) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1974385) (lf 882786897200971796) (lf 1974385) (lf 1974385)) (node (lf 3522875) (lf 108860778840134) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1099005861554978920) (lf 1138821)) (node (lf 3154436103) (lf 1135012667535654947) (lf 1098986073566904388) (lf 3154436103)) (node (lf 8781650092566125265038) (lf 7600923348458071916596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986896979) (lf 14965620772) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887797112474236461066) (lf 3309941) (lf 891794094777729044) (lf 9887797112474236461066)) (node (lf 29140480991253) (lf 9150287701274697891856) (lf 9003056064037875679324) (lf 29140480991253)) (node (lf 51133398278219) (lf 1080966172667281466) (lf 51133398278219) (lf 51133398278219)) (node (lf 1693423836756623476) (lf 1044957721042681906) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 99516339658901) (lf 107212584845336) (lf 91266713174052) (lf 99516339658901)) (node (lf 16980074677) (lf 7527109335172172431384) (lf 16980074677) (lf 16980074677)) (node (lf 942183) (lf 9298239989218691383372) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 134155385569396) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 107214463893556) (lf 945857087958302758) (lf 18143888187405)) (node (lf 57729259987013) (lf 981870486714122268) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 127558315212904) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391773) (lf 891803994811842598) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 120952453365772) (lf 2483134469)) (node (lf 19865075750) (lf 136352529055816) (lf 1044956072177893468) (lf 19865075750)) (node (lf 12470512453668972421186) (lf 8855355988668131672116) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306159669) (lf 127556167467044) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 11745222795) (lf 3539325) (lf 801722100888190996) (lf 11745222795)) (node (lf 1499191) (lf 864770298124697616) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 7896134310629814681664) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018089) (lf 134152767570015) (lf 17249018089) (lf 17249018089))) (node (node (lf 12282175639) (lf 1134990677303123992) (lf 97863783039012) (lf 12282175639)) (node (lf 516151) (lf 8043699234030272217112) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 9298239994716249522262) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 1099005867393450088) (lf 8658067577) (lf 8658067577))) (node (node (lf 188431) (lf 878307492667850806) (lf 101167015542826) (lf 188431)) (node (lf 129206509478091) (lf 8855419025868775440412) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722712141) (lf 105015306240012) (lf 62129722712141) (lf 62129722712141)) (node (lf 3457321) (lf 101167016247346) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3293533) (lf 108863999754252) (lf 9597689991)) (node (lf 1071961176664227982) (lf 1135024766928781398) (lf 990899677409542212) (lf 1071961176664227982)) (node (lf 16443482323) (lf 9298276004821570879540) (lf 16443482323) (lf 16443482323)) (node (lf 139104933028021) (lf 1004413778718703654) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14026940553) (lf 878285499884830736) (lf 101165002752020) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 7896134284241535614992) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718491165) (lf 1135012667535917120) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 107759388057668) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268893321) (lf 981891931620196380) (lf 114362497417252) (lf 10268893321)) (node (lf 565315) (lf 1116976278525444120) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 105013293678612) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 9127690252) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1135014320695902262) (lf 127557308317738) (lf 1826967)) (node (lf 51132458688525) (lf 864786790799114286) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449927727) (lf 7248535564) (lf 7449927727) (lf 7449927727)) (node (lf 3277107) (lf 134152767733876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 83572548509830) (lf 3178861) (lf 111057922768908) (lf 83572548509830)) (node (lf 32439284424723) (lf 6420151563962208682000) (lf 9003056054142271029322) (lf 32439284424723)) (node (lf 65426781003847) (lf 1116992771199860790) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 107758515421226) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 1098992668220751892) (lf 14161240211)) (node (lf 9150449853405433594008) (lf 6641611576436974796824) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1826911) (lf 119853210615880) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 945866978798223434) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959660571) (lf 107214061240366) (lf 1099005860212703268) (lf 3959660571)) (node (lf 1026932878448541828) (lf 9150395794262824747036) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 107761267105860) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 91268592222244) (lf 3375377) (lf 3375377))) (node (node (lf 12953329821) (lf 963877535526600768) (lf 9002902918560800620594) (lf 12953329821)) (node (lf 120960239378628) (lf 927837187193028654) (lf 120960239378628) (lf 120960239378628)) (node (lf 13577380161132323242088) (lf 1004413777510744084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3440961) (lf 1044946173352017994) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 101165002031116) (lf 1138823)) (node (lf 56628003266567) (lf 113262784528456) (lf 1044943977549987910) (lf 56628003266567)) (node (lf 132505178595473) (lf 8855301945472603127860) (lf 132505178595473) (lf 132505178595473)) (node (lf 7718199347) (lf 107764957872164) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 3408249) (lf 990873288056274964) (lf 1140973579)) (node (lf 1387172460461703188) (lf 9150368766067990708240) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 981890277923422272) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554793) (lf 107764488331332) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12147990677) (lf 927848735823216664) (lf 107756703268900) (lf 12147990677)) (node (lf 1581237) (lf 7600923333064909127704) (lf 1581237) (lf 1581237)) (node (lf 1892581) (lf 9298122896727891165262) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 1044950569250971730) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 963869287243235380) (lf 1098979475289178150) (lf 10478164982626875817996)) (node (lf 1477237857281687620) (lf 1134992876326420508) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136355080093924) (lf 134149546344511) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522845) (lf 91268592795686) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3342675) (lf 801731996492808204) (lf 4630814725)) (node (lf 10994736874783047434250) (lf 1117004868713644108) (lf 936857587298123844) (lf 10994736874783047434250)) (node (lf 14698602707) (lf 9150512901047276126260) (lf 14698602707) (lf 14698602707)) (node (lf 66528306044981) (lf 14966161444) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 13892968591) (lf 3441023) (lf 7231925398996240449556) (lf 13892968591)) (node (lf 11437512784544503578662) (lf 8043645186436697161744) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956933029609626) (lf 9298086860234290741312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1004413780731969604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 111063023042596) (lf 14429642887)) (node (lf 1564855) (lf 7896134288639582126104) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 9298239996915272777818) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 9127100428) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 918841538581725238) (lf 1098976173398310954) (lf 86441664369572614215221262)) (node (lf 129206375243915) (lf 1134992876326617116) (lf 129206375243915) (lf 129206375243915)) (node (lf 68726792429645) (lf 107758515421196) (lf 68726792429645) (lf 68726792429645)) (node (lf 3244331) (lf 990889783683940402) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 120958627840012) (lf 11208351879)) (node (lf 16174817455) (lf 1135026965952036954) (lf 990906280519106630) (lf 16174817455)) (node (lf 1810629) (lf 7896071254737473241142) (lf 1810629) (lf 1810629)) (node (lf 139104664461493) (lf 1004418176765280294) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422724115) (lf 878300893047848976) (lf 8117450179329202356244) (lf 3422724115)) (node (lf 106115288719541) (lf 1116971880478933008) (lf 106115288719541) (lf 106115288719541)) (node (lf 12839492374438441746460) (lf 927853678659469384) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16846119099) (lf 1004413780866187334) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805780629) (lf 1116999920441557020) (lf 115462680231972) (lf 10805780629)) (node (lf 1614019) (lf 6641611578635998052380) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 12818907172) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 81372987605012) (lf 3260675) (lf 3260675))) (node (node (lf 2214830105) (lf 102265520914490) (lf 1044936280565940274) (lf 2214830105)) (node (lf 59928551661581) (lf 8043645202929371578414) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 860278798225293332) (lf 16175194319) (lf 16175194319)) (node (lf 3424567) (lf 990899679288590404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885787659) (lf 3342701) (lf 134154378182668) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 7600743184681767469072) (lf 1098993771758911570) (lf 92487031319405306755432466)) (node (lf 12618104422856248672278) (lf 7527136375461634375738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 120952655151146) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496403) (lf 1080971122617221136) (lf 990873289130475540) (lf 15944596496403)) (node (lf 32439015923739) (lf 9297942723055982067736) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 136347495694408) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 1044957722653294666) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 107214061436974) (lf 114360349704230) (lf 10537361547)) (node (lf 47833655336967) (lf 7084387479601361141788) (lf 47833655336967) (lf 47833655336967)) (node (lf 7584161895) (lf 111063493312586) (lf 7584161895) (lf 7584161895)) (node (lf 3522833) (lf 107761266884644) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 981891934036115520) (lf 1098992670234017842) (lf 1335331)) (node (lf 12322920488879339945998) (lf 9150566940944269787182) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200706664) (lf 1004418175557320724) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3547567) (lf 120960238813276) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 1044950571398529106) (lf 155653)) (node (lf 1368227) (lf 1080969471201902627) (lf 1098976173398786098) (lf 1368227)) (node (lf 131405666967751) (lf 9298276001523035996206) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248952553) (lf 105013293449236) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624369291) (lf 3457393) (lf 120953527566348) (lf 13624369291)) (node (lf 133603213631667) (lf 9150269686876188377104) (lf 1099005866386817128) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 9298023806540972556346) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871))) (node (node (lf 83417800140907063963435012) (lf 783715955561054232) (lf 801731996492808228) (lf 83417800140907063963435012)) (node (lf 16845856947) (lf 8855247886883911794712) (lf 16845856947) (lf 16845856947)) (node (lf 1585320401457348640) (lf 963882476886474828) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1007727) (lf 122609641062482) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 819754099167117364) (lf 8117369124431514189862) (lf 12550627467)) (node (lf 98531217821732469624815622) (lf 7896071240443822080028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258185) (lf 115457848500306) (lf 7047258185) (lf 7047258185)) (node (lf 3326229) (lf 127552476479524) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335435) (lf 3293515) (lf 81371108376588) (lf 1335435)) (node (lf 1035927981531652258) (lf 6443040835) (lf 111063023321162) (lf 1035927981531652258)) (node (lf 1080978823360118928) (lf 1080962874132201524) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16577880243) (lf 122609103093796) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 3539321) (lf 828753600833699860) (lf 5301723147)) (node (lf 16443154611) (lf 810727104206766096) (lf 16443154611) (lf 16443154611)) (node (lf 138003542139091) (lf 7600977398250670227520) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130745) (lf 14966980792) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691192343) (lf 89620398997528) (lf 134148203560996) (lf 3691192343)) (node (lf 1482909) (lf 9150449835259330035736) (lf 1482909) (lf 1482909)) (node (lf 1925351) (lf 1135020364117311566) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 1044957723861254236) (lf 2023647) (lf 2023647))) (node (node (lf 14832345237) (lf 1080962877555081268) (lf 990906278371622950) (lf 14832345237)) (node (lf 58829979623499) (lf 9298077833243826683932) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742763) (lf 81370235961356) (lf 7315742763) (lf 7315742763)) (node (lf 3522847) (lf 111059801817130) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1098969576328445964) (lf 1105927)) (node (lf 61026049810447) (lf 1117005970372755534) (lf 945870284111102020) (lf 61026049810447)) (node (lf 133605092909203) (lf 9150566944242804670516) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936101522781798452) (lf 801731999512805414) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 149535729000462) (lf 107214597963811) (lf 801722104780570644) (lf 149535729000462)) (node (lf 135802102669491) (lf 79171280240656) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 9298122889031309770816) (lf 53332555816989) (lf 53332555816989)) (node (lf 8255332443) (lf 945863680263340100) (lf 8255332443) (lf 8255332443))) (node (node (lf 1261025489527685140) (lf 864780749122306076) (lf 12348915748) (lf 1261025489527685140)) (node (lf 1441222253865320480) (lf 963853889584152600) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693637) (lf 122605479125012) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 107761266884620) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826977) (lf 100066497658934) (lf 120958627840042) (lf 1826977)) (node (lf 8634058123378647646346) (lf 6862999539014284247086) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788191944845590604) (lf 115461539381260) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3408175) (lf 108864000294982) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7305658333200028598407) (lf 3162467) (lf 114362363183116) (lf 7305658333200028598407)) (node (lf 16174817425) (lf 138549404860512) (lf 990906280787542090) (lf 16174817425)) (node (lf 2007189) (lf 963870381587365942) (lf 2007189) (lf 2007189)) (node (lf 8121147507) (lf 122606687453222) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659219) (lf 864780748316999696) (lf 9002902902068126203924) (lf 10134659219)) (node (lf 136901614297241) (lf 702645109585575960) (lf 136901614297241) (lf 136901614297241)) (node (lf 121510733389981) (lf 1135019264605519944) (lf 121510733389981) (lf 121510733389981)) (node (lf 70926889558109) (lf 1004423676470984774) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10805780617) (lf 810743594935025710) (lf 990907372917112868) (lf 10805780617)) (node (lf 11953940561512800755778) (lf 7084360458003596869660) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16577798375) (lf 12818907178) (lf 16577798375) (lf 16577798375)) (node (lf 3408135) (lf 909808497716707348) (lf 3408135) (lf 3408135))) (node (node (lf 4362346521) (lf 105564055601216) (lf 936856486578520114) (lf 4362346521)) (node (lf 121509793849541) (lf 927837185985019950) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911023) (lf 101165002383380) (lf 16040911023) (lf 16040911023)) (node (lf 3440955) (lf 114362497957958) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 120955406745692) (lf 548883)) (node (lf 10773348927598900822020) (lf 1116998268757737507) (lf 990899682509815876) (lf 10773348927598900822020)) (node (lf 8781650092566125297862) (lf 8855274923874838855732) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1990771) (lf 105014500835364) (lf 1990771) (lf 1990771))) (node (node (lf 42333143965709) (lf 3178869) (lf 81366679322644) (lf 42333143965709)) (node (lf 8929061900174174208146) (lf 7526974222785304559632) (lf 9003002015344788996178) (lf 8929061900174174208146)) (node (lf 2039961) (lf 927843784262795322) (lf 2039961) (lf 2039961)) (node (lf 70926621122665) (lf 990889780932476978) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182836931262867980292) (lf 878301993096364056) (lf 945847186716147748) (lf 10182836931262867980292)) (node (lf 12953542837) (lf 819738699897421848) (lf 12953542837) (lf 12953542837)) (node (lf 843877) (lf 1117004865827766348) (lf 843877) (lf 843877)) (node (lf 909407) (lf 127558315802728) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 864790095440904244) (lf 882806693175001126) (lf 1286173)) (node (lf 1035941177349128326) (lf 9150449837458353291292) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 120955406639196) (lf 8121032777) (lf 8121032777)) (node (lf 3473689) (lf 801732002264268838) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 107756703219724) (lf 7158066364012550996100)) (node (lf 7046750245) (lf 131948912115779) (lf 134154378739828) (lf 7046750245)) (node (lf 63228026216531) (lf 7896125296833490157620) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 122609640030244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 3416479) (lf 8117315071340380995604) (lf 9731956875)) (node (lf 134702591025301) (lf 7084369458605781860368) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 8855355995265201438784) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114409) (lf 127558315606120) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838921751) (lf 1116999920173121560) (lf 114361155076132) (lf 5838921751)) (node (lf 1564735) (lf 981868287690866712) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1080981565830070358) (lf 1990891) (lf 1990891)) (node (lf 1827007) (lf 127550597431391) (lf 1827007) (lf 1827007))) (node (node (lf 778273) (lf 1135014320561684532) (lf 990883184735125542) (lf 778273)) (node (lf 99740291179273090748661770) (lf 963856088607408156) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 14965571596) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 127552476479530) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3539291) (lf 882803388063301644) (lf 4764917767)) (node (lf 16040452263) (lf 117660831187030) (lf 1098992671441977412) (lf 16040452263)) (node (lf 2007251) (lf 1135006070466150452) (lf 2007251) (lf 2007251)) (node (lf 16980549875) (lf 882810541465698342) (lf 16980549875) (lf 16980549875))) (node (node (lf 14026940559) (lf 136352529055779) (lf 114361558532116) (lf 14026940559)) (node (lf 135801968418983) (lf 918813495263854608) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057741) (lf 9298140903429819285568) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599019) (lf 1044942878508122180) (lf 16980599019) (lf 16980599019))) (node (node (lf 153933775577108) (lf 107212853280796) (lf 1044942872669356068) (lf 153933775577108)) (node (lf 2105537) (lf 8855419023669752184856) (lf 2105537) (lf 2105537)) (node (lf 6778560549) (lf 12818907148) (lf 6778560549) (lf 6778560549)) (node (lf 17249018049) (lf 115457848393740) (lf 17249018049) (lf 17249018049))) (node (node (lf 1826971) (lf 1116992774085738550) (lf 114362765885482) (lf 1826971)) (node (lf 59928551710789) (lf 810743596881182766) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211047) (lf 127556167467020) (lf 7584211047) (lf 7584211047)) (node (lf 3522863) (lf 120958628200540) (lf 3522863) (lf 3522863)))) (node (node (node (lf 684626317392527492) (lf 3309923) (lf 114362765885452) (lf 684626317392527492)) (node (lf 63225610018867) (lf 1135043456478969976) (lf 8560280153176907939914) (lf 63225610018867)) (node (lf 16443285653) (lf 963870382258569270) (lf 16443285653) (lf 16443285653)) (node (lf 7986896983) (lf 12819300394) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013723795) (lf 918823943845543952) (lf 990906277163663380) (lf 12013723795)) (node (lf 136902151184537) (lf 702645111196188696) (lf 136902151184537) (lf 136902151184537)) (node (lf 16980353181) (lf 981902372551442504) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025499227553884) (lf 122608834936902) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 837765199141748782) (lf 120953527566372) (lf 1269787)) (node (lf 15369609413) (lf 8043591149838238384156) (lf 15369609413) (lf 15369609413)) (node (lf 16040911015) (lf 12819300488) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 1044916486538067988) (lf 3260685) (lf 3260685))) (node (node (lf 6510092321) (lf 927847087293972544) (lf 882803390747803698) (lf 6510092321)) (node (lf 114362968260804) (lf 918829987938271278) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856946281) (lf 1004410478975811604) (lf 62129856946281) (lf 62129856946281)) (node (lf 3350935) (lf 1098987169857306694) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 134149546344556) (lf 1204357)) (node (lf 6912598055) (lf 1135012670153392192) (lf 909835988728627270) (lf 6912598055)) (node (lf 8781650092016033906830) (lf 7896071253637961613364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896947) (lf 122607492284452) (lf 7986896947) (lf 7986896947))) (node (node (lf 9887797112474035109892) (lf 3342709) (lf 909808493555646484) (lf 9887797112474035109892)) (node (lf 64324987412517) (lf 9297861653864642740240) (lf 1099005860212736104) (lf 64324987412517)) (node (lf 67626206978123) (lf 918839882200711232) (lf 67626206978123) (lf 67626206978123)) (node (lf 1693419988264583272) (lf 122607492759602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537345173) (lf 918823944382414872) (lf 1098969576328445988) (lf 10537345173)) (node (lf 1532061) (lf 837753100017549336) (lf 1532061) (lf 1532061)) (node (lf 843811) (lf 9298276018015710412876) (lf 843811) (lf 843811)) (node (lf 2105583) (lf 990907373118521426) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 918833290969448500) (lf 990893084232089638) (lf 51129237020685)) (node (lf 1477237857281687620) (lf 85768350007324) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1117024664621465828) (lf 12818907244) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440925) (lf 114360350474278) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3227987) (lf 127550328438796) (lf 4630618117)) (node (lf 19865075748) (lf 138551552344136) (lf 120958627971164) (lf 19865075748)) (node (lf 12470404365078690807826) (lf 9150503893848021368884) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727329415221) (lf 127558314950692) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13892706443) (lf 3359103) (lf 101165002211348) (lf 13892706443)) (node (lf 65424633258023) (lf 7527136352371890192400) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 927847082797678656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956185273) (lf 134155385372788) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12282159251) (lf 1135014318682636312) (lf 1098976173398310948) (lf 12282159251)) (node (lf 516143) (lf 918817893310365720) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 1080983764853325914) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 134153237332076) (lf 8658067569) (lf 8658067569))) (node (node (lf 516119) (lf 100066497462326) (lf 882803388063301674) (lf 516119)) (node (lf 113813212455051) (lf 9298140883638609985564) (lf 113813212455051) (lf 113813212455051)) (node (lf 68726792478797) (lf 12819300364) (lf 68726792478797) (lf 68726792478797)) (node (lf 3506473) (lf 882803392626851890) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 111063023042572) (lf 10134560903)) (node (lf 1581231) (lf 119857706958938) (lf 1044942872938086468) (lf 1581231)) (node (lf 14832787605) (lf 7527109351664846848054) (lf 14832787605) (lf 14832787605)) (node (lf 16712114405) (lf 122609506500646) (lf 16712114405) (lf 16712114405))) (node (node (lf 14027071633) (lf 878287698908119056) (lf 1098979474081218580) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 963849491537641488) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861196) (lf 9150666030031676768320) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 16846315707) (lf 122608700719172) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393367) (lf 89620667432988) (lf 1044943972181000228) (lf 12416393367)) (node (lf 581699) (lf 1134990677303361560) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 81372988039188) (lf 134155989721284) (lf 134155989721284)) (node (lf 3187075) (lf 134149546344460) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 864793393975787578) (lf 134154378182698) (lf 1564815)) (node (lf 59928551710733) (lf 7527136368864564609070) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449731119) (lf 14966161420) (lf 7449731119) (lf 7449731119)) (node (lf 3309875) (lf 909834885995774020) (lf 3309875) (lf 3309875)))) (node (node (node (lf 83572548509828) (lf 3244397) (lf 120960238452748) (lf 83572548509828)) (node (lf 63225878470707) (lf 6862873421732043227152) (lf 990907380701823058) (lf 63225878470707)) (node (lf 47834326425623) (lf 1135007169977778230) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130803) (lf 122608834625578) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 8117513229723985657876) (lf 14161436819)) (node (lf 1116998273120780440) (lf 7084333434206809341976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 794719) (lf 1080983764853276744) (lf 794719) (lf 794719)) (node (lf 17249050845) (lf 1004418179181199434) (lf 17249050845) (lf 17249050845))) (node (node (lf 6107144219) (lf 963865988708352046) (lf 134148204101668) (lf 6107144219)) (node (lf 1630279) (lf 9297969746852769595420) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 122608700948548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 9127149604) (lf 3440913) (lf 3440913))) (node (node (lf 10805780625) (lf 981890277923356707) (lf 8117477217419641045042) (lf 10805780625)) (node (lf 1695823) (lf 9150512897748741242926) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 114359142178836) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3473729) (lf 111059802095690) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 882786895388639244) (lf 1204359)) (node (lf 56628540137479) (lf 117660831105096) (lf 108864000065606) (lf 56628540137479)) (node (lf 132505178579089) (lf 9150449850652492824628) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577896691) (lf 107758515421220) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 3424633) (lf 1044916484390027284) (lf 1140973575)) (node (lf 12416622771) (lf 7084360451406527102992) (lf 12416622771) (lf 12416622771)) (node (lf 104576584825608357357961242) (lf 105559559307328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130805) (lf 122608701341764) (lf 16712130805) (lf 16712130805))) (node (node (lf 6641530511650192507012) (lf 963859940656201752) (lf 111055640805412) (lf 6641530511650192507012)) (node (lf 12953493661) (lf 7896071238244798824472) (lf 12953493661) (lf 12953493661)) (node (lf 1925349) (lf 981897974907617358) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 10537361557) (lf 963877534721294388) (lf 7453367402570055188518) (lf 10537361557)) (node (lf 180326886875206) (lf 8043699236229295472668) (lf 180326886875206) (lf 180326886875206)) (node (lf 136355549880550) (lf 134153237495924) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359007) (lf 1098969577671262246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3359063) (lf 101166210138124) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 1117004870861127756) (lf 936859786321412164) (lf 10994736881380117200906)) (node (lf 16309215443) (lf 963869282746941492) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 134155384815652) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7305712375291212873748) (lf 7600842263877932630150)) (node (lf 11437512784544503578646) (lf 864770299735310352) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 8043744292016778559552) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 114362363183167) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 819744752848519196) (lf 13960151076) (lf 14429905047)) (node (lf 1564847) (lf 8043708241229526974488) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1117024657037197408) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 91268592222220) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 927848737836482614) (lf 107764488110122) (lf 1319067)) (node (lf 129207314800843) (lf 9150666010240467468316) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 122608700391436) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3260715) (lf 1044932979212484658) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 127555697704972) (lf 13355835527)) (node (lf 16174669969) (lf 131952334995552) (lf 8560235114981610897478) (lf 16174669969)) (node (lf 2007261) (lf 864791190456238134) (lf 2007261) (lf 2007261)) (node (lf 16980549813) (lf 990896932522786854) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 8560172037099036901396) (lf 5570207763)) (node (lf 101717107974297) (lf 1134986279256850448) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 981896874993221704) (lf 14832853197) (lf 14832853197)) (node (lf 9298289549712696230074) (lf 122609506762822) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094446217) (lf 1134996726765027356) (lf 120960238452772) (lf 101715094446217)) (node (lf 1630403) (lf 7084333436405832597532) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 9127583780) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 801722106659618836) (lf 3285391) (lf 3285391))) (node (node (lf 2214830097) (lf 107214866743354) (lf 101167016017970) (lf 2214830097)) (node (lf 59929625468941) (lf 864786792409727022) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 1004393986301149204) (lf 16175194287) (lf 16175194287)) (node (lf 3506487) (lf 1044942874817134660) (lf 3506487) (lf 3506487)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 990907372917112844) (lf 5033271307)) (node (lf 102816619602099) (lf 7895891089861657165840) (lf 1044956073788506204) (lf 102816619602099)) (node (lf 12618104422856248573974) (lf 8043645209526441345082) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 127556167467050) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004465171) (lf 1116982327450206224) (lf 1044916484659019796) (lf 29139004465171)) (node (lf 67623924949035) (lf 7084360455804573614104) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827035) (lf 138546787385416) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 111057922941002) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 1080959579020197934) (lf 1098969576328478758) (lf 12550643867)) (node (lf 47834057990151) (lf 837755297430192156) (lf 47834057990151) (lf 47834057990151)) (node (lf 8121032807) (lf 122609103601738) (lf 8121032807) (lf 8121032807)) (node (lf 3178773) (lf 108860778528804) (lf 3178773) (lf 3178773))) (node (node (lf 303139) (lf 105559559241763) (lf 8117513246216660074546) (lf 303139)) (node (lf 12322920488879339913230) (lf 1080959575597514798) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507192074449) (lf 990873288258060308) (lf 132507192074449) (lf 132507192074449)) (node (lf 3178821) (lf 127557308579944) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 115457848606802) (lf 90119)) (node (lf 1466531) (lf 1080969474624847936) (lf 909834889216999492) (lf 1466531)) (node (lf 114912858267791) (lf 7527091336166825705524) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175145169) (lf 81371108990996) (lf 16175145169) (lf 16175145169))) (node (node (lf 111061010333835) (lf 3482023) (lf 127550597431308) (lf 111061010333835)) (node (lf 6863008549520194945170) (lf 9297843639466133225488) (lf 134154378182764) (lf 6863008549520194945170)) (node (lf 2040023) (lf 102261024423994) (lf 2040023) (lf 2040023)) (node (lf 9150697582724241866934) (lf 1004410480989077554) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 878297595049787416) (lf 101166210138148) (lf 10182728842672787832836)) (node (lf 16845856923) (lf 9150395792063801491480) (lf 16845856923) (lf 16845856923)) (node (lf 12987084341976450695200) (lf 981896875395989580) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007711) (lf 120960238477404) (lf 1007711) (lf 1007711))) (node (node (lf 14698111115) (lf 819754092724666420) (lf 8560090982201348735014) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 8043645193033766928412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 122609640472658) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 9127690276) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3342667) (lf 91262015537164) (lf 1597579)) (node (lf 1035923583015338118) (lf 13087014984) (lf 120960239206492) (lf 1035923583015338118)) (node (lf 131955422773392) (lf 1116991671688036404) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315731) (lf 13960208420) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 3187075) (lf 7231871355800711905300) (lf 3154239495)) (node (lf 134702322573461) (lf 8855247882485865283600) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003542139083) (lf 7896125303430559924288) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 122609640865874) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5838675991) (lf 107212585041944) (lf 101167015542820) (lf 5838675991)) (node (lf 2072757) (lf 9298023787849274884120) (lf 2072757) (lf 2072757)) (node (lf 1990887) (lf 981902372954128470) (lf 1990887) (lf 1990887)) (node (lf 2023615) (lf 120953527591004) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084564) (lf 1080962874132160564) (lf 114360350244902) (lf 990879889489084564)) (node (lf 58829979639883) (lf 7896134290838605381660) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960523) (lf 122605478772748) (lf 7449960523) (lf 7449960523)) (node (lf 3178789) (lf 13959757866) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 12348375052) (lf 2617368583)) (node (lf 11142328850567594852366) (lf 981902372551442499) (lf 990906280384888900) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 9298140896832749518900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566708) (lf 1004400584578973734) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 149535729000460) (lf 100066497421366) (lf 882806691967041556) (lf 149535729000460)) (node (lf 101717107859607) (lf 1080943082922901520) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605901) (lf 981890278326222912) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266907) (lf 1004418178778546244) (lf 8255266907) (lf 8255266907))) (node (node (lf 1261025489527685140) (lf 864776894858919964) (lf 134152767569956) (lf 1261025489527685140)) (node (lf 1441222253865320480) (lf 8855401009271242670104) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315693605) (lf 105014501302310) (lf 7315693605) (lf 7315693605)) (node (lf 17249050873) (lf 108860778528780) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269911) (lf 107214598307894) (lf 127555697705002) (lf 1269911)) (node (lf 8634058124478159274122) (lf 7084360467899201519662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358860) (lf 115455096930316) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440943) (lf 111063023550538) (lf 3440943) (lf 3440943)))) (node (node (node (lf 84122371432583) (lf 3195235) (lf 990899676335603724) (lf 84122371432583)) (node (lf 131954281660560) (lf 138551552344160) (lf 1044949476316086346) (lf 131954281660560)) (node (lf 16443482309) (lf 100062001168438) (lf 16443482309) (lf 16443482309)) (node (lf 8121147495) (lf 1098983323579875366) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094675) (lf 864770297789153296) (lf 8117477200926966628372) (lf 10403094675)) (node (lf 106115288703129) (lf 7526974227183351070744) (lf 106115288703129) (lf 106115288703129)) (node (lf 139103053766813) (lf 981897974504865864) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 1044943978019749958) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458905) (lf 878300895061114926) (lf 1044950569250865188) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 810733699665920028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 14966390826) (lf 15638257863) (lf 15638257863)) (node (lf 3457287) (lf 114359142514708) (lf 3457287) (lf 3457287))) (node (node (lf 6509830169) (lf 107215269199936) (lf 7748515314347014651954) (lf 6509830169)) (node (lf 121510062301381) (lf 95663954657326) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040714415) (lf 122607895740436) (lf 16040714415) (lf 16040714415)) (node (lf 3473723) (lf 990900778800218182) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 1098999264485212252) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1116998271643877440) (lf 1044942878038360132) (lf 1368103)) (node (lf 8191291231262545068174) (lf 864790089333997620) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679251) (lf 122606686879780) (lf 7852679251) (lf 7852679251))) (node (node (lf 81000833945388945089052676) (lf 3228021) (lf 101165002162196) (lf 81000833945388945089052676)) (node (lf 8929061901273685835922) (lf 702640713149677584) (lf 9003056058540317540434) (lf 8929061901273685835922)) (node (lf 16644751512) (lf 963872581281824826) (lf 16644751512) (lf 16644751512)) (node (lf 13872528070710259515496) (lf 1004423675128807474) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10182836931263069331460) (lf 864780748853870616) (lf 990883183660941348) (lf 10182836931263069331460)) (node (lf 1581243) (lf 819738701508034584) (lf 1581243) (lf 1581243)) (node (lf 876645) (lf 1135019264605683788) (lf 876645) (lf 876645)) (node (lf 115457138689183988937637950) (lf 13960208492) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 864790088998453300) (lf 909828290939273254) (lf 15944730714125)) (node (lf 1035945575395639430) (lf 9298023790048298139676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751488355205487820872) (lf 122610311561308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490073) (lf 101166210940966) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3457359) (lf 111055640756236) (lf 1089541)) (node (lf 19864535076) (lf 131954482479176) (lf 990907379091210322) (lf 19864535076)) (node (lf 50033618214931) (lf 8043699249423435006004) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 120952655151140) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 3441021) (lf 747678909252026388) (lf 9731956871)) (node (lf 16443154581) (lf 819734303461523472) (lf 16443154581) (lf 16443154581)) (node (lf 120410684874907) (lf 9150503900445091135552) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641238713) (lf 12819300460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893331) (lf 1134990677302861848) (lf 990889780730806308) (lf 10268893331)) (node (lf 532543) (lf 83569326751768) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1135024762163822678) (lf 1925315) (lf 1925315)) (node (lf 9445859000902036996286) (lf 127558314983528) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 837769597188259894) (lf 9003001991155533185062) (lf 221207)) (node (lf 99740291233316286277107722) (lf 9298122869240100470812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 137454927306954) (lf 105014500835340) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326245) (lf 9127690282) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 114361155076108) (lf 4765048839)) (node (lf 16040452239) (lf 1117010366271782998) (lf 8560235113882099269700) (lf 16040452239)) (node (lf 1728661) (lf 9150666023434607001652) (lf 1728661) (lf 1728661)) (node (lf 139104933028069) (lf 1004410480183771174) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715081) (lf 136350381572163) (lf 990893083024130068) (lf 10805715081)) (node (lf 135801968320663) (lf 9150503874056812068880) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332555702301) (lf 1080969471202164800) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599003) (lf 1044957722250641476) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893333) (lf 927848736091652124) (lf 107759387836452) (lf 10268893333)) (node (lf 12953526433) (lf 9298140881439586730008) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 14966390796) (lf 16443580645) (lf 16443580645)) (node (lf 17248952513) (lf 120955406614540) (lf 17248952513) (lf 17248952513))) (node (node (lf 1237135) (lf 1116999922186387510) (lf 1044946171204288554) (lf 1237135)) (node (lf 42336231399437) (lf 9150395804158429397038) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211023) (lf 127558314950668) (lf 7584211023) (lf 7584211023)) (node (lf 3162419) (lf 127555697967208) (lf 3162419) (lf 3162419)))) (node (node (node (lf 79174032212100) (lf 3342691) (lf 990902974870536204) (lf 79174032212100)) (node (lf 32439150206995) (lf 1135043458626453624) (lf 990902975944425546) (lf 32439150206995)) (node (lf 1098999269451923604) (lf 8855401025763917086774) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 14966784042) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 918841536031588368) (lf 1044949472692207636) (lf 14161207443)) (node (lf 864792845495992472) (lf 8855139800492854706200) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 139103053652125) (lf 117654187327560) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599029) (lf 1099000917913403462) (lf 16980599029) (lf 16980599029))) (node (node (lf 1946378259) (lf 864786796906020910) (lf 1098999263142838308) (lf 1946378259)) (node (lf 13758931077) (lf 810733701276532764) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 14966784136) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 81372988145684) (lf 3293453) (lf 3293453))) (node (node (lf 10805813401) (lf 927848738507571264) (lf 9002893911361545863218) (lf 10805813401)) (node (lf 120960239378634) (lf 9150503890549486485550) (lf 120960239378634) (lf 120960239378634)) (node (lf 70926084186217) (lf 1004411578487455764) (lf 70926084186217) (lf 70926084186217)) (node (lf 3375425) (lf 945866981549686858) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 81366276538380) (lf 1335429)) (node (lf 6912663591) (lf 1135012667535679552) (lf 114362498351174) (lf 6912663591)) (node (lf 132505178595533) (lf 8043645206227906461748) (lf 132505178595533) (lf 132505178595533)) (node (lf 8255332435) (lf 12819300388) (lf 8255332435) (lf 8255332435))) (node (node (lf 9887797112474236461060) (lf 3252619) (lf 114359141695508) (lf 9887797112474236461060)) (node (lf 64324987412501) (lf 6641611572038928285712) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626072694859) (lf 927847081589669952) (lf 67626072694859) (lf 67626072694859)) (node (lf 1693423836756623464) (lf 1099000916571226162) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12147957909) (lf 918841536568459288) (lf 97859890659364) (lf 12147957909)) (node (lf 2072763) (lf 864774696171208728) (lf 2072763) (lf 2072763)) (node (lf 942187) (lf 8043744299713359953998) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 1004423677276291154) (lf 2105567) (lf 2105567))) (node (node (lf 10477894764999764770828) (lf 918841538447507508) (lf 1044936279760633894) (lf 10477894764999764770828)) (node (lf 180324806475844) (lf 1080949679992668188) (lf 180324806475844) (lf 180324806475844)) (node (lf 1117024664621465828) (lf 9127690335) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473693) (lf 990883186614173734) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 7248052236) (lf 2483200005)) (node (lf 32438747488267) (lf 963882483530252364) (lf 127555697737832) (lf 32438747488267)) (node (lf 12470512451469747699730) (lf 9298077846437966217268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867109) (lf 12818677796) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222791) (lf 3383707) (lf 1098959680723828756) (lf 11745222791)) (node (lf 65424633258007) (lf 7600923328666862616592) (lf 65424633258007) (lf 65424633258007)) (node (lf 8191345281055680184474) (lf 8855365002464456196160) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018041) (lf 1004411581708681284) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429642899) (lf 783715955829489692) (lf 107764488110116) (lf 14429642899)) (node (lf 1581247) (lf 8855355973274968883224) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 1117012562409160794) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 134155384815724) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 107214598111286) (lf 114361155076138) (lf 778263)) (node (lf 129207314784459) (lf 1080949679992864796) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727060930661) (lf 14966784012) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522857) (lf 891810591881609266) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 13960151052) (lf 11208302727)) (node (lf 1433745) (lf 119859854442586) (lf 9003056050843736145988) (lf 1433745)) (node (lf 16443400389) (lf 864791188845625398) (lf 16443400389) (lf 16443400389)) (node (lf 16712114357) (lf 945860936248999974) (lf 16712114357) (lf 16712114357))) (node (node (lf 936836693155233928) (lf 783715955024183312) (lf 7453367392674450538516) (lf 936836693155233928)) (node (lf 9076653869361651826838) (lf 981863890047156240) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12839366271999406604316) (lf 9298239982621621616704) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 16846250203) (lf 1098986074036666436) (lf 16846250203) (lf 16846250203))) (node (node (lf 88520954912905) (lf 107212853477404) (lf 1098987168514752548) (lf 88520954912905)) (node (lf 614467) (lf 9298239960631389061144) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 122605479723028) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 81372987555860) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 878307492936286266) (lf 882806693980307506) (lf 1826959)) (node (lf 59929625468997) (lf 7600923345159537033262) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 134153237331980) (lf 16175194347) (lf 16175194347)) (node (lf 3424565) (lf 114362363740228) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3260781) (lf 127557308317708) (lf 1138699)) (node (lf 63225878437907) (lf 7084234350616960499728) (lf 1044950576230367314) (lf 63225878437907)) (node (lf 12618104422856248672326) (lf 9150666024534118629430) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 13959421994) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 89619862126608) (lf 8560235087493820203028) (lf 7748434236364146507923)) (node (lf 1116998273120764056) (lf 7527055291976643887128) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778331) (lf 1135026961187029064) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 990902975072010314) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107389979) (lf 963877534318641198) (lf 801731996492840998) (lf 6107389979)) (node (lf 47834058006599) (lf 7084369465202851627036) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 108864470057030) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 97865662087204) (lf 3457297) (lf 3457297))) (node (node (lf 12953329817) (lf 981890282822516800) (lf 990906279176929330) (lf 12953329817)) (node (lf 61028197556295) (lf 9298086850338686091310) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 122609506353172) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3506497) (lf 1098989368880562250) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 909808493555515404) (lf 1335431)) (node (lf 127005875364007) (lf 119859854393416) (lf 114362766786634) (lf 127005875364007)) (node (lf 131955422773452) (lf 9298023803242437673012) (lf 131955422773452) (lf 131955422773452)) (node (lf 16846332147) (lf 122608700391460) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3449251) (lf 81371108507668) (lf 3154255887)) (node (lf 101716973740181) (lf 810727102596153360) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357895706) (lf 1080969471201968192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554745) (lf 122608835559494) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 963877532842246168) (lf 13958987812) (lf 1237015)) (node (lf 1581213) (lf 8043645190834743672856) (lf 1581213) (lf 1581213)) (node (lf 1990885) (lf 9298140911126400680014) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 115455969452114) (lf 2056415) (lf 2056415))) (node (node (lf 14832345243) (lf 981891933230809140) (lf 936856485773213734) (lf 14832345243)) (node (lf 180326886875204) (lf 918820092333621276) (lf 180326886875204) (lf 180326886875204)) (node (lf 136355549880548) (lf 134149546344543) (lf 136355549880548) (lf 136355549880548)) (node (lf 3440927) (lf 12349145130) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 114360349671436) (lf 13221568645)) (node (lf 1433647) (lf 113260637192270) (lf 8117477227315245695044) (lf 1433647)) (node (lf 14430134419) (lf 8855401024664405458996) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 105014500868134) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 3506559) (lf 936846588960456724) (lf 1187857)) (node (lf 11437512784544503480342) (lf 8855301925681393827856) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 963875879816708160) (lf 1810525) (lf 1810525)) (node (lf 8389615731) (lf 114362363404356) (lf 8389615731) (lf 8389615731))) (node (node (lf 7896026202252887867526) (lf 878301993364799516) (lf 115461069619236) (lf 7896026202252887867526)) (node (lf 1581121) (lf 927825092565123096) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1135039055815114848) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 9127149580) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 963877534855512118) (lf 111063023042602) (lf 1319063)) (node (lf 8634058124478226456770) (lf 9298239962830412316700) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408036) (lf 122608834625548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309867) (lf 97865662562354) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 12348915724) (lf 11208417415)) (node (lf 1581201) (lf 131954482479200) (lf 8560280150977884684358) (lf 1581201)) (node (lf 1810581) (lf 8855301946572114755638) (lf 1810581) (lf 1810581)) (node (lf 16443547829) (lf 1004423674323501094) (lf 16443547829) (lf 16443547829))) (node (node (lf 5570224147) (lf 878301992559493136) (lf 882786898073387028) (lf 5570224147)) (node (lf 136901614297269) (lf 9150666003643397701648) (lf 136901614297269) (lf 136901614297269)) (node (lf 16980353243) (lf 112156629106760) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 945864779774967878) (lf 2072701) (lf 2072701))) (node (node (lf 10268876937) (lf 1135014318951071772) (lf 127557308317732) (lf 10268876937)) (node (lf 1663171) (lf 783712101901647900) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 14966390820) (lf 7986798663) (lf 7986798663)) (node (lf 3293443) (lf 101165002981396) (lf 3293443) (lf 3293443))) (node (node (lf 4362346525) (lf 1080966176089964602) (lf 1098979476094484530) (lf 4362346525)) (node (lf 12249124504285601153036) (lf 8855301942174068244526) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 105013292908564) (lf 16040943823) (lf 16040943823)) (node (lf 3522871) (lf 107761267212356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2885804043) (lf 3375473) (lf 1044950569250865164) (lf 2885804043)) (node (lf 100617462112403) (lf 8043465042451602014224) (lf 120960238583900) (lf 100617462112403)) (node (lf 14430134471) (lf 864793389479493690) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 127558314950698) (lf 16577880247) (lf 16577880247))) (node (node (lf 15944596496389) (lf 1116999919636250640) (lf 9003056024455457079316) (lf 15944596496389)) (node (lf 11585104751532957909018) (lf 7527082313574408159256) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 1135039055815114824) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 122609103372362) (lf 1056879) (lf 1056879))) (node (node (lf 14698127515) (lf 1116988376039227438) (lf 828760199111524390) (lf 14698127515)) (node (lf 56630687883271) (lf 864776895194464284) (lf 56630687883271) (lf 56630687883271)) (node (lf 7047274569) (lf 13960208520) (lf 7047274569) (lf 7047274569)) (node (lf 3227925) (lf 111059801817124) (lf 3227925) (lf 3227925))) (node (node (lf 319523) (lf 105564055797824) (lf 8560280139982768406578) (lf 319523)) (node (lf 114912858300615) (lf 1116988373153349678) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194345) (lf 1004423673115541524) (lf 16175194345) (lf 16175194345)) (node (lf 3195205) (lf 13959757932) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155659) (lf 3162439) (lf 1098993766927073362) (lf 155659)) (node (lf 3557072901) (lf 1080969471201927232) (lf 114362364133444) (lf 3557072901)) (node (lf 131405666967695) (lf 819754094670823476) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248952529) (lf 122605479493652) (lf 17248952529) (lf 17248952529))) (node (node (lf 15944059559947) (lf 3506545) (lf 1099005860212703244) (lf 15944059559947)) (node (lf 8929061901273753084066) (lf 6641530507245635469328) (lf 8560280157574954451026) (lf 8929061901273753084066)) (node (lf 1761433) (lf 1080966172667084858) (lf 1761433) (lf 1761433)) (node (lf 2039929) (lf 1004411580500721714) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931263069331474) (lf 810737553325326360) (lf 882796790993436708) (lf 10182836931263069331474)) (node (lf 138001260109979) (lf 9297969744653746339864) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 9298140910026889052236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974959) (lf 122610312151132) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 878301994975412276) (lf 801732000385220646) (lf 14698373275)) (node (lf 1035945575865442498) (lf 864776896805077020) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098345) (lf 120955406614591) (lf 8121098345) (lf 8121098345)) (node (lf 3408153) (lf 134149546344484) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3391821) (lf 97859890610188) (lf 1335443)) (node (lf 1035927981061849222) (lf 131948912115747) (lf 127557308973160) (lf 1035927981061849222)) (node (lf 131955422757008) (lf 1135006070465953844) (lf 131955422757008) (lf 131955422757008)) (node (lf 16846315699) (lf 14966980644) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 3375485) (lf 936839991890591764) (lf 5301723143)) (node (lf 12416622741) (lf 9150395787665754980368) (lf 12416622741) (lf 12416622741)) (node (lf 121510733373595) (lf 8043699256020504772672) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018101) (lf 122610311954524) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659603) (lf 1080971123154092056) (lf 882803388063301668) (lf 5838659603)) (node (lf 2072733) (lf 927825091357114392) (lf 2072733) (lf 2072733)) (node (lf 1892547) (lf 8855419057754612645974) (lf 1892547) (lf 1892547)) (node (lf 1958111) (lf 1099000919389798492) (lf 1958111) (lf 1958111))) (node (node (lf 270359) (lf 1080971125033140276) (lf 1098992669428711462) (lf 270359)) (node (lf 99740291233317385855918146) (lf 927827291588378652) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7181262891) (lf 12818087948) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 115457848393770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 111055640805388) (lf 4764852231)) (node (lf 11142328850567594819598) (lf 981902379597906006) (lf 1044949475913433156) (lf 11142328850567594819598)) (node (lf 1810643) (lf 1080962874132398132) (lf 1810643) (lf 1810643)) (node (lf 139104933028083) (lf 105015709843494) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956873) (lf 107215269134371) (lf 891813891221798932) (lf 9731956873)) (node (lf 135802102669479) (lf 1116971880478736400) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398229021) (lf 8855419045659984740416) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 990899676537126980) (lf 8255135803) (lf 8255135803))) (node (node (lf 153933305790484) (lf 878307490923020316) (lf 114362363183140) (lf 153933305790484)) (node (lf 1581241) (lf 9298122867041077215256) (lf 1581241) (lf 1581241)) (node (lf 7852564549) (lf 14966784063) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 111059801817100) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 1080963977066709046) (lf 12348915754) (lf 1269903)) (node (lf 1679437) (lf 7527082325669036064814) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 120952655151116) (lf 1957999) (lf 1957999)) (node (lf 3457327) (lf 13960151176) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432581) (lf 3228003) (lf 1044942872669356044) (lf 84122371432581)) (node (lf 1466419) (lf 1117024659922944112) (lf 114362766164042) (lf 1466419)) (node (lf 14832672917) (lf 7896125297933001785398) (lf 14832672917) (lf 14832672917)) (node (lf 8121147479) (lf 1099000915765919782) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 878307490117713936) (lf 909808495837659156) (lf 12013707411)) (node (lf 136902151184565) (lf 7895909108658213191704) (lf 136902151184565) (lf 136902151184565)) (node (lf 16980353229) (lf 113256140750920) (lf 16980353229) (lf 16980353229)) (node (lf 114852675792889672658419804) (lf 1044957722384859206) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393353) (lf 819750800632234030) (lf 1098993765584617508) (lf 12416393353)) (node (lf 11953940559313576148996) (lf 7527082315773431414812) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257831) (lf 105015306944562) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 945837294735736852) (lf 3178765) (lf 3178765))) (node (node (lf 4362346513) (lf 918839888039215168) (lf 8117450195821876772914) (lf 4362346513)) (node (lf 990906280989769924) (lf 1116988373153153070) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8855513644349823500462) (lf 882810540257738772) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3506491) (lf 1044943974328762438) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 127552476512360) (lf 1106053)) (node (lf 3691372583) (lf 1116999922857476160) (lf 107764488437828) (lf 3691372583)) (node (lf 8781650092566125297806) (lf 7527136372163099492404) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679219) (lf 12818137124) (lf 7852679219) (lf 7852679219))) (node (node (lf 9887797105876965343236) (lf 3277173) (lf 882786895388770324) (lf 9887797105876965343236)) (node (lf 1482805) (lf 8855139796094808195088) (lf 1044956067077619804) (lf 1482805)) (node (lf 1794139) (lf 9150566947541339553850) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 1044940128856637490) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537312403) (lf 878307490654584856) (lf 1044926379994693668) (lf 10537312403)) (node (lf 1532085) (lf 7084387477402337886232) (lf 1532085) (lf 1532085)) (node (lf 942181) (lf 9150666036628746534988) (lf 942181) (lf 942181)) (node (lf 2105595) (lf 13959528543) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069845) (lf 878307492533633076) (lf 114361558679590) (lf 51129237069845)) (node (lf 8486466157489704943750) (lf 918820090991411228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803303) (lf 127556167729256) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522841) (lf 882796795557085222) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 13958938636) (lf 1409392645)) (node (lf 162734700544036) (lf 136350381572168) (lf 1044950574619754578) (lf 162734700544036)) (node (lf 63228026183699) (lf 918833286473154612) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727597867123) (lf 122610311200804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892722831) (lf 3506557) (lf 9002758786880050085908) (lf 13892722831)) (node (lf 1098979476296319124) (lf 7084387473004291375120) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855771) (lf 9298077853035035983936) (lf 138003407855771) (lf 138003407855771)) (node (lf 16712114361) (lf 14966784108) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893319) (lf 1134996726496591896) (lf 1044932977064558628) (lf 10268893319)) (node (lf 516155) (lf 1134990677303164952) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 9150666042126304673878) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 1099005865245966440) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 864791194952532022) (lf 1098969576329019430) (lf 221199)) (node (lf 120410416455883) (lf 981870487116922908) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930667) (lf 122606686879756) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424553) (lf 134149546344490) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9666409167489918418951) (lf 3277149) (lf 107764488110092) (lf 9666409167489918418951)) (node (lf 131403384938639) (lf 1117010368419266646) (lf 8560280149878373056580) (lf 131403384938639)) (node (lf 14832787653) (lf 9298239976024551850036) (lf 14832787653) (lf 14832787653)) (node (lf 16980582645) (lf 1004411579695415334) (lf 16980582645) (lf 16980582645))) (node (node (lf 114909770817673) (lf 734170311808974864) (lf 1044936278552674324) (lf 114909770817673)) (node (lf 7010591510958326464662) (lf 9298077826646756917264) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1116998268757999680) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 107764958199876) (lf 16980598971) (lf 16980598971))) (node (node (lf 101715094462601) (lf 963877533110681628) (lf 1098986069003108388) (lf 101715094462601)) (node (lf 1597507) (lf 1080947480969609240) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 81372987777044) (lf 15638241477) (lf 15638241477)) (node (lf 1157563659344281792) (lf 127552476479500) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564823) (lf 1135007172595253302) (lf 111057922768938) (lf 1564823)) (node (lf 59929625469003) (lf 9297969756748374245422) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 12818677772) (lf 7584210991) (lf 7584210991)) (node (lf 3227955) (lf 12349145196) (lf 3227955) (lf 3227955)))) (node (node (node (lf 83572078723204) (lf 3211625) (lf 1044946171204288524) (lf 83572078723204)) (node (lf 63225878454323) (lf 5756068777307456864272) (lf 1044946171472969802) (lf 63225878454323)) (node (lf 1761367) (lf 1080963973644025910) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 107764957872170) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 963859940119330832) (lf 114359142285332) (lf 12013756563)) (node (lf 1116998273120780468) (lf 9297861658262689251352) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135028616763637916) (lf 1135024762163740744) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16980599005) (lf 122609506795594) (lf 16980599005) (lf 16980599005))) (node (node (lf 1946378251) (lf 878307492130979886) (lf 127550597431332) (lf 1946378251)) (node (lf 15369543813) (lf 8855247889082935050268) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 107764958429252) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 1098959682066612244) (lf 3326221) (lf 3326221))) (node (node (lf 10805813393) (lf 963875884313002048) (lf 8117459203021131530290) (lf 10805813393)) (node (lf 120960038027460) (lf 7896134300734210031662) (lf 120960038027460) (lf 120960038027460)) (node (lf 13577380161132323242088) (lf 909808494965243924) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408193) (lf 990902977823473738) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 747678904554258444) (lf 1597573)) (node (lf 6912532487) (lf 1135014321366990912) (lf 990900782021443654) (lf 6912532487)) (node (lf 114912858316945) (lf 864790090944610356) (lf 114912858316945) (lf 114912858316945)) (node (lf 8255332403) (lf 14966784036) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 3375481) (lf 945837291111481364) (lf 1171471)) (node (lf 64324987297813) (lf 7084333429808762830864) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033349713947) (lf 963875879145504832) (lf 50033349713947) (lf 50033349713947)) (node (lf 1693423836756607080) (lf 107764958822468) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 10537312389) (lf 927831143637172248) (lf 12348375076) (lf 10537312389)) (node (lf 16980074653) (lf 7527136356769936703512) (lf 16980074653) (lf 16980074653)) (node (lf 106994141370981130044981282) (lf 963883576398102606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105535) (lf 1044950575089516626) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875818004) (lf 927840490224205876) (lf 101166210711590) (lf 10478164982626875818004)) (node (lf 1477237857281687620) (lf 1116978477548503068) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 131957033582820) (lf 14966390892) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490077) (lf 1044926382142717990) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3293523) (lf 134148203511820) (lf 4630683653)) (node (lf 58827831894059) (lf 112163273048140) (lf 1099005864776204392) (lf 58827831894059)) (node (lf 12470512453668770955282) (lf 927840485727911988) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867061) (lf 7248535588) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 3408255) (lf 828760197903564820) (lf 13892706439)) (node (lf 11437260579116744491030) (lf 7896071233846752313360) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224371956933029675162) (lf 9150512907644345892928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 909834883244310596) (lf 16712016057) (lf 16712016057))) (node (node (lf 12282159239) (lf 878297595318222876) (lf 108863999754276) (lf 12282159239)) (node (lf 1564859) (lf 9298077831044803428376) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 1135026961187078234) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 81372987424780) (lf 8658067521) (lf 8658067521))) (node (node (lf 778255) (lf 918834390481076278) (lf 990889780730806314) (lf 778255)) (node (lf 120410282221707) (lf 1116978477548699676) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930637) (lf 107764957872140) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162411) (lf 114361155780658) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 115461069619212) (lf 13355786375)) (node (lf 1974447) (lf 1117012567442522202) (lf 1098986069003436100) (lf 1974447)) (node (lf 14161584277) (lf 7527136373262611120182) (lf 14161584277) (lf 14161584277)) (node (lf 16980549861) (lf 945847187588923430) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 878297594512916496) (lf 936856484565254164) (lf 1204243)) (node (lf 9076653868811560468630) (lf 1080943082923098128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788972978204) (lf 9298276011418640646208) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 101715631349909) (lf 1116982328255512604) (lf 990902974870536228) (lf 101715631349909)) (node (lf 680003) (lf 9298275989428408090648) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 9127321636) (lf 7449944167) (lf 7449944167)) (node (lf 3227907) (lf 747678911131074580) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 981891933633462330) (lf 114361558777906) (lf 8191210140627507527822)) (node (lf 51132458639373) (lf 7896071250339426730030) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 122605478903828) (lf 16175194343) (lf 16175194343)) (node (lf 3359031) (lf 945863683014803524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1812045835) (lf 3309933) (lf 13959528460) (lf 1812045835)) (node (lf 92487031301390908245950482) (lf 684626313029550096) (lf 115462680445010) (lf 92487031301390908245950482)) (node (lf 12617996332616565440534) (lf 864793387868880954) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130775) (lf 14966980650) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 107212048171024) (lf 8560280123490093989908) (lf 1220629)) (node (lf 1531963) (lf 783709904489005080) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 131948912312392) (lf 778327) (lf 778327)) (node (lf 1153060609606975708) (lf 1004423676739420234) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361555) (lf 95668451147822) (lf 101166210170918) (lf 10537361555)) (node (lf 56630151028807) (lf 819740898920677404) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129454243913) (lf 122608835166278) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490065) (lf 12349145124) (lf 3490065) (lf 3490065))) (node (node (lf 864779649611399312) (lf 981890277923381312) (lf 114361155551282) (lf 864779649611399312)) (node (lf 43435743043599) (lf 963865984212058158) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 945837291984273428) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3522881) (lf 115462680674386) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 114359141564428) (lf 1597575)) (node (lf 127005875298439) (lf 6443040803) (lf 990902981044699210) (lf 127005875298439)) (node (lf 114912791199888) (lf 918833285130944564) (lf 114912791199888) (lf 114912791199888)) (node (lf 16443662515) (lf 122608834625572) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 3473785) (lf 747678904822841364) (lf 5301739535)) (node (lf 134702591025331) (lf 7527082309176361648144) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825607806998102042) (lf 1116998268757803072) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130793) (lf 122609103994954) (lf 16712130793) (lf 16712130793))) (node (node (lf 1677910035) (lf 981874339165716504) (lf 115454224187428) (lf 1677910035)) (node (lf 2072769) (lf 864774697781821464) (lf 2072769) (lf 2072769)) (node (lf 1876163) (lf 1080977167783559246) (lf 1876163) (lf 1876163)) (node (lf 2056383) (lf 122609640243282) (lf 2056383) (lf 2056383))) (node (node (lf 10805813397) (lf 107214464090164) (lf 9002893904764476096550) (lf 10805813397)) (node (lf 1663051) (lf 8855355975473992138780) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 134155384979572) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 107761266884650) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 990883183660941324) (lf 13221666949)) (node (lf 25841409253391) (lf 113262784675918) (lf 8560199085085080240196) (lf 25841409253391)) (node (lf 16309248211) (lf 981883681256456244) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 122606686912550) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 149534722342924) (lf 3539327) (lf 8117369114535909539860) (lf 149534722342924)) (node (lf 101717107957927) (lf 9150449830861283524624) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 8855401031261475225664) (lf 53332555817037) (lf 53332555817037)) (node (lf 8389615707) (lf 122609506746436) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 837759151358033948) (lf 120958627840036) (lf 1253401)) (node (lf 175926223028256) (lf 9298086838244058185752) (lf 175926223028256) (lf 175926223028256)) (node (lf 7047258149) (lf 1135043453861691488) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 97865662087180) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 981884785264377910) (lf 13960151082) (lf 1319055)) (node (lf 8043708269824413548682) (lf 9298275991627431346204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144652) (lf 122609103093772) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326251) (lf 1098976174741028914) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 134152767569932) (lf 13355901063)) (node (lf 1974465) (lf 136350381572192) (lf 990900776921169990) (lf 1974465)) (node (lf 2007237) (lf 9150449851752004452406) (lf 2007237) (lf 2007237)) (node (lf 9298276040563618513076) (lf 1044957720237375526) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570256915) (lf 837759150552727568) (lf 9002893894868871446548) (lf 5570256915)) (node (lf 106115288719513) (lf 9298275985030361579536) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 1080976068271767624) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 1004418178912763974) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416393365) (lf 810743593928343587) (lf 13959528484) (lf 12416393365)) (node (lf 1728707) (lf 7527055294175667142684) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 105014501638182) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 882786899952435220) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 1116994973108994106) (lf 7305793456577180106802) (lf 6509830173)) (node (lf 114912724082885) (lf 9150449847353957941294) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943791) (lf 122605478952980) (lf 16040943791) (lf 16040943791)) (node (lf 3359035) (lf 1098986070345678916) (lf 3359035) (lf 3359035)))) (node (node (node (lf 5033517067) (lf 3408241) (lf 115455969345548) (lf 5033517067)) (node (lf 133602945179827) (lf 684626314640162832) (lf 1098999269317050460) (lf 133602945179827)) (node (lf 16577650887) (lf 8855301948771138011194) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 134153237332010) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004497941) (lf 1134996725959720976) (lf 1098959680724369428) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 8043591147639215128600) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 1135043453861691464) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 1099000918181838922) (lf 1056863) (lf 1056863))) (node (node (lf 12550627475) (lf 1116999921649516590) (lf 7231925408891845099558) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 7527136358968959959068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454227529) (lf 14966980744) (lf 62129454227529) (lf 62129454227529)) (node (lf 3277077) (lf 13959757860) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 105559559266368) (lf 9003001997752602951730) (lf 352291)) (node (lf 131405666967755) (lf 1135002771931267118) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194321) (lf 1044940126843371540) (lf 16175194321) (lf 16175194321)) (node (lf 3227973) (lf 134154378346612) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p35481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141627985048a0313cc280450389e6140a9c8c1eb272101ce27d8072a6d7080c9b5532b8ae24caa9d6c1e926894eae3a19294a6b3169c9ac532986ba4ca2996c62926594b861a892e0a753151497952df840a4b7a986c32f26194c1e1ac9306a62b13ec98a425186760942209c4ff08250dc61ac8370896713ec25943c586ba0f121dfc35d077d0ef61ae83bc881b13fc206440b89fe102a208c4ff08210b4619c82d085ab0ce416a42d786720b5a184c3370611089e10182268447080c1114229840608a2142c20505090a261028288888b0d7c2224221840608821c6c35b0719120e27e8482859f0ce416742d386720b4a146c20505190a1e102828685170814145438b86b60e2a1c3c35b070d0e261ad838887830d741e043c386ba0f0a950c5d9254112ee27d84ba896f13ec25b44b589f612d225cc4fb09714a761ae929c871f0d6c1c7539385c64e4a975c33925d5170610185c0a67f036413b933f02154e9e0a293a590b21e2644e8788a74700dc1b353a18a4a197a9cfc2770f9b1f34452888b0c814e763f8822d0f5f22743d7483f90be20fa3ecc89d0fb14e6e32083672733200c44853978f022242364c56f0ace1ae2127c72d049e075a1c7c0610ae20e3a05ac2050d9e1b2414640b1816a02c4015436786a20d9a9cac527003e08929c9c3390cf204c4169539189e61d0c282538f83ba4e360b88196a717061405581d6a713077c43081970f331fe43cc538783d64c3a284c4f30a114e162b38598a707175c2ea8534a7030ce409882cea6ff216444dc89d11354df62b38594a6f7015401d8068a6f31c4438c86f6a6ef0d4401b8109269a0d9a987c4f30e8614149878344a6eb06ec0e28168a6e7168c03c8517047221b43dfc7eb0f7d4dc600b801f00d14dbe9b4936aa6db006c034536b80aa089a9b4c56f0ad61cb213bc20104ed4d9e0f68168a6cb00ec0ae806ea6c7080c2b38222a56f027419885cf0e7e4c5c2fb87c1a56e1f02841c09d048d41c639886370dd141a69b090648bbf178c2ef8534a0cb07fc03c823aa0c3418483490650796420a834d06120e20f248345071879e4182836c3c3078a0ffc1f85061a0e241b41ea9060a6c34acc3b3535f8e661ba29aec3d1079a49429adc03306d14d660ff807f04750da62a183688ea70f642a185a306a207fc03c80330ea5200e4298802a6af036c01a829725b64d5696981088f03214c3c053538c0617f43965351840a04bc07582270a4a0a229a7c35107ae064c9709305269b20143c1c7eb0f054d2e1ea83d71ea14d2629185250db548ee2b8923aa68f173c199809d048921fe45488ab10fd0d0e39b8342a68b13cc39f8506a68715142d181ff00f24bcc11c9341a5661e9299fd3350ef54cf695187450e594cee1ad84ff09fa0e3a99cc6a10d661cb299bc07f04714cd645287cca66707cc998c0af01a9495e99885490a8a495a998d14d0a82453a997d32f2492151c942532f8a82150c925532d81e6111215dc33105754a561969294a6570afc91d532982fa05e41df53278fda4c9645a87c083a707040e980d4a647215c990c8ab0f214c6e2fb92b710514a8e36586c90a69499e2d485e6844b080c112523b84064a8a83bd06b24924c6c91d506ba0d60f341e59076a0d7499c1ec906aa63f06bc060531d82e6127298dc3d30796418a98cc5cf0bed4c5e2e7820f048d103e27f80b9081d4c56368843f096d4c4e7ea8ffd07b23d2293ed27d24920f5c83b527d87aa0f6c8315073a0e649f41ec9244a62313cc0f592950a0e4c3e3fa885d90be2172986c6c702ea0bf2985c3370dae1754396530989f60cdc36c872ca60f00fc1b852f78a2e4bdc2e15305852a036408553038ff60d9a980c6cf0e594bfe43987a6a5fb20ec45a8784a5f71b941ed85c2a5f3201c3fd436386a20d8a97bc871114a218a97ac6e50c854bce0fd803104154bc62d085bea5df0d441b452ed8b4616fa972c7ff10e7225443947b7a5ca1eda3a9c23b0f6e1d4c3fd8368a5d71a0c09d82d2a5d3034403652e78b1216fa40ec81d25cb22943fd52e38326024a970c547006e0da296fc6270db20a2a96ec0db02154b6e2a4829704154b660ef81b90a0a1e6c45a8854a5af0d5c30680db086d4b5608592d38f521dfe43d877e8d4b207445287668d331a64352872ca5a3064c1ed8094a59f049433392cd82921a54965c78d10be2282964c331024619a415e92c78d2a1f5c45a889680e71b3425b407180e6003c03852c58b26171634f86b10e5917062b382c500ba089a286c5c50a1a1702961c5a1079e170a071c0e501c6075a207c5e5081d4b0627f85e508254afe09882db02d14af627f840e901b214c40652bb8bd2165a95cc70d0bee22cc95bc8b510f94ad6452881c900f1d4c40352b3914a1eda41ac34705e91d6e3ad883490df15641c047558eaa21ba3e8c75b0fa120263aa8808a563207c44a8832a55f20744528870a55b1ccc2fb48238c0a165a3afc75f10451f3e3e787b9912a1ee2955c0c52553216c3bac8850ee904e609a813900554a9e09b8133005504b6097812d00554a9604e80c2a547018411352a189f610541d7840ea53f1f7c45a88a6868b0cb41a2529d82f205f41e1529ba536488c1ec9204a5370f4c1e6920ea533080c292828304514a5e94b8f5500623cda94bc02f006a3ce294ac1eb0685) (ReplayFast.packedGroup 6 0x1cbe58283270e5d2a9e0ba86c705fd1cbe3978c4916e2077c1308aa7286e306ca0b87f50eee4f72a20c19927ae0302a1fc175093950f609882d4a87701541125439875e12d2a1bc25f0e5d4c7e98f8198a86b1dd43f9833ea867159c112542d82ce01c2987c7371873079c61c4c4d824a05225e6c78702851cbea168bcd0e5e0c9c3a744b982fa12e2397cc49179a1cbc6268b7103be50b460d930f26e550c60ef8508a85f17341fc542d86962f32a15c36107e150a62b8838ca84f071c06a542582e61324628c6bf09392f365e68327189a2dc46288c1b03ba1d049b987f510ba14246245423875e12e2a10c5452752507e97f85c298a30c7c5e6cc4d18a21ccc6248bcd183650760f5940d868a4c3e3fa885d0a110ece1d98084979b0c745e64c25875e103a5e6cc25189a31443998b711892133c0ef8505261e215442d8c1b264a220c12e8253154e2f342e79319045622a29f0c3af0bf3061c36c84b88be717e437e85f2a6e70774621c741068930e61a28c3381861ddc3fa4c25960a0c9c5828b711892077ca0684bd099a130c6198c4318722a9c61293e10186025c04f9372a7c3077c3ba87f327c2505e3a18344984b1b3462481df189a30942c4941d084a505aa0ec73f075e12e40e3850910b2216c40a8883073617dc1b985c70825506e1fc839f07dd506632b86f6a82f0fc48ae836b0b39505604f83f8a827027c9ffd3ff018550463ba80c298732dc462481df160a3094a0684bd099a130c6198c430d9a30e41f8940f88be1bda61cc41b082e313461c85890e7e17349fe85f6a81b3124582938727c1502e2a68598a813220c2fb540783324c8c28254058b9a0dd41fd53fb8fee22229f1c7510ff54f8618f8c1a8f0f4c843c34b0598a24f849f184bd18921304621817d27f62c14a01c1ed02260692a00c0c527ff1dd442d8508a7f71cd40f293fb154e142442c885b10c21e243ba87f701864a540d88c1b028607c49e053fb83ca07bc0d280f727f60c7460d53fda7de14229fdc34302964fde3c687f4a7c74f8c9fb8c1aa7f305440eb53f798a21cdc45c8c48a7eb0dd41cd53eda76201b29f1c31d27c331445b893e316e231449f68c1b0e6e07749f053f38b124fc62e685f6a7df217444353ed98a22dc4612825d154e076c129825f179a31349f5c09d0e66162498c93e9a6ba030a9f3c25d00e14f960688070a7c7133c62453e1868a1fd442e850518914f7e2c49318a7bb1fe412b8bcca7b7174c12353d981864d742fb53d78eea1e529eac75b10014f4e186828aa7a31afc24d53cf82164f360038092a79714149e4c6eb278f223c42b53c5a75a4f0e95480c2a78303dc0d253bf8fea217428253bd90061e729ddc5a320ca4ee63df879ea76f1cdc0ee83450fea217498253b590ca21529d9c76310a94ec6028805303ad4e2e3ae879ca6e74a8461c52aba5564eb29b7c1b910d14d763bc8888a6b7176420853578a8e4e6a9a8c87b0a2d4d3e2ec8608a66f1afc437531d813e030a988c735260b133c2825303824a420a97dc8830be94bd63f48860a5b703cc314828aa5b31ba42a086eaa5a3151c981424f8676093a93ec1ff26e541b61ae906ca10713cc96c507384064dba45fc02f25a122f62a092f49177150497d48b9865a4c4245bd27d20e522d627d938a91670f4c9ae48ab87b24d6a454c33321052296098935086870cb41a1489d83f64d5a1b4c35106d1225601b934e910b169c99b486f89ea4c7242fc35310dd214e01a92da909300dc98242458666091211dc1ff047508e60ff82388ff3079c952437f86a60dfa1c1c35307050af619882bc848f0ccc12343ab86aa0eaa15cc33105710ade19882b6841707ec1054279840209e21a0c32d06810cfe196833e86cb0d441b2443586ae10d21c0c35307010e161a9838488630d5c218443386ae10ca24ec4f509390fe627c83f8893313d424c47918ff21e423fbc7f90fed1fa63fc87e88fbb1fe43ee47cb8ff21f2a3dac7f90f691e3e3fc878e8ef31fe43bc41b990be06e23cbc85f0f2d20be42f882e9033217c424477790be1dda3f5c85f10311e3642f878c801b1fac00647ad8fd61eb23b7c7eb0edd1d76429875c90a3214c428476d90a61db241bc853106d1d86442876091072214441482d910a20b240bc885102d1f1e44287c68f6322143d847d5913a1f5241ec89d1079205644e8814911f22ac45448439156210a413c8ab104d1f8645587e090cb22d44324763916a1d8a420c8b5108120ee45a883a905322d441447df916a1f7a3ebc8b50fad21ee43d888e909f21ec427484d912a213240fc895103d1da644a87688f4322943d04751914a1d42418c8a510611c3645d870c90db22fc386486b916e1c32434c8bd0e19219e45c870c90cb22cc386451790d2145a431c8670a2d1e8e43285168f43218c28b479f90da145a3cec86b0a2d06e63d081b88f371e7c0dc47918f4606e23b2c79d03711d8e3cd81b8809f1d8c02747618eca013a006c76100191d763ae800c8eb31d6400647578eae00323a8c7510019141e0ef84f30a0e215c455879102e2065c45486c10dd221549d7c8b50fbe0a5417ec32f05f90bfe19782fe893f13d424f449b89ea126a23ac4f708e911e627b847888ef13dc23b447b89ee11ea1fdc4f907f50ea61aa83a8875b0d541d643a786aa0e9a21bc357086d)) (q (ReplayFast.packedGroup 6 0x320e641955c9a8b382c6418e5b0a96152472584651cc90cae70580351abe0a3c195820a9907382c0fd8c831cca214c6418e651b5a357c14787a910f65562641ce0b006a357c147845f1c96152c64187ab0415320e705854b006a200c97783d51cc128560af82f28143382c050832b8a961524725845f1cc9028670582ad006a357c147820b0f5655347328e550f02357c1478e0b006a555c085810903b207ec6a2833706560ce419d83350caa196c66b8a15190631845f094f902e2048c3ed81b9014a02843ae4e55aa9a399472a955aaabb116c72d4e559abe0a8c720861908963952aadd54d1cca382c6af828f055a00d410587ab10061e043d288312aae042c22d82ad2aae382c01a8e5b09a2132497784371c96115472a5559917a39826d6c60f1b5a3902aabc0db01b23954a0f8e40aa9b382c6af828f055a00d410587a910f61eac3c08e472a9a390406c860f1c1600d46af828f06720cd432081090d0e04fc179554d8536357aa0fc337067218a60798629051938f62a78dd9807a0dc26d6c3370672182c306828d01e63952156cdad1bb2357c73095571c160ab473285490542390414793a92a9a507c3d386e510e616fc71e93a90f561db43d292b300624d0c83280792a920be42e7808f03b622a40cb87970f91507eaab8e0b1abe0a3c9d4954d283d555e2d18e3caaab21cc2de5553aa8a023aaa6c3db2a9a396a3e5c7cb10d9554608493970c81553e30f8286aa9b0f642338e4aaa9751b4049554980f2024aaa3c5a320c955163b487a6aa8715941c64b078c32038421a4aff96022bfc2608b06aa830cdc19a85c301261b740c58328aa7f1dfc3d4820aaa7b183c320553b8a92183ca9cc6411127224ca9bc7ad0415357e19c83351c8e0bb40b38d5eaa6b0cec19a80d10c0a0992a99c48b05d954c635782eeaa5f0ce419d952d80aa0882a95c5cf0be94d6e20c935aaa530cbc3608864aa4f1fdc43644438a4a0e2c22184828c47189c31155258d821baaa91d0cb24560a5c89d55218116076c0cc551f8cce1a32a33c0a928cd54763ad8516a78f06bc06153118e6a077c9e39310a98b07a404f94c50a11546e092873b2a330794a8bc1450f1221642845515830e1b6425b55138e6a52d2055c0ab015a00aaa88c17902ee543e0338065005554360b886c105f9542e34082d6aa131cd42608504a4c712fc1d09262aa0f1d0ca82c1e90a11540e338812b05795406092866708f153fe3ec87e28f3313443cc54fd8f5a1e7aa7dc85910b6226c44186950e0e17baa7cc1230cd20af29f8c58727e153de09d8482a9eb130457754f38d7e4f2aa78c1e5029153be3338690a4db048ca72523da0c222cc91e83d924d953b607880ed03ad53ae2c4839aa9d3132c26684bf1765539e01e806e98cf048c0928c66a9cb1ceca26c1e52899538e26483aca9c3078c1a154df866e05ec0eb547989d20db41f85299a53251e2a6ec4e9289652f401554db8bca02e42085399a73218ea1d9c0b30765529e09594a6a9b30bfca6bc7e10fdd5356363943ea8a31384a2854d3875e0f9a97dc4d10b6e1ccc0ef931125f64f2a2cdc59b0a3216723cac09d28221e5298fc1db0eee1e5c98f54d18116076c98892a90181533e0f493fea8e3076c07f947102954ece279812527661422a66c0ff03b2065aa65c1df2621532635f86eaa947528c0cb4ba197422edc2688d0a9743133c2658ba0a98f0a2c96f8629096d53161fc882d905a216aa61c20d04ce0b5aa60c4e9297952fe167867d051552f60bb810f034952ee134930ca97309a417e54b3825652caa5bc0e7050952d628293c7a78e1ba2a59c4f7065e19c413482bb29631f7443654af888a11b29e5c735279552b61af835d096952ae27481c5280552a60d880c2a94f19c415d47878036046a0cac78703295156a2a882aa94b06040eb4c8f8d821afc64753d781864f5c0cb54a38f2e1f9a3ccc1710d821e640cc52fb90b61c0c97d4507899e141aa50c49d10321f9aa31c3fb07f21564a3183aca93f0834118549d811e526e3b7880482db1d743de40fb81f605b2a4cc81f0ead525e2609390a92b015c9b2549380764ec40155491a78e1412a47c7890fe20d12a46c83d10b1522e7fd8f7f04563e4aa44c84310ad521e0f080c2a90b0d140cc87970fe9520e27383f08fa3511c1b347598242047c13b87d10eb152062e793170f8217d2a3fc17702f200aaa3ec123029151ee1b98412a8f30b2414454778eea1e6aa3ac12528e54f662c493d8a8e70524a38d44901854e9628493a5029551be2e1946d8ede21e2a35c67b0e5951a61d094678ba60fe2311c6230e59519694e8412a8c71d7c3ce54618066024aa2fc171033151763908250a54b216c3ba92a4a8b705c436082fea8b3223c3f75457902e216a950d2a1075e02dc05984b5088200aaa2ac83d08f5514e3b7879ea8a31b34a11c17d2845513e0f4944d8a124e940a4544b822e0692a24c7890ee5511e3d68804a88b4c943b85443868a50de9fb8148a82f4a9c16a541581520fea9eec6d9097505b60b6819698930dd4338812b08f519be3608171065e133c39a81df09e6215442b87df2642223c17f82fd032e066437586e925b201e42d1860f01b2022c2df887125664cd43d0823904ee19bc2e88864983704c41694b718b9a5052582d3fb0be91e6637587991161) (q (ReplayFast.packedGroup 6 0x4b7c99c85990a4a158c14586032611563601e803f1ede036c7c390131b323fd41b6801300224acc4189591051e0a447df95990786123c21b860b2b195666295958cab2300f4016803f1ede036c7c390132b224b52acbd3390b31565603d80db03260f44248810b0ef64ad441883ad2b27145421b4d99807a404c03d803d007e3dbc7c3836f005a004c00783d31b32024cac8c19308b240322cec5970b3a14942b0828b06064ce26ccc3d30b42151403d81fb1b3236741ab87670ede1db495a88790f5655cc1d685bf0b8655d424884950bd21ccc2e6935f2022165c453855510ca18443ce558d85160bdcac6558f8aca0e2aac6d5471f5d562e3bf876a8f371d843cd52d5a5aa4ea2ac4c60d01b6064c24892dd086e4eee418877a90a3150414782951eea0a2c17b8f7303fe4eea26cc60d01b6064c45d887110ee21d4418878110a221ec21a8105024a150430680db03261b9408284d929ca18ea95dc5490b321a1c31d888d10e64aec2865587871a3d823e9c8370fa5561636684b2aaeb14fc105829104563efc7e88f9b057e55d429282269cb716841e995732b06396c2df558380f60f4c047558182ca054c0eb557380f61684ab9557f85360a2c17b95471eb155f62d083aaaaf70afc113557985223efcaba957784563e6aabac28f05120afc7e8557387a60eaaa9fc83929ef1e0c0845355a6aa4ea26eac3d906c9373e34194f69b67146c28c83fd071636c600c83c09b4f00c47a14da181420ce419a822b05da0bbc0ad86ad1b1d0ace1598db285e3152c01c820a8567369c6db854b00720a7c6d88da101b20a441598dd52a7e0bc2159c2910a9600e40508dcf0566082a3c9d5590d210ace30780d906a207f43d287ab0f524cd43c0880310f6212497786430b661e842ad879305650bc6154833706720cd40858109031604fc194864f05e155963079564aae309dc99a87a4aadf0d0c3b187eca90b0774a4242b38c1e09dc13c86430c820acca2d86e10d2a226c3f147938c1e03643d287ab0f524cd43c0880310f609dc13c884902124bbc321864105660be40ec84d10e62066434a889b0f2555b60708619086d55a67328868aabb0f2c2d085c2aab31fdc451554190f621d2961c73d0d22228c705c7f70689370e39e834480fb0f541b4404583fa01f4022800c9b13124421b4d7982ba01c214fc29f1b4d352e19b83391a950a7e133829f0a96152473d82a31da935d63d688529adf149428e85989acf4bbc97285be9a97187c1518286853f36dc6b38d4b1b42028401c941f03fa370c6d9829f1baa0a5c6b78852853f0cdc19c861f053e0a1a6b7c60d01b61e943d587a910621e0443d843525ba0424320864303b21cc49674d67866e0ce415094b69a9708ac05042ad90e60ab2404c5a311751e8e24883ac84d7064caa440a184d6359c0504717a5fe16fa135d559014254bc1358716855b0eb404984c9258509ae050952f0f462024ab7955d2ad214fc6a5826b04160a4c1488d9b08d63542135c7a710e61eac3b687a5256a09ac40483e507be55bcaae95690a7e0f1c6c48d79258616841564c5386760cd41324809aade5574ab4853f04d60f1c0508e0b1012082c3d1828f2a5e55b46b78d7506ca358c40287ff0b4601e43b788732a812026ab7955d2ad214fc13583c70142382c3d5880318a6202405047a38f460282ab7c0a12a5e55740188d4aaadb54bc6a55569814254bcab4556b80f60eaaab4d5591b1d559e43b876d10bd5576aae80a08e2f1ca438b833b066a074c30482649b5b1ef43b6954884d702846d6826aaacb1a1c3204ecb80f239ba406c80d0f3939862d393b926b11ede3db83649aeb0e446ba426b9cc209ac765853f0a7a3862765cecb0a9638c2135ce6104d60282ab1c12529de55869658144aabf1a1c1788e96a5cf14ac32f4d679ace0cdc19c833b2abe0882135c33706720cec1358d6725ce557e00d828d0a4a088a973c339067608826b3c3390676088402a8d6684530a1c1428525003608a273dc33706723b54aa78e8284d709aca978d8e9b03168c73d485f80f2023a135d55d04d62026a978d6e84d709ac3d1d52f1b2509ae13585a32abd09ae135885f0f461864404485faa5e35e2404c0391c160ce419d8221044654bc42f80190a4635d46c0880707860e443fd84a106ca0f546c447a384d60d44ab182010f46202442fce0b06720cec11082232a5e010c00c85231aea35e41e0839107e6217a135c03906a2558c10083cb0b425584135879d10c6200c43992e706c9558e7058339067615542ac822900aa35d2ab0c3cb0072382c10587ab1006314e1b283912a5e35d2135c337067209bc1358c52aabf54bc6b1555daa5e3562730c0a11cc20cec19c85190445556e2d187a0aab336b40505557801e0dc2aa6c5a70755538e29183c09cc3028473083709ccb13e405481b89cc30ce419d800f0441396e1f98e55817a17a42104e4b8a923cba723c437106e1eaa720c71f0392112422c84b69c170ce419d857100c208a26d6c33906764d8a156c07b29c6024a050c0a10559357e977953710093516068806a86ff15641bf4c8380ae0e32195c07b01250286aab832b0f4a4cd43d4887b1abe0a3c70580350f561e0408581091a8a02846418e64814302840ee8d5f051e36b432186410e6e0d1472387f105361f6472094f904ed) (ReplayFast.packedGroup 6 0x1e8ea0487f28f3707ac3a186bf09820d0c3b0d4590dd103a607484448dd70afc176466d86be4cb230bc25d05e916766de838f1b5d144e02b838886fb16841b7c5431acd086614a930c842f185c360827883774dfc282412980c250a206fcae929ea2baa024c747260100fe0dd9426801b00f401f802d00260044214836d1b32183409480df1eaa35746ac80db042e0a3caba8f7708b23e040c98219050a0a2c15f8f71001a3df41e083c3091e10dc41c8783020a04fc7bf83fd07fe373c31186b5091900360fe803d007e3d5422c8f810326036c306802d06ae01ec1e884910a2620e44198783001a2134082804909ae1354371944c84333e0421495151ee60f0c7be84910b4e10dc958877c842f00f401f8f55005a085c3c092dd03261e6a10bc03d1f0a183444888bd0f35037e0948d9901be085c10c82970a9218341b6803d005a00449d492d50f4a1eac3d38193256a20c43b68873086e123c1e184591fde396c7fc4219805a037c6cc8549042e0a5c0fd860d007a0d5c429889d0f4a1eac3d488310f0221ec21b843525ba190c32084f5024a06440c681930e621afc33386eb115a22bc41e881908f6127403d875d008e06e422c8d86842f037c6cc8549025218341b6803d007e00b400882172aea086210bc03d007e085c7ae42198432082a10bc011007e00f409480df1b320db41b780150026003c1ac821684331e944188437091e0f0c7b1849106f9085e6aa8d51043214d4313957b042d08662a4860d06ae149410c83c31ec60a6c2aa852503f60a2c17b8e611eb10866306848f086e20e43df957f1ed9037e6cc854903f604a4306836d06de00f401f802d002600440078357000e038406d80df1eb608643b387a510e2082c1478f5d0b3a0f041e192df1eda19b429285552afe1ee443185a31eb119b66aa8d510cda3dac115957b1ead19b62cb85990bb24ce22cec54904163d741478f631eda35546a885a107a6560c45d85bf0126076c2f481970b3a4c847b583470fde16249b98c928433004401f803d0252036c0708f5b1b320db400992b3256a08641478f5d1eda55fc292876107863d8c2d0866c8ec318341b7803d007e004c21484591ed2545437283db050a4aec15f82f99ed608ac7ab42198c1a1524016803f007a036c10587a910f6190c22c8f690dca3db2094cd9906de00f401f802d0026167c10c812901c2036c7ad8f551ec60be43d292b50cdb1df41bec4591ed10be62a48d551aa214ac291820b051e0a2c1448f5d06060afc10bcf5704563dac2cc85970bfa4ce2094cd99043214ac2cf860d007a00fc0168013001e0d5c0948f551ec607ec2a4807b05f21e94105828f2aea0a2c1448f5d05ee0afc7ac8f5720ca39843de82170eb90be6291859f06ae20c43d08751086a11bc1be95868253366410c803d005a04a414a82f90ec23df217ccd990a9204a414a82010b3e1834016835710a622743d287ab0f5220c43d0878110f610d496e86430c8219b40c887310ab24b3a094c03d02520be43d18d750f46152401e812905f208642cf860d005a0d5c41c879f086a19b41be88530f4a1d4403d8ff28cdb003c291846f071a0a5c10c803d005a3f84aca866c8f4700f410c859f0c1a3df42898833103e1e6c3bec07b07a21e8a289c03d086e12443cd42f983f63e12094c2190a56183401e802d00260d5c09481fb0a263df44288760825315042cf860d06ae04a417c87a0825304a401e87a510a63dca3b0d5950f350be6094802d0432148c306803d001e0d5c418843508de0e3417c875106fa3dec7f082972b1219b622c8fe485f301ec7d14129805a15042cf860d06ae07fc094804f809e1e82094c1ff0b3e1e944298128809f01e40ff92b320ca013c11c42198b3e183401e803f005a003c1ab82f904ce19b47aa8f851ee6036c2a081ff00f24c2483282390252013c3d04129807a21c4ac6404f86ae20c43a88437086a04a4052821906fa4c343f0804e8cdb0be4133800f002600b401f803d06de366c2cf860d06ae07ec2a4866d0416036c06f87a50f52354c6a78f6d1eb24acc3d0887b2686419432186410ba21b04398866510d61f8417e42f9807a00fc17c866d01c2036c7ad466d8a92003c009802d007e00f41b78d9b0c1a082c3d4887b0c82190c39887a710e607ec2cf83570f4a1e844188523086e10d427a846f0d7e0e343be88bb0cda11647d4466d8cda07ec03c93430ea20ccc2e88129014a08641be87610e191df67d68fe900f20df43a842f9801e004c016803f007a0dbc6cd859f0c1a356c7aa8d571f0a3dcc7ba80db0a8207fc03c87cf05f24c2411c877d10e6563645d879b88b23e023bec0db0c1a0d5c419877d10c61d5c21a92dd0252029410c837d03221e6a984c5230b3e0d5c3de87b9106e1d74431843508de0df498447cf84f21f3caa34d9b9b3655d6aba8293052a3d52abacf5b052e3dd26cdc28f0a56148c306835705160a2417b83371b363d547c28f7301b607fc03c95471eee1ef415f88370eba3dc421a804d08de4c261c68f7a9b3716ac2d485230b3e07ec14b85491aaa3db47ac8f5d2a8e0afc3dc8f5710c6156cacb8f6a9b330db41b7803d007e00b40098011001e3dbc7c38d9f1b3636647fa90132b1a1e949d49575051e0a448088fbf1fa2167498485230b5216acacb53099b36367c1e083c30bb2)))) (q (q (ReplayFast.packedGroup 6 0x1fec455845f1bd509ae30f80e7054a0a2a022c7651d9a38cc2a58dcd00660114791826b1975011622d804484d724c47918e01100a1dbc1358e7c9263118c02247e9900a1dbc049426b8fd237343b28ecd006609aa496d54929360da2425c68d1136219a3f4c92d0ecb117c02244d9809a157c1c0418f8c1a2eb496e4045831e3b345248044831f01146e68f2d07b6063a022c0451d9a3cc46e684611c02112478d84591e4600bc73e8f2d0b4613620c7c4591e45029e3ab881f2ae5011602280331b990116798854725de200443d80450c1a063c0538641052e38ca13cc1e51961063e0c780a789fa029c10bc13f16ad063e7008f31008a18342a392ef100221ec31d89311a2901160c78f310a8e4bbc400887b0ff64cd440280a71a9213f427884fb1e360d7c9968e9115d2183c3c1854706a20a5442480d90c8619040ec8173042e09e413b84c90936048c422884b0fb21fa43c894f9008a516a0c7cf310a8e4bbc400887b100a1e0c3fd933506a2029c6a484fd09f62d4478d835f265a3a44100860f088e3c8c2268e01052a212406c864103b2063c13b8765099e190a3b2c4fd09e213ec27f8d251a3604aca8080a3107a1d925a8cf310a8e4bbc3fd88310c1a10dc06d8e0116a2345622e8f2296a3029c798854725de200443d860d0ff620c4218843701b62d447964b578d0e12325a8c4bd0a8e1c7438a84fb0dca1bdc69b951b0c75029e0538d90969b015c99d4b3f8f0604121d3c5a1079e12441d34b31985e2d9c2618c2c95ff0f3497740a7814e059c7554aef8a4a0a22574c44d1c0111ce27e84fb09fe0efc1de802107eb14ac22241d5a9ee2012080c61f0515037e01780db06ae345445540a783aa037c25e80a70dba04041e3845d08b2111c22d8ae91c023b3478d8f3101b600dc30692e10ff620144188783086e042435f828f052a3aac1fa886f108a212c4208f2d1b9a1f643fb88550dc20644a5383430a0a2c3458f82e116a10fd606f8101078e2ba42238f1b08b63cc4306845d1c02036c22c8ecd25c21fec418843702e6029c35f92b5006e0d440ea8d4909fa13c427f8dcd1e5a064403d86e12ae60fd4773838f1cbe0e240fe80430ea10fd6239847107ee0fd49b74101814e1b7406f84fb09de062c0808ae988ba1164223845b1c023b3478d8f31006e4b8406d8d148203040406f492d94923b32053c0df014e04065248ae8814f029c59980df166e13ac57281df09f62cc40b98f2d097a1bd4798845d08b2140c7008ecd10aa215c01b892d06d21f7c99082950ff6066498692b32a8e39f2053c0df08b60402051c0a3014e1d42080c0df09ce2d4c2748aef03be13ec5a68b3f1c020f1c79681d51e6215045ab868708b2111c57f8ecd1e3604041b4842b27312d5e5a980df097a07545ab866719631cec2828ba990b2226c34a4b3f88ba037a57fc459088e3b3478d80370a8e036c3068cb0925b3cc406f892d15d31164766492d89fa13ec01b854725c22014400878310f6042432180d701b6182c2228f1a81bf3c8c27d8ba901be070c0e581a508c63c8c798892d12631b94796492d9aae380479184fb1752037c6e68d5b15fe3cc40c581d509fe2d344968931167e2d4c25f810f1c660a4c0188e911aa23c6c21684911df2359c14585250a560f1403a8019267639f4773954906f62ba26b3cf23175213ec18980de9ab7355c7008f2309f62ea408c80de9aaf070c79184fb1752037c0e593c095ff13ec57f4d5189fa13ec3364d4f89fa13ec27f83870712148c00c83c497533aac5d4871d0e2a1bdc68cc31f0c9e0bd265dc3d725dd2ea65d48eaa996304245d6d3970c852ea638e871505521bda5a8cb53160218dc5a840df81be2ea45a484cf16992ea626184c916a507560ea8eaa96d31ae42464ad1817a1092522c2d5050d1ee60ef8b390a09075665d8cb115a207542f487b91e5a346479187151e5a0f1c2f4871d09fa072c27d8dcd28062ea4286887710062da42618193148a34a470088ab0dee11ac7664b699e5a17a428688770eda13f45d6832516d239f471982072a912ea627e84fb0982133c5d44d19878e346265dccb115a20f1c0ea85e91e5a32ec68cc3e107ca3be47668dcd00660df265dccbb0f7134569a6810499773c8c27e81cb1b9a500c5d581931c02056c6c84cb183aa1c9c38a860895a307541308ad0968b036c306938a95a313fc20f8f0a949337341ec8f2c83ab075427f841d1e1507563dc84fd03aa29241a38cbe949313f469588518e8650720eac4fd09fe0d1c0ea873f10a232c40f592950fea1fcc42e888314922b4412a8b450bed292627d84ff09fa34549d69509098634641938ba490a31cfc1a384fd0b9a17dc44487f72756292455b8b41097a2142524cf0b01a236420eac34709fa13fc68b8cbd17de2b4c12a8bf709fe13f468b80a917de2b4c3a085cd1492292c0ea81d10386072c78585f701a2221c43e8889105e4c943fb83fb07f2091c1a28373073e08340ee8063010a53745d54bef8e8217340f38b478f460d125a2c4fd09fe173c2e68bee96831cfc9d68b39a7de17da574c7690ead2b9e0d3850891731d041a0485189fa072c27d93ab1976130ca018b828f7313f45a184fb16821ee45a2825f16361d0c45c84c309822b9c1938b468f7313f45a1873f09fe2ce42e685f711121fdc9d583471635) (ReplayFast.packedGroup 6 0x5121f1cd391779049e1f181271bad0f8e1f18127008a384422e8e2f1aca118470e4d6587b6168c03c853906a200cc5688e3b089a38ac45587530ff620143ff82f710621dbc439826b0126170c70984c92ad9356e372863a9a2b118c5244ae986a2168c0ff93bd11552b461a8880925ca22aa1f1c1271c710dee3068640824f01140938e071b2e08ac7578cb11cc50a96010811a824f2ba4093804506f60a941f14473857e08821f1c4fb09fe37d41f183e1077e0ef400c852308e6095c112822b1bb511ce27f842301a235521f1cdf906ae34542d1853f03f611cc3d083e30c323782239cdfd07b6168c018853f09f61d9c43895490b7e170c26484cf0b1233c21f1c3571a2a168c03c80310a7e07ec27d84ff25661e84aa382390c16183417b823d1c120a8c14580d70042006c3a883c50a464cec6f6804d044a376a152c37b15d2049c022835d09fa13ec99684731bc20f1c1528deb07be37d2152cd15006214fc1a883e306ca0a941c88dec87c7168c0fd87fb100a4acc3d087ad2a8e09bc9d4437b95d2168c0938031008a14fc27d84ff07c60efc1de801100320084291851b15a235946b393a904560a3c6ad8d7506f616fc2f4858908460d9405e8d87900a1dbc42f4d7588d6119c6ec8d8d1012367a6b3c5a309fe1eac3d3876d10e6217c72a85be9acb0f6c1ec8d6508ce37646c64d6584560dea568c4fb09fe0ef429183bf003201141158ad09ab701e4438887725661db411c9549047a062c112811b1ac2056c7244ad19afe3a8c729815b044a09549bd43e395d2168c0938031008a14fc1e383e3031655243b7880510f216fc115858906ca2b446bf8ea31962394a1f1c3c715d2168c0938031008a14fc1f195490ece1dbc3b692b3100a21e43d595470b7e170c9d482f70dba08ac2c4828f06ca2b447518d43868e0ca2568c3df06f50f8e0938ae9078e168c01880450a7e13fc1f18d4307be356c2df85c30bd235943d5876d15a2217a6b2c5a3006214fc0fd93a9045616242bc837b06a20d943fd92b30f42551c35e826f0c6605c417e82990faa1f8a6adc0310a7e21dc401822b25de0dea6a1c3c70e4e1c543048d4307e134e669c84c31a79350e2d1807900623c1c6ad887110ee4acc3b682391a86217a6adc80908d63c426a1c23d017a3a8c344c34704c90f8e1e385a300f200c429f84bd07c20f8c75f86890ff62014959876f2a8e08e442f81710f2b076c3ca819695d3377c0228e77045635947368ae91c7d33960ad811a974b039c08d47e98fd24bba40ec1db27ad1a2e95a957286f735cc74d8ae91c99049e093845d06f51a261b285a587223b6c3718d7e892f034420f43e98ab61564706838f1c3d0e0ea4d836486f7049c6f883e908b237ac01980450a7a0f341c883650ff60d5468a8e070b4216946f08d511bf200cc022853d079a0e441b287fb256a01ec70385a1075a125c68a88050ede55cc1aa8d43011e0e0c1bd81fb1bad0e0e01980450a7a0f341c883650ff64ad4ab983f7100a1dbc403807b09e20e0c025809303b651dc06145a584021e8430c860f1bf21144704449389fa11d60b3848c87d337b4152c6e31aa9049e02282a5024e37f46f8881d1c1237f46f5853b006632ec3fd92b507a201ec0e181cb034a11d41f483ac88eb345429d80331976200443d87fb100e0d546a184fd09e213ec24884931bf20d7c9968de10402183c67286890d161e842d283a510d220fc5d2847508f20e440258380974b13f427f8d1709862e9268ac4fd09fe156c2ac8ddb071e37b2672c60f0c761b94703481d9c12011429d84491bf218346728ded0ab22072672c4fd09fe0e1c2aa881d80120fa62d08e06824f11841f482a5008a113468a83510a7a00cc1eb8127103a3bcc77f860d25de1fec67287a103f6388a672c4fd09fe156c2ac8e51071e3b6240ec0450a7a33941eb80330efa20749774ce5889a36140ae8b57a7ca3c0a093c44d024e3bcc2d08f1e96771e140a441279ab635ec1528d5b1dfe0fa468a83d70066011429e92ef100221ec28a84fd02ba049c3718ed907220fbc66e84c116ae18ea1bdc42d06f61d42371c4fd09fe144a093c15d07ae00cc29e92ef1002213c43d88050ede1fec41884fb09fe10c421b800701ae049c3718d1b167607940a187850f12339441d88590722142437d847a9ab70a942d08f350a2a0a941f48d1507ae00cc022853d25de1fec4188491086e035c95a807b0752169c400884f10f620143b78d6500f61b8e27e803b02ba2d5c31d86410dc60a3c08d818b011a13546abc09f299d345622680451d723b5c762853b0c1a352468a800989220d543be88210ebe1d6c3ce8009086d352627e84ff0ab61564726838f1d6934562d08ed2996300ec0ad8b5180aa01ba574c15b01a24dea524c4fd09fe399c1c78eec81d313f427d80e89263039c14543e99dee0a940228f271492118476483cd0a764bbc3fe8755100a1dbc57486871b1a3bdc76483cd00f613fc5a883e9126217a45d6c0d1084924c6498858d072252547714b5189fe3c1c20f80bd011d2ba66c684fd02ba1232524c03308c23b22498c4fd09fe156c2ac8e5d071e3b8a3b2d3ef0be90a962318dfd1be20a9470342ad8a7e4bca152c07b07a2011429c85a1054a37e422a8deb00664bbc3fd88050ffe4ad43b782ac854b16841aa877d256a)) (q (ReplayFast.packedGroup 6 0x51e0a581a7028d54060d68196a9f30a5c6af54f78d0e166a283c7350a0d3b16a4d80610bca3b12a7ac48d088e120aa79c73d22a9510e02e8226a2ab078ca215129852a422a848d15521220a5489454ed8e760252a6ec4e10ded52960c38308a9370184112548f855251de35782f4a74b01749d25469aaea3e1aa2bc3452ab21a52a25cc1910a2311a7f5cfeb20220e447ef542986020a2aa13c1e50cd2048c39d850910b21e243ec889b1dee051414a8690a8471cc431b8690a833004400c806ea81b19a4091936ea8131abc2a9540180aa014c16b53d78e764f060f28508a77b0a5488153b3a5ca0da29d2c2c5044d4bce00892f2a7470dd49fa847b107620429cdc4491b9d4e66a2b8508a64f1ce49935397902e227a9a0c1e326814dee0f58094a6b70dd423d53558002526c1b1534d81ce0a22071c0e302354d063a1940ca6771b1c9da4ba9a9da111204acba90a1102463348694800302540008090a663015cac7532da6fe1422993c669262f17bc34a930991362202980c85b110617ba979c01900d54b7e092944ca5ab015c1c552d181b235da967c35125a14aee01892d4a56300c49aa52ab83ca4e9294cc1e527654a560f09400a0db16a48364e9183ce3a426adc5411ab52ba62a18ae886fb0f2c1be51f1898253ca87ec05d253141ce0f0947c9cbb54bc8394da181de397248ec1df12392bfe0198afe9a9314f46a44049866e0122155c2ab1b4132ee0198cbaa1c7150caae4e6586663992860c0a928d142f6274944aa177139ca0c506586664c5a78dc54b1e353d6e20b8df09b4f00e46d34f3183ba0d0a796c4e3284522ae1a888aa910b07fc442485383f6214a791c0af26b5397e10b8e5e9e3700e41b24d5f8a96357a785c0790b4608e277fc4a107853be62b085630e593bde33482ba9de7141441683fa9dcf05f425b4ee38a4e147c2c94edb80be0e22221c1c5037a069209ac01b026a110a766c5a907893b162b4838a9d57016c0eb4e91867e4c9c4544e639cc63f5273ecfa51e923ff49a18f7e9cef39dc148829723f139de8788293217939ce73982930522438a739d0bb052e47c2733ce6724020a5c8604e6785260a4487e4e639ff60e447f14e61814208ac7544e5d8396072472cc6230515395627f80af03ad394e0f18144923b130c282491b9236247429a4e5183ba079c0f18a6e9c9f21344194e4d97fa027456c4e49a1d6456c14b927e9c8b177429a4e3f813e17341fd4e3387c2380604184a70785357e01c8d5e9bfb1c4c38d86f6916b07cc45a950f09f652926f8c1ef266137360ef81969b5f077c0cc4d9b8e7653ba6c8c8610fee4eaa6c4c035052e063a6bbc60f04ed35d627d8cf11722133c67a4d61852e0a547094d4987224e8a6a3c0db1b11345641884349493036414893768c2b187c32f436786ce117c74d86af1a2a35ca1b3cd49071e0e4429e82170aea185435784631ace00dc06d8367100a1e0c154845b1492358417a813f02ce4ddc0828d47052235a26b0c3470c29351e6d581931c5d29261548a488c2b385c2ba8db5024e00bc1c783910a7a0d9c3ff8873100a1dbc3fd92b31a92036c6a3835307d213c40fd8eaf07b239b469c85a300f21d4c42f95490c2218542df82390ea205c40c885ed0bd60274025936e9a93112c75286af0896361468ac16719b70aa441a4a49868e142a10bc575042e049c6d742179cc6085c72c838f1a2a39341c88a490a7a0d9c3fd8cdb1cba116c733860d06a60fa469c8e3e99b70e3c68a8e4d0722292429e8367100a1dbc10b8e5909f613fc6a48cdb1ca20efc03a8e631b5e0f6c9714cdb89f612441e48cda9a930e3c68a8e4d0722292429e8367100a1dbc1e38daf032635223bec4912b261df26a4d5491c7d345610b8e5901ee0fa40e181cb08be11647338e5d0a7618347298daf034a064c68a83df1ca2398c004c5a10011345672e8e670e3a1c5473186f707b61b945d14217871e1124726853d14920e442248e4d09fa13ec1af932d1c8a34542258e67052a183c9bb82172735345627e84fb01b6036472c866d1c892d3632a8c20949300e470646eb83f6214c9a088848b3b0d1c1774511868e1baa1c7c38f1ac1142e15f82ee89274b4c6cc438f8dc63b6c06886e31db6393c02a838f0a4613ec27f8425083e17a41e3806d1dd60044016803d078a3ad41be8ed8871f124c524838e89272d34727805503a21c8c133849305a6089a249cb4d1c9e4daca1d8e1f092600d4148853f047a393c2ce8e7300f2082c3d292b3266a08e428a8510892715d46bb43e98aea15542ad8559092635845a6850b1ace0fa46a4838f052634526a4c5550ab615646b08a499aea2d346e6450b8ab615646b084930aaa393c1f48291071e366c6ba438f89fa13fc1c744938ab2156c2aa8d91092635242858e4f1ac215f60b3803d16a1142e27e84ff070d124e6c885590ab6142c52486af0925144615882bf1d0e036413b44938ab2156c6c884931ac1142e6f880370a1614442be4df18ab2156c28585110aea359c1f48463007229242bec57d0af64e6a6e6ce4f1b370154abd4d99806a04221c7ce87071e39126c8c5590ab635d26bbc1270b39358627e84ff1aee0e3c6b04d7589fa13fc74e838f1c91167627e84ff0b390fa627e84ff07d1359e0938da49acb07a49554d3983fe14e4aad4bbda91e) (q (ReplayFast.packedGroup 6 0x5a9e39d85049b0f361c1b256a5a33208ac8a256a3a32648c4115913ead43004c00d806ead3f15842a78596ad3b08c4b4dc7af0fe15a661159074ad2f005400e806ead2b15842f3569389863262b48c1492d1f4fdc19f568d80aa59cab45c84d0ffd5a260419687895a0622b42d2550456467a86dd08f214a08ac86d519da28e46741159246ab474a448b6822b23591d9639f87652b45594e64d96532a995a0e0549064ad0315ac111567f824a3162b3ec123024a31aa980c73f260214129abc03326ad46f62d085a32379593e06c92b09f33403c7c2822b1f315536aa68c429e8b3d141c88f4eaa9b4fecb27407f80fe55327cacf951f0208ac804538b809a4e2ab3dcf3b04563d3a3e8c2f10a9600e43e8537781b6151c9bb544785e2511c78d47bb90f61eeab3cc53f252559de7bb966facde3f32b3ac5430a7a45ba929c53f0a8a152c92956738ad60892b38c56b04960892b37c22b1f1959b6968917aacd7183c3214f899f5608ac7c4566990f6599e3068642accb16243d1546983be51a2b31c44705e659866e7848cacbf32749c38cf6acbb162c2c48d0eacb700dc9ab463d8c1a18f2999c417266551be2d1807928de023ab23c54324ad196632c8552abf7591cafd56598e7e2ce2b0fc1df2c3d1e8e3a087a326e558960ee9624ab7756ec24655fbac0657eaaacc73d2ab20d12b2bd5a50b0a2ce2b2ac5850bed594e0f581e3165959460f581e3124537360b984c31b9936262a481931b11593e3a085f4ac9b568c9f7d3ef0be5194632886b8ac970ebc2065649837a073406a5647ac06078c0ee8aea887b10f4246449b8d7e05cc264849aa5eb532c97a945aa26306048985645879a4872996c73b265a366ab21c5a907fe0ef277bcef72c8306b417e540789ba1bda920c17d280548f60f49406a0c3134456548b3a0c248f445983db07ae4902a03c08b099a501aaacd5590d2558fe3f0950cac7b4b6c6e753058e624c12b1dc4f72c73199c9b756378b6e5492b0dc73d2c3558d604f809d17e158ce31b873103ce0d0caac94eeac63078c0ec8a88ac3b03fcb0e562f89822e12b16c1eb0a1158ae39d8667012958a644d86370d2504460889366ab5f0c3cad7562790ca1b7c34656258cd2515aac7c04d2b1d588e0f494eca6f71cf49bd562183ba515ab0fc17128d1587613494a29ce70e44739561b8e623342b0cc41b07d5524626794908fcb220c3f25617a1ee45a414891fca7334e641cd561584d231a2b09c4c3194d58469db8b54856f048c15b560f879a4372898c4410975427684e82952261583630f8288ac1702bc20656098e761cf4666560789863322861c2932185515e39e9456815b02b40314c6d8cce19a463656058b6e32b2b01c1eb03be079457056018ad20e1aafcc5192bf110ee390848308760d7c72255ff971a130c6654c63824a048c63155fd931e283c31b8a16abf72c7c0ec8b86abf3146c2f3535b89a213246824ae78b520f02415c37507f620ac414883d10aa2b9c9ad55f781de0c0414249f5840a27d4a5289d2a67713cc99d891ca62b061c98a4c2d8996130461655f5898605cc841531589b64c5221dc43b0905574e26f95d2abe755649d555f1897a11b2af7c20505ad57b61079502a82b0dd4a0a8508abd715842cb5415905a5052ae7c2db2b9d57a6292852b0bcd579e07f9500abcb0494a79550183b20d143f887f50f121e5ca8055e3824619a4ab055e182e23992aefc2d305a204dc11255dd8e6a03fc26795d68f27538431b8792ab8b1cc40ef95c4abb7080c10282d0abb34dfc34955d783b2141442c88570f124c84a80d5010289571626786372b8a1412aeac5610b29528ea868171294539162f08e44aba710fc77355d18b0a0242ae7c27f18351a5e363817509351a4e34b86fb0d250a0e141862aa77f07ac3a184cb277e0d0aae4c7352b9157360be81a4ab8f18dc39d95c6ab97077c54455c989961402ae3c5012b8b216442b889b111e1a443809070a8d351a428155c3905a4302ae0c12329e15156054812b28a95246a489524a8ab0dd43389454ab7f1f6415d44e589ca1232a26c735289956f691392150722481aaddc449090556e62c5839c89cb10e46e744b989ca12e2ab0d5610d2156de39d8508ab6b008400d80baab6704ec16b5389825611e2897d3890a09424617086b89ccf399c848912f22e144ae73b9161212a0a548955469a64636ba0a5c14b28d156c618595af851a0aba993c585264d44be14a8297225d52c619886712962540aa2ad45507f555fe0f78e54a5fb4bf40a445ef8e7216142f7957f27e9566e0f2959aa62f1ce498b55ad82465132ad5c1231ded56a61ba95a78cce11eaad2c73f0a11568e39f8500a123399c84d4e739ce642420cac1d9032a0512ad0d3510c85567e2c2959aab3b00e4977559b8e7e4c04284465d8cba154aaccc7432899565e07781d6ab2b1cfca26529ba536417482783cb20a5564e8078ff107a63d3aac8c4390919563e2af8384ab1b036c21a558988b2118422490f701b64a1a965c14925961a42ac3c13b05a955fe3f58886aaab55543d352c7a58e540aabdc7d7057955d69379085079a494aaaed0a1052642baa0dc85d105e140428484bd0352506aa14c0ef2851556e42187eeaa5f13a4a0154098d6e5022a8dc6b70b35050607f8140829755d47b782911f7d) (ReplayFast.packedGroup 6 0x18928dbd1ef23e93ee622c83db1f72117c8ff4fb987b646dc1a983c71f72153c89691fd10a615643d28d390c1a47ca723ce470a360f6c1e384591f7337647dc4e4788b2391a8fdc605084d391e1ed8e4723e711248fd4e478852036c22c845f1c8d47be8f98db323dd391e1e983db078e47cc89691ff23f60f0c3068853091e391aabdc2972561557e33c96e4aaa3199cb624751ac7a4baa10dd33503fa183c06c87a10ea2086c6bb546b89fa51aaa6cc60d01b655420c0c181088212d2a44c24904490316180828c817f02fc0d480c4a90b1ce43f887f31136220cb6c8694a8ab18d42da86e6a88b1cdc0b984c929094fbe282948909394e2e9b9817129b14a4e38082fca1bf1cccb1b4ed5a7de4eb2767c7af04653b2ea2280c29d83173c74bc73f16725b7a741c5230a560a2caef4e7b9cf641e248ac9e913ce00aa489c915122600aa13bc5870461038607082769cf7492c1ec92849cdf491c1ec92809c331c84b4682d49bcf4154b2292069b6f423c8f6829121bd2f062a5853f241926162a1853d0a8e4a4a314c3d922bd0aae29485210b290a7e19c81332b2e19e416942758a9e15942cc404f8142386413a828f1cde36dc76793a926861e9499a829f1daa013c74b82a71bce03641078d76809f0a7c76a8e191b6e09d41478ecf27521e942a28e6f0b4600c405081fd066e0ce4741862927163b041ab860d009d0a7e13a82a91d2d09d613a829f1c3239bc6db8ecf2a8e4acc3d282ab275109d614f8e191b6e00c413a82ab85220a4c6f38ed505563a5a13ac275014238647378db71d9e4d0c1078e191b6e3b3c9d487a51cde4d0c76580a103fa0ce44c282110ea109d619d83390142386414f81fd001609c413a8bc11cde36dc76782370a8a4ea43d282130f410a7e70c833706720cd47418e7b0c520a7ca5b82871d8200c46f3860b113a0a5c09f955f0c494e2e06b8337067218a414282a11d82036c6f3533187fa4cc2793c6ab28153c560f181e714fd3c1e09883390e5a50f416b82db060e3682764c5d328a9025639d858b041e024404a8897034e55ea2e1c5a30b853a9ea3695489c5f07fc03c87509b9307f49c54217842e38ba6c6c4fd09fe5c8210bcdc90062085c783860509fe36345d68f069d1b00441b84217808a08ac7538d8d160a085c7938e8d1e2a0a5c312858b0fa215f47644f15824e3722746c60f0c1a3a346a88f14ae6b183421b47d784d219a436087d72e67225ca114ef78ef604123ebc7d70fbe3bda988c4cf2621194e32986490a695cc619d85e30e595cbe79f8f5305263ce2b90c565070d06160c29720ae5b10e425a54598dd251646e1572b97262cb407f8c20ae53097c19452cd8b164b32705ce0b11615c9e2b28c82ae4b21c4976572385d60992b90c18100555c7e12a8bf0ae3b1764af5571b8816103439081cd09055c660e384baa7bb061c9ee46d18da21b5429a57178bb24af2569cd2b04c22b4a65dc54719755c560578410a59b1c240d581b50dfe4b32b89c25529355c462238ec2ae1f11246e2570d888e3c92b85c4611bf55c263a48608ae0f015c0375705807a5b02967c03b02ba01aa1bfc37f100e4b3ab81c44d1c090ea627c84f507515c066e2844d1b454eee9dd92dc9bd311746f456ff8c1a13d427b84309c9f13d427b860d2df2393c21856f989ea13ccb7c56fdadea5bee41c87ad10a54f5627a84f70c1a4f541b456f98dca134a9ead3d508610dfe27c84f706fd0ea603d83a8adef064c26a56f589ea13dc06d843284ef186413b43ad8b420eb2a46d5a5291a11eab5cc0a92d715bce19c86790e595bc63a096d68ae301842b850b98b22163c29a508fa11e0a5c14990b8addf064c0c7553982ce057c0a545718ae20e2a94fcf831ef20e447bd508fa11e0a5489350f98a46146c2cc50dd8c460a1a312c5492a710f2687c90dd0792439a310c6250c421cb230ec7310d82516c94f86e88c37187430d872caddb079c06140b1821e045c05853db81524f6ab75d6550e0e1a52a0ec741283919ce33a86730a695ba61b994daadcf0ba42cd56e585c650f2b71d5830d4a55caad3c1252b4d4ff69fe9318adc307840a453f7a7ee310ab6fc73f2a095b7636696db8e8a1bdab6cc7070bed44a680a8295204d44568949114925b0f6449656d78b9e02749ec56d5870e5804b69c56d0e595b4677c8592ad9f080c12856cd802a0074036545da8ba0b5ab65c05b07115b262e79654aa8b5514aa45271a4e24a44248928cacab1ce4b2a56b98ba6519cb5c82468f9713e419985d30f96091a969c13102d1040e9698102ad8f079caac56c58b0a1a525f7c58717dd5b0e036805100ae1042b60c05700d959063f887ed0fb21f7cb2082baacaf1ce4b2b56bf85ea4baab5ec73d28394a8e2c8858f25455aee09882f4ad7320bc3e44b0586ce0112086c741160a0d02083c10d0006041a3dcc73f0f715ade0d783f8ad6b036c06c91e4ad671cfc39a8cd4ad632e1cb57ccd109923312b56cd331a7a13245da56758b1217ca87ec0eb21f958c62a59674ac371cecb0d560983c258c233dc7392c1104d633d8134ab9f19f4ae755d38da2574a25cc6cd0971561e3419586a93715c4a4d5481866652023acc1230eb14a86a5692a0acb35964ad24ec58ad63b12679ccf719e6130c5ca56aba44e463c115913aad5348a482a83d9240d))))) (q (q (q (ReplayFast.packedGroup 6 0x77c266850310aa20a4b38896f07f627e486089ed015e0d742098325131e3c8c504873f0b8e05cc42b93210fbe0ccc298802905ee4cec14597392976533450789b12726243a1fdc6e724a2285a04aca0111ce1b9c50b835b06ba582c4f6809513d20fec4a384b913f213ac93143fb812a27a4500835b11ce0d74b0589ed2ce225bc3738a1703be133428188551052430494c4095940227941ad88e706ba582c4f6967112de02a42e984f30dce285c199835f2792519c27689f9128e130c0ef850310aa20a43b183fb023a0dd44f88dcf090626c433b8095141d13b61ac84ed07e1519e3738a17279227e40b98175128e0c5c4ea53c989c25cf294cc9f924a31374b9e4a598dce0c9c50b48e78dce285c00f801700520094473891509ce5d32473c6e7142e59c44b788e7013a5d3425e8a0103d2140c42d877509d6251c04580c08dcf29644a3974d09be1b9c1ad835d24a24a644f68f232c16282420b85b713d14a66ba686e714b2251c014801f004a005c9e48a090b6e4a629e4d25113f259c44b7835906ba58649e489e8a53313a448a5251ace225bc473809d13f2519c9288a010e6a29644a386dd2ce225bc1998323062657f44ea8485091605d44f89299121d519e5008a59128e12f426096d8a4a31b9c52c89472ce225bc1ae974d09d2137c4f489f90b6e282492888e7083227b49e4d5c32b2d4946500873524a207a4a5a46e794021cd452c894724a24f24ad389f9098258dc3739467115d58de9288a01279229644a395a713f213041ac835f0c5a11b4089890f03ca4f2aa33c85d0a014f26a3393c8abeb0d6c1ae95b2a79327a49e49597ab9228029e4ca0109961cd492893c8a8cf5b1452cca59140149461ae835f0d8258da52cca592606494450787312e7259c44b7833306ba0d7c27981df099e141442a885d10d254a4b1b5303ace225bc1ad835d0b8e173c2e98a092b2e27b2928ca592602280439a925113f212144f8967112de0cccafa81250256243c4d88679272a5b92980d67112de0d6c1ae809d0152239c4f6925f882e582a928c48513e22804267873514b259c44b7833306b60d741af93dd09b6275425994ad02e21c6c0e3841313da02a42459303121d29661ad925124be29647918a08a4bf28040ef873513d21344b38896f06ba0d7c4f6850510aa215c4149321111e4304a3389f927ba2754a2f83d32a49494650081df0e6a27a4268818b0dba0d641ae835f11ce22cc28284ef10ae4f74990973b13a9296650081df0e6a27a4268818b0dba59c44b7835906b60d741af85cf0b6e4d149808857111e2794a9289d527ba13bc92f839124a125464a88a5912b959c612a9670ae9f137cad3574d86b20d741f788b313d15d2e3ba885b0a095d261638226ae8f0d6c1af8123024a5d164e297439b9e292a469c8d32b4e23caba0d74114c21cfc53457418e721cec52e567184a659c252cca5914c95cfe49e8dcf129d29662618a58ae7b0d741af95848cdf532c283866e92a3254426484cf14a925464aa84c112a15cee045945eae730d6c1af86690cce26c46e789f0ace3095cb385737823211b2b6cd5a713f15b162748946ace3239c50495cd13da027c500964583d2030c3ba885b2dbd58f60458d64ab9b1794ae6563793aa1afc9ee89f8ab9b0d6c1ae80b9082556de1ad835d0bb2104aad9c5d90815569e0be94acab2f105420552c181724b02a7fc10125b603bc03954eb85c219e419c82d305a2074409b96710e591b2633c82d10d92577aa53c1ed29bd52860f695cca93b54340b886c12941510e0098011033a06229cbd39707354ff616a856d0d06320a9fcc2df270102563348094a5fb1cfc2c293989b973ca41ec8dcaa5cf162c9cc525381060f121c5c3df0715423e255846c9b6f423c6db51ff8a364b9a8fed2532c62453429c914a8c8f191c32685349cdf39bc83a51ed915600cca4e51e78cf20b5a672c2a719c9479603d808ea13740cc0c9909aa3c3049497e95a6883302bc2ec84192579477e04f9405105a5b7a8ead5a510b22054a7551b78b121cfc9fe487f83d256da2f8c87f0be146ce09894429d0b1a0cad94db79b6e453a6d6cdad2a8d36ce0fa92d29a8b09a4a5d94ff294d16f600c801100d9033e6d983d907a647842de80810106006400891e3009e3a147d980cf03ae05446a240cf819e058c97945bd87b236cc2de8fb2a24f107c130841c8b7b36cc1ec91e3078e034420f83d91b66478c06883d323c20f6c8f391b7224e45fc8d985a30ab607f41e3853907fa477c1a9844723ca475425384270bd2116c8f6860d10c621cc2de86dd033a13ba8eacdb307b2478c1e991e108020344038804f1d0a058c9fc51279b660f641e991e123c60f1c1ed91e723ea013c742912726d2181c21380d11f65449e8db8db307b20f4c8f091e323e6477c2ac83530a72013c74283db23ce47f495987a51f660154a1d80d100e208f4124806d224e46cc01d93a924fa0a3c6db860b23aa1bd40b0936b272604c432f851b1c66075a8fec3d91b6647f4a1d8fb2a3fb36cc1ec91b3047a3c2a8fac5ab094a0f0a8f9c3fd0ae146de1ec8db323c647a430283d91b6647a4a8d91d49f73020420083be9c8f18142cd4db39c8e0f6c2308459217d0e2e6d983fd06e2003c00894e30715391e1e383db07a6391c0088fb906e211648db51ef8c1a) (ReplayFast.packedGroup 6 0x28e0d98a33036629b405181190a3e149c2cc830a8637077cb15430b8b16121c52886670e761a3434a95f3012906ce08c81b32e9e0c2c52b84c106364b12185c0a30a3e149c185858b0b32062c2438115027e0a3c346809510960b6c0f5937b2c5619a44de484b83d60d7c91790cf01b6041c9bd962b0ef6198c68a468d803e0d6400b835b05ca56f49748fcc86171a340f5830a8d1b028c2438a1b2e9e1cd43338a1d0982141442c886111361fdc34a8587145a17be12f93ab012906ce08c80a30366252c4ac8487129e17bc2c581eb2c5506ce0d981188bdf0c6404a41198232028c2438a4b14ca045451284f712aa298430887311de6147c29385990b161a3452e8a59109623dc44c88c3147e4fd42f78811102e227cb1348c386b60d74068960a913307cc52c858b0c221cc41ac835b1cc64afc4e2812b2aa24c5c45085b7107e28dcad48417147d212e52c81db07f24f62346ca250b1625541ad868d1fce0dd451f8a0f1e9d1a36512858b003e005c1ad835d02ce01b420c8a3f06ea486208fc2630129046653080a3022a0d641af974f023211b4243862d149628942c58a650e62295427a86bf023e2974308868d11421fac4258a370aae4fd451f484b9132223c5328a550d7e243c374411f8c223bcc52c858510950466532974f14aa184439884bd09d228dc08f811914b9047e185861114ca1cc41ae8487149628942c586951142228c41f87f7068a069c0f395a911ee106451f40a3823e29840518a5d11ce098453287310fdf23dc1fc8c38814717a40514635823228da308c35b06be199c334974482331afc27a85b714b23bcc432886910fa046451f95cd2a5625e208cc82f10320e84b5b8c508147047c05189550232297452c8a6514c21cc4779835906b60d7c51285850c2213a4ad3846d091a29543168dcf09ea1afc42586691389184652e8a61144a2964532835b06be28dc2db9327091a373c4e2443591fa290c04e88c686170c6c04a40a3823e299408f830b124a298451b861111ee028c4bc8199147e02a42e9843483330d6c1ae925e8147184447b873103b25d1c464834f06b60d741af95cd2ce228fc79884f90fe21fd43f687ef0f121e5c40c888f1ca603e407e825b14ba296421a81af01461d9c0cc8a5527ba136c25989db295a1c64a9481c50906199c525419989924cdca64958303311846ba383f9086a296452e8557147e174c4bc94f32ce1155e20a95f4886b1cc40ec97471de60d6c1ae835f086a295426d94ad096605ac0e287190d76120cb1d8a4a886b1cc40ec97471de60d6c1af84f50d7e05cc0dc940d10d22714333974287f3027c04e8a168617047c18c80950e6e077426883450fea1fbc3cb888f061e276cb9d90df11ee098452e411f87f2047c0d9c4cf0e6a077c28288610fee0c647988094823f047c1918900823f0fe439a830b06b20d6c1af81e5023e256408c846d097a141442c8789035a293c6e795c1139906b6237848c823f047c3c4885927ad047e1fc830b06b60d7cb3081e50e6a13cc1a7835906b60d7c4a6846d097a141442c885511362104ae08149127a230c08e81ad0366049408f84e909be26f44dc89c109061afc62893d10cc221941d186110d221a542ab84350c6a54724a6c0f702320514091893c8c231844317869087f324cc0f28a6d0e760fe425e850510b21e241ad835f091a373cae089d087f324cc1fc8a6d03ca0c2c1ac835f08da03dc9d393d687f30d6c1af812502460fe2185c30b14da24cc3168951114225324a8c85d27ad253639d835b06be1a446cd866907f10c2e31687350646116c1859671129a4edc4eb869111422174b16494d86ba0d7c4ac84cf26061aec35f84b314ad0c2e191845b06ba0d7c4a684b312a20c2c04a9603272221843fb834292d30d6c1af89691b9e25d2185c62d0615253631686bb129a52b44a8930293af0d6c1af86670cd25cfa4a6c71b0d761c6439a84f306b60d741af816b038a071c24184132622133c4808959126e253c4a681e50666049433389d6a6231aec316930293af174cab4430b86ba0d7c98186bb0d821afc259830b13ad291e1ad835f2ac6578c5238dcf13814c0e988951303ca2402980d5bf0fc54b169c38094a573097404a529986b60d74931c41d084e49360578412a107161c95c4ef3865a0cccb388978967329549ee89da95ff1d042fb4a598b9a173c50bca3f2b9a25e2507c35b2bea3c8c20a88f7011628da504c1dd02e6065a500c6bf0e6e1ba24fcc1db294527c601891ee93db535ca8649e984b601b24f2c1cb0e59261e4c38dcf13351f362a3860f0f9a03824eac67905a126c695a87fb15fd263eb34887492df4accb9249478a962bfa48ac1fb0a8a1684a7e820a921f29942628a5491cf097c04a48d38b420f2c2df48c7ab9a25fa373c1e318850fee39f96df0b9a2ce21fcc9d11b9e29421d2c4bd099e13044694377920a49b44b44095ace200a400f851f004a14b41a783590a4e005c1ad835f118e25bc19986e7142e239c50084f313ca025452c894703be0fec48a93012606105c9e49467083627b44fc8a090bce130c39f95a51de65054841941b10aa0ddc4f8811d105213f424183f90cc21c643928677074a21a49628a0f0d861254acf8585249a150c97b43fb8dce285c1fd831513a90fee47386e7142e0d6c5008a59128e)) (q (ReplayFast.packedGroup 6 0xd6c1af848d1b9e0304035835d1dc606ecb8d873b24a200a400f8025002e047c9eb85011242130c25f890109da244a08fc73b09e649441ae835f10b221543c48317023e248448581b3124e246419885850b9a49d4932849510c9047e928835d06be57044e089c90c6a26ec93a9265023e12444dc84e724f50c5e488926d136906ee035868d03761234060835b06be373c39d83592c5a216444d83170c5a11b407b83a51216249cae88910874b07ac1ad835f1b9e1ceca8b811d0246120c31a866126f50c5e34886930cd218d20ddc0c100d612f427383a5084d047e9eb885510520e84a1781b129c903060d6806b06b60d7c3088a4b1b9e121c4e289250376047cba08a5d14b203044aa83170f1a22842c38694862f121c49281d906b60d7c6e789c5024601ac2bf8144818327149288a5509ea3bcc30880c1133e0c5c4ed86c704d221b43ee95aa823f10d40f1811e886b0d7420c8a3f0246494452a84f51de617bc12d897901521d8c0b98175086a25522f7c7ed04c6370c04a457f81fe15fa0ddc487124a0d6c1af8dcf138a048c9288a5511ee07840dd878520e506ee47b83f909ea3bcc3b181bb02ea10d618b89da835b06b421a85ef06b20d741f788b3146d17be035925114aa23dc1fc84bd09d6139c4aa8a37011605cc0ed9440835b01ac1ac835d06861cec21a806b24a21af447988ed097e140443087f7035a17d42f7835906b63b8c2138e6302ce56f235ec73b2a0a21843fb81e900d61cec18f834501291a3618f80948beb10d4474887f10c21fdc2fa93ab2ce117d643f855783d24a944b844358976289425d84350aae4ae22bfc325133d155e33389550b16588221ac4bb035a01ac21a862d144a155c19080948aaf199c39e86911142228c44f883f0fee220c2ab8a5d14b259522abc73d06ba106451f95a9034e0d1225dc851257110d61ac835f022613ac23643a5a70e4ae21a1c4e707dd0c6e39d891c8377255477988f702e60fe43b140c189d60d641af865b2e6d028e18f806b814601ac53680c1135624cc246835b06be373c4e8942714c9046684590b1052642d2060c0a300d629b4298851f0cbe121c528866706b20d7c5328a330e76162c18d869512ba231c450406b91320d0c11e806b090e06ec06086610232293c33889cd0d7a295c26083a52589046633084870cce19a44de811910c21fdc9d58095074b0b7c9ca943c818322641a1806b090e06ec06094231142217408cc7352c5a140443f809504ba0e92060c899068601ac24381bb0e6a293c51880c10ba602a441540c19132028c1a1806b090e06ec51886bd14ae14c428f865f0232216c441877511961a3439a84f3069e290c2fa88fd086a07a42bf8a690aae56dc51d81c7097603044f094d106262562060c4cb03d22104a1f93cb07a6030235ec35d06be4f74ba789e10a0e256225dc35d06be1aec35f84bb14ad15fe99283330b9e4d1c98c952b10ca54a406095470b4615fc2bb86bd277117d61ad835d2c1606647918a3b253229a42db85c70be91a360518899068601ac24381bb0a62147c32f8855112e508c08cc73506b20d7c28094cb097a04644ac4635936a16144e441bb8666298452586110e6213dc31a81bb2e6518d6530835b14b2174c52e8a3f1e4623dcb1988e683770d741af88652a521afc59c406b913201ac49589250366508c450885d0e625714480974f12421304280406b81462264298851f0cbe1a344258095118601ac0f2831d0e6200a41ac801706be046c4eb846d284612f40dd406b8d1a255444c868d109602544618637014614c428f865f00d618d448481e104be5d3c1ae835f04ba3b8c47488f30b0a49c2035c25f003e0d6400b835b04ba3b8c516806b1fd52426425809511321a3446186370e62028c298851f0cbe242431ad74f0e6212f427486110c6a2952484c35906be11b407b86112e8e5582461c31d12b1212e34680a3113214c428f865f1096230c4ac484ba9c21fc444d87370c6e53bc484468d81462264298851f0cbe212c04a87370d19212e298851f0146197c00b80290316046c44c95dd01fe298431b834721a51e4e0378e6286870d0c44c85310a3e028c32f8793125625fcb3887371095230eba78a5714c213049c3479386862264298851f0146197c39886371186243c33394ef0f26228c3fb93ab1249243e48488511249242631b873106b20d6c1ae835f0f261a340f186610e02275ca2c974f097a11b407b8bbd148e0474262848307de28d2461d67112f259c4482848d08de509c4b44343913214c428f80a30cbe0d641af848711861cc431b83432ce225d44bc94ef2b8a228449b88c790ba044caf88500868718dc39883432b9a25d44bc95f329dd0d0e42886111496289451f94231142228c41f87f72b52069c1a148c392fe29844289670913314c428f80a30cbe1cbc44c8991133e230c398835906be242449c811308da13a44ca88c72b9124264618731099e077c28288c790b2226c2c586949133028c3978731113259c404a89651212264412e825f11b2269c0f096d691870d6c1af86670cd2261a44cc0a3133e36449c884c1276e2674ba78938909753843fa885d0d1a2564ba78a61292e295a346c02906b2005c1af818b2bce046caf8430b824a394a0d9c5310a3e14b4293835b06be199c334891b1b9e242a08cc11308d9) (q (ReplayFast.packedGroup 6 0x98a3c2d197246a08ac8a14761a7f622e235ec3ed08b20faa353c5890d37078c012469183ce310a346c58b0b12299a328c203291518d61018611acf63ce22fac0b90bca5b3a2bfc0ff028d155e4b78f0a8a4f18147e3451f91621fdc79842d189922802131c97704c621444b642638aae15fc28f8611120607641318967061a25ac2fa961c84c70d1c10282031d0a25cc4ea82d10cc2155c308890312fa04942938533004e007429080150dba1cc41318319063a09744b0865f023601a4155914521a655e480842638c22240c293826311aa07849654611840a080c30893f912cd184628f8527061a25ac134831f04be0c744c0897b126a1b04399950d0fbe229c2fa86e88a4f149c2bfc31d1269149e2938557863e260215dd2930575149e0c58027002a149c2ab89030afe0c6408d45f5899e25da2bfc62d061a25ac1a3820504062754157896712c209a407f90b68aaf122c2934531840a14b608a82ae8a4f25f431b851f863225820ccc187033113b639e8c38885b161c21644bb802e4a8c9a941b38366541a21ac73b012110b60f5841b8b9a009220cc69b0d4e1cb21fcccfb172613246784379852e214c01a810286bf19d42b9435d98424e1c606435b807a01b21acc7370ec20d021a7c74318710bae00b86d30dae42e210ac1df03ba076c55d4199840a1b64184410d82761a0ca7a40959ca20cfa012c741168d005e1758a25042a02541758017124a078cba394371885005e08682eb147e005c4cf834f004a0d6c24482e914960dd490a80d11f8504361a7809505d6005c10a8199133e29641928a3714ca16dc086434f842a02543a082eb0fdd025604a831905d6005c4cf42eb90a2025418c88512ce212ec00b8215132223644b285891d8100a60f193f71ca5005e00b8029083210d2014c029090a0092014c215004a122c5128a1b12221cfc96f401f8e7e546200bc28f004a00a400b801f0916249420c8359069e255408d80ff05d50d66ba388f707f20784a39434fae9e295401284851496289446482150bd2147c1a783590a4e0d6c1ae835f04aa165c9ca8589253e59ec7f88fe71fb6400c103894700f60de421693e288330094245841885d7289410a85e90a3e149c2cb85891ed5007e00f82150976214447496710aae5b7a00fc2150bd2009400f851f0a4e005c25d84252b9a214404a8597272a01b417588d70b1259dc7cb82e1041e2372175d3950a3e149c10a85e90b2e1cfc01296df03d2216c3ba841b0186027448282eb2ced106e0f494a9289d0dde6db8e731ccd096e82d839120a10856276821506ee14b412d885111ed096e1ad8f2304b6106c2bf820f0a6115fe42889788a6321444bc802506b60d7c51f93db0f8a1e243ec95031496122433b8483124a04740f181488a5b0254296826311d114b604a9671003e149c113802506b2005c1ad826311ba01b446b857f041e1adc7c88f9707223e3a276c21511f24ae44288a5c842b02f400f8377002e01b410a89b5139215fc20d83470129106e42889c4842b005c00f80bd00da0ddc2938227042a13b47c6820f12e2106cb3844ed802e007c05e806d0a4e089c012853100521abc20d9671012a25c4173820f051226447cd8f7105263e2a20dc0bd0836289210ac017003e02f403683770a4e089c012835906b613b435786b71fd614b410a8fe71f2208ac7bd452d804a1adc1ac8fdb1f1e08ac7bc4215803e0ddc293822707223e5c0fe8215201e0d7c801860d06ba3fc42a380250d0e0d3c1e585a10f421fec44592e11ab63dac22e900889db005c00f80bd00da10d4293851f06b20d6c7e08fc30722208c7e64435804a0d641ad8e630d6e3f1a1bbc02506ee0b74170843506b60d7c6e786af0d6e13b404a8017003e01bc296899b024a56644cf452d812a078c1ac835b0a5a1fc43c48149028e049450d85efa53e0a5c7f5452d812a078c19f44ed86ee009421a82e1012a249c130825711a224140f394350ff10dde21a8377003e147c1ac8527002e0d6c516806f0b2e125624a8fc086ef0ddc21a8261004a13b408f93952b9a4dc41ad835f1b9e14b42bfc35906b63f042bf8fc28a5b244450d81250bdd13b69b8835b06be373c298851f0a5a149c08e81cd2b6e17bc48d891909da24422f7c1e306b20d6c7e08fc302921e2c3ba857f14324c74474457f87223f1c3028fcc89db0dd47e144959f860e447e64377812a0c341bb44358916009220dc8e903ce1d0c284941310b628643ba95cd0ff225c220cc01f002e01ba1d2c7450ca10dde01286790a6200a4293833d2ce2577c18c828a83773644a8341b3a5521fe20d6c32d02e655ba08fc67905a9028e7ec8fe507224022012c02501460252060c7770ff10096012885114c101ae07f8dcc804b009424380c1035a01ac08f88f110fe21843fb93ab0d19047e06096bd2571009603581ad01820d6c1af848d1b9e047c0dd802527ae216c3ba926d036623741d295cd06ee1fe447343a586b20d741a1841e8367494493689c127ae2154414835d0832106c4dd89b9218209544b4402580d64944060835b06be12346e7811f0376009446881b312220c5e2c59622804b106c012858b062d06ee28f85270b3206ea012c73b0052007c01280171242242c48984bf0a02216444d809083770d6c246835f1b9e030400f8359002e0d6c3c98316823f) (ReplayFast.packedGroup 6 0x236c234826480d30d3c101820513aa08fc131823d220a45dc81d91970a8a09b405e806913064ea419183190f4e24ec132887308d3022c2f492ec80d308fc101820513aa0d3c13680bd22fa44141478291052601a485191990226193c234893b139e464c26789c288d70a4414990a3233211ac455918a84db080c81d917700f244140189197040a45f4462826303f2236c130825d0fde271c4d787670eda1da42e788b925661eac3f6954727524c941368247014a1d5a1a7c23f040a14841018015069e44148be91772076465c01887c70ece1db495987ab0ca11fbe1019105006245dc29080150f8f217c3e1c3c707b20dc48c542b58b460ccc0188545275250843d287ab0f4e4acc3b688732a8e55242df86c102e2173c39990650f860ad4b1f434f817a007400a806d069d1a363fd880525661eb4328d54704d24ea21a7c23f040659dc411918e8483080c1028e8504c60ccc4a38a051426250c4868a0d13de27f42e787390a3e13dc33393b511cd08fe11f865110460d3c131820f047a081400e82030a520c8c18c826501a259dc7cc89350c6a0a9c1548079252e09044d789e31d0a0b741c6868c8483098c49a8241040659dc15482a7041e1f1c16e801d0a52080c1028263041e24d412087c71d0a0e343468a29145e25242c387a28d1b24d42d1826304261a344ac47c7936624ecb3289c6847f1944411834f04c6083c10187ef2cee22c449a8241047e0c94191830f04c2233c49b82e9135e1f1c46d48cf84c60ccc1028203129e3a1416e88cf13de24345098a0d11aa147c27b81252c121cc4b1c48cf84c6394419f87f50eee233c47787f911fd233e13187f9119d23be39b8c3911de579447d494f935e273c98788da9047148429488228ca30d3c29085290ca2253c2cb4651869e098c107895d126e26cc19283230632273c49d89af0e6e07741a287f3110619443f793df138d2576b4b865092b308147dd8f8320223dac7f385450c1e03641a98dc8929f16644aa8261129d2556102820305ba27524a7c34f04c6083c46d8325063202744e7930f135d1fbe00e801504c201b2386c8eb13ce13b451c434f840608143f78e850e1a0d1c1a789ef13fa253c1308a050e7e255496f890c92ab1c341a3834f13fa253c1308a050e7e098c10182050fde04c4aaf82d7141a19842c38695113e220c98c494f8e1a0d1c1a789fd040608143f78e8504c6238c04e81e9129e557c50689518e764ffa4a7c9fd11c607a4131809d13de51d4486494b824a24aa1a7c70d068e098c4a582030fde253caaf88f5013a0d3c2768a5e929f229c19f87f50eee098c3fc88f590a223d24a5c7ef0e1a0d1c4a582f5121e0474428892b1245253611592809297098410187ef2abe251e4288a5b14be22e4436c58729091fbe386834704c6083c4d787ef04c2271c45c87f31106098c485858913651fbe386834704c6083c4d782ef124e08f446d826503ce0cfc3fa885d0fde0c9c4e7886d136e4efc4e1486d938654bc0be9497137d1fbe4d7893b13861d0c3f794cb139d1fbe3a4864f120224744df470d928e098c10787ef1306007410180150e1a01b4b3b4207a19e08ac846406993060814013801d002a01a47e78f411f3a3ec47bb82930522081c7e88f5d023611ac0c5892d1f811c362ba8263041e270c43689af063a097c186831f12761c3428389ce90db098c10789c30366236a3f7c94704c6083c10187ef04ba26bc13089c70e820d043f9888304c6173c4364947840a080c4ea8939127b098415587efacee03443f74939840a080c9c08015003a01a4b3b852113aa14a42938594926f081410182db27011a162438684926b080c499cf891ee524ae0f19690924f0d1c17649259d0a0bca490c0a11cbe075a48dd1770456471248cd03b0456416a488c1c913c9243e102820323cd1d660ef87589217173c57f43178cd20c5a484c74b29d5241639c9550920707948db49018d9a501a47ec1e72de123e604f96ec818b03bc06242df85be36ca47bc1eb1e2923ce3a196b291e3077c89747598e6a5242100c2010eb123b626d92a091d313dca5848e783b24c1246fd1eb019e412a46ec0af257923660f387710eea4c943f988a90dfa0d123e3c4ed13951c3613189d911be277495b89ac856b1f243e381b9056a1c3246bc5d11d2123564e981711285219e4a184cd13cd090e121886691a30a4ca9d48cb8fea0cfa464c4c92999147e35d86bf0d8227d2168c9cf05a2147c49d42d1927626b41688199137d229eb2889fd03ca243244cc17d09be500a1fdc73307f517d601995488be34a94b6f43fb8be25322131c26307f617d412989fc8beb098c2fa83fb147a095447a809f03ce095c52d8c3318851e4e3bb80c287f7098c12a82630bea081410188a707f6214447189eb121a07a498e87730f1205240918125135e3a144f743fb914e22642ba879310a2098c2fa88e313d60fec50247938c0a1e4a44cc899114e081410196cd2cee0ba4428898b02be231e357814a914f1e4c13185f504b2109244cc89904c617d442888e313d6283439d887f10b6220c9f888a69187161c2fb48b184060d1cb3b48a784ae281244cc25304c521b62ba85f68f27098c12b8792909740f4b4c902e905705c491e47ef84065aaa3eec09f18711e4e3c9801d0a42080c294801500da165ca45479384aa)))) (q (q (ReplayFast.packedGroup 6 0x11a4850446b8d0e009c101801504e64224234c2a70916046a168c8092a82356a139c027040600544688031202e339479d426d80d208fc0138203002a42bc153811b02b63e6a120c01d047e0814101830b0482444c8c49043235e45ec34680d911564aec8cf819308b246b2120c687047e081410182412072461c88180cf22ea00bc2d18d5f284218948bf86e50c1a460c2279180848308fc101860f0432440481291110a821904448888d100621cc4558809220e11648864219806a23420d1c30b040a080c88991892086593c8d7401d80d20d1c11f8241003a0b8c1748983034609b4185846b135e044c49d81dd067e1fd43cb82190e8a24044e18dcd137d086649d89af139e086419486e5033228244df426d88d2090210cc9af06520bdc16841a3848201a400e82e905c6260c11f8205040644448c38291052642b48d7815b0d5a3e6200ec241003a08fc1019041222200c4102918700d21a1c46886af235d0076101820500d208fc120826d004e005400e90252072086480b811b064e068c81f846920861b9414989a8843308fc10182052072409412080f7052211a4304401d848201a411f826d04e61abc0348927121e07141a3823f04c608140138203002a0864486830b08d6046c0c583270346229c491892f067e1fb499293db122e007437291830526443200ec30b08d6009c00e802304060054889917b235a1e6c018892d07b6247c8cf8913075e115c25a430b840a080c185911305224622185c20504060a5c9de421980d2249c487811d040a0d1c11f8219061611ac07f8943064e110c50984bd09d2229c4fe851f2a26279c14a80ce86170d1c013801501ee046c19389fd14261cd4a8c4219847e01a4493890f061611ac07f81e3067e1fb43ef885112a60c4c193844309be276453184bd14a61b0410c835888d70814101955d21110c2e03481e3067e1fc43c48927121e047407b8e5284e70904034823f04da249c10182051d0a0d1c4c58999120e078c19f87f10f1211a413980f7061511a6357806884e708fc034824104da098c1a3898b120e078c19f87ed264a4f6c4cb87f10f5e080c10289271d0a1a1c139803127521e9499a92b52ae611a4070953b0a66009c10191a92342111425083af235a0f6c4c94469a7521eac3b6803104c6081410180cf22ea18d442f85cf1d2109ce11f822c84db1a1c1028203051e255415382a90e1a18241368469220509060348347047e09044e5846b04e6194417a8cdb051e0a9c3044651847e080c1029039204a01a449b872f0522057c80b446b848208fc0348203040a272c888918708d624dc397829102be42b2235c34705ea336c14782a70e1909ce0348241068e28343e087ed0fbe1fd4101820513963a1452684f704c60ccc328803104e60bd4494828f064a0c8c187812503c64ea4535895713be1eac0b8945b0eda06e404e88fb10be09842db8a6684e701a41a38a0d04e609844a342738406081409882d70e321c4449b8263047e01a41a38a0d0f821fb499293db148208f4132846b04e64d3a328c06904820d1c11f82030eae0bd43b486508f8322e419f8a6703ce098447d47698e5e080c10291030a66148414a91130cbe1bd4193910d0326255a3abc203040a440c14782a7055211a6844911301b2183c2a0939e848301a41a3823f048226bc177873d06820a3c15382a90fe21c3430487af04da08bc2c589b2848308141018e85048211a449b848c8c13081410190252072405c30490428e1b08141019111230e42b48d7860981b218244294635840a080c2a293a90f4a1e9c99a887325da45d4b36909e8c13183cab8446980d20d1c10182051d0a08fc17a813105ae1c4438c872108d611a4887858b0406081488182f50c1218d44c589ef13fa07a499682950ca3057c84446358c121cf41a087f510ba21fc510460991ea238a235c5210a521662234c069068e098c11e8265003a080c00a860908d209cc0368f9884e709ccb66893488d3007400a806d0c690d3e46c87f88557174c7484273855600c42a28069068e098c11e82650bd25b3413983c725da21c443b92b30eda200caa3954905ee062c194834f07ca503a1a7c23f04064bbc7c74273847e1484011852f040600541e0837104e60f4c1ec919a855701a41a38263047a099411f85210406005420a96cd06e209cc1ec8f8e84e701a41a3826311d602743864241840608147428069068e08fc00e852f0a5209841558241026207cc16b872104e6522c0658921069e4ccc1c68947082627f4719929d10ce3e521a7c26100d20d1c33d894700d20d1c11f8263140a27ac9ed87c127e109ce0b3806884830984034834705ea0c94191824080d308fc1019105047e08141018469069e45f48bb903b232e1a34235823f040601a4234834f232e15148bb85a3207608148be8263047a4ea43d287a7256621ccaa382730ca21d5c13282ab063246542c389a28eaf080c8bb8521002a17a43e192ec8ca3098c0fc872f11f6233418c87a111ae2832234c069040624f21a7c93900d208fc29982050a42080c4e5834f04be0c6418f89c70556260c32f8587230a0a4c91b434f84c6236c04e8069139613b44d7426d8a8a00c44c193a9064a0c8c18c830f0f561e9c4e7893b135e26b43b688731e621fb43ef945b04da02f4130885f0b6e271a136c263047a) (ReplayFast.packedGroup 6 0x1834307890f1c55155627e84ff0aaa157c1c38e1e906f0d544838e3b0a821e743d088371116351c45e8e2b1aa2235a483c5a31c21224e44985450a923cd2449c1c3112613f435b848d02ce367a449c1c309fa224c35b848d027e2272449c29701ee070c0dc83c7097a13f427d889308da1adc2468d6f027e059c2228d7301ae0752449c297006a070c0dc83c7120e1b9444988bd0c8a1454343859b0bd216ec489d53710f1224e14b80351125241e2248f1e8387070c72f41cb89fa13ec749866d1e3d03a6305860d01d238aa0e1c4bd0386072c48989171b56049c0c980f7034a38ec0dc84bd0e3a1c5427d8e2708920f7c48386f71c721b945d9491784560112489c045045612f471d8e1d1b56049c07b889508da243e6a88e12921b54cc17749098a7a00dc97748ed8c1e22f2432c55f25ed0756970803703a91c9e12882648ba719b475244f182be1adc17a41d18ce209a4b208344837306e439384fb03a223b418f88ff10a206e20e8c1b90e4e13ec18e832710a223ea0dcc7270372244c64441b98e4e243c61784ff1a02074456581b91a1613c45f5825304ae32a45f78d0889e313f43938d03121e30bc0e88acb0372342c33384fb1a0a1b1c19784ff1a0213c42e9886504be32a40f3873d2a4e0d120e8c4fb1a0a1b1c27f8d0109fa340c0e8872304c2095412e8d0917d632a42e680a90e8252cc45c8c690fda4c943ef824729864c320dcc72709fe340404f81b917d6094c12b8ca91a121d0461c41b98e4e13fc680809f09f634140ba832f09fa340c27885d310ca097c65481e7067e3a443fa820d041e06e463481252abe2cca432c0bd05ee2194393890f185e13ec68284ff1a02074439184231e06124477796b9077a0efc106852b00420a2c4868e8890cb1c9c4878c2f09f6341427f84fd1a061c742788d51122632243638865065e32a4129825d04be2fac2118d090b9e245c7448d0b04d2242463449178cce1ce484148658e4e244c64484fd1a060cb448b8d0b0cce1cf443287ed0681219627d8d050d8e13fc68084f110ca17342e98d09123f095c5f549178e4e243c6178d511226322448b8d0d097a1c7438a864f0ded245e19684fb1a0a05d427f8d0109fa340c2788d4518d24e4c599812503c653843fa81b91cca027c5f582551595244e18a831311d9243e192832311d9243616b9614920f388c2488e2a91eb23d46eb48ffac262dfa47dcca7098232ba47ac15f1c2d23be092951891db1c9c27d88eb1a1a34142648b9c91d7239c5d184c11735239e26184cf1a0d238e45a8c3491b7235c7048dd70526378246bcd611d2a0a4471d472789fe13ec39383bd11ad22c64588c4a91ab14ec29f8e3a8e4f1c9c38e88d50b59235e46b8dd307a23bf246bc3db079e36fa46ac51b09f613fc1df8e8d11aa3b4c1ed8dba91ab0f541eb8dd2919f139c3279378919b0b5416b82db05152326252908e918b398470a48c18e6a513a45fc671271114d60be88ed06da14d245dd09d052e430a45acc2d185e131461f48b196da132461f48a7ad760b5a433c297216d208e36694dc901b2064a1247ef82e623223e7c5cf00491f1e271817d0ead1f0e02f8eaa8f83022c98f479b89964d123b5c26d03491da623581a48eaf07bc0d2470d841a4da42b38b048dbf02dc01546d182e6077c9f7468d83d24f12339c80d0701194e06d84368a5314a42b3856500c600aa328c3050651191e6598bdb18b63b2465e463596b62dd45c08ec9170518be3a885712b0d182639087130d71177e0f093e92ca915a62b496d28a6b13a4a694017802e191a28fc0170ca5124e00b86d0830b005c0c240b1802e02c2235c01728fd11a600b92a28617005c33942fb802e505a15dc0171c890ae600b88b4856b005ca874273802e5442055c017015509c600b85de84db005ca494263802e4e0a121c0172679090600b92a6825b005c0964139802e04e2015c017005508fe00b853483f31fc43f687d90fbe0aea0d1d129206d01a60929598804f1b94286401d917e1b943b5876f10f621e43218515117500560348347003a0ac400a82a92a61005600e82b100d20d1c00a82f3027e0bbc1538323051e08fc131820503f2080c0d18027215a42248509017213e168c2a0868d275209cc30788ab0f4a1ea43d390a5256620c443d88732a8e190c40486c10e6242ac22782412151009e0348347003a0ac4179823f004e28343e087f10fb2540c2438a4c804f009c00e82b100d20d1c179813f05de0a3c11f826306660814101866904da40e48c391031c86033c8ba82b90322168ca1082b50fb21cc436f824284db0364136849310a509b606c860f04c607e41019101204a444401787cf0326168c2a0810905f644343bd877f0f0220c440088911156190c8838731089e442c120c357160e1e842e888e8804f00741588069068e0bcc09f82ef054e0c3c1918325051e08fc101894312ae230449f895b004e041c39e83410c5e09c43bd87f106f21ebc8809111045e15ec69c41a38406068a00ac01d056201a411f82030d0e00540c58323124e04fc08982410347068c85742418406009c3078241220240948889089005e1504168830b29b224b4886910b089e441a120c8d1043200c480b4027840a080c81c91872206033c8ba90a1005e5514429401580d208fc102802704060054120826d08d6)) (q (ReplayFast.packedGroup 6 0x2431144ff8012537a136c00904d913f600493b0849f0024127449780124da220fc0091cb90bc6004933884870024121421780121a620ebc00926150756004872c838700240eb41b9801218845d44003800e000c0474127a9d223aa022c031005e4232004c127083e163402285a509fe13f41788513072236f424b8ed9079a14f40dc8d67006e070c004821708b6111c4848eed1dbe1fec40288010c1a036c418878310f60754ac692dd0aaa1902093c1b909fa107c0e18009042e1b8c6fa8127006e3c442238f030c1a1d5424686870c4a389a3aac6e3037237d40048217088e3c0c0938f11027e227471346e385e213fc2e9c6051759163620f836105e2002410b84fd0eaa174c246815d08b6111c09f858c8ba70bc427e848d02ba002410b845b088e04fc2e98e471acd174e20f81c30ba61b8c71d47558916049c343841f0386002410b845d088e1d546fc8e090c1a4d5c6d24755883e0bc40e187552cb618345ab475585e24f94788466b885619ac23c45d38ba6107a395c05528651c5610796b8883f1c5470e8ebf1b76049c76b81c30012085c27f85490e56107c21283c707c217a475c8ed327524bfc978472b9d7e03441784723aaa60ab238ed3a90062554a24bc2f10012085c27f83e1092d1c36292851d0b2d1b8e9bb8e2a85e33574004821705e211646b942f19a9a070c17888ab1b2d190e1a382f285e320143d682f08ba7070c3e8458d838637d47888f0326ee3afa2aac1d923c114463068d3889f750cc12b937c87d3304c1ba8c108387002410b845d024e13ec00482170ba6070c6eb85110d0e1adc02288d51c4e190c1f48009042e13fc01b8d49072220143fe876f0eaa16342f48425083a02f41f08dab1c72560c7114511838613ec27e848d02ce35720e1c4fb0a220a5c0e18d668a2313ec28881c383861552288c12711b613ec14780451b3e059c11585111cbd174e38685d30dc6155238ac00908b2085a386ce1f0dc63572321c4591c39174e0938ded052e3bb22aac1271b3e0a5c6aa44fb824e3acc70b8297037237921fac00f0f0d06e6004845d042d049e004845b042d042660a8c1709823072004c3f5008a00240848b050456385a084c109027e1552084c3f502122c14022822b0c8504260048db503720f1c1fa80450c8614fc00484fb1d36567440287830212049a27dc64307ea00242308d671d6636d4084877f0f52214a084c00909fa13ec0c9802f020a042406d85d31d01042600480d902120a5475946438012385a2aac3f500121c5427e872316d10fd632183f50e1a155400481b91d3e0f7c751470d87ea117c0048eaf0dca3aca321c00907ea1124752455587ea117c38a871d097a1bdc6c6800909fa13ec27f84911a3a33d469483751d3911d695a88310ef90fd62aa83f508c600240dc83c71d66151c23a828f1ada057401d8e17052656747408805174a1dbc0c58db500e202f4000447587ea00246b6846300123acc2a3844d1d4a183427e815d091a1a1c3208891100632ec6da43f5801212f41fa846d1aa2155423a8eb31d0222546da43f587ea190c6f580351c39190e01980371b490fd61fa855580123a6a1fac1b9078e15546af86ab089613f47158dd701b6123409f81090efe20041fa45558012385c14786ab0a9a00240dc83c70a9656743ff887308ea0a4474086150dba3abc2e18e6c88eb00246f243f583720f1c97783690a9638e21f3cb2b165a1304597438f84c201c21b3c5670b2d0d8e1fa83c481d3148ca1d400981d206e425e84fd09f613fc1b380090afa059c65894192d4211b4222852b078a0fba004c0e907ce01141b3836308920fa40dc8d9f1b0a14ec3068d4d1afe0f7c6cb80091af50d8e074820d07ce01141c78367097a11d46b9853d1b3e155407b836308da35446b4455587ce049c6a6436383720f1c1b1880110f620143c182950c1e2124321818b0dba155223ac3911ae50f9e0748367037212f427e84fb09fe1adca8d8865270a35bc87c854f08da111401083e686cf0834395871d0e2a1c347938b0481d313f407483670d5e11d21b3c3671ab90f9e1e2860507cd224e130835a86cf03a41b3804503861ab42cd86051afd0d9e074822b06cd20de3568cda8aab13ec1fc8d75098613045cc41cb8d6e28520e1c16709fa1adc24640e98386072c0748d8d1dd903a60e58837038603a42aa8d8d08c237b2445c3ad000e5cd22aacd8d1d6903a60e581c301d21b946c68eea81d306e41e380e90a925674400887b06c2072c0e184bd0aaa222c432846c911713f427f8d512e423a1a2aac549052659aa0e5c0e9106e070c0dc83c7097a0d4c2aa888b112615244328deb1bb611b4ace855f085235440e5860f1bc1072e2a481fb0ff620043d0887b0c860a4c0e585a31cd1224e0e188371c12219627e88649117070c41b84fd11162194704488b838620dc27e86e51c0e219635b815f091915562aa84611c0d15561a981fb0a8a11842248e091bb637e4372855f0c1a06e41e38ddf0b464bda074c8371c76383471c8dd70a8203a40fe890710ca388c2aa83550f42222c6ad868709fa23d424648659c7638e437280e90a8206e41e388651a9e387a432c90703fa219241bc1b9078e224c71d8e0d1c7215040fe86e5120e235c41b8e231a9e387c432c35310c920de71d88d703fa38e42aa883691af) (q (ReplayFast.packedGroup 6 0x2c5a59ccbd1041e3152595cb7b17321f5c5bb4b1b96363d1c1e58f5096370f641e68ff29633315c5e98ca519263b246514b0990a22c1e26584cd17192c165288a4f0e6a5134ad6967e886b4dfc21a4aff84ce543233fc39124610c4633f81d485e311a4178428d855e0c441464a6d86060a1a535c907044904ce223845d026529a6181829b0ea9299e183875494cb559c9764a638e7a0d02530c929056b020c15a4a57866e295a52fd49b27f9297624686832b751c8e018872294b755541054a59841a088c24bc0a1092d24de76d949b2a160e1a48ac35512290fe61fc89371732130c67a4977844a00644bb4a5780de24d44c04085838a02141204a558672090401581c301de0b5a529c4a50db51f2e05487ca94a3328465c8c6119863b245f04a4b9492292a527c9e11629293601f875694972c344a58c6a9493048c495498789fa261a523c20f27b5290e01c9028948300dc80a4a3f807a5c1a51ed18b226a08ac9064919923240a251dc5db2d1928e619b81c2946f193cb6d4a35821a1232519c1c5058a28ca096c241025a0bca519c2f303e6274a30ac2a30c2926764ce8370946330bc9c38c0e945f28bc58a8c9b289a3282517c92b10a22cb2240c0090902070a4cfc2f5133d28b66078851185d28a62b883871db6542a512c22304421464aab4a2199ba338c5c784cf143b33749c38c9294372c3459e8af71d922d0a50cccf918ca58945c94a1798d2340c5f58ec91a0128565b284cd1841284e6498a0f90a23372506c9af05a528264d78c1a940b05c44784483a692564424149dd93ba311a310d3a306ea069c9cc41cf8c3618820e0c1c1039e05a24fec7390d2927d639d87311a7927be2a3854b2c8e45ca396c54d0dda1cb24f5c54d0c36197a369c29b054e03d21f1c3e3099e13045d841d7866e07540eb86d293bf1c644ef49e793024bca4f2c3050952510a4f1c4cf2c5d27865848b1b15e63b2458c49df8b5a26ba4eecb4f01fe2ed2184c6d9294905fe0bf81c301d60c2209ec0190279276e0b2815f0349276660b8637199d275e6508c0d0c6e327a44ac90107851d2e3a5889493a7241c11046f38dde1bca4e8c9af03a9273e38c830305a527368a29125052a42324e5cf451e8527260048388938f0b5416b89c585360bd24e1c4ef088e4f724d5d143135643421d2c67905ba0e92097c7450c45018e09780629383125c11346d38da608fa33fd46b0cfe08fa4dfc4cf16cd26f66428c6519f61f5c67c49bb83ca29d2310c62108d926e682e9053079e4162379c6f303a926deb0790e6936b406c81183cb203926ce7b58f5f07223d824d7c6810cfa08fa4d6c5ab03a926ae14891da9353061c0e1469d8d3a1aa40ea49a7a26a45041c89136827b008409e49a38d461ad40ea499fab0e12324cec45907d9266e1fe93289333403c7ee83911fd1265e7cf8fa107223eaa0acc391243505360a68159038526562b797489327121409449918e321c3c35c498bad262df24c3c13d0385260e1858242890312041c4414f82c2053c0e1498182a2058c0e1497f92fe40d429c903292ff14fc2a2908492fb41a442f41ef83de25ee0bd81a492f330dc5b68c470b9a1e8a4bbc49312c125b64b687aa92eb04e42414973892612ca4b8c877004d25be17b92da92db00bc3c0876d279d1dee68a877a92d749fc44e927292d30c040c4495da45a064c82b495580624792497c669125d174e22c85d2928f1554144489383f607f488445d3928e09844a380cd1126257427e854f0b2e148c2e980191c7a39044aa496797b632ccb418c5a92cb12c44b0495d8392153c4b2895d0e32158c2e2890e92cb17f4af5495d8392257438786030b8a166a4aec1c91126174c00c8e3d03aa25741f689618b560f124aec1c903aa12c41f6494780e2059c4a3495b895e24424acc6ad055216724abc25f05dd25561e283ec928f251c301854f12a616644aa85d31d4125562d28893007a43e403885d3003238f40b1869907da12c41e24953891601c24a7c20f0e6e2526b4e834491b3236447c4947927201c2049c07b032600bc049958b020d250e2a086e5131e009a445c5410dca009caa0864485d70cdc17581d490c717e4194410b81b6064c01784750ef6042a40fc07b0e3919b696d85f90cd9145e2a085a106aa124430688630a2e207c3ad888a927f06141db8084927b456c0c9902e927740a489f81932119224e01e806f112624e6245859a926f133c2608b90926b060c0bf802a922f153cb8e8e3d007a245c1ef8417082602dc0364133826603d2497c20f258d236610788d881ab02ac06a4929867204c40e1492383ca4752490c73b03d24b9a48bd7152d851b561dd86d52e32104a088c2db0221243e2a785989213152cace490780ba01640e148f5838e4ca494e85dd082123ae1488d5e91b700bc0c992dc91af152c52448d5852a4b42071c03b01c5225633c9090828307740a04865813e17349ec43bf87820efc2d584b68f8703bc15a400980121f0a2b4c0090ad11dae004876a8977002425d441980121062424c00921b9038e00480e28ffb0024a5345c5801217123c3c0092b011dfe00497308efb0024783429f80120a7a3aac0091cb11cb600496d08c430024310461b8012186a371c0092da91a6600493ec8c470024b7945a580123be22c6c00926a5012600480488aab) (ReplayFast.packedGroup 6 0x181483b457d80320624483450f8c8a143c31f4569a4560a4c89d449f8b9e2fba241c5891f9910362b2859687cf2e0c14543998cf634ea00ec01d00e10a1e02782b307b23c3200ec0d1003a0ce417980a10d6e38941158f08825b357c712401da7ca007208cc1191af60a4414b91b880d354546b6401d803a336c03440e3993e161c64e4069803a5064b4b8069147e00f4179812d14b901a600e806905e6038c141ce85091909b69278d5f22d1038e0388261003a166c17a8553064a0c3c12a9697293628ccb46943b0a46120a034c9c5003b1abc03880cd018e5a84a0c9697003a01a4071819b04d901a6038801d05da19e406680c72d425064b4b86b5090a0a0c4808327081a5004037803d2812520c034828708da37f40dc42878de61bbc223862a80d3357483b912b00d10a0e24286b50d6e01c400e82ed0cf21a1c12a80cd018e0984b5094192d2e0a0c1b08a3f007a15f422c802b0fa613f4133816b0602299c1458d910b8e182c28e960b1bb20e7c19483c7075e062c14383e71c920e6424f8b1d164a130458f449f893e50745aa84c11695127e5a48b4f16264c34a6b88b8873315a41cc84712b2a240c0928bd688e333542608cc68733334465e8bdb18fa3334662873309ee0ccc3608589261a1f8c3f387e1102a2064435839908e2127a2b4c94b03c60cfc3f687df0ad2507469884c11a4d15a6646930d1a490f9e13080bd07ce04242b48b01283a2c0a2b4c94b187a507461d43e79b9a568c2a0864111221db4000903f210208ac81842879b920a1c1c6894b07cd0e366508c9b09823262143cced19de130467542838d6a1adc038801d05da19e406680c72d425064a0482870ad20ca414183f1116e0c248958dbe850712140388679018e5064b4b84bd088e178427789c3071a0a0c57345e180e219e412a80c704c25064b4b83eb175a3574141912b29360b5c08e85e11876305c4a58b008bc34e1c2eecafb2b2a30622b4c2c1081a26a42b4428785da01c412a80cd018e09841898bc70ad250040378d8d28f20b5c08e8a2f22560a1c6db85891cdd15a696d8dbd08d91036160896903850a0eb8a8ce50e360a0a00ec2dd0d6e1ad424282a700e2033406396a1130e5064191830f03120e34480801c871b01c402b8a3f0bc20e344648568803b01c418796a12832062450d95fb04aa54b414780c704c202f4206803d06e2116429b85dd003a285c5258b091b91292e6688dd7199a16dc8d24a17867e21443f98a4b11062d4c5a785b72ce900766618dc91b6a162483a9281003a4a0a2eec2611a2a34a44288a4b165910360c48a17081a1774b43846c942f285c45b8b18942f12f42538dd320ee285a50dc07104aa031c5d68a3f2c962da45828cf51496286a5b4ca2f19ea318c5b44a678d6a299c4d14ddb98ba083c5ee4dd798b6083c5ed4b05960a191a6e9d387160925364a691a4901b24ac3fa8b5316922034575427184e209426e6d28f22d608ac8d54dc9a4f6468c115915a9b7f238c5184dbd858235d40e14dbba34e08ac9414db7960624ac60c4db5a14e43b411590949b671afc3684dab85820c040e14da59a3a082a0d0c1a1033a070a2eec40d2e2a17747004d9f8dda16926cdc20508d5277e39089de9b2f14649d04d91851657a43aa4d8d932a50ecb46934903a92e0e0758b829b0b175c2b94bc782fa2f1a6bfc0ff11e135ee88a91229aeb0c040ce832890c71f1c4314bc789be1d5a4dbd0cf22820a448ec49b5936a26dc1e983d921a90d7e10e835e947330844288c0c850f30bc6188afd12062f1a077c0ef01d628e41434c238e5e162c2c38c2299c759746714d73935a0f0a6b6cee7065135a68a38629205d359e3a286b892e725cc78d49ad8b5226b26b0c4590786112425b4d5d92c23b343114d558b5216ac4d14d518b4625f246eca3f0ba517862898c830bc223723bfc77f274a093a097c12f05d9270631189c09a9f188c1764d1d807234725ccc4cd173135362c5858919a535261fe94e325a9274619c89d095cf2b9c8fa81d49a8f1a04a1d4d458a46146c2cb4d299942326c62a8b150e6656b2576caed2c222c82520c0331481347601880352035345664e8d0790a233da315c62b057525ce97c84d8887f10fc4b94cf590a22c125ddc5890b162eea672c2bb0821338e670858719bd330e5cf8cab1a124edc6884cb1a692125a241c74f0905329e20b88dc9913004c9b64069981e30ac617806915f90bae3a482ea8da3130c3684535882a14d2466c131119906b60ee81ac98d715142e148e7899a239a536c74127e524b6019892c93eb189c53649178e7227d236ac5dd0da9174e48b85d2822304c40884497841a125a630c56f03a906b627a81ac98671ce4a7d4c2d8e7251525f7c4cd0f712ef605d81c29767004c34c4bb187d60f145d6c4db07e12ea606282ae974b0b5435b89c68fa7500452a422f8f5e08ba2fdc5fb0c022442070d56d0fa603825d1cbd72c562f7a5cdccaf099e2dfa506ca0d04060b3a5c8cb1501fe2df24ecc9d919a110f6246843d1b9d0beeaed82fa970703bc0e14b81ab0651b49784b7b9f820f647e74b7787a6487a58ccb19142d120e24683110e32120a50cca1919352cae5958b96826b0a1409a8286942f285c66e4b6994362cb25b3c7310c6e1a3a5abc4a909dd2c664288b18903f0f4c40f4b4783ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24347198e67126e28e44288435188d2db65b5916f0a8245c25b5c53f0a7614e48b94b319f7a3e14149901294332dcc2668c4a8413057c10449e398324e1c62344c796d6131c59847618ec242024c5c58b17411d868b4928f103e49aa2f1c98b1c3a33ca21ac7610bc5082612e82612a360824224848b08be04fc6a6420984ba10d4245816708be08244bcc2611c6609542cd8e25093f25e44288c0f178a2d8c24f8c1892f32f2c60b8c4718b22db2104c435121a0ce40a981f30196070c22481670916121c22c845f027e0f1c1b5933307be095494b801504c2166c05e892f10a2038c49b94290a16149421f86111f2a3e64499838713c6262c711946f04120fa249bc9371cce388c1f48a38925f09842cd8baf1c4a24ba104c2090a823e1a497c979182d19c62c294848c6b347c5fd8c6f1d9234aa21ac2612dce0b6c17281670869178e3a0931914da2fc221ac48b090e116412a8261061e0c9421a85e310a21b7c5e880e3193e325c4978c548bc72ebc50c443584c219c442886df01c6178c999863503be10d45d18c5f19823b2465b45e3944a178c7ca467184c22ebc71c93330c8e19c445c8bf70fe2521441e8c711892348271cca251f2a18447cc8ba107b619ec6348d03125e2faa6a6cd4d1c672ebc700c85101c53536941927522ba227487640e39a9a038a5d7ce2b175e3802715c58b0b0e33da38accb318b61c545ed46718ce232443608d3c9c4f0f6ca374e25a0223dac14b8f829c47498492d90e1113a454a70fc54f1c3d0a0610281f3065235d414080ab1251387e20685d29c3b2e4c5f28c5919352fde65e8bab17ee31662e787a2975f162467c49bbac0e2e2a263cbaf098e30fa47fc8ff099a239a47bc8f7137510d6b1588510a1210d462c4e1791ee385c0f08aba8ce319c45fd4d2f9a5e2b6270bc8f713762c7a70ac7350a11384e55c8abb09822b026fcc9e32bfd34c67ca861107b63e62257ca59095e274a5abca5916ae274a50dc9330c22168c50d87171ef1345e1ea83cb21c923ee7ee8fd307a63d0a471c8fb0996238a66fd02f20f20a5c80f49bb83d226ea4a3ccdf128d108e2f284228237066c08d4d139ca22b823f3c7e7065122d645a8d30977f13cc27b84f91a2d2e865d08bbf1a252b3e26784cd159d2a4e5468a8b09962a4a622c31d06460bd25d7cb6b16d9238e47d84bf199522d647188b5097e31122f1c851160d13166fc8c16824f178c0938b9d177213145d74c6184465a049a48c60977f2e845df84cd1a7d2e6e26584d116d9239e5c384bf1709145e1e785168bc7239c5cd435f8bc60d7a534c70f14d114d600a85349c231cfc9ef4e0d8c0a546a4b2c08312c9086e14a821a8ce70d4c3394a6183e629824bbc20312ed1cb6378872c94d31c6c5344e098b92172c3d0423980f255249b08238854b0044152410f822e043c0154d9f8bca02e46cf4e078a4a19f4aef4e019a76214466943118e220c426fcc1e9153537d611296769bdb1334b1e4deb83d2572a142cb830509379601e800d1fd92e6e9ad8b9a9bc33d240068ff696d72cc425f84cd16d5377e79c8f37052e3d4a220c05506b503d601080f508820f0a48bd23b2582245a6ebd4290349374e6e9802f006a40ba6e9d0950062407a049c3d101252eceafb8bb3050936c66d882ee9b9b56546544d5d833e066c27e49859aba26148a7853b22953386059841099bf0cdc1424cd9813a13b2216ccdd19be3384649842d19b1272672a89c886930d243a74dbf8afa08926dec3911f6936de7f08ff107223f4a69bce85126d2e6e68684c71a6d08a615f8228960f2c1c5cd4db1935e229a613cc27181a30849db8b64977b241c1628bbc8dc716142f9930913f90c1e19c8387126e1b8c76d83890a4a016c18342c185820b0c6cfc3071222070a6c6c6af1fd5245ea4d82212d02016420947cb809a38ba338cd3b1a3e31bc3388917041e1f2a697c4cf15bd1b7e48b87350e7e35022f3c5e703a902ce05986de98eb1adca454c6d86763632453c8a705dd19c66368c750ce234ba581ce011605363619a8d8c8bcf125c2f34d8d83a609926bdc35106ae490a183c1c3060e0f9a6b6c24105ad35764c285490a7e4952658ccb1044933be6778c429a6322d46254d2983d24a92693c0f12d1133d604580be99df4fec2f94ceb82ce33969f3801c99b700cc81743118e321c84392831081df03bc14442b597060ad2661c2db05b20072646c11326cd270e1e683d924dd16fe4e185be987b4d2c7ee83db1e85262e428898a97df2b042678a8896f71b1c3684b699b3e3c9a5aad3b30a192d2e0738754963326644e583db147d2c261c383890a4636c2582c01b01762e0a581c40103852b9e1cf92c094cf32bc4288d0c85d71d2400a82eb0ea9292e2d18716839f12140e794ae947f0f647ec4a3387b2286a517cb7b1e81286e019836e942f00cc4e2c5a306dd270e97283648a4f149cb3b4085839a0212058c1bf01620692448c8910ae715cc1eb83d9246515ce82e83d520b1075e2b981d6935300648fa498784ae526a464c64b0cae08fa448d20f24160f6c82747178a8a1c5c105486b9fa20a5c7ae47e7861213ba2bec01b0af91f8624b8a6a8adb15c42b645698ad2475a3e9c1d50b4a179a322c8d123ad1906208863f816e50ca2b6d587070e3b6c2b682d48c57179405c82508bc3) (ReplayFast.packedGroup 6 0x70c693841d087649324cec2550056190c14d802b13363a1409d949b14b9266e015848c92fb16246a0410d821a526c7424979a93634da497c92f1602078c60b496b8e0e53b249cc54f06e124de8769283052e457209ec485027924be0f281eb15f51bae7d58f831fe23dac37590108cdb11b423e866c922301ec03c91ce917722ec1a1412b98c62ca40958b0a91f73cfc0678fbc9177208c4b086f6859f0b3c6a38c1a8f872c6c47d47698a8a2db2369d37f13f9178e91490550e3a44ea298c3ff022114b620981118106044448840458d6a1a8c20989a301060112289c07b075912c65dd8b970b0e2e52235c5850d2510b645d920322e60a4487f43b793de495a1c3d53f25ad09ce056838683e726b42f341efabf257aa0e9ccfb03832144650415381060f02099c6ab0b35044625883c2808b12c46b9403f972621445be402b8056011401f801504e500fe01581f3018e0984245859b02a200fc46281c2807f059c015c02b04c224e2015c1f3008a044c243802b04c2122c0e0813105be04446f8803f03a654bc09981528223122c022811303820b7c193802b03e64b4c0888131178e121c065892903de032c19c804103420edc00a846a876f098420e83f302f21d3c19c9297031602f421682c700c235cc71988b3142626644e583b7132d10b6130841d07e6062c05e80ad133622cc67186111f3224cc1dbd6e3125a48fa0f7c4e91eb607bc1f7844b050107060228113076e09540e043b784ba01141dac32312190e1eaf78a54860f0c1c5cd8a18860f30d44df8c2e85733ffc7bf82931f6d07060f981c126ea274cb3b41c989b60edc1f740ab86520a241844045860e031c183804504c2122c2cd80ab118a26020d6ce2b19f1019e64d8ce717ca2e4c67881ad19f501966af89a6808b097403281c5008a122c14783070392071c015826101a20c9403380150571019e2cd812709de22dc671826c80cb02ac022830701a200ac1f883eb08b6020c29887c30a590116130893909160c1c068806700ca071c055802b26ca0e1c36e91fd29065aa413080bd19c6416c91a91c5008a51ba1c3c329002a295a183c25d091609842cd830686c7125450943078156122c172c2611c663f32055c16702be02aa15ac9c307a648fa10fc12904a218acb0041d3807e074c4e441338b36107409941538b361074731842c81ab265c4e58d51133102ae055801501a902ae015826101565b9c16d82e503e60954245815303e60ad40e989d32915054e130803f083a0fcc0e4828f04aa4a5c05e8325061e0aa43a78e3302a613bc5ab84a70c223e64b71923f1efa270c6af415387e64a5c2368d27122e22cc30889331f3201e4b71871d1ef9035601580ab0082087c01582612dce0b940a9848b03e60ad41f880d5088e1b4a15ac26101961e1c7198d8e843f072405582e504c2122c192874f26660f1cb7382db051e09540158487017a0c3c15481ef1c66136c630861112663e6403c871d1f0502ae12e8015121a0ce401582612a3647f40f9825502a6122c24380ab08b6087c15a8e551392107473188b714250ad694b8261017a00fc20e8e33093e0ad47ca850b2c2d0ad615a8329030e049a15ac3390dba192c32b86ed0de20aec0ea82c70c2224cc7138f98843f02ac225845b121a0ce4130951b03e60954015848b090e4ccc1f783f101961e1c71982810c961bc4a148307043d0a064b291ff00d2494a10fc3ef078e47f494b804104c202f436e8281043e28e42f19616843f195c1da81851192087c6d842819332272ca3789968157122c0558978826738cc73740ab921a0ce40158153008207cc15a81c3019602ac1f89483050204ca15ad333121a0984a8d82550056122c2438041027e07bc22384e7050238cc4978851126d07be23683ef01d303c40744169939625f44cb40e9810612b41b1402b805607bc0f980e900ca019c0898459002a1da2074c11302d21164221402b870e031c289802b056a117c08a8dd90a4204fc22c844901d20c9409390eb12d6456a15ac387018e144c01583871bb214841308e1f03de117c22c848b08c203a4a918c23098e49ea015c1ef08be118401582af0a620e1c068836b04c2387c03381f3018e267446282b5130103a60a88e41057100ae0f7838701a20dac074802a850b48c4867819320b503a60638067040a019452b82611c3e07cc4ce88c5050a2e0c530402b870e019c1b5845f03de122c23080d1133a05441e382611c3e019409f80bd018e097412a80e92a5a231400a89191302295c041802b01ae0ca436e89ab1846276a4d5c0451cce04644d58b6b28dd03a69c080e91419276e867914120b64ac491a451381a20e1a21ac4870a2505a62308168870f11840f781c103e64b4c12a937513a60984245859b2ced06b605481ac84132e4c67b8cf119363214363938a83df059c21a83870412044c5e3845f03e6098405e84590892276c0f794bd149a107414d81c7039205e4142828b1c1a0fcc94b82bf0a5614741e183710c223e64b718de4886b0e1c1048113178e062c22f813f04c211642458a4d1c1a0d1c19383231c66399c45a90f72b1245a41bc9290870f0824089845f03e613a41b68f5b2a5e07bc22194bd090e122c2248347086a0a6c6cd828b0a1614941c380ac886b044c1a384e90916121c5268e0d1eb604fc130832304aa)) (q (ReplayFast.packedGroup 6 0x22f422c9080856b0ad41e583d3133a419a6a3c2a3020134de2938264933b116415a83d3079e420215ad06f07b649ac22c82b4927f17fc21348d3adf64b5a011c023127d1c962a188d2866f02e44ce417f866e05fa0f9c72503e510fe292843e96531c84594435b81a20d6a5fbc3e117ed349e02c948884f70d8413d4a6991ee385a38fc71f14d1347602980709a2f07acafd802b1bd509c600a827096070f845814b698de22da22dfc5430b7d24fe00c893e887f147421f44998d7e130424c40b3837e42f40594d11802e5b6a679c1af2479301643f872929c90c5e54f8c05062e30ba671c1d903b6077453a4c7180560bb2631ccd5099e2e220a0c1e32d1e050262cc0351ec91d0e3a1873b0e7a326a3a1ccf90e86327a624cc4922ba14f48a34c498a7e152c9234c27984e1d0439b8d10984f32ac3998cae98371b944604c07805e0d94402878307062fee003810497e32fc48784bf787fa449a5f8cf6f01a22fc25f9c53f256a21c42c492f097030f4c5c04a6587b2150c5324bf180e2059c8694bd984be0cc230bc02b0c2d2ef614782f48ba7014c2e94bbb8c0a2ec62cd8b9980a6254a4d7c3e1258103d607a84d109962e4a07acb9919f501262928015135e542c024828a81e703cc07a4bafa13645a25d2c1c7037e069210fc1290c565b2c10f43e387c65ab20e5c0a1041a0ce419a8a4d0396149a5d1cd811e512e6e5cd8c1d064e2d8a5cdc32506460c645c64b97988e098455147e980661fa25b9c02b2e45046e1e992f100f6552a072c0e502352d5e01582f48aab3f441498fb081df15540774b538062217a5a3cdf92d612cd60ec95e084ff09fc703471189161cba111c7190e22125c1114b298e220b0c4a34b1b84ae2f4a042c08513be0b52585c055007a01b257ac05500d9299e8e580d11f4529862cd93850a4d29566448ce0941347e45049189226608ac8ee8e0d240110861f9842094133efc8ee8a0904a60cc2504cfbf14aa080c7df943b2a5a146429181671411295e33c8d6680df18142fe8ce080db01b4015806e94ab4f948fc4a4d80a635e22e9d7050ba52906029942c93cf020c4f34135a5b6373c09a4a198e221d344534a0d884e489a4f7c3c3243d27b6ac3949b0ea1276e60494d5182927567e093551e812726aec93d693872ef44e949bf84c24e144d5c0710a4d269e0ae93e4933b087c960499b8a9e0d9a1e4c3c91a2e43641e790d492ab09ec977494fad164bba491d46d0be923d64c886f691bb15b46e748c1aa9251b42e1480d8b9a173c5f942c1830e0c2487e81c281df0b04077451186ae14423e9c3e70516008416c46918ce21a421d0c3a116e11ace39a86b311811ca642d81b128211ace0d894ce8bc70dcc491449f8ab6145a029c26100a65c9c242859a85c30b8400e40ab935a1f4a029c26100562374068951b2d520984029828f2a36034405e91bf20aa01e42f1405384c23514029849f0b361aac01588dd076e034412a872b04ba546ca0c80bd01565c541e0889314ce48a48c7921d242a415489d922b237a0d5440f89550abe18cca2940ab8056014c12e80d1019a0954395849f04c2166c358869f0e1a5064b5085750e5207bcb058d73015604740158261101a2ccc58b8af50d662cd2406c92b101a32aa055d60b04ba00ac72a8ba511ea02aa406c92b1b99127e130859b0d621a7c355802b2832014c06380d1093e1044b0587291bfa13746b9449f84c2166c355951b1a8a1c3401596a100a603442ba825d04aa5a5440685c50d9e0c9414583270ad2127a406c0d10e270984a8d8ea080a709846a2802b2832014c46e80d1176114be297802307890fee2d1823a870700cc1c1946084f7347452041958056047e12e801c80a700ac67280530076034401588dd018e104413095eb0a9a1c342cd960b073e1ca4a6d872b2c9603342ba894f13aa047c08e827b07ce0fec1898195067a0fc425e802b270e57ec406833e87f71c6c38990ba832b0bdc20883f1097a171cb25802b04c2266c12e8c17199a2c7c5c38cc519a203fc0b9819507f642cc3a990c493370fc425e94db04ba00ac130952315f62f144f18903181909ee08f811d13aa099c1f884bd073e171c0158261064a09ec12e8323133657ec4ce88f30a0a21543ef89ab261a269a4d5cc7f0f722de24d3c02b04c22f646638c9912062c724cecc7d170e3314a4e8cd093374e1c4958aeb16a62c4c4bac9ed1e61253e029803b01a2031c20882612bd61534386802b2d4256bc06880c708220984af5854d00a600ec01588dd07e212f4a6d8575290613a44a74053805601bc0158ce501a2031c2088729019a13f401588dd07e213a40298261290612f4af5854d0e1a536c2ba8e1908ba2ea44a7c25d2a4600acafd8c2712ea2f2c6258c17129e301a4bac02b04c24e1c60c8afb1217240c5e246b392164fec9d546778cee32a40f18b328cef07ac5a346018cee25d221dc6b30c02166a20ec1d505862122198c16700390cb6009801b00d90b6602880ba85070cc41968c54801b40040068f4c84470b1c11141f3920e2652086c41d053610ec16c841700560984192874f04aa032c0698979133a043414182c5058e070c4b281f2821b00ac4cd810d07dd26769cd899a887700ac321441d864626742a982550056190c187829b04c2266c742813b0406526c6e780cb01a6) (q (ReplayFast.packedGroup 6 0x1d6cb7f845908923c4a65dc3d927a9135627c84f72b1d11f623e8ed108c2381422c802f1e4a064c2308e051ac6112471b8f1d052e4eecb7f447d9ac6151c26a8ee919763c7423e83a91df511f623e83fd177d32ee26a8ee91ac6151c1d496ff1df61d6c5fb880119763c9226ac0331ac6151c6c88f2b1b2a014c26a8f1d2dfe1d6c40092ef078e47ea26ad70d1ac613d42798cbb07ae200442784d503265c0a6c8c03306fe358a6c7c3db2df135fe716844f1c51128627a84f309420f8468249b188722efa1d4c3cd13620ea26becdc11e0a0f5c75e437f87220dfa6b9c4471e011c96ab992af0e4935ae2a18dd49ac736746758eb093cf02044f34d5da90e51240a14d5989e632a26aac31d04c9352e1ed8d1388b23f2a533c07900f6299a671c54d0d561652636ca4d14c1040e01a810304150026004838896972d2c51e414983c2216442d87890eea05240d894868397079c0e547a38b8e1e8a630c88314d91e663998798976718dc91b45b18b625682356c6ad0a9e2ecc3a38c538b32301e37684fc97671ab42cd410ba32240ec851918d0216464a4e6d1630326425a433c9cd10ce2fc41488a0890cf0a4c4334ba39eda381c7a842fd82e20bf25c1c2bf13e92da667596aa96a32d446758a3d0f0a1164b5183db12312d466758b4b8f0a0f6448c401d803a35fa086c01d0219053e00e814e96130074abf4b05803a35724f3c01d13cd270e00e89c28fa700743e940ab803a02aa160c01d0581107600e841c81df00740774b03803a36aa022c01d008912be00e84ae94d700745354a65803a367a4f5c01d18c1274e00e8dbe938300745d945e7803a179a4d6c01d1605268e00e8b4a839f00740e747e1803a1f821f3c01d07cd15f600e857c930700746b94981803a2e0a0d0c01d034125ae00e8d5492b300746c84923803a26b2483c01d13810bc600e82f08903007424046f3803a1bca396c01d0e5923ae00e89ea829b00740a648c5803a260234ec01d0d39212600e89a2907f00744e94787803a260a3b5c01d120d06e600e81b8801300740044755803a1daa25dc01d0975106600e84188d33007442445c5803a1712310c01d0f0d186e00e87548b4b007430d458d803a1a6229ac01d1ca913f600e85a4897f00742c64479803a13f2121c01d0485085e00e821683ab00740ea41c3803a070a205c03b16a1069e038848b034d0c6e1d792c0834f01c42ba8015157e166c6b781a70c5a153479382630aca116c34988a110ba0c6c55d840b156611e456094cb0c4214d45444479803a1d1c36685a488170074ae48b6915810c6e03881631572188418d8abb15661cec25f85008637007419685bd002a105455d84110636071c3b58a88834f166c55f8071149a174c2ba88c50bb2121c55d97270e76069c2368479157220fc273841509d22b042058a89073e36ca41fc57500e229342e981a708da11e424397270b36231487c85bd0786391cad94479957e121c55b86671576137c68b94ec834f01c42438ab715762afc2ba84290cce1cec34a88a1107e11e40d394ec918b2afc03885750c432ad4558848715762adc39d86670c41221626781df29964c8ca2f47db803a36440108b048f1b540c3ed878d1899078e0f1947c906f526cb39971485d700742fe82ea8f7707940ec8b9c8f6f595c2c2896a8e27310c9d58d088c83076c0ee8b1700562aca31dc7bb2a7915ee5838ca88abf0ff4584453f807a360229dc01d0056058c34c4423875e104a206c3d70326301a19dc5d929b6190219cc54307961edc4424335a56a1fec45542b38a9e10320e5c58b28ad028601885451181013e2ed8422803b0acc462833b0396007405082b304563cba00ec1cb0a76013c29f8339056602840fe8335003a09ec09f8dff1b0222744298ee51e2e1e941a9855f1746507c3d0860f1d1d14fe050822b0397072c6ac453b856614fc725404f809e00f46ac804f007a0ce615980a10456363a159c33904c2546c159433b88be013a159c2b31ad50ce6159833b066a09943028d7c814f0d5403d80a68567174c027428799c65824689412d8a86248c976404f825a0a1c6c78335009e37fc13d8ea8809f013c143812d1c62372ca7c8f2f1a9623ac7474287866a0a1c19880a104563562143c12d118909ee0ad801c83970cd4198412d825a072c13d8d6b06760cd4029826484f70ce415389270056314a0e5c1cb025b013c19c827b025a256429d8713050e314c2f48ead138a39aa096c04f04f604b4029953518a60a1c2f482b31c1e271471a42b3850e013c13d8339056615ec2d18717051e3a8435b859c8af73774a7c8e7e85673ccca7c8e02825b013c13d82b31ad604b42bd85e91c1a31b22bdcd6314ca364a096cd6b009e0ce419a80bd18a6181414386b705de0a3c096453b866a0cec3028265005654d441b8d6a8a2321d443d88710a761834288857b0c75081e10390a29c2f436c5208f5e9c0f064c8054df180f21fa2082d3cd02090436130859b02190e1e06d83869bd7183c99f4de5805e00dc7a14dcd83ba370a6cdc5430fd1360602b806c9aff0b144e94c5998b23dfa6a6c73f02e235fa123c5cf048d230e39c88c293f31d4c49689f910bd267645e83db056a26741c5845924b9267622c927a917b40cc45e8461204122f622f908710a622f4224907c917b1ea443d82970c1a) (ReplayFast.packedGroup 6 0x10e30f82a3062a0a2c0218981064e0c7c0fb80430c3e0a8c18a828b00360c7c2799429118a1bc43768073092e0b2c112824b036901cea1e85270e421c9a021c61f05460c54145801304d613cca1481bf0086163496940438de206fc30f82a3062a0a2c07584f328521bb4021872103560b52021c31f0dea010c30f82a3062a0a2c009807300424b6c2799429040a06d41658657010a0efc20494db191234da021c61f05460c54145801300e61bd4a7f831f064e13cc37886ed040a10f40fb89811f72322412681b5083a16b41658681008659da126c5ff080e09343ed443d8c3e0a8c18a828b002650a429d861f05460c54145801300e613cc37886ed127e109c0da841d0596149a131c0d301962602039c65708be1bd41f883ef0de21bb430f820509e6119c039862304c61092039c61f0dea117c1f782a32852112c039843d0886008418a8100887b187c15186f508be0fbc10286ed0de213cc23384a107e206d41618315084a0a2c00d856d0a4e10f40b189e90fa513ce15183152a9d135637a86ed146d12ee33c84ba89431bc43768205092e0b2c49188c888fb125c112446785760ec44e844438c3e08148368ecd0aa20aea05dc41d049a09942ec80ba88670054131400380064dba1eac0032a510dfe0018762849f000c3c841b7800621a20dac6f10dda07520d5c24f0fc101f615f8a58808715342d2823e806f11fc2af400389ea13cc0018cf109f2346c233870b035606dc37f8037082e10542a3403789ea13cc0018cf107aa00dc68283d700fa119c27a84f309f2000c68d83fd07aa010c22d84f509e613dc6928ee107223c846c584871a3901f627a84f3000634141bf84a080070dfc22184f3000601f421981b50b8510ce13084f308fa2b2a0dac07d09ee13cc01b808b1a0606ac0da81b7090e2ccc21981931ab901f600185e9088601f423383d5006e13e427a84f709e610545d384d50b2622ac51987fb0a2a20c42188df703263c4a2c9c00308ce10544d84003888613cc00185930b8711f45ce45938b26119c015800300fa00dc279847d166610cc0c980d11aa510ce03e83d51bf603fc6af8e2c8007164c05e844308ce00dc1ea803309f213cc1e38417174e347c26a8543000651bc12e8cb3136213e42798443174e1c14a8a938b1915000e27c84f308862e9c5df807d006e0f5401980430c5a13d427b89b1115654543fd880519161214418876f1a42000c42f861d0866064c6fb459388ce109c1ea846706c20fbc1d7842489ab01f401b8e0503263c92221c44309d2119c26a8443082e10541ea83610e1613d40d581b70dfe13cc1f783af19e2151e69993d915a9110e26a807d09ea06ac0db86ff09e60dfc221847d1a0a05f4a508b09034a2ccc56581f11ab20d143fa8777290d135627c84f509e6346c26f84d509f213cc23e8d0089ab135427a84f309f2346c0be8bbf00fa119c021862d0e1206ac1f081a503e232cc24292c31a41135627a84f309f2346c0be8bbf09aa138cb9644d589ea13cc27c8d1b1a02137c250c3d5006e0f341eb8ef488fb0f5401b83d907ae3c92233c46700fa37ca233c04308ce112c78044678086116c1ea96f5106621341b0803709ea13cc6be96f71e090f56021845f1ae233ac74c431189fa166203ec463008500de021803708c6368a01bc043006e1fec41896f50896371201bc3111b7200dc1bf8dc700fa37421bfc45b00850c4622f804380860c44b87804306fe368c6b196fd1b510dfe2308311808636e46b18311008637446e383d51c9e0dfc01b970086ff358c2a380431ba2371c1ea894f2df10c46021845d1b46010c6b184f5088e37144698da88087010c6b18f0f06220dfc782445383260ea6429829712d90dfe6c7884f10ea202473a43118086358c7878d7306223af41bf84591e090dfe1ed8e4e862300cc65d40439ac61bfc27b84f308fa1504021803307b24f5497783a90ff62004403884f1b1e0c447788f1307c22fdc6818edd1b9e1214243837f09aa31a468592c916650c460218d6308fa15041ec83a90622119c25084531bdd119e019854107b24bbc400884f1b1e20143d687fb25660ea477a846727520a3c1498e8b25b60bdcaa38e788623358c23e8043006615041ec92ef100a1eb44298801109e363c1888467894238b2188c0330a820f6497788050f5a214c1d48e208087170c22485c31b2211f46b180431de25bfc41c88330f5a21346c78ef508ce37bc4298e208087170c23e8d6309ea13dc27983df0716202c40780431a060f6c1888f131c5a234cb85431189ee13cc26f84dd0f7d010e89386d500865bfc41c88330f5a21346c7845908c238b44298dfa8087121c2428edd09aa395c10180431e32153c2b383110926164c22c85fb096d010e27c84f70ab20e146c1804329cd203e27a84f709e625d4692480b901e202c3d6875b109e5bfc6c78d7f1e26214c2338df692eb13d42798cf1090a34d424392cd16911efe6968bab0b6e022c56945c39b223adc23e8d631c36170c1ed8ec72e220f6c76384f511a637a22e1c0310a82364c76196ff1c9e20e44198ec70f7e1dbc3d6887307c24ea41498e99068e356473885c32a8e25d4aa44d9389423b1cb7c884f10ea20247384d919ac611f427c83d32ae620843ad884f2dfe5be46c88ec3088e3b1a6c8c3d309f255cc410884f2df2)))) (q (q (ReplayFast.packedGroup 6 0x84484a893d11824472108c6e51b123d9206ed16117e208448e9408d804e0f3c23092970752116422f838b224e0fcc04683a701ba2fc406d8193080e3fd206ec3730a821b9406e8f7d1b123d8a1d3cf5312fe0dcc1fb80dd8dca18342d08491074e208495a887b0eb6213c4388d5b086e10c426984d70b76199c06e81df291902367a68f81201a02349d4885305263e547e5932b217d02363d292b52ae63fba013c45908c2112422f802720f643cc945927322c6214c1c591270f4a49a41f9868a804f117c2248461079e3d2c013808d07163fb2046d0e922b2114c93c402788923fdc22f844908c20f3c1b9845907520eb47a5807b0b422dac94b802722ce2734372912707e60eac41292b50ede21c404680bd084e17a42dd4027a00e009c7b388530bd210847d343cf87520fac1e783db07ef18442b88f4907fa3d1a1f5c4591e9a0f4c7fc838b1fdd0f5e6ec85191905009e01388790a7e1eb44298f66875b45944ce907d21ea4a1c229928c8753153c2b289390b32003c242954287031b7c284412f825e0bd2082c76d0f02064c1ed810486af0c0c529421186ae084417b838086af168c2a280790062082c9a194210e2e1c743d287ab013a1ccc959876d2a8e5524360819303221ba43c988ae842303dc73b9523051e08449258357047a08a48d3822b2506174c7ff435781ee548c14785a300623c2c11c92b3031621c463586dd1a85084606d835701ee00c43a988ab1abe0bdc3fd828f2a4639dc9598e2f1e1608f41088229234d0e06942875324964a140188dad0326116493f40b1838e02c21b3c83f02fa27aa19ad01f21ae0f64877428587d641dc0d940859d4e4bb2025c04b01a211042e989188097112406884410ba6001402583c71bb21544023808522860f6c103c459227d02163c283c71bb2146c1ed8459040e48b2025c00501a211042e9804b08ca02140c7c1932d4502162a88dd907be00f423280d10882174c038813f010a023e89c922104564632042c015011e5a8c1968093010a0a3c148810bac1a14ea047c02f227a44fc06d84751ded012e02580d10882174c023818f07ca0f7c002808f000a00bc06d860d066a0a5c95d810b03260a142ad8915243d0cd689f9141220a44e40fe849e831f012c0238541000a00bc06884410ba6376428d851d08b2023c103913f1276450488286e5036607f42ad818f0a2e0a3c433913928520e2c4f38d610786500c4c884e513e9081e30680db0a8200bc14b88532af64aec3d287ab0f4e04fc0c992b510621db443992f30ca6396c24789ee811f25741d4913c8097034422085d30f09011e7e885d301a211042a3400586ce1b548689019040e00cc19a90cf21960d9c8648bf7218e0e446b588050ede1fec40392b30ab20f642a18de3211a08ac1d68381000a011c0258383011e076c061877106fe05c4aa390b2875b42ccb5c8f0a840f0cd48678367097a0eb4863908d07ae55cc1f98571040d0f5e1ec8033256a2fcc3fd8d6a875b01ec1ec80330a860e446b583830ff6201495a876f075a55ccac1817307ee207219ad0cb0c0a3d74029833506ce432c212865f07e60f84ab990c886cf432c27b8367218e0f5c31f8f5d26620fbc34a463f9eba0d9c86390cb0c7e432c06883d709ee0fbc32f463fa3e6081a1ebc367218e432c3028987040d0d9e866901909ee43141eb908d219643441b38391219e391c355868086cf406427b90cd218a0f5c7ae90cb01a24234868832d1e36511c3fd828f0c7e4acc1b390cf0ab242ccaa38ae905ee09bc08090b686cf433480c84f7218a0f5c8468f1b0ff6201c2a683668d2b014c21344f789ee432c34a8f5c89ef174c7ae44218f561db43d292b5073e0f4403f84f708411366401890886cf432c30283670b2e428c2b290c709b20fcc21246d588b2431234dc24b2d191a5610380d108811a066af863f8c7e42ca32fc427219518fe5f8908d218a00e44338267121220143ff876f10e631ac37289f9203118f61bf8b3a8c3f00cc01c8f388c3b21ac7bb45a584c226aa2afd3510c7906ce2af861d0b4a2e7457287bb0365187630e8b9c8abf2e742af861d90a22dfa2afcb9d00562a2c0f481b383662e7c39f855f171d06ce12f8b7f04c22a2c5ce825703662d7a2fdc4690b89170e06884948b4b0974545455fadae157a2c9c1e90f6d157e1298b5e8a8f5a9491b453ba2fa08ac8ec4515903e3d3217fc85510b61f7c3ba93c705fd13e621389af084913de05e8a67011d07be0f7841704ba171c2ba84f90056098433b84f71952342434d8b3289f30f1c89383ff1c1a0984b4f929a89ef596427ac851195507be130825503dd13ce24593e489ab104c960863e8943095c24bc6b9132219e452c44938ab23f92233c5ff03a9110e1a3829b124910f60288412883b075424989828813586c34a440788ea1d9c19543bf9ffe1b947fe426b95262b3c8308ada849b100416c40eb882a0fc205dc45b1482117c355854d0c5a35bc05d865f051e09842ba860504be0c8c1f888b7040a2e842bd80eb2d8e07745454205a27e357c90540eb974255642bd40bb9e4e1d1c6034073a5ca31aa021c61f05461bd4376820509e6010c015865700e61a0c0da82bb09aa112c30b88dc80e728dc24640438c3e0a8c18a828b0036008418f94290de21bb4021807301761882039c2a31a32) (ReplayFast.packedGroup 6 0x1cb432b855b0056123423f85c304c228e471989b68b87170cade4653917a4212326d74b19e91916a9683e7059d19062be847c89fb076c04584fc8c7f3cc4aad942489d71cd467994d089bf1aac7938d970ac615840da4133864e226466284df0266044c64d8323182e13ac62d82e3199e2764b0d8bf10b160c4c32082910c7d190663e930d0c821f8a31fc2e3199e326c2c582330f62227c34944eb8646305c66884eb0fae18fa26fc45b09be0c9c66844df83da044c0d2817b18fa5284662848b199e04cc1548c1703161b746cb8487197a199c22f81671e4e508c64d88970b161f7c7a78fdb154e24b4807413389be116c09944eb862631f2099c4df022607b40d294bd02f64dd424581331a8e333c64d858b136e0c8c60b44df822607b41918c1709be122c6678c9b0b1613ac19389d889d748dc6b78dd710cd137e1918487197a12f427584df19a2331435f848b19a2305c66790710cce22b444d94228c83226ca8f8487197918fe2458cce8c4b25f467f461f86523f3c7ce82f71aa1185661e8f4d147e402a2edd4ef26fe5a9a2ebc09704a117064998611010a3e6227dd4bf28790b5627d82d483d707ac0f48abe8b770ff41f745ad8dca5bba2b2c85119f114b615382a908d907ce0f9852c849b1b5c2d640c981920932096c3d9025904462a292ec803b071400e402392460442008c01100450eb63a083ac879f193c1e7455b80861852299c1d90c8110fe299843e80931464024455586c22552298c9bf0b3501160e380448a5b1dfc3f045218e8a23d2279c9230a610b3e09882ce87cf251c165808c877f07a44a843bd84ae54b21bac26112a50d6e01582f284fb06f40e683e684d70d1c82d42418e6a5412108c21106320c345888241166e2ccc57e8507063a06ca120c31f04232c5c4288b3283cb083431541cb83ca009c130800d08b2097c12085d3007a0dc4038806d0882146c0b180512d565a8c2c691270c0e14b420582110cc24a745d08a2104d6072c2bd424188be118422c84490bd23f1c7e580471f9e3f2430e8942842337641ad91270b7a146c2a88895081507962ff85fd0bb6175c7e3943b2d55031e0c98084801b118422f80c7056638f449c8459089200347fb8f7f1ffe3d947a483bf1b11033642c88150739031e108848b27ca084413e846108be0794428848b1bb214642908991007a0904157855b090a112428e84590c12009c0389715018e03341de898109660dd43a595b086eb329465188e306ea49620f2c27d0422122c2428dd90a4200f422f860908c2009c1b084f32e12548c6158afd183e30c40f295a510b220541ca837518525c5452a427d8422122c22f846104fa30bc9f2952284fb08442428d0309162ccc6ec85190a42117c4c8803d0482343466e860908c2009c1b082af09e65c246848733063219dc654834514921fc4634881504fa0e5467083751a0113ce279821188be264423084d30d0e112422c848b2db615542b28d0d04223f2c02386e5200a18348a1828f0c4915964c896db06321592108cff71e923ffc7fe8f7f042248922b2c851055e099c33b8caf1c2a21543ef8323061e06cca868c788ab7214418c8c928aab118422f845909162644b6d84850c3a30d46158c2f15fa1cd40928555289e2a7a2aacc2f10a20974607453b9b6a212c0c98dc88a2f15242a2928489fb16dc3cc44fba70219f44984399868a310c1cc44f7930622ca25bc1872e5100e625b80390062418a272c6750b1e361225bccdb228d0ef61b8851b077a054c25b44d788c2047a02bc057023e1184269411f8c3e369c7bc405780ae269c269405789a6057403884d302ba118c9b2805300ae5c5408f860889a7122c94b93e51ba5127e0f3833f0fea1ddc98e87f91791124667d938719410bee33c82fa88eb2174a8441398272070a21ec7371c16280221bc171297110c61ef9126826702ec09942e185c60b82205c0570879101e01c91ee87ef17cc9ae8cf48767345c10a8b868483146c326855308b23442113d12b055e1cba101c545241d067e02e943304ae266c2e084070ace0174113840b0d0e067c164943304aa095c1fb8203000a071468e8de5086201047e3824107661092218c4272456191489d440b80ba50cc12b859a880f153402e86ab09f5067e2b3805d2866095c671856700ba50cc12b822705920ac411e83f70816067c2e08461089a53dc203442188ba2242203cf771fa23d047e79343237646c43e691c08637109418d842687ef159c8d942cd8aaa3dda0cfc5c100ba50cc0cf9029222e08f412b91431e161ef440188ab133644d20cfc56700ba089c16694330496067c2a6828f0d564df430184bf0dda23aa0cfc5c10ace017411382c910ce46cc20585548337066c0cf81c287d74d2427e42b38c0a0aca1ebc5c506210f3e3a289008567153c706859b05660dc46a28011224e109c0f7924d07864c1c5e38dd91f9e1aac22c8449079e06cc7e5800503263d021e7c00d07b63d021d6c73d0e6e35021d4c297008d0e9e33381ca87172c0c1f340dd856a4a3a046c1d50606186a013c4590892009c046853f2009023601383a9011a04a41eb8f98811b009c29f8f5108be009c046846108de14fc7c28f6d20260a5c06d860d0ef6236a046c027201633ac91940278a7e1164230845f079e009c0468ff91e924a5c06e85410dca)) (q (ReplayFast.packedGroup 6 0xa5c9a18f4880930124009c00300262c2c05285d3223a07fc29f915122ba15641a990952d564424026915f1ba640bc0ca85390b4601e434485e901b611948b0844f168a4562052c5d31616253405291d1045645e2052c5d316165aac0ca86890bd2212c6da80350a8a02946dd846501b7212c6e4853b07b60212052c5a300f2065434485e919ca04fc01a8347052e214c13a87a50f561e9cabd86dd25661e043b6887301b20fec08380db05ee062c14d83288027000c0098f651efe3f1c052811118b23ffc0ad82911f6d056e05d8fa51e92526c0b087ab0f4e1db4439815b01b505869d482ad2501056e05d8ffb1ffa0ab43d280bb1ff63f8c1a985591a72186422a8ff68223316414b854902b63f1c1a388530f4a1eac3d487a7266a1e043b6887b10e6036c06c88d505625594179813f1b31036e8fb86f5236a4134088885f0bd2036a0adc0a51f8d04162fe8603011902961a3829b057e142c17693632d025c245b9401380063164a458fc701763ff444980a500263e4c7d28f7f1ffe37847a48e7d0b4601e428b820b041e084c3d2800b256604147db4013814a004c7e3948b01760a3c8958b290e3e12fca8d40a5814a31d47e34105853625bc11d40db817a1a22052c0031f8e3ff4a45854f0176316405285e901b604fc1b88459078e3d947d28f7f14963ff462c8cdf1c923ffc082897081b7522c3018fc7068e153c00a864305ea0c3c14d83250b32153c2b1950b07d635b41b881cd002102961a386890b2a00acb24835b0ac6271a001d1c924923f540528003228e418caa392b30f4a4ea4147867d02b6481a052cfd521ae481c8a38003068e33940b090632a8e4acc3d288532752492c052828f052202ec8f1919d06060c0428586a903e5000e831920700060bdc052d24b017601e41a380a5047a3c2c3de876d1faa4674672827b0d36015412490d7132a053c06d819d0efd029692582a90176491c03c91470062151405290d7031a08a4a4d91e324720a441a9855904161e943d58d390eda186406d84512485063605d919c81b7451c0189245116e4b8a052c4632495000e00190d7240e0d1c13d8fd48007451c2a285a3006201e414b934309e206340c8800310a61e9c4398809088e4912001d14710a61ea443d87a510621eb43d5829703f63aec6bd92430c1a227406d92d706f61e7c3ae96670d7e1cc433285d10242029400144f1a28e0a5c42987a710e6202492280310f561e0496e84472485137e306855e82db01e40b68f0a89772dc441693ac88d30f648f643178cfe485a188d00f07b6116480442f185a63d040e58d4b1f9d0b4e0e582610ba611045a8428d865a16342de81888517187c7a042858f82232a13ac54514b5089e0f381dd151d085e2e6931b285d080e20b83c481771aac26f82a90b363c9c2b380ba826f24b47ce40b58a96080a024c2572a35005e19280490ace181400b85fd04be1d1c12b943b016a4e142a790f926c650cc09b801b00321a4c18a83270aea186c10b872f044e0b4c330937909ce0f042f08285181e14cca2b4227858e0bd40ea81650d9a15f210bc56909e2052a05ac04904ae4d8c00a84ba802f005400b940b0baa085a024c0150bfa17ec13080490a4e0cb42d285fd04ea005428e8747016a24042438444816b012405a854f0a4e29342fe827508da0c942fe86f3009202d42d285fd002a147428c852704c20cb411383150515089e9c08684816b18140248747062202d437782f107e102d63a383110dde1c642fe82750092098400a851d0c0a0bc429388b70a6231b4196943d016a0a34a918317044d0bc62e98fc684eb1d1c2a6821718a502ee05d8526842f00542348216809309d402485fd002a0bc487c87470b3a116449c854f0dee004c1a3871f064a36c22cec61304ea012419285fd04c2005417886f308ba0d1c25e942d0c0a1674161912b262628c2309c2750c0a0d1c30982a709e1184e130942d1ffe22dc7bf8fd5053b53e47b242758bfa005417887470a9a314a024c6130d5a17f400a82f10e8e184c2a783110d9e181427387190b3209d42e983c721f217a436e8347053a4a5c19282ef05ea1be40988049027e035c376915f0a1a21dc79c8f81020a3d52376c6ed250a43bc44e83792512064c83f46eda52e1b742a2850d10e221dc43c87ad0416377c3768297020a4032376cf611eae1bb47ac46f9a5b6229a14ec29d054e36c2309c6052905005e00b940a8a3b1494295851d0f0e35ba21bc61328c509a60f493c10e5254620fcc17103ba048c13481f9068a1be437d9301086d1e4637c87030bed1dfe15481b506510a7614e89a28ef730749c38c4a86931ad41a4476397a221445f2434d869a07da3adc2612a351d2e179872d891a009c9cd4727823e3fac94f89cb11a2357c39191e880174cd46bb860f00161e82385cf7f1ffe0a5c15c934d1ec910ce2c487ce84ff4e149b1874904fe10cc3114709838e5192081c54b2752040c3d580070eda0f64a3047059b7a3eea37fc25d194e326c20d8ce68deb413406791f68de31214b5f46ed86a61f2a36fc5cd0e7e531236bd5bd0dab33ac7314695a59e05741fa4693a9360cea0abc15703ed1a06167952c8cfb00ec0368b0507e919d62a296788ccf00ac9f296768cbf00ac1308b21171203fc60c465b83360fd223fd3790cb6117c231825d04c2) (q (ReplayFast.packedGroup 6 0x48e4818c4d090a2f5a086c0a9064600ac130810d04ba57ec47981370a0a21643c48123270e31342428cbe826f09844288c62821b0974130859b01520c8c06881232682334c071810d1391048e015826115d902a612e8323026e06540ec8b8719a202a420b8ca9193616dc26885890d0e0c8c147800d01a2402c7ee900f1f9e13bc05d843b0d4207bc80981d51f0a101c25190048153076409b8cd1032a09546598bdb051e03440918fcf01521ccc06880bd1936162498c82171e82220440f8ece824732cc5ed80a90b9a1ccc4ff802b163e27ec1918b872bf6003416e814518b6259c38a81232902083c3e287c9264a168473285b70fb220bc43e816f02e60adc15e84370bed076612a81d9026e00ac19195fb17fe10cc67d41d9826e0c8c01595fb03b2553467785cf0b1209545f241d9826e0c8c01595fb0b6e076420b81f399ba10cc12a8bea83b304dc19185b703b204dc37387f311061fb499281f303fe339a0f9c137032a0c8c01595fb01a2173453680250aea09545f28a4727b6319410682dd2ced07660158aeb04223cc420b87f3165a318459e4195826e0c8c0ca81d9199e161c147800d01a209842cd8fdb201e3e0c2db8d5e83b30c8c09b802b2bf609840ec802503c716240d641d9805657ec62185cf10da09545fe41959772334469f886d26e504de1308ccd064600acafd826106462ed469e802b169e3cc43f687df0fe21e2409b8c4d1a56078c637830f05ba4bac57f8c90826f00ac1308b4f06462ed40ec80d11a76166c7159559021b3f34316810c81b73f3c7e081371e8103368fe8f990c221c7494f83831ef10036230800c808f07bc304400d84aa033422f80db0d6a0034015825d008e0a3c17680d1082e052c090c0d3019609841318b0312b1033622f804701a21872023c0d1252e097412a80cd04520c8c192830f04c20034247812104ba08a41f283df01a202f402388511bf21d847e58f9501c61ad416e89ea8243153c2cd86b103e5011e247825d032a00341f283df01a202f40238b872d5e3e0428a8fee808f097401595fb091e065413080bd008e0f8c69e8bb5087a18fca2285411701011e12e802b2bf6123c0ca800d082e09840238c430e821fd43f987971032220c2fb85390b1215e41fc803f03a6019c5f28c85165a082450f8a23087a4e3c2d7849b024208d45a24229805609844978229188e308460b8433179508a6015826110a2306457d890b18190336006825d07ca0f7c01580cd0452218c36695852b22117cb6d422984c23054620941d187d033612a8323064a0c3c22f80cc83ff011c35340cd84ba0334130874f0d621ad43878195001a0f941ef83c701a202f422484b31f963d041fc83e30b123e0c533871c819b034c065800d01a24a5c130836b0452033400c8011196207cc0ff4229889200341b583e507be1c6439084b30c820f5c0ff40cd801a0dac06980d1252e098406681f30452274c0ffc00d032a1da41f283c701a2098405e81fe845300340ca826106d607cc3b483e5082e0f1c06880bd0a464d242f381ff9f2a24cc30883f907c651bc2c486e5202107ce1f58596819b1124006836b06da032c1f283df01a209840c084b5038a03342948596819b00341f283df089212d40e284b3087e105c01580cd17521ae42b68a5c819b097401595fb001a105c13080db05ba12140668d150c6a2144015826118ba293c6ed878d197d033612e800d082e1c6c35d802b2bf6065406685eb0bda162401f8763039a04ac0f98b39192e23a462a41f3988621443fa8c85166a339a066c25d005657ec00683e507be105c05e8761019a21440238024819b003420b802b2bf60d8413081f311e6294406684cf007d07ce00683df082e191c37f41cd965e2b8c58a93b7165903360668508832b0654006825d08be0f7c1e380d1017a07347cc900f1ea23e147f9807b0e460a3c59882bf18e107363ad819581a23f3a0c6c5cd0b9e2fd20b0c02b04ba2c8a023c5cd0b9e5c7a006c00d04ba00ac023872d06b5011e015800d04ba034422f804705da034c22c86a30d6a11841598161031a10b415f8f98831b0acc006845f08c21ad4351804701a600ac893825d05da11640c6816083230afc0a5418d81a24a5c05783f3017a052c15f80ef0c220ffcb718f7d1ec60a5c7fa416184ba449c51c802b01a20bb413081611462278c7ca8589058a0374279853482c3056cb6d86cd064e131a0adc307178e22d2023c00d05ba0344159804708b2056c7ca4047801a0b7412e802b064a0c8c2428047042215ec633892a808f0344159804707b6056c308404782b63e62006d127015e0acc068802708be118412e818d0d0e00343048991249a3d040b080d304aa295c33c829f089211647e583db03220a3c802804713e2450a0c8c069024e0c4c3ab8e832539063606882b300561cb40b0d67702b709545124145876e02ec8fe4111856a55d2083c5f7004a220465287891899036e12e802b021a0bd2052c45d08c2097405282610b3638cc906905b246a471491b8ad1246102961538b56803f00ac13082110cee05143c487f10e2632a400f8caa80930a9c41a40138026118400140138006004c01e8af50006004c2e98b6880273f1c7bf8013000601247b2948b049608f47d28ffd291602947ff85511cfa0a3c1488fb7057e156c4fa869c814b) (ReplayFast.packedGroup 6 0x34c065802104ba02a400680d1017a047c02381c30902047419482f701aa019a023c069082e095412e80a901a201d402397130712006c0c4830112f231c4b3b404780d2011c03ac02104ba02a40c18328808f071403a83e108b6117425e806900420974054804706520714068800d0082005449a80ad060200ac2468553061601a43438417078e0954010825d0152098405e86510bce0d247a0886714ce1c9c1ae4047805601d422e80d1001a010408f83e108b612f4034848d078e095406980cb004209740548261017a167c29180470d460bb413989d305ee05a40e9803f2cbe073407687332bae540464d40478a46095406980d1008e59dc12689d280eb01a4015848d082e0954054800d01a20fbc03a808324a62594074906d0a4625ac20c846d07ea37d203ac06900e9019e0e9803f14720734aee806680eb034c20b80cb0902070c00683c704aa008412e80a901a202f408f8329025e0bdc06a83f880d300ac246841704aa034c01080a9001a0344130831309d253041f780690a5e02ac0b0816f088a01d42d483b912d610642368117021e03943b5967680eb00ac0698313019609840108255082e123400684e907de01a4055818b0d0e0f1c06880bd24a602bc0e184810eae01d42318145019a00742e189d4819b047c7cc8611126603340a3846928de18cc7ef416f84c2008412a8417005612340698313001a13a41f7806901561a1c06880bd0a4a182c295864924a602bc5358075028d0586130802104aa105c015848d01a60c4c00684e907de01a4055852f0d0e034405e896512c216ac9a480750db6147c535860b028f3e643088f95126611a41688fde81571ac434f870d1a8a1b6c055406981a60c4c00684e904ba008405494c10316032c068817d0f8e0724a6381c3217a11342318069028e383406d41478e3200ac246825501a60974054899105da007400a8d6c825f3f2c00e8f9481e714942b38a4481db5cac9c38090815f080c1e14021815200840578616804303b4057847f08b60082078c00d253503b612a8021036a008432b80af04c25754010864b01da00340688261224e0d0c933856b2ced03b600a82ba815f193c010c327062a0082048cb91181900860978021082e03b412e802b04c205bc0488b7d192631dc64e8b91099a03c2048c12f04ba00acafd8021082e03b40548261012208440d98cab01e61edc25e88ff2dba32b2048c16f025e008420b80ed04ba03440488195015e06dc809409182de04bc12e802b2bf6008407680a9001a0984343867b16ae1234284842110b22154002889b0fbe197c2358585052a53b40488701028e03fc17e8b0e828f2de45ba930d25d61d445c283fd09ba19b2057c16f025e097401595fb0042105c07680a9032a05840a385030cbe03fc42c8855102a21040c68589015d058612e802b2bf609840b08b2115c22c3c1e7873f268a05c458e88570d8e4c8436883d31b5d06de12e802b2bf609840db816116422b8458783cf0e7e4d140b88b1d10aa23c436393ae836f097401595fb0a0621543ef814701fe0a545c58b79261a0f3c5c2414784ba00acafd850310b21e240a3419591fe13341e78b8a831b2e2c5bc83cf29aa2e12057c0af073e0f2c15a839303de51ea0b7c12f04ba00acafd8021082e03b436e80a9001a09846068c0f15f626344c48b6318123064266832f0e7e4d1442c885510ba2054420816f0e5e0f3c60a89db0d2e1b1c1d183b7031a143c26f888d0aee172c43981b72b36438c2ae8392831b03b412e812f0152008420b8c0f16c6133401595fb04c230649a2885510821b746068afb131a26240b7872f079e276c00680d1031a0f2c7ef418d81a2404a0b7c859113611ac2c282791866198c33285410b6104be42880ec804303b412e80a901a20984893832700422d5c2cd8e011f9903ce9c38a311956353463c40f18e7e2812076c0a900560c9c07880ed082e008424683150c5e00ac054825d01a209842cd8fcd01c6308c25881e3169e32440fc8c6e81e309740548b57064e0084076c0ed04ba00ac19395fb04c232a40f98d0880430f3c3a280a9001a00ac20b84e7117637f401082a5039d03b619380a9001a03440158261078e03b44ee80f101e604bc893972b03de100c4cc8589056904be054802b04ba04bc00686ef116503ce006929b01e30974054800d01e20f3c26e8b57112103c607680f7078e0974054800d0056590c0788c7116ae04bc3a286791306008437781ce81e300340688a2e81db00340768421000903b61e3832704ba02a4006802b18e22d5c33c8745079e03b4b6d86232c86117400689b481db0f3c3a283c70e361b2c377816f039e11b41e480ed01e203ca0b7c3c7054a13da0a9c4f302a504de226804081530c94054412389ea3422054c25501510436b028cd6815302a4191810d02460974428873f005657ec09b850510b2216c44d888302de2f7c7088c9e82df161c2048707118504de01595fb04c22c1c20b813701c6133c0c6965882470c8c015825d2bf60434054812302de07040ca8b2508662be20cac903283a2f820b7c323005609742678851026f2b845ad890316f9048e054810d0e7e0c8c015825d2bf6141443087f710b6220c621812315e638440e641238152043439f832300560974afd850510c21fdc62188590f12048c24292df192d))))) (q (q (q (ReplayFast.packedGroup 6 0xa1c561943501e103b607682e301de21440088ac3172633e40f38dcd0fea1ddc07840ef90a20044561832719f603bc98740ed90a203b439e8011158630e4077c09d01dd03c698e80211726339c67a841519b903b64288011158621440f3810501e22cb41938cfb261e1cdc076410590a2041c67c810510a21d240878117169a1ae208bc6050041043e5968b93090a05040928cec820f122c67c410590a2004433c8ac319f2041407888510042079c0838dc3082a1fd466e8b930eee33d2078c13101e1041e39e88510fba339a082c6790d061232078c02d191903be12b8be481db0d140d8943681d3298c19f81e7158d032e0f48c9a801b003421340c58116034205ec0c519ee341c64e80e919fa032c5138a2b0cde02f2074cd07063e3272062c011158902d63f2931880e701cc1b4402d805a0f1c13080d50bb202d4b61803d2d5102d605a802d071e044c0258605169502d601683c704c2110494d96a90b7a22448fa80550c0e095c23e402d805a098419685bd071e07b40898015016a13a43aa8021009610541f7848701d211b205ac38f0646117c245844b09d2097ca97832707de03ac140402d81aa1764130832d06ea0e3c0f681130626097c0e5832302a20c9c01696c100da163438480550a5643e48ff84fb142628b40628376805b0984196838f02a203542ec85bd03da044c189825f03960c8c00a802d016a1d5446284bd08b602e450e8a3110ce270430d8a5f0c0e180c36b40b5831605f40e585e901da483c89a904f237602d404240ed839617a407691c72286417405a8df081db0dbc2cf83c32379039e20a934e81cb483c6d691ba81ab449c01040d38022254a01cc0111af1008e16d8a34804300840118012804300847bf402381a200c401082570bd20d840118fc729163ff4a4d83d90daa034a011c039004600840688ffd07b20a7201cc0bb00423ffa011c0230042118c7ff402386c2008c010825701a2035401c86d681ab00c42f48ffd07b2034e2df85a31f4900e6a4d948a80470d8406983610046357c31680391ade0a3c01082b90e16039c161810480733f1c010c021149a035401085d30072000c07685e91abe0392076c02104c20cb405d828f2a4644ac38f8b29097d0356130802100e204fc5cc90f90b7a174c01c8003017603441e3862907b241ac45b8e7b07823bfc1e185d92d8649dc247803b066a0a5c1c3402197b2004c06a825706c2008436b40e5a2be271488e40d581aa03941b096a881cb035400183c705a503562f480d101aa00cc00940d5802658c41b287ff10e646fc976922881a7095c5cc80d326c61adc29340d38d6e19e42c88b990176149c06a943300360bac5cc85270b221a4c2c780390bd209fc4bb907701a648a206ac52714c24d8c3a486c881a7000c4e28fa481a33d246759054819b1cbca2587b70ce20e6460b40cb863a2e5205ec30d190d02be0158cfa815b172c93e40ab813a095c5e840a9894a13ba052c09d013e2f8a03accd117fe2b6c1558d2280d30ea400240538a9219d2023cab110a22b0a015cc9b158633e4610963319d9004600680130022011c1b0802b2832339412a83c700a600346f396ab00aa089441b94e2808f00440298361001a00ac67296ab18925c4c36b800d017a415402391be8023003405e8f4900223ff2033c361265e150c29e80bb2501011e0198d868047117445b4021a9365aaa00fcc5710a231a2008cfa500f211a2006c02b04c20344006825d00420044023801f0b8e121489383ff0f8619dc1088c270246284c2c48106803f00ac068800d0152097401080cb01a60954008804700ce09841a4806901de1a8c176801f03860b5c011971324c5007e033802b04ba02a4a3b80110042034408e801f01ee052c0ad8a3080d303bc35186b70f8625ac0a981c3003a3e6403483db0c2101a6176801d056251dc08f812f0c221f9c22e83d9019e062c0a58fdf1bd6385a033c0470022008400680670d621a7c0f781d500d203c444884a509de0c4c03a40698022019c89383f303de011c34f86b104aa034c065825d001a03440158261017a19dc108812314263f3c7a08fc100665b8c7e2802303860474aca8ca908662faa033c01104ba034413080670246120c509406784aa008412e800d005609840788891097a2fdc2e1965f0ec612442e785b70eca594a023c0a904ba391c30b80d105c90046023801108c612140524011808e105c12a802104ba02a4015826100d200441a482ed02423a12008c01100ce01d4034866680eb00841308e470e1a35140f786db0b8901a612e80210152019c1948047082e095406982612e2604d40348367090a1d3a034c04704ba02a401586f080cf011c12e80a900560c4c03483010de2019cb89831305ee0044068800d023e0f1c12a802104ba02a401580bd05da4d8c00280d507f203b2033c31300d20c0412e802b01a2003408f8047078e008405480bd1d0a019a034c25d00560344006811f008e0f1c06980cb004202a405e81c30276019e176828a802303440068041008e034c065802104ba02a43e380110652061c0cc8138808f095406980cb00420974054800d01a200ac2468069008e136c0e483290db20c2416093152a2a05fc144838b026e0bea023c0470042383403483c704ba02a400680d1017a047c145404780d200ac20b83c704aa) (ReplayFast.packedGroup 6 0x65436e8315037607945be81c516f208245c496df10b6220c3ba8859102a1624b3a80bf073a1e442a183d90066230417f420983760c9c0f28b7d038a251418a8b79128206540a3864f0e8a1b7400b825716b6027406187710eea4c943ef885b0a12140c37e84bd048a22a437b8521046e083410986cd06622e144738f99261a1da413792f683cb21440ddc327170e122c575892b024a12145d54147864a0c7c0a38c1709161214580894b1875051e192831f064e0c5432786dd0376051cb6d84bd270e0a2c604961f0116139c5164147832a1aec3668147098605cc9c3898d05162624604850328d20bfc42a885710b6022c04380890fbe2104990877505fa12740cb80c3263a03642d383ab013652620ddcb9b037607ca0a3c147037630520e7c2b7001a0f7c96041c782de082452481ee837b04c427d41778e76176a065c62702ed03260f380ca81030204064401d837a00720bbc5ab06ad056e3a48a188167071c059411185f61eda066c327091600dc2cd832305de00dc0668133075a0d043f887f50fe6226c3bb88830222162c0bb8287046a0d740ad4177826604c40f6811311f230e40f38949012e083449484ff02ee0994315945d056e30dc6a3893682230eb41a087f3110634ec130858911fa29b40f38bfd1a4207944a440cd86460bbc01b88f3019a07ac08886251a82335c0e788fd004a30e460183338b8e25240cec097041a0942088c1eb03da21440718cd302d25b5c4328bdf196e18ac05c820d125208c40be87b308ea3322066c323006e162cb5e80cd19aa164c0a940cdad7a23cc088950503d22164b1480cc82230a2c19995c6806f0c8c01b848b004203a40dc80d502ce067425e811304be07b44ab892908b6116420084050c0a04442f789b2837313a401b41118e5e28c42c58110806f095c08981ed034a49045d28323070e0ed401b838b0586189c29581b90bb2368430380208373035492983ed02f3181c2334037806e03541da897905c6044c12f833103da06949208ba5064e0c8c0bc837108be00844bc82e30226097c2f481ed027e181c2ff80e9090e06e4a9c872f0b16388c1f48851093e2e5a1b8c3c707de494c07491ff01d900de1da82e30226097c1988ba503da0694193832302f2176401b84110826105494e80e923fe0dc458c80ec86e30ed41718323064e044c0f681a50bb22e940bc803708221054209929d23fe146c1c3825f066249041b89539001e181c45a8cb11f2900de2ec82e30226097c19881ed034a17a40c5949b14321df49a780e7006e009c459929723fa17021dac25f07690f0e0ad8c731a4623645ff41798c0618141c381ed02260c9c0d28ba5248205e41f586b721f2243c1f880d507865c5a1c3c11303da25ea0cac2151a2e06541c343c9869602321e0c1f7038501fe03f90448773057c4d94333897a490419a424f8666027412743b3938a0ea648d9116874b124c80443a38bd2402c7c08a4b1f510d762c388c30e0e2d9a125c24b04c906560f38194827328541ae40e98156255a01ac0350271004600880e8808f0044023402b802200aa057c011015d01d60088074844f0044113428d80220a320abc01102ad0e660088688869b00441a641eb802207aa1c9c0110d290e1e00883b281630044ada4015802a02c21bdc01109f10c6e008831a86ef005420e436f802235520d3c011034d0db6008893e809f004402740b3802a02ca1b3c01113850d6e0088a0c80df0054037432d80220cb21a4c0110fa50b6600882d886870054300433d802229a219ac0111c250c2e00888f6860f004469741d7802a075a17dc01109890bae00889c085cb00445f742d7802a2742160c0110b790af600a89de842b004410a4095802202520c2c01503090aee0089608857300447264243802a090a132c01104c90ade008842483ef00440fb42ad80222a02155c01111c90a7e00888e0853b0044554428b80222a6a144c01115390a1e0088aa285030044557427f802229ca11fc015047d09ee0088a9484f3004454b4275802229e2139c0111569098e0088a8484c3004456c425d80222ac212ac011159109360088a7684770044561423580222b5a114c011157908960088aca842f0044566420f80222a92104c0111559080e0088ac683ff004453841f980222a620f9c011150d07be0088a7e83c7004453d41d980222a0a0e7c01115bd07260088aaa838b004454441b7802229ba0ccc011152106560088a8c831b004456e4183802229d20bfc011156d05be0088aba82d3004455f416180222aca0adc01115b5054e0088ac0828f00445504145802229f20a0c011157104e64898c6a826f135c94b4135890a325a097c443091901fe03f90528247118494b4121acee02ec7e8410f93720f6c5bb410785362e0a03ec29b170601f2038c01100e1001e4028007167d04161f2800c81e31c147d940ef970e305c659809f28e103b62f489851366028c4cc89971396379406340ab81da03bc12f80111562032c64d832719421cd49ff801101562ac2077c25f01da326c5be80ef01e21dd442d848b0e8650c2078c0ed16fa00441d98011156203c401040ef802203b41d98b7d1562008407780f199ea4c746498415192903be0768b1516fa326c01087730eea1e2442d94cb27ae328464f8605074a15fc60640ed80220cf442880ef01da)) (q (ReplayFast.packedGroup 6 0x36c038813f00060f7c8fe83e1078e105400396a312321034002803b02aa0f1c001841501b600b401983df23fa01b423c8055058217a41b287ff10e6063c8a192ed222d063e2f487d10f0a0a3c2df850d0b3e1b7425b83c482e3036c4d380e5000e000c1b091fd000a15544028171000a036c038813f000600cc07284350ede1e0c12d8bfb28c1001e001836123fa036c038813f006601542b8806d007600140c7831704b6064c2aa80070fd1063e0d980da811f105406d80e50006023c2b8818f036702ac1de418f8bd200cc0c7837d02b1023e001803301ca023a019c0331485023e047800282b3056491a418fa4420e44909408f8bd21e141be808e81cb2eec06d400381b6012c0408bbb000502060258081209e03940028193031e4824223920a831f012c06d81e5010203949f28005226a413c0c9920b027e22740c740e581b6269c0f240818096413c02580db03ca020444891350062483c5e091bb01ca168c460808504720bdc36e85e9047a28f4132836f00aa0d2c0d98cb107de0ebc15b408188ba44d45e08005226a00c48dd8247224e00341f9802d071e095c120845b027e05440b1832d058202049088379135a070c22396b5077625a2123d20f078e0f8404282410bd20fcc15b4241a41e481494d95730d4a55220f2c04b0005063e22d92108097012c0094171831e2462025c0db08c2012a06dcfcf1eee07947ce8fd102e2001442987a710e63d0406d8fc11012344a0f2c0db08be3f020cfc3d30a2505c606d84611f81036e7e7836101b63f4405d8f77033e59ba06dc1e51f3a3f047a08ad100f222ac3a980db08d21fec0b892b30f2a3c2a0f2ca2f1f8253e47bb419f9f8228bc7a081e50bd2090405d819f0ace3f4469394f9000a3e74123823d04ca50cc2cd83190916196a123cf0b09b21ef2120c20d1f8200cc2a1848306ca1fec40292b30ede3e74104cf0b16a617d404e824703b63b2a0f2ca2f1e823f0450b8f9c83ab0f6406841aba5d604ec34181ab0606189c3178a6513d906ae975813b0d0607540d58ec506021d4206ec2b50ca603741e8926e83a318e431892f682c3058424581d082c332a40b08cad077e079404e8b1a83cb05846548c9310fe216c3ba81e9018602745e9873b1aae328c655800d2dd24bf20e8c21102c232a40f481d1180a32b20e8c21102c232a40f48c93002e32bc39a82411aae216c6518775018602745e98257192632a4655800d0bc6536a088c39f0dbd042660b828b02122d8c0bd8c19018a027c1048c1d099e1a32084c109182e0a2c062817b1832121460991df181904260848afb018a05ec60c85cd0516027c39785df18190316608811102f630641458c0d002e3074062810916c6305c0e881e529962f1442a94db2582210418d839f284a3052062cc0d02f630642c4828b181a2bec0bd8c19002e3074399824f102e220c98c8bc5182e4a54b2285f3073a031404c85b50b6e062c3f4424f851630340bd8c19002e3074399885b2a0a305a122ce972b4a08de38386d28427161439c819d1112228cb75419d8ef21e3ca4381b12dc104463978c0d02f630640888c1682f705ec0ce4201882a00820ddc5ff0041067611b8c0c82f7067460e828b182e0bec0848b630042532c42d877502f6105498e8c1082f704245b18c17033a307460794cb10b61dd40bd419d82122d8c6068c170516005c010872f10fe216c3ba817b181e1054608809f077d05ee67a828a82133034122828b182e067417d85090376304460c9645013a2f142f288551082025c1098201118a05ec0be91d506e6104c1cf89db064e0422100c0cd040109161098021082a06ec6084213848a084c1458245013e304404e8bc50bca025c17d8c1718320034208837325fa1c42122cc17033a0bec9ff828a846f305c0ce828b15f6541442d8775290e084e145809d04ae2f12104cc0d182e0a2c00b872f02223062100d4ab1919074660c858903a1079660b828b0e7e0becb6b41d1982e30641b9873f05f64e620ddcc17033a355c145419d85161cec39a872f002e3072062c257033a306439f8afb2bf603149e0419d83621772062c85b0eea030c1454087899e4eb442b888f264221543ef88610e6a0cbca92950d02e2517c36092f5010e1ba43078201049e03141bf40ef892a02aa062c09b02d9005e245819d01de06ec00b8211001a031200bc3272bf603bc0f28017033a21445a78c430fe6220c3f687df0fea1ddc3a0814703761adc32787450d0e208c5a4848509ce2d0c37b83150d762c4c0e8938b261a2c3413782e10b1259d405f901105a240220cec0ef03ca0c9c24595fb04ae214419f8af701821fd200bc48b064e57ec077864f0376079410488cf09ce359c6fe8575002e21445a787410f9e252461c819d15ed082632782110116034400680170a4212f414240ef84120c9c15d81bb028e03bc19f87f10f1215fa104c85101de07940dd8327032a051c10480170e8a095ca388149013e02742818bd5099a039c5e940ef83ca06ec1938147051e15fca3880ef0f1602743d88bdb0c560834118858904ae33320f2c1e509162c7a0f2c1bb064e06540a383150916193c0388b0f079e05c40f284c30a06587c42a885701161f7c9908211261a065c27382952019082607f82690e7e12141e78cbf198e04945e6806a83cb122c58e41bb864e) (q (ReplayFast.packedGroup 6 0x2782023d635261e191a01ec6b32cfa24ac323403983760ba40fb82dd0d460a3c0a3801f003615c40ca87490506073412b830f044220fc4f58047001e00640b5895b014a0d0c095863c8037045c0dd970900160f1c2f4801b015600e41ba80272cee3e6401e828f028e074c3728f95054e0f9449984d303c900f648696768037045c00583c700720dd43088f990ed2006c36e8017126604dca37401b822e1d240dd83752cee2124351801f0016121401e890d0652006c0eb836b281100f608b837503765c2401c80271f32002c147803d1f2a0f94020c11f1f32002c1e385e9143500f6343800b078e17a44454039822e1abc069967680370e24514801b0e3d009e7c395772021007e100800b8016007c036804119d61f0a00fc04119d601b408b807d0016117c0208347003e00e417780ab004e01b408b850b2a721cbc22c858b01b900e6020802705b601b40208ceb022e00f4512807c804f010400f83470e95007e036811701aa00e4020800b0f86007c16e891700f9007e06a800b022e00842ff803900da1f0c0138413016e010400f803d08c2564c12f86af00de052c239807d88b234c2037c17b10a208ac5e5834f050d01b6020806d02ae0b8c12f8161001601f403780d519ba245c00b8d0d261e18ac04e8bea80fb097c0b08851044901be12f885102c101b612f804580de0582020c00b0072010429380d5122e072c010836d0156261c1f985e909aa36dc4e589992ae64ad439288711fb614e497840418016010422c929a8083063c0879232807b002c01392c101a9007e0d98f84801700e40058527130e007c06a86050675007e12b80210c0e002c01c801f0a4e261c02080ef007901060058039003e224412f8362803f0bc4005c04101aa045c2ec970907fa007c27280451092002c19286a305d20b9c16e84010e9200e4191834d0152070c09e83770a6e34c4041401f81aa045c2ec80412e120ff4022825700160ba417382dd107e0c8c0fb400b80da11640208749022e03542ec9709018219e427986230d760b8c158801f04be095c20083fd00720fcc065801d00fa070c09381f7064e002c4638039116a23ec24784ab01c23d2c1ed90048017231c062877b1ed23e0480588fb074a16cc2dc835910a607ec00587a48197045c01c8d308183010412f953280db007c08b80d50bb201043a4825f04ae00e406082ed006e01b409c80cb007a18447cc83d91ef2033c0548848819f0f643a4864f062a5a1434c8293019d032e06a81170bb20104b8484010e9200e4698822309e61882036c0d5022e1764020970907fa00e40368b188183035408b85d900825c241fe87490d0e00e431180ab1396266494f8b190d5e11741ec86ef1fd626cc065821911bd020e0b080d50082015c08b80390bd218447cc8933010a155c976853310ee0cfc3b687f50182217a00fc25f02c2010412b808305da00dc2448195067e1fc43ec8851003e2facaf68d028107097c0b0804105c601be19e8211067e1fd43bb8851125652a4112404184be035c01b80e912ae01040378083064a074c0ca80f5022a326c142823a822b4e1c275825c81eb2df49c38b9281070c9407a406f864a2882020c25f00de035c02080e912ae045401b813f022e00e4041845f00721164224832513160562074c1170082035c12f80ab00de117c23082db0072020c22c80e882b340347c08f69113a4002074c58b1a620644397406f82c2214403740d784be1d2c02040838622194a031c14910fd0106010860704ae035408b83fd04be020c01b84010072057c310804109e6088c031818501ae01b4277832501d1035e01c80d71a62284a06bcb1902ad020e01c82f30156055cb318b1880db03541fe8039022e4a7c4cc89cb080204fc01b815f0c4226cc041806d08b6035cabd8fea82af095c12f816110a22fac1128cd91a15049e0cd815681cb15bca1d40519a9e0bd201eca591352088201cc2c1005a014401e8ceb024e000cb54929b112203946a491f500720f640ac80ab0f0a181c20f4187899a1932093c12706ea061c12f8160830f21446858cdd044a0e9c6814127890e01c2037c161044a01bc04e891e80df342c276822480db129c0c4831509dd019604d80c280a33604196805100de0352028c25f00da014403888c500da01546758065062a061c180830f0fce049cb51406580da03541208055065a33ac10482c10bd2062425380652e521b74001889100662d543c2406580da0354120832d058206242538ceb1b0208241478325000622440328a2084831764205420999d60b4a016c071006e00b20f2c5a30b7e292c7bc41b39e720f4c7be418f897a043c4dc83d1244504ce58f8133170d05560ca9241067901fe03880da8073096c48c8039208a414c2d3902903f600cc82d853d06c20d4482e929b06720d94a2385bf047a1fec7a08579051e17a413292b3256a1e8403881f526b201fc305868105ee0fcc1a4403980664114003905d0b4600342f480ab0c0e16fc2b980db058247d420f400781b601c409f800307be47f41f083c7000e02f40aa83f307fa0ebc0c781b31232103401c80048367100406d8071027e0cb4001815d000a103481487d111ae53e4147904920be040402188a50ffa0fe20c7d1fd000600cc1b288050ede1fec959923320b244fc90b89730412470a0aac2b7000f) (ReplayFast.packedGroup 6 0x17409d80ff171651440a384b881ff0c9407f816917be027402e85cf199e1cfc0f5813881ff042402e8ccf0e7e053c59180ff027a23bc660413d827613843668ccf02d2017421c813d0965053e0a784871981053e667816900ba11bc0a78c9f23be0cdc65b414f8276333c0b4805d027b0e7c1d7813c828f0e7c09ec6df196d04ee6678161064e2e2c18a805d0e7e05a44158c8082734f6464f412f9e160c6409741378b0e2eca097c23d016104b667d812784aa02f4b22809d17d2094c0e0412387de0ebc055411b8b925082004c0090495045e00481ce820b002408240bd801202f208ac009044d043e0048bb081eb00241cc40f180120e02077c00906f503b6004831a81d700241b740e980120d6a073c0091335038e00481ac81c3002471940dd801212c206bc00901c503560048470819f002438640cb8012546a063c00911e50316004867a818300242cd40b78012165a058c00904c902ae00482b6815300243a740a580120ab2049c00916dd023e0048c0a811b00245ee4085801232d2041c0091a3d01f6004823480eb0024114406f8012083a036c009171101760048cd280b30024623405180123332020c00918fd00f60048cc680730024600403780120632018c009189d00be0048d3a805b0024501402b8012281a011c0091341008600489a4803b0024590401b801232fa006c009001900660048d0e801f0024684400b99aa002608b8021001200c4004800b07c2023a004c00f0036097c179816700320c941878257054e0a6c154800b001e006c12f82f3037204fc004828f078e17a494b8021082a181c1f283df0c0a00745b58023005600b41aa811b25e2168403d88710e2e4ad40cf848f13d600bc84c912d22da086c886402f891e132426183c3168d00b65b5929700160f1c2f4802d2236455c0639092805b002c1e385e914963e8a015c00b078e17a4015902d1496411a015c00b078e17a497885a110ea1c5c43d9027206e23b4818402380320a3c007801b04be0bcc09f800b001200841ef802300563fcc0498f508057002c004802107ca00641539297051e0f1c1d1402380320a9c7b6401d803a49bc9479085012643ea00ec00b078e17a43b4801d22422ebc0429032803b002c1e385e914961c5c2d091cc8013006c007800b04be0bcc0dc8019061e0084303860504ae006c004801d13d6006414780410582002c0108415001e006c179802305b2053a011c019051e06241968040803b0c9400c40098012003c00e800b0042181c41181d30c0a095c00d82f30032006c00584db0a5a33ac0b284af1f2a009c3728f9880130084007801b05e60064153800b082a00741e384db0a5a0fbc675848702ca12b4004860501d9007615480188037006414d801905b6003c2468e85130e003c00c82db091a04ec00d800b004629741f8401b81561814005841500320b6c661800f078e0aa4153801b058a0b1c2b88a352b7603b200dc019001e0b6c09740198032007400d401984ae00ac00c802d05920b2c00e800f0016526c24694f514ba1d441f889cf02f100b6015801d001e4bac246402b803a01c4007895701b5007612b8021003a097c00c800b0372003c4ab82c7057e10542ff8179007a54e43bf81b5060a365c6938620803b036c00c800f001600b41968b0b005e065401b874704ae526c395860707e21b5c25e81d3090e0074015403780320cb451d82570c8900be51d874d04b2191200cc02f0032149a018c00306c2002c1e383f101d60fbc0b88006805f00b400c800b078e17a408b89190f0a0e4c002802f0766000a00fc45b2d4500769c389d7192e05dc64f4019822e006200dc00f106900660078019006e311200cc00f12ae006412f899e8033003c4ab80ab04be095c675800f12ae002c00c8021082a006c01e897901e24a7c14883b88037003c4ab82c304ae002c20a860702ca17fc04680b113010066005801907be008200cc2570032008400789570586097c098800b082a17fc0bc86070e3e1df405880388033097c00789570016229c0ad80e7057a1544a9c803c801f097c0078323001e00b40c5811700160f1c2f482570916006400e801b0c223e64499812d003e3de435781230ed2021200fc00b078e17a401885450109006e3a4848b0376045c12b8019003a0144007802d03165c2400f8571020e006c218818b0036002c1e386af024601647a88f85201e24445988723093e05ea02cc5e90ed2016479e811b1f45016600583c70bd2021479c972f1495006e00583c70bd247f408f89990036272a00ec00f005a062c08b801f0e92002c1e385e92cee125c7a0857108be47f408f8999003702144cb4019801e02ac01682ed01b5003e12b800f003e006c08b81bb0e92006424b88490e92125c675800b020e00744b286510dde051c1f78461029500763a48497003a33ac01c81bf107e0d9c17182a5029600f60bd849f10a20a1a01cc62107810066007801b022e06ec00f87490c9e1abc20c845f003202ac110805d00b219440e1848b03ed00662b8849500e20cb4322400f801e006c08b87490caa1282007c1bb05d200e415384d30e92006c0fb82dd10921a8c675828f028e007c2b8820d04ae0c3c110883f13d6003c00c895b09520d0c01e807510a22942023c85103dd00f600583c7074600f40e3885105c900f601e804710a2)))) (q (q (ReplayFast.packedGroup 6 0x6c0b7805100c6085464d8589002e334407f873302c22194b6b8cb317b6021c04480ed090a087a044c16f00a2085466887332dae2f6c4328cb30b1227fc4fd8cc52d5e05cc35f809b093a126c1cf92c106e60e6c40d88150ef2220403280bf2cea4ab404495730b6a16bc2e580a70ebe10bc3ce409b8e6621942c48845108e205441e877511060e6c1ce8065018602fcb3a92ad036216d445585cb0ff6201c704866b0709021ea6d8c25081e0dcc662839f07365094421881280c7014400d8b87064e3344399816f0266078464d88652dae32cc5ed8589027e01c406d819d103622241cd839d2cea0dcc1b094db01de032c80486e51b1901760ea8012809f0c3c01040478be616dc0a98ded1719008e0f481868037006c011807500a20174031801c8047006c19e8023199e05a459181492b49008e00d802302de326c1098b1e8047031400d833d01ae142411b96588037035c09f80870046008402780c5003601444fd89ff0266326c10a96d710ca2f6c659862b041a09dc3d987b10f5e1ddc44f888119ea026c2f9401b809e021c0f480d7008e07a4b1587b7090e006a04dc5f706ba1c1c2e485cb03a21a3a027cc9f01ae021c0118021199e07a402e873f10ca5b5c5ef8cb7013603340f6804f19920c9c18980a919ae320464784c102ea4fbc315839f122e06ac19b409b809e332402e873f03d2282c5c589bb123a1a346b287b91daa215c04d80890e064c8436880fb014d008e04380d7064606540118ccf00ba013c64f8b8b0e7e5b5c4328cc913762f7c65b891d0d1a35943dc8ed51bda179405c88590132022438188150da20e7cabe8413256a0dcc3fd8369072d008e1918195010e035c0118c9b008f091405e40238646065404380d702122e1c023837300460b6c1878c7d00a20e6c408881b102a1f7c41d87791102030cb2a879103621c1c23d8cbd25d6099c17e402386e6014406b8c5b272e008a023c1090646065404380c500a2219465996d717b602e42f28b87051e035c06092c108220e7c023800d022e33141e383b101a6316c33480230dc62284451889f0eee20643da8883017e5094119811b2ca9034eae7830f01a602a436d865d05ad042604380c506460304490837310fe216440a95b906c21b5c084806d021a023404e83be821b02ac18780ed2582010401e839f16f50426060892106e621fc42c88152b720d8436b800d078e02ac0ca828f01ae5914b2b80970b8e104c02383e1064a37e4136408782d20424191807502de09740ca95a510aa215c42d9321111e220c708830f064a0a040e280750e7e0aac0a982e5010d04260b4825d02de01d406b80c1021a04240b4802104ba01d4066832702a60cd409b845b2461043612e810d019a05f4a9780e8821b01d40b78109832a1eda07fc5b707ed03f6191802081a7196411f821d04e102ce8fe845f16d902b61ed8452814b02ac2dd800c812702ac242833681170abc4338020808f02ac1d7800c804b07bc0238263004a06dc0458093061a09fa049c507011f0c64010408b804a06dc9db8182808f07bc18f8851030500c61928020804b0094018832104c500c6018824d0646008405288811136011c0ec863708d5011e443882f10ba011c0d4802503e2093405281ef0e7e57242808211097a13040a2817d090a078ca028275075e022a023c1ef1c2a216c4418031804a09340f780a504a638440ff4025808e060a010c031004207cc04780ea804300c4010802501660424129827b0b9e0c7c14e84cf0f7216241444031811e02c401281e9004217c40478031063e2f3a018c08f004a07a4010809312c6034c3978587063a2d6426794cb1682215442b87072642223c01880ac81a7122c01080250126023c18e8b592996216c3ba88590f12133c4b1895f03d22bc4a4381b1028603e403780ad861a2f0a049c31d0126008401281e90e7e5b5c5b24093804a07a495294ca811f094c01288510211021e360803128be549497a92d90cca198c93e406fa75a215c99081e9010e03f49c640318fbe1cfca2f86c12a1a54941ea92f5185a4d7c30780ac804719a42c389fc804300940598109063e00c4011802100de0c3418e808f0cde024a059c8510049022e0d284b508ae0fba02ccae72849009661080590b120a1c045810901621d040f38c3906660092045c34701b6034c397808b1842016414382131601022e143872f00b2308434881090b0a121c61d89051142227c3f5888307364fd4b648373186e2f2ca6d80ef01da00341e3800306c2081418e831f1161013e07f8cd702d2333c0598b8b299607ac02792a517bd013e07f8cd700ba333c0598b8b2996215c44788550fbe133c39f823d009e136c0458c810a0e4bd43ac86c1110a0bf478585b50c761ba2045c0ff19ae333c0598b8b099e05a402e93e10bf232dc1cf84ba809f03fc66b816900ba333c0598b8b2996215c41384cf0152058408684fd01160f7464080d1073e1b641878309224e013c89883e70c5502ce02e80b302c203fc66b8ccf03d61e6c42b888f09960c4c86f8c808167138c0be805d199e1cfc0b495d3022232dc9f083af1e5a50e40c087190e3610a421c80b3082633041b981292a0a216441e88bf08ee317c09288cd16450446271817d199e05a402e8111096a10e466091df193d044602e81690222333a07fcccf02d2) (q (ReplayFast.packedGroup 6 0x6546e187f50eee03142c588f909da252404b820d0c56094404187a3174d006e00d81f5002e002c2c58347000600cc06080e9078e450491a8319061a00848e2801d246e18dc039401d8042000c1b080c101d20cb46a389b700c600ec146401b8016162c06083471f99005e18e800b0b16030400b8071188a036a00bc18b027e044c06692350626416c00280812282037c081922f051e4b6c4db400b801602c400b858900360074015831f060e076c0118bfd27d634fa015c0170b1200ac3dc81df0a061c0c2e385cf101a215442d81f910821dd48ea8cf52c8a0dcc5f680970826108c1cf886f17f100ae00b82b917fa09842e781db27b21ccc18f8d3e8047133cb2c85cf063e300a00ec19916c23b045db401b801603aa00bc02f007200dc04e81e901861dd442d831f01e1002e005802f04a6006a005c0170015006e4288000802f094c00081eb03ce0982005c5890016094c00d400b8e820d14428841b0fe234843d7949f0c550006000801b064e0654028800b00ea0714ad28325062a215442b802105021f7c99083cf028201ac98694bb004a099c9c981c88017000400d8327032a0144005801d0986140c0b988572642065c00b83250916024200ec01716f9002e000801b064e0654028801d0016193c36696db097a4f0c281401d80360004193819500a2122c0d881af0c9e1d1400e88230d9a0584b6d84bd0a06216442b878926425484a788ae0803b00f4aca8b1c80030144063802300ae06546fc850510b21e2402e8001007a2e1466589f313ee002c0d8801d163a57740a1802101f201bc1878c7a803b122c00d400bac8a00f2000c001001601440638057032a008c6fc850500da017442b9321005a0144015866f0082006c245801d0fde013a000c05d00a2031c02b8195004637e4282885b11061dd442a884110b2205400d92a5008e01941b9848b00ce00045be8bd100b23252033c865013e521c58a4001817e59d42c4839d07b222ac00087fb0d165092032c057032a014406380231bf2141402e92a510aa20a471f91d500ca006c2458c9517a201c4a6d80ef1fc901960288057032a01748ea80c7004637e42828855105238fc952801b132632543158bd0808f014402b8195008e4754093404780a2011c02b8b8d018e06540118df90a0a216c3ba805d00ca220c0338865024d019e1b98a11018e32e4960839f0da21e4436186c50b0215e42c4867280bb054c03a8051018e015c0ca80231bf2141442d888300ba05842db967504b9017602b81c500a2031c0ca80231bf2141442a88410282054ca12839f00ea216c441805d04ba384413c92c106e6475202ec0ab0046050402b81c500a2031c0ca8df90a0a21544208153284a0e7c35e405780460144063805700ba058400688e30026140442a885b10821dd4441806700ea002c01e81e9017e030c1e681af18a1019eb3a85b707b202fc0a9405d80ae062c0118051078e017406a83352dbe162442c885b2c8a20543ba888301320e7405f8d9b2ce901761e380570316008c02880c70a02216442d88150eea220c02e803d199605042c48077017e59141ce80990fd10176028801b00ba122c185405d80a2031c280885b11061dd41e380570316000405f80751c2209e406880750b1201448ea837301de3d340d3908080030144063850110b61dd442c8815000201d400586bf263a030c0428097035e027404c93ef011a0e7c2f2841306e60e6c1ca85830fd1000602880c70a02216c44188551082006c2c496752cb2173402e82ab053e054c00080770ece4ad47049573093210ac242817e80bb1624b2c85c90b9a140442d88830f22216440a9645073a06bc04c93ef28c21a94ab540578316008c02880c70036097405e80c9024e0e3464c96df0d7e2154952882917a201741e38067015601ec2d7805704ba359405e405787e60f1c04393ef2ad620943b780570655021e0d7964480f7097402880c923e101de2c085b50be5019e00980d100ce0e0c03b807b27dd017664c80bd04ba058400683a1192a536c4c9862a808f002c0a98be11a525b7a011c051018e02240f480230a12216442d8815110601745be806d0b120e74023808680bb022402880c703d2142442d8775018606c404b88590f1205f402e84e301364904a78801c80bb0584006805d1ffa2314038409b89c6026c055942b0025026e0448051018e07a4284885b0eea138c058817d018606c404b8859107a1794a1c842308520dcc8ea84770872325a044c02300a2031c0a981c50162014403a825d0b1202240b085b709965932044c25d00ea138c0aa93992cb20dcc04d402380a2031c0c58215004601d40a982e52996216c441808902c209742c493991c221ee41b98279013717340768c2504e502260a9807525f60142011c051018e355c10a85090046216c0b0877501860274044800b19722f841d792c1025a0dcc2c493988113085400d8051018e142442d87750186027442c8815004602240438013013616241ca808d06e603b204dc0ab17a2179407684850252175a043c08702c1022602884cf0036031c10a850910b61dd4061809d004605846ab8089013602ac043801281370854284885b0eea030c0d8809710b220f4011816108460dcc9cc80bd2cb21c1c23d81348113171c5a080850bca0232043c36100c72eb426d812280a3) (ReplayFast.packedGroup 6 0x4e74016401d9efe029494f401580060f1c0068d68802718ac0114009800600a48a74007925a068a002cceb068e000c058823d0002008414d82a9064602cc01687f10f5e001c0028687001208347cc861112663dd4013863b1e1500161918001005a1fc43d782a7053602c411e8009041a110c0024009800608b2003c0210646000401687f1054e0a6c05884870f5e08f4002c21f00064a5c79c822d1f0a3dd47aa8f731ef607f402680d906a605b2001c01d01960d1c058823d000a00841538003252e0aa4004805304161e9495980150026001c01282dd247600bc3e8402580420a9c1548003252e014c10587a525660d1c058823d006e001a009c00906c200340094005851e003c0128005068e000400486af08b6002c50780030c29009622f8004802b000c4998f991e161842004c01d019603d411e83c7000600cc1478323054e0aa494b805304161e949598009004a087c00a84850015009611e8003004a272c4cc8f0b132d009611e83c7002b511c003400981ea002410f8485068e0004016800b0069002600182a7252e0a3c154805304161e9c43987ab0eda0d1c000802d0fea1ddc07a823d078e00ec24582dd2bf600e408283df00124b043758015090a1d042c4812b22aa009498e8b268077000c000802d0fea1ddc11e800b017a00ec1ef92c10dd6161c06e820319d2077498e403b851e00e611e80031cf900ce1a38001001e00cc357800b002200d605e886d0ac900ce0108005800a000c0a5402f801a1b5a00ad2ed25e23e8a004cf51174655247d64005800a117c0028039006a00842308009000600540178015006500e601a8021000a003c0349522806b001414d8361009500ce00182f8800f000c0034005800a0a8400740238156522a002c01d068e001402186af0546523c0058001090e2144057401d8006036a002c00501960014011829b0042002400e402f852e009a00ec003003a3894013822b29f23d5a011c023000900261a3829b0011008e14d802300410026004850b020e2122011c0031ebe0a5c7ef401d878e003498940058006187400240079e863f747858f9e800b00841db8da50f4a4acc00280331abd0016827920f025e46ea001c10f19d6007401a807102ba00140018021052e008c2a3845b000d008e0ae81510162015434d824915ea231401780078066008c50983f1000e0fba017c0b10492083400084bd034227949c3802f0072241c20c87451aea022a01cc00b01c500ce1e3800d2d51000e0388ceb00060cb4160801d016200d4147803304920c8c462830f0312357c94d84a70ae500ce675801d016208f448c80330f0900760388167065a023c1478071007215d4115815d000a0a5c148801d0076042c8cc403b80e2023c147801d065a00ec577936a807701c41298680807301c40ae808f051e001414b82910072476405d8a088073000c1968039019e4f4a01cd23704d648d408082f70ea6471201bc00b0fa100d61b0807102ce000a019d343075100be118969b005b0cfc45c8114803b094c00c401b84a6006c058834700fd006e00d848b004202c418f831d00162f9c5f28be92b8a2d7200dc31901610066098800f05be0b3c70c832d003203941e44019861a06f200ac0e7019600542e98120802b032c2e98fcf08b2032c2308015089200642e99297051e006c82c854904161ea443d86e52cce415a00dc0cb08c2001422c80cb08c202ec0458015089200642e99297051e099c2ba80ad2386006c1e382b32449006e2a4820b0f561db43d292b3006a292c9a195472a921b8405a950c8033032c8a180cb205215042e98461252e032c00a828f0032422c84b845921321b944c788088033081c2a086e507b6064c2d688c1223d00562a780b70196118405d808b0a4a158400a83030b8a030200ac56304fa03ca007c45d002a1184052802f001e0fd400a805b029a118c0af806100be00842b483010035003e00a800f090e04a4aa1801c801f118445b83f1002a525407b800f090a264caa1948a801f084400c802d19ba0894109800e805b084439d92aa80330064685802d042d00be230811307e222dc015402d8e7e09a2015c31d008900a688c9149229a306c81540158056118c230845d0052032c2a9801526f237f418f8049124e090c1af80b0802b00a4065802b002a113422e846108c601c4010802d00020ca404a811f2a2a1fc440a802f13323fac58c89cb132e028c94f86e500e620241ce85111fad00be05e812d007e0fe43a093b72bce2cb2016c347005300ac03f401588c200840158071031611742318015019600a405e811f076e03dc18e832701d60004096823d11721fc43ea802f0532099c30a972f005a3eba017c071023e00cc01783c7001a22da019cf4d0dca3d42017c02d1f5a1b947d4402d80f208e41c185a31fb900a6051929f13323fac58c89cb0dca02844cb401588c600ac0388021002a033c166831312610056015807108ba03dc24a80bd063a03ac000801510a2066c08e8029165900ae0af815d01b5008e245800a803b05740af967680370b54a5b401789160302005c0c10016162c00d80711f9a0d1c00d8071002e002c2c580c1032a00046e187f11f9a205417a828f1f0603040388ffb001a0f1c6af839c8037002c00d80012d7a002c00d8017032a02c40008dc3003a21b403e401d8002))) (q (ReplayFast.packedGroup 3 0x440039676800703840014001802e023c01880fd000a122c000800b025a000c07193b701b90016065800480230a3c11e8018801f0a3c007400d851e0baa004c23d2a59001e11e883e8007000c8a0400599d60d1c001800500420044009801d000600347bf40058006008c002801100420a3c00784d301661abc189818b0026009400a846d00124b6c216800702310096010801100460c9c00986af025a0034001916122b61b948af400d804600341ef80930161008e00880228027116427480150055004624580210006033400080b10022004c3f8820d01c208ba011cbbd00090086010801301610086001820d0002) (q (ReplayFast.packedGroup 1 0x122c005800701820004002816300060c7c18e801b00220024096800f061a2cac4de800d099e007c04540078002003c060800526ea0004001801b03ea) (ReplayFast.packedGroup 0 0x4002807e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35481 : (runProg 6 (evenMask 217) (s35481,get4 s35481 0) p35481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h20 h28 h40 h84 h86 h88 h94 h100 h106 h108 h112
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35481 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3637,(R Z6870 u4 4),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4540 u112 112),Z7631,(R u49 (R u1 Z831 1) 49)⟩,⟨Z2007,Z5506,Z2007,Z2007⟩,⟨Z2902,Z6160,Z2902,Z2902⟩⟩,⟨⟨(R u65 Z233 65),Z3828,(R Z7031 u70 70),(R u65 Z233 65)⟩,⟨Z1273,Z4748,(R (R Z7830 u40 40) u118 118),Z1273⟩,⟨(R u108 Z2224 108),Z5661,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3062 127),(R Z6404 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z476,Z4052,(R (R Z7173 u82 82) u85 85),Z476⟩,⟨(R u94 Z1479 94),(R Z4975 u112 112),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5792 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3237 63),(R Z6631 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4366,Z7326,(R u79 Z657 79)⟩,⟨Z1788,Z5140,Z1788,Z1788⟩,⟨(R u20 Z2660 20),(R Z6006 u4 4),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3418,(R (R Z6760 u4 4) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z6898 u70 70),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),(R (R Z4574 u100 100) u112 112),(R Z7664 u28 28),(R Z964 u84 84)⟩,⟨(R Z2079 u100 100),(R (R Z5547 u100 100) u112 112),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u113 Z2952 113),(R Z6203 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3863,Z7055,(R u15 Z314 15)⟩,⟨(R u94 Z1320 94),Z4821,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2326,(R Z5716 u100 100),Z2326,Z2326⟩,⟨Z3106,(R (R Z6466 u28 28) u40 40),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z517 15),Z4104,(R (R Z7199 u82 82) u85 85),(R u15 Z517 15)⟩,⟨(R u94 Z1542 94),Z5009,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2529 113),(R Z5833 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4409,Z7376,(R u94 Z713 94)⟩,⟨Z1873,Z5163,Z1873,Z1873⟩,⟨(R u49 Z2706 49),(R Z6030 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3465,(R (R Z6784 u4 4) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3733,(R (R Z6930 u70 70) u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z1142,Z4642,(R Z7746 u118 118),Z1142⟩,⟨(R u106 Z2116 106),Z5578,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2989 u42 42),Z6242,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3903,Z7104,(R (R Z377 u24 24) u40 40)⟩,⟨Z1370,Z4858,Z1370,Z1370⟩,⟨Z2351,Z5741,Z2351,Z2351⟩,⟨(R u63 Z3128 63),Z6546,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z586 u4 4) u28 28),Z4145,(R (R Z7235 u28 28) u82 82),(R (R Z586 u4 4) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z5042,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2546 49),Z5872,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z6719 u4 4) u28 28) u70 70),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4452,(R (R Z7428 u28 28) u85 85),(R u79 Z745 79)⟩,⟨Z1920,Z5418,Z1920,Z1920⟩,⟨(R Z2777 u22 22),(R (R Z6075 u40 40) u70 70),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3536,(R (R Z6819 u4 4) u28 28),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z6993 u70 70),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4716 u112 112),Z7795,(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5607,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3018,(R Z6286 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),Z4005,Z7142,(R u1 Z426 1)⟩,⟨Z1427,Z4910,Z1427,Z1427⟩,⟨Z2382,(R Z5759 u100 100),Z2382,Z2382⟩,⟨Z3188,Z6587,Z3188,Z3188⟩⟩,⟨⟨Z608,Z4314,(R (R Z7277 u40 40) u82 82),Z608⟩,⟨Z1712,Z5100,Z1712,Z1712⟩,⟨(R u113 Z2621 113),(R Z5968 u4 4),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R Z6739 u4 4),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z763 15),Z4508,Z7589,(R u15 Z763 15)⟩,⟨Z1952,Z5463,Z1952,Z1952⟩,⟨(R u127 Z2849 127),Z6120,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3591,(R Z6848 u4 4),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z6878 u4 4),(R u1 Z15 1)⟩,⟨(R u20 Z879 20),Z4544,(R Z7646 u28 28),(R u20 Z879 20)⟩,⟨Z2016,Z5521,Z2016,Z2016⟩,⟨(R Z2906 u118 118),Z6168,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z258,Z3832,(R Z7037 u82 82),Z258⟩,⟨Z1285,Z4757,(R Z7838 u118 118),Z1285⟩,⟨(R u108 Z2278 108),(R Z5676 u112 112),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3073,(R Z6424 u40 40),Z3073,Z3073⟩⟩,⟨⟨(R Z483 u42 42),Z4068,(R (R Z7181 u40 40) u82 82),(R Z483 u42 42)⟩,⟨(R Z1499 u85 85),Z4980,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5811 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3242 63),(R Z6642 u40 40),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4377,Z7331,Z669⟩,⟨(R Z1813 u100 100),Z5145,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2666 20),(R Z6014 u4 4),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3434,(R (R Z6764 u4 4) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R (R Z6905 u28 28) u70 70) u82 82),(R u65 Z32 65)⟩,⟨Z969,(R Z4578 u100 100),(R (R (R Z7671 u28 28) u40 40) u118 118),Z969⟩,⟨Z2083,Z5551,Z2083,Z2083⟩,⟨(R u113 Z2958 113),(R Z6211 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3874,Z7062,(R u15 Z320 15)⟩,⟨(R u94 Z1327 94),Z4825,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2331,(R Z5721 u112 112),Z2331,Z2331⟩,⟨Z3110,(R Z6482 u28 28),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z530 15),Z4114,(R Z7218 u82 82),(R u15 Z530 15)⟩,⟨(R u94 Z1549 94),(R Z5015 u100 100),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2533 113),Z5856,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3261 127),(R Z6702 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4418,Z7387,(R u15 Z728 15)⟩,⟨Z1893,Z5178,Z1893,Z1893⟩,⟨(R u113 Z2738 113),(R (R Z6035 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z6789 u4 4) u85 85),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R (R Z6959 u28 28) u70 70),(R u1 Z102 1)⟩,⟨(R u88 Z1161 88),(R Z4678 u112 112),(R (R Z7752 u40 40) u118 118),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5582 u112 112),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u106 Z2994 106),(R Z6248 u28 28),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z386,(R Z3958 u112 112),(R Z7110 u28 28),Z386⟩,⟨Z1381,(R Z4867 u100 100),Z1381,Z1381⟩,⟨Z2358,Z5745,Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6556,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R Z4150 u100 100),(R Z7253 u82 82),(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R u94 Z1645 94),(R Z5047 u112 112),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2550 49),Z5942,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z6724 u4 4) u40 40) u70 70),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4460,(R (R Z7446 u40 40) u85 85),(R u79 Z749 79)⟩,⟨Z1929,Z5423,Z1929,Z1929⟩,⟨(R u63 Z2808 63),(R Z6088 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3542,(R (R Z6823 u4 4) u28 28),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3771,(R (R Z6999 u70 70) u118 118),(R Z188 u84 84)⟩,⟨Z1236,Z4724,Z7804,Z1236⟩,⟨(R u106 Z2181 106),(R Z5621 u112 112),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3025 63),(R Z6300 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4012 u100 100),(R Z7152 u40 40),(R u65 Z441 65)⟩,⟨Z1436,Z4916,Z1436,Z1436⟩,⟨(R u106 Z2392 106),(R Z5766 u100 100),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R Z3200 u30 30),(R Z6595 u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z612,Z4320,(R Z7287 u82 82),Z612⟩,⟨(R Z1737 u42 42),Z5109,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),(R Z5980 u4 4),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,(R Z6744 u4 4),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),Z4520,Z7594,(R u15 Z767 15)⟩,⟨(R Z1972 u70 70),(R Z5472 u100 100),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2859,Z6131,Z2859,Z2859⟩,⟨Z3596,(R (R Z6854 u4 4) u118 118),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R Z6882 u4 4),(R u65 Z20 65)⟩,⟨(R u20 Z923 20),Z4549,(R Z7651 u28 28),(R u20 Z923 20)⟩,⟨Z2028,Z5534,Z2028,Z2028⟩,⟨(R u49 Z2926 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3848,(R Z7044 u82 82),(R Z271 u22 22)⟩,⟨Z1296,Z4766,Z7850,Z1296⟩,⟨Z2300,(R Z5702 u112 112),Z2300,Z2300⟩,⟨(R (R Z3094 u28 28) u44 44),Z6440,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z497,(R Z4084 u100 100),(R (R Z7186 u82 82) u118 118),Z497⟩,⟨(R u94 Z1533 94),Z4993,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2515 49),Z5815,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z6652 u40 40),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R Z4384 u100 100),(R Z7337 u28 28),Z682⟩,⟨Z1821,(R Z5152 u100 100),Z1821,Z1821⟩,⟨Z2684,(R Z6020 u4 4),Z2684,Z2684⟩,⟨Z3452,(R Z6770 u4 4),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R (R Z6913 u70 70) u82 82),(R u1 Z41 1)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28),(R Z4584 u100 100),(R Z7682 u28 28),(R (R (R u20 (R Z995 u4 4) 20) u24 24) u28 28)⟩,⟨(R Z2104 u42 42),Z5556,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2969,(R Z6222 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R Z7069 u85 85),(R u79 Z340 79)⟩,⟨Z1341,(R Z4849 u100 100),Z1341,Z1341⟩,⟨Z2341,Z5726,Z2341,Z2341⟩,⟨(R u108 Z3114 108),(R Z6491 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4119,(R (R Z7225 u82 82) u118 118),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5024,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z5861,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6708,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4428,(R (R Z7411 u28 28) u85 85),(R u15 Z735 15)⟩,⟨Z1900,Z5184,Z1900,Z1900⟩,⟨Z2756,(R Z6050 u70 70),Z2756,Z2756⟩,⟨Z3512,(R (R Z6806 u4 4) u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3747,(R (R Z6973 u28 28) u70 70),(R u65 Z115 65)⟩,⟨(R Z1181 u85 85),Z4692,(R Z7764 u118 118),(R Z1181 u85 85)⟩,⟨(R u106 Z2168 106),Z5586,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3004,Z6264,Z3004,Z3004⟩⟩,⟨⟨(R u88 Z398 88),Z3976,(R (R Z7116 u28 28) u118 118),(R u88 Z398 88)⟩,⟨Z1389,Z4877,Z1389,Z1389⟩,⟨Z2368,(R Z5749 u112 112),Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R Z6563 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4172,(R (R Z7258 u40 40) u82 82),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5052 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z5958 u4 4),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R (R (R Z6729 u4 4) u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4468,(R (R Z7471 u40 40) u85 85),(R u79 Z753 79)⟩,⟨Z1933,(R Z5454 u100 100),Z1933,Z1933⟩,⟨(R u63 Z2824 63),(R (R Z6095 u70 70) u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3559,(R (R Z6828 u4 4) u28 28),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3810,(R (R Z7014 u70 70) u118 118),(R (R Z192 u84 84) u100 100)⟩,⟨Z1247,Z4736,Z7816,Z1247⟩,⟨Z2203,(R Z5648 u112 112),Z2203,Z2203⟩,⟨(R u63 Z3037 63),(R Z6311 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,(R Z7157 u40 40),(R u65 Z450 65)⟩,⟨Z1443,Z4952,Z1443,Z1443⟩,⟨Z2401,(R (R Z5779 u100 100) u112 112),Z2401,Z2401⟩,⟨(R u94 Z3216 94),Z6607,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4332 u100 100),(R Z7291 u82 82),(R u15 Z621 15)⟩,⟨(R Z1761 u100 100),Z5113,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2636 113),(R Z5991 u4 4),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R (R Z6748 u4 4) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z787 79),Z4532,Z7604,(R u79 Z787 79)⟩,⟨(R (R Z1976 u70 70) u118 118),(R Z5484 u112 112),(R (R Z1976 u70 70) u118 118),(R (R Z1976 u70 70) u118 118)⟩,⟨(R Z2881 u24 24),Z6140,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3616,(R Z6860 u4 4),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,(R (R Z6889 u28 28) u70 70),(R u65 Z24 65)⟩,⟨Z936,(R Z4560 u100 100),(R Z7657 u28 28),Z936⟩,⟨Z2066,Z5539,Z2066,Z2066⟩,⟨(R u49 Z2932 49),(R Z6194 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3859,(R Z7049 u82 82),(R u15 Z302 15)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4811,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R Z5712 u100 100),Z2316,Z2316⟩,⟨Z3099,(R Z6455 u28 28),Z3099,Z3099⟩⟩,⟨⟨(R u106 Z504 106),Z4092,(R (R Z7192 u82 82) u85 85),(R u106 Z504 106)⟩,⟨(R u94 (R u86 Z1537 86) 94),Z5004,(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u113 Z2525 113),Z5827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),Z6663,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4398,(R Z7342 u28 28),(R Z695 u30 30)⟩,⟨(R (R Z1842 u4 4) u44 44),(R Z5156 u100 100),(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6025 u4 4),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3458,(R (R Z6777 u4 4) u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3706,(R Z6919 u70 70),(R u1 Z45 1)⟩,⟨(R Z1046 u22 22),Z4614,(R Z7734 u40 40),(R Z1046 u22 22)⟩,⟨(R u106 Z2110 106),Z5564,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2980,(R (R Z6228 u82 82) u118 118),Z2980,Z2980⟩⟩,⟨⟨(R u79 Z346 79),Z3883,Z7097,(R u79 Z346 79)⟩,⟨(R Z1363 u28 28),Z4854,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2345,Z5731,Z2345,Z2345⟩,⟨Z3119,Z6540,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z556 79),Z4136,(R (R Z7230 u28 28) u82 82),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5030,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z5867,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z6714 u4 4) u70 70) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4436,(R Z7422 u85 85),(R u15 Z741 15)⟩,⟨Z1907,(R Z5189 u112 112),Z1907,Z1907⟩,⟨Z2770,(R Z6063 u70 70),Z2770,Z2770⟩,⟨Z3521,(R Z6814 u4 4),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R (R Z6978 u28 28) u70 70),(R u65 Z126 65)⟩,⟨(R u88 Z1217 88),Z4708,(R Z7778 u40 40),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5602,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3009,Z6272,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),Z3996,Z7133,(R u1 Z414 1)⟩,⟨Z1421,(R Z4899 u112 112),Z1421,Z1421⟩,⟨(R Z2374 u42 42),(R Z5753 u100 100),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3166 127),Z6572,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4184,(R (R Z7272 u40 40) u82 82),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5088,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z5962 u4 4) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R (R Z6733 u4 4) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z759 15),(R Z4498 u112 112),(R Z7575 u28 28),(R u15 Z759 15)⟩,⟨Z1943,Z5459,Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6106,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3575,(R Z6844 u4 4),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3817,(R (R Z7021 u40 40) u70 70),(R u1 Z200 1)⟩,⟨Z1260,Z4743,(R Z7822 u40 40),Z1260⟩,⟨(R Z2212 u44 44),Z5654,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z6335 u85 85),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z460,Z4040,(R Z7168 u118 118),Z460⟩,⟨Z1464,Z4965,Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5784 u100 100) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6620,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4356 u112 112),(R (R Z7300 u40 40) u85 85),(R u79 Z646 79)⟩,⟨Z1774,Z5127,Z1774,Z1774⟩,⟨(R u20 Z2654 20),(R Z5998 u4 4),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3399,(R (R Z6754 u4 4) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z811,Z4536,(R Z7617 u40 40),Z811⟩,⟨(R Z2001 u40 40),Z5501,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6148,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3620,(R (R Z6865 u4 4) u40 40),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z6871 u4 4),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4541,(R Z7632 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2009,Z5508,Z2009,Z2009⟩,⟨(R u88 Z2903 88),(R Z6162 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R (R Z7032 u70 70) u118 118),(R u65 Z238 65)⟩,⟨Z1274,Z4749,(R Z7831 u40 40),Z1274⟩,⟨Z2241,Z5662,Z2241,Z2241⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z480,Z4062,(R Z7175 u82 82),Z480⟩,⟨(R u94 Z1480 94),Z4976,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5803 u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3238 63),(R Z6632 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4370,Z7328,(R u79 Z658 79)⟩,⟨Z1789,Z5142,Z1789,Z1789⟩,⟨(R u20 Z2663 20),(R Z6007 u4 4),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3420,(R (R Z6761 u4 4) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3668,(R (R Z6899 u70 70) u118 118),(R u65 Z29 65)⟩,⟨(R Z965 u84 84),(R (R Z4575 u100 100) u112 112),(R (R Z7665 u28 28) u118 118),(R Z965 u84 84)⟩,⟨(R Z2080 u112 112),(R Z5548 u100 100),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u113 Z2953 113),(R Z6204 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3864,(R Z7056 u28 28),(R u15 Z315 15)⟩,⟨(R u94 Z1321 94),(R Z4822 u112 112),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2327,Z5717,Z2327,Z2327⟩,⟨(R u108 Z3107 108),(R (R Z6468 u28 28) u40 40),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4106 u112 112),(R (R Z7201 u82 82) u85 85),(R u15 Z518 15)⟩,⟨(R u94 (R u86 Z1543 86) 94),Z5010,(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u113 Z2530 113),(R Z5834 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6692,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4410,(R Z7379 u40 40),(R u94 Z716 94)⟩,⟨Z1879,Z5164,Z1879,Z1879⟩,⟨(R u49 Z2707 49),(R Z6031 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3467,(R (R Z6785 u4 4) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3735,(R Z6931 u70 70),Z88⟩,⟨Z1145,Z4644,(R Z7748 u40 40),Z1145⟩,⟨Z2125,Z5579,Z2125,Z2125⟩,⟨(R Z2990 u42 42),Z6243,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3922,(R Z7105 u118 118),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1371,(R (R Z4864 u100 100) u112 112),Z1371,Z1371⟩,⟨Z2352,Z5742,Z2352,Z2352⟩,⟨(R u63 Z3136 63),Z6547,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4146,(R (R (R Z7236 u28 28) u82 82) u118 118),(R (R Z587 u4 4) u44 44)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z5043 u112 112),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2547 49),Z5882,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R (R Z6721 u4 4) u70 70),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4454 u112 112),(R (R Z7430 u28 28) u85 85),(R u79 Z746 79)⟩,⟨Z1922,Z5419,Z1922,Z1922⟩,⟨(R Z2778 u22 22),(R Z6078 u70 70),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3538,(R (R Z6820 u4 4) u28 28),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z139,Z3765,(R (R Z6994 u40 40) u70 70),Z139⟩,⟨(R u88 Z1228 88),(R Z4718 u112 112),(R Z7799 u40 40),(R u88 Z1228 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5611 u100 100),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3019 63),(R Z6288 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4006,Z7144,(R u65 Z434 65)⟩,⟨Z1430,(R Z4911 u100 100),Z1430,Z1430⟩,⟨Z2383,(R Z5760 u100 100),Z2383,Z2383⟩,⟨Z3189,Z6588,Z3189,Z3189⟩⟩,⟨⟨(R u108 Z609 108),Z4315,(R Z7279 u82 82),(R u108 Z609 108)⟩,⟨(R Z1733 u42 42),Z5104,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z5970 u4 4) u85 85),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3342,(R Z6740 u4 4),Z3342,Z3342⟩⟩,⟨⟨(R u15 Z764 15),(R Z4514 u100 100),(R Z7590 u40 40),(R u15 Z764 15)⟩,⟨Z1955,(R Z5465 u100 100),Z1955,Z1955⟩,⟨(R u127 Z2850 127),(R Z6121 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3593,(R (R Z6849 u4 4) u40 40),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,(R (R Z6879 u4 4) u118 118),(R u1 Z16 1)⟩,⟨(R Z889 u22 22),Z4545,(R Z7648 u28 28),(R Z889 u22 22)⟩,⟨Z2024,Z5529,Z2024,Z2024⟩,⟨Z2912,(R Z6170 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z262,Z3842,(R (R Z7038 u82 82) u85 85),Z262⟩,⟨Z1286,Z4759,Z7839,Z1286⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5683 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3082,Z6435,Z3082,Z3082⟩⟩,⟨⟨(R Z484 u42 42),Z4072,(R Z7182 u82 82),(R Z484 u42 42)⟩,⟨(R u94 Z1527 94),(R Z4981 u100 100),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u49 Z2509 49),(R Z5812 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),(R Z6644 u40 40),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z4378,(R Z7333 u28 28),Z671⟩,⟨(R Z1814 u100 100),Z5146,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2667 20),(R Z6015 u4 4),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3436,(R Z6766 u4 4),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R (R Z6907 u70 70) u82 82),(R u65 Z34 65)⟩,⟨(R u20 Z974 20),(R Z4579 u100 100),(R (R Z7672 u28 28) u40 40),(R u20 Z974 20)⟩,⟨Z2095,Z5553,Z2095,Z2095⟩,⟨Z2961,(R Z6212 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3875,Z7064,(R u79 Z328 79)⟩,⟨Z1330,Z4827,Z1330,Z1330⟩,⟨Z2338,Z5722,Z2338,Z2338⟩,⟨(R u108 Z3111 108),(R Z6484 u28 28),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4116,(R (R Z7220 u40 40) u82 82),(R u15 Z531 15)⟩,⟨Z1553,(R Z5016 u100 100),Z1553,Z1553⟩,⟨(R u113 Z2534 113),(R Z5857 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3262 127),(R Z6703 u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4420,(R Z7393 u118 118),(R u15 Z730 15)⟩,⟨Z1894,(R Z5179 u112 112),Z1894,Z1894⟩,⟨(R u113 Z2743 113),(R (R Z6036 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R (R Z6790 u4 4) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3741,(R Z6961 u70 70),(R u1 Z103 1)⟩,⟨(R u88 Z1162 88),(R Z4680 u112 112),(R Z7753 u40 40),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5583 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u106 Z2997 106),Z6254,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z389 88),Z3966,(R (R Z7111 u28 28) u40 40),(R u88 Z389 88)⟩,⟨Z1382,(R Z4872 u112 112),Z1382,Z1382⟩,⟨Z2362,Z5746,Z2362,Z2362⟩,⟨(R u127 Z3152 127),Z6558,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R Z4152 u100 100),(R Z7254 u82 82),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5048,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2551 49),(R (R Z5954 u4 4) u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3297 127),(R (R Z6725 u4 4) u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4462,(R (R Z7461 u40 40) u85 85),(R u79 Z750 79)⟩,⟨Z1930,(R Z5427 u112 112),Z1930,Z1930⟩,⟨(R u63 Z2811 63),(R Z6090 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3543,(R (R Z6825 u4 4) u28 28),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3773,(R (R Z7009 u40 40) u70 70),(R Z189 u100 100)⟩,⟨Z1239,Z4730,Z7812,Z1239⟩,⟨(R u106 Z2182 106),(R Z5639 u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3030 63),(R (R Z6302 u28 28) u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4014,(R Z7154 u40 40),(R u65 Z446 65)⟩,⟨Z1439,(R Z4917 u112 112),Z1439,Z1439⟩,⟨(R u106 Z2393 106),(R Z5774 u100 100),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3201 u30 30),(R Z6596 u118 118),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z618,Z4322,(R (R Z7288 u82 82) u118 118),Z618⟩,⟨(R u106 Z1755 106),Z5110,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2633 113),(R (R Z5982 u4 4) u28 28),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,(R Z6745 u4 4),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z768 15),Z4522,(R Z7595 u118 118),(R u15 Z768 15)⟩,⟨(R (R Z1973 u70 70) u118 118),(R Z5477 u112 112),(R (R Z1973 u70 70) u118 118),(R (R Z1973 u70 70) u118 118)⟩,⟨Z2860,Z6132,Z2860,Z2860⟩,⟨Z3613,(R Z6855 u4 4),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R (R Z6883 u4 4) u118 118),(R u65 Z21 65)⟩,⟨(R u20 Z924 20),Z4550,(R Z7652 u28 28),(R u20 Z924 20)⟩,⟨Z2029,Z5536,Z2029,Z2029⟩,⟨(R u49 Z2927 49),(R Z6184 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3849,(R Z7045 u82 82),(R Z272 u22 22)⟩,⟨Z1297,Z4767,(R Z7852 u118 118),Z1297⟩,⟨Z2303,(R Z5708 u100 100),Z2303,Z2303⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z6444 u118 118),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z498 106),Z4086,(R Z7187 u82 82),(R u106 Z498 106)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z4998 u112 112),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u49 Z2517 49),Z5816,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3250 127),Z6659,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4386,(R Z7339 u28 28),Z689⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5153 u100 100) u112 112),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2694 u100 100),(R (R Z6022 u4 4) u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3454,(R (R Z6772 u4 4) u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3701,(R (R Z6914 u70 70) u82 82),(R u1 Z42 1)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28),(R Z4588 u100 100),(R (R Z7683 u28 28) u118 118),(R (R (R u20 (R Z996 u4 4) 20) u24 24) u28 28)⟩,⟨(R Z2105 u42 42),Z5557,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2972,(R Z6224 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R (R Z7070 u28 28) u85 85),(R u79 Z341 79)⟩,⟨Z1356,Z4850,Z1356,Z1356⟩,⟨Z2342,(R Z5728 u112 112),Z2342,Z2342⟩,⟨Z3115,(R Z6492 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z550 79),Z4120,(R Z7226 u82 82),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5025 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5863 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z6710 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4430 u100 100),(R Z7413 u85 85),(R u15 Z736 15)⟩,⟨Z1901,Z5186,Z1901,Z1901⟩,⟨Z2761,(R (R Z6054 u28 28) u70 70),Z2761,Z2761⟩,⟨Z3514,(R Z6808 u4 4),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R (R Z6974 u28 28) u70 70),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4694 u112 112),(R Z7766 u118 118),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u106 Z2169 106),Z5589,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3005 106),(R Z6268 u40 40),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z399 88),Z3980,(R Z7117 u28 28),(R u88 Z399 88)⟩,⟨Z1390,(R Z4890 u112 112),Z1390,Z1390⟩,⟨(R Z2369 u42 42),Z5750,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3163 127),(R Z6564 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4174 u112 112),(R Z7262 u82 82),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5053 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5959 u4 4),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3318,(R (R Z6730 u4 4) u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4470,(R (R Z7473 u40 40) u85 85),(R u79 Z754 79)⟩,⟨Z1934,Z5455,Z1934,Z1934⟩,⟨(R u63 Z2826 63),(R (R Z6096 u70 70) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3560,(R Z6840 u4 4),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3813,(R (R Z7018 u40 40) u70 70),(R (R Z193 u84 84) u100 100)⟩,⟨Z1248,Z4739,(R Z7819 u40 40),Z1248⟩,⟨Z2204,(R Z5649 u112 112),Z2204,Z2204⟩,⟨(R u127 Z3045 127),(R Z6316 u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,Z7159,(R u65 Z452 65)⟩,⟨(R Z1445 u84 84),Z4955,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5780 u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3219 94),Z6608,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4346,(R (R Z7292 u82 82) u118 118),(R u15 Z622 15)⟩,⟨Z1765,Z5114,Z1765,Z1765⟩,⟨Z2645,(R Z5992 u4 4),Z2645,Z2645⟩,⟨Z3394,(R (R (R Z6749 u4 4) u82 82) u85 85),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z789 79),Z4533,Z7608,(R u79 Z789 79)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6143 u40 40),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3617,(R (R Z6861 u4 4) u118 118),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R Z6891 u70 70),(R u65 Z25 65)⟩,⟨Z937,(R Z4568 u100 100),(R (R Z7658 u28 28) u118 118),Z937⟩,⟨Z2072,Z5540,Z2072,Z2072⟩,⟨(R u113 Z2940 113),(R Z6195 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R Z7050 u82 82),(R u15 Z305 15)⟩,⟨(R u94 Z1315 94),Z4815,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2318,(R (R Z5713 u100 100) u112 112),Z2318,Z2318⟩,⟨(R u108 Z3100 108),(R Z6456 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z506,Z4098,(R (R Z7194 u82 82) u85 85),Z506⟩,⟨(R u94 Z1538 94),Z5006,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u113 Z2526 113),(R Z5828 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4400,Z7354,(R u94 Z703 94)⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),Z5160,(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6026 u4 4),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3460,(R Z6778 u4 4),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R (R Z6920 u28 28) u70 70),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),Z4616,(R Z7741 u40 40),(R Z1048 u22 22)⟩,⟨(R u106 Z2112 106),(R Z5573 u112 112),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),(R Z6232 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z349,Z3884,Z7098,Z349⟩,⟨(R Z1364 u28 28),(R Z4855 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z5738,Z2347,Z2347⟩,⟨Z3124,(R Z6541 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4138,(R (R (R Z7231 u28 28) u40 40) u82 82),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5031,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5869 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R (R Z6715 u4 4) u70 70),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4440,(R (R Z7424 u28 28) u85 85),(R u79 Z742 79)⟩,⟨Z1911,Z5190,Z1911,Z1911⟩,⟨Z2774,(R Z6064 u70 70),Z2774,Z2774⟩,⟨Z3522,(R Z6815 u4 4),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R (R Z6979 u28 28) u70 70),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),(R Z4710 u112 112),Z7784,(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z5604 u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z3010 106),Z6278,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3998,Z7134,(R u1 Z415 1)⟩,⟨Z1423,(R Z4900 u112 112),Z1423,Z1423⟩,⟨(R u106 Z2379 106),(R Z5756 u100 100),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3175,(R Z6576 u40 40),Z3175,Z3175⟩⟩,⟨⟨Z605,Z4186,(R (R Z7274 u40 40) u82 82),Z605⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5091,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z5963 u4 4) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z6735 u4 4),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z760 15),(R Z4500 u112 112),(R (R Z7576 u28 28) u118 118),(R u15 Z760 15)⟩,⟨Z1944,(R Z5460 u112 112),Z1944,Z1944⟩,⟨(R u127 Z2841 127),Z6108,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3578,(R Z6845 u4 4),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3823,(R Z7023 u70 70),(R u1 Z201 1)⟩,⟨Z1262,Z4745,(R Z7827 u40 40),Z1262⟩,⟨(R Z2214 u44 44),Z5658,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z6338 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z465,Z4042,(R Z7170 u118 118),Z465⟩,⟨Z1465,Z4968,Z1465,Z1465⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5785 u100 100) u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z6623 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4358,(R Z7306 u85 85),(R u79 Z647 79)⟩,⟨Z1783,(R Z5128 u100 100),Z1783,Z1783⟩,⟨(R u20 Z2656 20),(R Z6000 u4 4),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3412,(R (R Z6755 u4 4) u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4537 u112 112),Z7619,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5503 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2891,Z6155,Z2891,Z2891⟩,⟨Z3632,(R (R Z6866 u4 4) u40 40),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z6872 u4 4) u118 118),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4542,(R Z7644 u28 28),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2010,Z5512,Z2010,Z2010⟩,⟨(R u88 Z2904 88),(R Z6163 u118 118),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3830,(R (R Z7034 u70 70) u118 118),(R (R Z244 u70 70) u85 85)⟩,⟨Z1282,Z4750,(R (R Z7832 u40 40) u118 118),Z1282⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5668 u100 100) u112 112),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3068,Z6412,Z3068,Z3068⟩⟩,⟨⟨(R Z481 u42 42),Z4064,(R (R Z7176 u28 28) u82 82),(R Z481 u42 42)⟩,⟨(R u94 Z1483 94),Z4977,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2477 u44 44),(R Z5807 u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3239 63),(R Z6639 u40 40),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4371,Z7329,(R u79 Z659 79)⟩,⟨Z1791,Z5143,Z1791,Z1791⟩,⟨Z2664,(R Z6008 u4 4),Z2664,Z2664⟩,⟨Z3432,(R (R (R Z6762 u4 4) u82 82) u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R (R Z6901 u70 70) u82 82),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z4576 u100 100) u112 112),(R (R Z7669 u28 28) u40 40),(R Z966 u84 84)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z5549 u100 100),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2955 113),(R (R Z6206 u40 40) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3866,Z7058,(R u15 Z317 15)⟩,⟨Z1324,Z4823,Z1324,Z1324⟩,⟨Z2329,Z5719,Z2329,Z2329⟩,⟨Z3108,(R Z6472 u28 28),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z519 15),(R Z4108 u112 112),(R (R Z7215 u28 28) u82 82),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1544 86) 94),Z5011,(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u113 Z2531 113),(R Z5853 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3259 127),(R Z6695 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4411,(R (R Z7381 u40 40) u118 118),(R Z719 u70 70)⟩,⟨Z1885,Z5166,Z1885,Z1885⟩,⟨(R u49 Z2712 49),(R Z6032 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3488,(R (R (R Z6786 u4 4) u40 40) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R (R (R Z6934 u28 28) u70 70) u85 85),(R u1 Z100 1)⟩,⟨(R Z1153 u24 24),Z4675,(R Z7750 u40 40),(R Z1153 u24 24)⟩,⟨Z2135,Z5580,Z2135,Z2135⟩,⟨(R Z2991 u42 42),Z6244,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3923,(R Z7108 u28 28),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1375,(R Z4865 u100 100),Z1375,Z1375⟩,⟨Z2356,(R Z5743 u112 112),Z2356,Z2356⟩,⟨(R u63 Z3138 63),Z6548,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4147,(R (R Z7237 u28 28) u82 82),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5044,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2548 49),Z5891,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3291 127),(R (R Z6722 u4 4) u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4456 u112 112),(R (R Z7431 u28 28) u85 85),(R u79 Z747 79)⟩,⟨Z1923,Z5420,Z1923,Z1923⟩,⟨(R Z2779 u22 22),(R Z6079 u70 70),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3539,(R (R Z6821 u4 4) u28 28),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z172,Z3767,(R Z6997 u70 70),Z172⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4720 u112 112),(R Z7800 u40 40),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2179 106),(R (R Z5613 u100 100) u112 112),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3023 63),Z6290,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4007,Z7148,(R u65 Z437 65)⟩,⟨Z1432,Z4912,Z1432,Z1432⟩,⟨Z2384,(R Z5763 u100 100),Z2384,Z2384⟩,⟨Z3194,Z6590,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z610 108),Z4316,(R Z7280 u82 82),(R u108 Z610 108)⟩,⟨Z1735,(R Z5105 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2623 113),(R (R Z5972 u4 4) u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3345,(R (R Z6741 u4 4) u40 40),Z3345,Z3345⟩⟩,⟨⟨(R u15 Z765 15),(R Z4516 u100 100),Z7591,(R u15 Z765 15)⟩,⟨Z1961,(R (R Z5469 u100 100) u112 112),Z1961,Z1961⟩,⟨(R u127 Z2852 127),(R Z6124 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3594,(R Z6852 u4 4),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z6880 u4 4),(R u1 Z18 1)⟩,⟨Z917,Z4546,(R Z7649 u28 28),Z917⟩,⟨Z2025,(R Z5532 u100 100),Z2025,Z2025⟩,⟨(R u49 Z2920 49),(R Z6172 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z269,Z3845,(R (R Z7041 u28 28) u82 82),Z269⟩,⟨Z1287,(R Z4764 u112 112),Z7841,Z1287⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),(R Z5694 u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R Z3092 u44 44),Z6436,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z485 u42 42),Z4078,(R Z7184 u82 82),(R Z485 u42 42)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z4987 u112 112),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u49 Z2510 49),(R Z5813 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3247 63),(R (R Z6646 u40 40) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,Z4379,(R Z7335 u28 28),Z676⟩,⟨(R Z1815 u100 100),Z5147,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2668,(R Z6016 u4 4),Z2668,Z2668⟩,⟨Z3437,(R (R Z6767 u4 4) u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z6909 u70 70) u82 82),Z35⟩,⟨(R (R (R u20 (R Z991 u4 4) 20) u24 24) u28 28),(R Z4580 u100 100),(R Z7674 u28 28),(R (R (R u20 (R Z991 u4 4) 20) u24 24) u28 28)⟩,⟨Z2096,Z5554,Z2096,Z2096⟩,⟨Z2965,(R Z6219 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3876,(R Z7066 u118 118),(R u79 Z331 79)⟩,⟨(R u94 Z1333 94),(R Z4834 u112 112),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2339,Z5723,Z2339,Z2339⟩,⟨Z3112,(R (R Z6486 u28 28) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z539 79),Z4117,(R Z7223 u82 82),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5017 u100 100) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5859 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3263 127),(R Z6704 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4422,Z7394,(R u15 Z731 15)⟩,⟨Z1896,Z5182,Z1896,Z1896⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6038 u70 70),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3496,(R (R (R Z6791 u4 4) u85 85) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R (R Z6964 u40 40) u70 70),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z4686,Z7756,(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5584,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3002,Z6256,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z396 88),Z3967,(R Z7114 u28 28),(R u88 Z396 88)⟩,⟨Z1387,Z4874,Z1387,Z1387⟩,⟨Z2363,(R Z5747 u112 112),Z2363,Z2363⟩,⟨(R u127 Z3153 127),Z6560,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4160,(R (R Z7255 u82 82) u118 118),(R u108 Z595 108)⟩,⟨(R u88 Z1649 88),Z5050,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),(R (R Z5956 u4 4) u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3299 127),(R (R Z6727 u4 4) u70 70),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4464,(R Z7465 u85 85),(R u79 Z751 79)⟩,⟨Z1931,Z5429,Z1931,Z1931⟩,⟨(R u63 Z2814 63),(R Z6092 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3553,(R (R Z6826 u4 4) u28 28),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3774,(R Z7012 u70 70),(R (R Z190 u84 84) u100 100)⟩,⟨Z1241,Z4732,(R Z7813 u118 118),Z1241⟩,⟨(R u106 Z2187 106),Z5640,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3035 63),(R (R Z6304 u28 28) u85 85),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4016,(R Z7155 u40 40),(R u65 Z447 65)⟩,⟨(R Z1441 u84 84),Z4918,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨Z2394,(R (R Z5775 u100 100) u112 112),Z2394,Z2394⟩,⟨(R u94 Z3210 94),Z6600,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4326,(R Z7289 u82 82),(R u15 Z619 15)⟩,⟨(R u106 Z1756 106),(R Z5111 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2634 113),(R (R Z5984 u4 4) u28 28),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,(R (R Z6746 u4 4) u118 118),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z785 79),Z4524,Z7596,(R u79 Z785 79)⟩,⟨(R (R Z1974 u70 70) u118 118),Z5479,(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨Z2870,Z6136,Z2870,Z2870⟩,⟨Z3614,(R Z6857 u4 4),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R (R Z6884 u70 70) u82 82),(R u65 Z22 65)⟩,⟨(R u20 Z926 20),Z4551,(R (R Z7653 u28 28) u40 40),(R u20 Z926 20)⟩,⟨Z2059,Z5537,Z2059,Z2059⟩,⟨(R u49 Z2929 49),(R (R Z6186 u28 28) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3854,(R (R Z7046 u40 40) u82 82),(R Z273 u22 22)⟩,⟨Z1298,Z4799,Z1298,Z1298⟩,⟨Z2312,(R Z5709 u100 100),Z2312,Z2312⟩,⟨(R (R Z3096 u28 28) u44 44),Z6448,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z501 106),Z4088,(R (R Z7189 u82 82) u85 85),(R u106 Z501 106)⟩,⟨(R u94 (R u86 Z1535 86) 94),(R Z5002 u100 100),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R u49 Z2518 49),Z5823,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),Z6660,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4388,(R Z7340 u28 28),(R Z692 u30 30)⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R Z5154 u100 100),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨(R Z2695 u84 84),(R (R Z6023 u4 4) u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3455,(R Z6775 u4 4),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R (R (R Z6915 u70 70) u82 82) u118 118),(R u1 Z43 1)⟩,⟨Z1037,Z4600,(R (R Z7685 u28 28) u118 118),Z1037⟩,⟨(R Z2107 u42 42),Z5558,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R (R Z6226 u82 82) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R Z7081 u85 85),(R u79 Z343 79)⟩,⟨Z1357,Z4851,Z1357,Z1357⟩,⟨Z2343,Z5729,Z2343,Z2343⟩,⟨(R u108 Z3116 108),Z6536,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4130,(R (R Z7228 u28 28) u82 82),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5026,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z5864 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R Z6712 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4432 u100 100),(R (R Z7416 u40 40) u85 85),(R u15 Z737 15)⟩,⟨Z1905,(R Z5187 u112 112),Z1905,Z1905⟩,⟨Z2764,(R (R Z6056 u28 28) u70 70),Z2764,Z2764⟩,⟨Z3515,(R Z6809 u4 4),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R (R (R Z6975 u28 28) u40 40) u70 70),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4696 u112 112),Z7767,(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u106 Z2170 106),(R Z5598 u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3007 106),Z6270,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z401 u70 70),Z3990,Z7129,(R Z401 u70 70)⟩,⟨Z1392,(R Z4894 u112 112),Z1392,Z1392⟩,⟨(R Z2370 u42 42),Z5751,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3164 127),Z6566,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z602,(R Z4176 u112 112),(R Z7264 u82 82),Z602⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5055,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z5960 u4 4),Z2594,Z2594⟩,⟨Z3320,(R (R Z6731 u4 4) u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4472,(R Z7568 u28 28),(R u79 Z755 79)⟩,⟨Z1941,Z5456,Z1941,Z1941⟩,⟨(R u127 Z2834 127),(R Z6098 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3566,(R (R Z6841 u4 4) u40 40),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3814,(R (R Z7019 u40 40) u70 70),Z194⟩,⟨Z1254,Z4740,(R Z7820 u40 40),Z1254⟩,⟨(R Z2210 u44 44),Z5650,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z6323 u40 40) u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R Z4034 u112 112),Z7160,Z455⟩,⟨(R Z1446 u84 84),Z4957,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5782 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3222 94),Z6615,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z634 15),Z4348,(R Z7294 u85 85),(R u15 Z634 15)⟩,⟨Z1770,Z5116,Z1770,Z1770⟩,⟨Z2647,(R Z5994 u4 4),Z2647,Z2647⟩,⟨Z3395,(R (R Z6751 u4 4) u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z790 79),Z4534,(R Z7614 u40 40),(R u79 Z790 79)⟩,⟨Z1989,Z5487,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6144 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3618,(R Z6862 u4 4),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R Z6893 u70 70),(R u65 Z26 65)⟩,⟨Z961,(R Z4572 u100 100),(R (R Z7660 u28 28) u40 40),Z961⟩,⟨(R (R Z2077 u100 100) u112 112),Z5541,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u113 Z2943 113),(R Z6196 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R (R Z7051 u82 82) u118 118),(R u15 Z308 15)⟩,⟨Z1317,(R Z4816 u100 100),Z1317,Z1317⟩,⟨Z2319,(R Z5714 u100 100),Z2319,Z2319⟩,⟨Z3101,(R Z6460 u28 28),Z3101,Z3101⟩⟩,⟨⟨Z512,Z4100,(R (R (R Z7195 u40 40) u82 82) u85 85),Z512⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5007,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u113 Z2527 113),Z5831,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),(R Z6667 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4404,(R Z7355 u40 40),(R u94 Z707 94)⟩,⟨(R (R (R Z1844 u4 4) u40 40) u44 44),(R Z5161 u112 112),(R (R (R Z1844 u4 4) u40 40) u44 44),(R (R (R Z1844 u4 4) u40 40) u44 44)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6027 u4 4),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3463,(R (R (R Z6781 u4 4) u28 28) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R (R Z6925 u40 40) u70 70),(R u65 Z65 65)⟩,⟨Z1129,(R Z4634 u112 112),Z7744,Z1129⟩,⟨(R u106 Z2113 106),Z5574,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,(R Z6234 u85 85),Z2987,Z2987⟩⟩,⟨⟨Z353,Z3885,(R Z7100 u40 40),Z353⟩,⟨(R Z1366 u28 28),Z4856,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2348,(R Z5739 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3125 63),(R Z6543 u40 40),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z562,Z4140,(R (R Z7232 u28 28) u82 82),Z562⟩,⟨Z1606,(R Z5032 u112 112),Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z5870 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),(R (R (R Z6716 u4 4) u70 70) u85 85),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4448,(R (R Z7426 u28 28) u85 85),(R u79 Z743 79)⟩,⟨Z1918,Z5191,Z1918,Z1918⟩,⟨(R Z2775 u22 22),(R Z6068 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3524,(R (R Z6816 u4 4) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R (R (R Z6980 u28 28) u70 70) u118 118),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4712 u112 112),Z7791,(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5605,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u106 Z3011 106),Z6280,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z421 1),Z4000,(R Z7135 u118 118),(R u1 Z421 1)⟩,⟨Z1424,Z4901,Z1424,Z1424⟩,⟨(R u106 Z2380 106),(R (R Z5757 u100 100) u112 112),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,Z6579,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z606 108),Z4188,(R (R Z7275 u40 40) u82 82),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5092 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2608 49),(R (R Z5964 u4 4) u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3325,(R (R Z6736 u4 4) u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z761 15),Z4502,(R Z7577 u28 28),(R u15 Z761 15)⟩,⟨(R Z1948 u40 40),Z5461,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6110 u85 85),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3579,(R (R Z6846 u4 4) u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3826,(R Z7024 u70 70),(R u1 Z206 1)⟩,⟨Z1264,Z4746,(R (R Z7828 u40 40) u118 118),Z1264⟩,⟨(R u108 Z2217 108),(R Z5659 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),(R Z6340 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z470,Z4044,Z7171,Z470⟩,⟨(R Z1470 u30 30),Z4970,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5787 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6624 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4362,(R Z7320 u28 28),(R u79 Z648 79)⟩,⟨Z1785,(R Z5138 u100 100),Z1785,Z1785⟩,⟨(R u20 Z2657 20),(R (R Z6002 u4 4) u40 40),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3415,(R (R Z6756 u4 4) u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u112 112),Z7627,(R u49 (R u1 Z827 1) 49)⟩,⟨Z2004,(R Z5504 u112 112),Z2004,Z2004⟩,⟨(R u88 Z2892 88),Z6156,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3633,(R (R (R Z6867 u4 4) u40 40) u118 118),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R Z6873 u4 4),(R u1 Z12 1)⟩,⟨(R u20 Z878 20),Z4543,(R (R Z7645 u28 28) u40 40),(R u20 Z878 20)⟩,⟨Z2013,(R Z5517 u112 112),Z2013,Z2013⟩,⟨(R u88 Z2905 88),(R Z6164 u118 118),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z249,Z3831,(R Z7035 u70 70),Z249⟩,⟨Z1283,Z4754,Z7837,Z1283⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5669 u100 100),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3071,Z6416,Z3071,Z3071⟩⟩,⟨⟨(R Z482 u42 42),Z4066,(R Z7178 u82 82),(R Z482 u42 42)⟩,⟨Z1492,Z4978,Z1492,Z1492⟩,⟨(R Z2478 u40 40),Z5810,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3241 63),(R Z6640 u40 40),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4372,(R Z7330 u118 118),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),(R Z5144 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u20 Z2665 20),(R Z6013 u4 4),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3433,(R (R Z6763 u4 4) u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3672,(R (R Z6904 u70 70) u82 82),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z4577 u100 100),(R (R Z7670 u28 28) u40 40),(R Z967 u84 84)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z5550 u100 100),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u113 Z2956 113),(R (R Z6208 u40 40) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3873,(R Z7061 u40 40),(R u15 Z318 15)⟩,⟨(R u94 Z1326 94),Z4824,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2330,Z5720,Z2330,Z2330⟩,⟨(R u108 Z3109 108),(R Z6480 u28 28),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4112,(R Z7217 u82 82),(R u15 Z525 15)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z5013 u100 100),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u113 Z2532 113),Z5854,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3260 127),Z6700,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4412,(R Z7382 u40 40),(R u15 Z727 15)⟩,⟨Z1892,(R Z5168 u112 112),Z1892,Z1892⟩,⟨(R u49 Z2719 49),(R (R Z6034 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R (R Z6787 u4 4) u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R (R Z6938 u70 70) u85 85),(R u1 Z101 1)⟩,⟨(R Z1154 u24 24),Z4676,(R Z7751 u40 40),(R Z1154 u24 24)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5581 u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z2992,(R Z6246 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u88 Z385 88),Z3930,(R Z7109 u28 28),(R u88 Z385 88)⟩,⟨Z1376,(R Z4866 u100 100),Z1376,Z1376⟩,⟨Z2357,Z5744,Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6555,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z4148,(R (R Z7250 u40 40) u82 82),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z5046,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2549 49),(R Z5906 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z6723 u4 4) u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4458,(R (R (R Z7432 u28 28) u85 85) u118 118),(R u79 Z748 79)⟩,⟨Z1924,Z5422,Z1924,Z1924⟩,⟨Z2806,(R Z6087 u70 70),Z2806,Z2806⟩,⟨Z3540,(R (R (R Z6822 u4 4) u28 28) u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z178,Z3769,(R Z6998 u70 70),Z178⟩,⟨Z1235,Z4722,(R (R Z7801 u40 40) u118 118),Z1235⟩,⟨(R u106 Z2180 106),Z5619,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3024 63),Z6292,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4008,(R Z7150 u118 118),(R u65 Z440 65)⟩,⟨Z1433,Z4915,Z1433,Z1433⟩,⟨(R u106 Z2391 106),(R (R Z5764 u100 100) u112 112),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3198,Z6592,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z611 108),Z4318,(R Z7282 u82 82),(R u108 Z611 108)⟩,⟨(R Z1736 u42 42),Z5106,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2624 113),(R Z5978 u4 4),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,(R Z6742 u4 4),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z766 15),Z4518,Z7593,(R u15 Z766 15)⟩,⟨(R Z1971 u118 118),(R Z5471 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2855,Z6130,Z2855,Z2855⟩,⟨Z3595,(R Z6853 u4 4),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R Z6881 u4 4) u118 118),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),Z4548,(R (R Z7650 u28 28) u118 118),(R u20 Z922 20)⟩,⟨Z2027,Z5533,Z2027,Z2027⟩,⟨(R u49 Z2921 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3847,(R Z7043 u82 82),(R Z270 u22 22)⟩,⟨Z1288,Z4765,(R Z7849 u118 118),Z1288⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨(R Z3093 u28 28),Z6438,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u106 Z492 106),Z4080,(R Z7185 u82 82),(R u106 Z492 106)⟩,⟨(R u94 (R u86 Z1531 86) 94),Z4991,(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u49 Z2511 49),Z5814,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3248 127),(R (R Z6647 u40 40) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z678,Z4380,(R (R Z7336 u28 28) u40 40),Z678⟩,⟨Z1817,(R Z5148 u100 100),Z1817,Z1817⟩,⟨Z2678,(R Z6018 u4 4),Z2678,Z2678⟩,⟨Z3439,(R Z6769 u4 4),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R (R (R Z6910 u40 40) u70 70) u82 82),(R u1 Z40 1)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),(R Z4582 u100 100),(R Z7675 u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨Z2102,(R Z5555 u112 112),Z2102,Z2102⟩,⟨Z2966,(R Z6220 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z335 79),Z3878,Z7067,(R u79 Z335 79)⟩,⟨(R Z1338 u82 82),Z4838,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2340,Z5724,Z2340,Z2340⟩,⟨(R u108 Z3113 108),(R (R Z6488 u28 28) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4118,(R Z7224 u82 82),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5020 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z5860,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,Z6706,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4426,(R Z7397 u118 118),(R u15 Z732 15)⟩,⟨Z1899,(R Z5183 u112 112),Z1899,Z1899⟩,⟨Z2755,(R Z6040 u70 70),Z2755,Z2755⟩,⟨Z3510,(R (R Z6792 u4 4) u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3746,(R (R Z6972 u28 28) u70 70),(R Z113 u4 4)⟩,⟨Z1174,Z4688,Z7763,Z1174⟩,⟨(R u106 Z2167 106),Z5585,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z3003 106),Z6260,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z397,Z3974,(R Z7115 u28 28),Z397⟩,⟨Z1388,Z4875,Z1388,Z1388⟩,⟨Z2364,(R Z5748 u112 112),Z2364,Z2364⟩,⟨(R u127 Z3154 127),(R Z6562 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z599,Z4168,(R Z7256 u82 82),Z599⟩,⟨Z1659,(R Z5051 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2570 113),(R Z5957 u4 4),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R Z3316 u112 112),(R (R Z6728 u4 4) u70 70),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z752 79),Z4466,(R (R Z7466 u85 85) u118 118),(R u79 Z752 79)⟩,⟨Z1932,Z5430,Z1932,Z1932⟩,⟨(R u63 Z2815 63),(R (R Z6094 u70 70) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3557,(R (R (R Z6827 u4 4) u28 28) u118 118),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3794,(R Z7013 u70 70),(R (R Z191 u84 84) u100 100)⟩,⟨Z1242,Z4733,(R Z7815 u118 118),Z1242⟩,⟨Z2189,(R Z5647 u112 112),Z2189,Z2189⟩,⟨(R u63 Z3036 63),(R Z6310 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4026,(R (R Z7156 u40 40) u118 118),(R u65 Z449 65)⟩,⟨(R Z1442 u84 84),Z4920,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2398 u112 112),(R Z5778 u100 100),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u94 Z3213 94),(R Z6604 u40 40),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4328,(R (R Z7290 u82 82) u118 118),(R u15 Z620 15)⟩,⟨(R u106 Z1758 106),Z5112,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2635 113),(R Z5990 u4 4),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,(R Z6747 u4 4),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z786 79),Z4530,Z7601,(R u79 Z786 79)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5482,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R Z2880 u40 40),Z6139,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3615,(R Z6859 u4 4),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R Z6885 u70 70),(R u65 Z23 65)⟩,⟨(R u20 Z927 20),Z4552,(R Z7656 u28 28),(R u20 Z927 20)⟩,⟨Z2060,(R Z5538 u112 112),Z2060,Z2060⟩,⟨(R u49 Z2930 49),(R (R Z6188 u28 28) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,Z3858,(R Z7047 u82 82),Z300⟩,⟨Z1308,Z4802,Z1308,Z1308⟩,⟨Z2313,(R Z5711 u100 100),Z2313,Z2313⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6454 u28 28),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u106 Z503 106),Z4090,(R (R (R Z7190 u28 28) u82 82) u85 85),(R u106 Z503 106)⟩,⟨(R u94 Z1536 94),Z5003,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2524 49),(R Z5824 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3252 127),Z6662,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4390,(R (R Z7341 u28 28) u118 118),(R Z694 u30 30)⟩,⟨(R (R Z1841 u4 4) u40 40),(R Z5155 u100 100),(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6024 u4 4) u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3456,(R Z6776 u4 4),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3704,(R (R Z6916 u70 70) u82 82),(R u1 Z44 1)⟩,⟨Z1038,(R Z4608 u112 112),(R Z7686 u28 28),Z1038⟩,⟨(R Z2108 u42 42),(R Z5562 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2978,(R (R Z6227 u82 82) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R Z7095 u28 28),(R u79 Z344 79)⟩,⟨(R Z1362 u28 28),Z4853,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2344,Z5730,Z2344,Z2344⟩,⟨(R u108 Z3117 108),Z6539,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4132,(R (R Z7229 u28 28) u82 82),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5028,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,(R Z5865 u112 112),Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R (R Z6713 u4 4) u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4434,(R Z7419 u85 85),(R u15 Z739 15)⟩,⟨Z1906,(R Z5188 u112 112),Z1906,Z1906⟩,⟨Z2767,(R Z6062 u70 70),Z2767,Z2767⟩,⟨Z3517,(R (R Z6811 u4 4) u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R (R Z6976 u28 28) u70 70),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4704,(R Z7768 u118 118),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u106 Z2171 106),Z5599,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3008 106),Z6271,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z406,Z3992,(R Z7130 u40 40),Z406⟩,⟨Z1393,(R Z4898 u112 112),Z1393,Z1393⟩,⟨(R Z2373 u42 42),Z5752,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z603,Z4182,(R Z7268 u82 82),Z603⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5056,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2595 49),(R (R Z5961 u4 4) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3321,(R Z6732 u4 4),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4496,(R (R Z7571 u28 28) u40 40),(R u79 Z757 79)⟩,⟨Z1942,Z5458,Z1942,Z1942⟩,⟨(R u127 Z2837 127),(R Z6104 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3572,(R Z6842 u4 4),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3816,(R (R (R Z7020 u40 40) u70 70) u118 118),(R u1 Z199 1)⟩,⟨Z1259,(R Z4741 u100 100),(R (R Z7821 u40 40) u118 118),Z1259⟩,⟨(R Z2211 u44 44),(R Z5653 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3050 127),(R (R Z6324 u40 40) u85 85),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R Z4036 u112 112),Z7167,Z459⟩,⟨Z1447,(R Z4962 u112 112),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5783 u100 100) u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u118 118),Z6616,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4354 u112 112),(R (R Z7295 u28 28) u85 85),(R u79 Z645 79)⟩,⟨Z1771,(R Z5117 u100 100),Z1771,Z1771⟩,⟨Z2653,(R Z5996 u4 4),Z2653,Z2653⟩,⟨Z3397,(R (R (R Z6752 u4 4) u28 28) u82 82),Z3397,Z3397⟩⟩,⟨⟨(R Z810 u112 112),Z4535,(R (R Z7616 u40 40) u118 118),(R Z810 u112 112)⟩,⟨Z1990,(R Z5495 u112 112),Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z6147,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3619,(R (R Z6863 u4 4) u40 40),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R (R Z6894 u40 40) u70 70),(R u65 Z27 65)⟩,⟨Z963,(R (R Z4573 u100 100) u112 112),(R Z7663 u28 28),Z963⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z5542 u100 100),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u113 Z2947 113),(R Z6200 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3862,(R Z7053 u85 85),(R u15 Z309 15)⟩,⟨Z1318,Z4817,Z1318,Z1318⟩,⟨Z2321,(R Z5715 u100 100),Z2321,Z2321⟩,⟨(R u108 Z3105 108),(R Z6464 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z513 15),Z4102,(R (R Z7196 u82 82) u85 85),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z5008 u112 112),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u113 Z2528 113),(R Z5832 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3256 127),(R Z6668 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4408 u112 112),Z7361,(R u94 Z709 94)⟩,⟨Z1871,Z5162,Z1871,Z1871⟩,⟨Z2700,(R Z6028 u4 4),Z2700,Z2700⟩,⟨Z3464,(R (R Z6783 u4 4) u85 85),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z6928 u70 70),(R u65 Z70 65)⟩,⟨Z1141,(R Z4636 u112 112),Z7745,Z1141⟩,⟨(R u106 Z2115 106),(R Z5577 u112 112),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),(R Z6236 u85 85),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3886,Z7103,(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1369,Z4857,Z1369,Z1369⟩,⟨Z2350,Z5740,Z2350,Z2350⟩,⟨(R u63 Z3127 63),(R Z6544 u40 40),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,Z4142,(R (R Z7234 u28 28) u82 82),Z565⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z5035,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2545 49),(R Z5871 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R (R Z6718 u4 4) u70 70),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4450,(R (R (R Z7427 u28 28) u40 40) u85 85),(R u79 Z744 79)⟩,⟨Z1919,Z5192,Z1919,Z1919⟩,⟨(R Z2776 u22 22),(R Z6072 u70 70),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3525,(R Z6817 u4 4),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R (R Z6981 u28 28) u70 70),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4714 u112 112),(R Z7792 u118 118),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5606,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3013,Z6284,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z424 1),Z4002,Z7136,(R u1 Z424 1)⟩,⟨Z1426,Z4903,Z1426,Z1426⟩,⟨(R u106 Z2381 106),(R Z5758 u100 100),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,Z6580,Z3182,Z3182⟩⟩,⟨⟨(R u108 Z607 108),Z4313,(R (R (R Z7276 u40 40) u82 82) u118 118),(R u108 Z607 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5093,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5966 u4 4),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R Z6738 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z762 15),Z4506,Z7588,(R u15 Z762 15)⟩,⟨Z1951,Z5462,Z1951,Z1951⟩,⟨(R u127 Z2847 127),(R Z6112 u85 85),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3589,(R Z6847 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3827,(R (R Z7025 u70 70) u118 118),(R u1 Z213 1)⟩,⟨Z1265,(R Z4747 u112 112),(R Z7829 u40 40),Z1265⟩,⟨(R u108 Z2223 108),Z5660,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3061 127),(R Z6346 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z471,Z4046,(R Z7172 u118 118),Z471⟩,⟨(R Z1471 u30 30),Z4974,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5788 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),Z6628,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4364,Z7322,(R u79 Z656 79)⟩,⟨Z1786,Z5139,Z1786,Z1786⟩,⟨Z2659,(R (R Z6004 u4 4) u40 40),Z2659,Z2659⟩,⟨Z3417,(R (R (R Z6757 u4 4) u40 40) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4539 u112 112),Z7629,(R u49 (R u1 Z830 1) 49)⟩,⟨Z2006,(R Z5505 u112 112),Z2006,Z2006⟩,⟨(R u88 Z2895 88),Z6158,(R u88 Z2895 88),(R u88 Z2895 88)⟩,⟨Z3635,(R (R Z6868 u4 4) u40 40),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35481 ok35481)
