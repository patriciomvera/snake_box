import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s19076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551887888424) (lf 57349) (lf 57349)) (node (lf 1417373) (lf 9298167939321234718810) (lf 1417373) (lf 1417373)) (node (lf 15369543845) (lf 8560280132286187012132) (lf 15369543845) (lf 15369543845)) (lf 3391835)) (node (node (lf 1417349) (lf 7822257251347178405932) (lf 1417349) (lf 1417349)) (node (lf 59929625468997) (lf 1004410480989077554) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 1098992666073038928) (lf 16175194343) (lf 16175194343)) (lf 123156241842216)) (node (node (lf 1279072873654468628) (lf 95665565302830) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 121510330785989) (lf 945846087204503560) (lf 121510330785989) (lf 121510330785989)) (lf 70926621122665) (lf 1080987068958376032)) (node (node (lf 8633859947400709554314) (lf 13422755916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1135030266232520916) (lf 936830092259754004) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3326229) (lf 8265105201110486532124))) (node (node (node (lf 1335435) (lf 1080980466318344232) (lf 1335435) (lf 1335435)) (node (lf 11953940565911115702338) (lf 14965997576) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1908841) (lf 8707664936990316838954) (lf 1908841) (lf 1908841)) (lf 3260777)) (node (node (lf 5570207763) (lf 94566053675052) (lf 5570207763) (lf 5570207763)) (node (lf 62127843434573) (lf 1099000917779185732) (lf 62127843434573) (lf 62127843434573)) (lf 132507192107217) (lf 95668450787374)) (node (node (lf 1237135) (lf 102262634922036) (lf 1237135) (lf 1237135)) (node (lf 48934106587207) (lf 882803388063301640) (lf 48934106587207) (lf 48934106587207)) (lf 16846315739) (lf 1134992876326158364)) (node (node (lf 7449468971) (lf 1080983770759037018) (lf 7449468971) (lf 7449468971)) (node (lf 106389051217826615441096736) (lf 7231871364596804927524) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3162411) (lf 954857684640038952))) (node (node (node (lf 13221666949) (lf 138546787581992) (lf 13221666949) (lf 13221666949)) (node (lf 127008023060679) (lf 1099000914557960212) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 1062947375842787378) (lf 7181262891) (lf 7181262891)) (lf 3449251)) (node (node (lf 14295408787) (lf 8855419034664868462636) (lf 14295408787) (lf 14295408787)) (node (lf 120410953392339) (lf 1004418179583852624) (lf 120410953392339) (lf 120410953392339)) (lf 16443662547) (lf 13087211572)) (node (node (lf 55528357437477) (lf 963886874261880884) (lf 55528357437477) (lf 55528357437477)) (node (lf 138003542139091) (lf 1098989367538040840) (lf 138003542139091) (lf 138003542139091)) (lf 1139548161054703836) (lf 8855220867485170778140)) (node (node (lf 63225878470707) (lf 1135023662652096588) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876131) (lf 7231925407792333471780) (lf 1876131) (lf 1876131)) (lf 3522871) (lf 1080959575597105192))) (node (node (node (lf 145138219294726) (lf 94563100688428) (lf 145138219294726) (lf 145138219294726)) (node (lf 99740291179273090748661770) (lf 1004411579695415334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110016382146554406048989228) (lf 1062957271447437380) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 963877533110681628)) (node (node (lf 3959660571) (lf 1080959575597170734) (lf 3959660571) (lf 3959660571)) (node (lf 51132995625029) (lf 1099000919389798492) (lf 51132995625029) (lf 51132995625029)) (lf 112434676543674628493180980) (lf 123156241842252)) (node (node (lf 126455045701766) (lf 123151745384502) (lf 126455045701766) (lf 126455045701766)) (node (lf 51133398229021) (lf 8560027921910960783380) (lf 51133398229021) (lf 51133398229021)) (lf 8658034785) (lf 1080973872201596956)) (node (node (lf 11437512784544503480342) (lf 8855401038958056620110) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7047258149) (lf 8117459195324550135844) (lf 7047258149) (lf 7047258149)) (lf 3342663) (lf 123151745204264)))) (node (node (node (node (lf 155659) (lf 119852807847976) (lf 155659) (lf 155659)) (node (lf 516155) (lf 1135030259722158176) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9003056033251550101540) (lf 7047274567) (lf 7047274567)) (lf 3408225)) (node (node (lf 1171595) (lf 109962706124844) (lf 1171595) (lf 1171595)) (node (lf 44535523106831) (lf 122607492595762) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 9003002015344788996178) (lf 16040911023) (lf 16040911023)) (lf 10939727912)) (node (node (lf 14832345237) (lf 8043744282121173909550) (lf 14832345237) (lf 14832345237)) (node (lf 117112149942421) (lf 1062939679260966920) (lf 117112149942421) (lf 117112149942421)) (lf 13872528070710259515496) (lf 131954482544752)) (node (node (lf 3020251173) (lf 1080977173689270350) (lf 3020251173) (lf 3020251173)) (node (lf 1135030266232471708) (lf 8560235087493820203028) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3490077) (lf 9298140883638609985564))) (node (node (node (lf 7158066364012550996100) (lf 1008923970718318632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97926681115943859833552900) (lf 134155384815624) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282160193960349040680) (lf 1098971775352111146) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3285391)) (node (node (lf 12013707411) (lf 927836089292013612) (lf 12013707411) (lf 12013707411)) (node (lf 14027448521) (lf 122608834773062) (lf 14027448521) (lf 14027448521)) (lf 132507124990184) (lf 1008913530592428078)) (node (node (lf 6509830173) (lf 13422755892) (lf 6509830173) (lf 6509830173)) (node (lf 999917328870719638) (lf 1062947375842476040) (lf 999917328870719638) (lf 999917328870719638)) (lf 68727329366109) (lf 6862963500321660567580)) (node (node (lf 96218677297294) (lf 1135030264822464608) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101313244) (lf 8117315080136474017828) (lf 15101313244) (lf 15101313244)) (lf 3244337) (lf 1080958476085461032))) (node (node (node (lf 4764803079) (lf 900815594528817196) (lf 4764803079) (lf 4764803079)) (node (lf 8486430125394151096454) (lf 1004410480049553444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 8707908135768241799218) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 1237015) (lf 1008900882584829996) (lf 1237015) (lf 1237015)) (node (lf 133605361377491) (lf 1062972121565462608) (lf 133605361377491) (lf 133605361377491)) (lf 16846315731) (lf 13423370316)) (node (node (lf 88255274414891845003001860) (lf 981902372551442484) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9224371956933029675162) (lf 127550328864776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1007727) (lf 963856087936040988)) (node (node (lf 133052920774802) (lf 1135024762163740748) (lf 133052920774802) (lf 133052920774802)) (node (lf 1892515) (lf 8117369123332002562084) (lf 1892515) (lf 1892515)) (lf 3506491) (lf 13422198824))) (node (node (node (lf 1171595) (lf 1008900880973856812) (lf 1171595) (lf 1171595)) (node (lf 981897982089117834) (lf 1004423674323501094) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091565) (lf 9003056050843736145988) (lf 139104396091565) (lf 139104396091565)) (lf 107212853674012)) (node (node (lf 6107389979) (lf 109962840342574) (lf 6107389979) (lf 6107389979)) (node (lf 46734814781461) (lf 738671705165299720) (lf 46734814781461) (lf 46734814781461)) (lf 138554908754132) (lf 963883583041880142)) (node (node (lf 2751782921) (lf 131949449314358) (lf 2751782921) (lf 2751782921)) (node (lf 53332555767837) (lf 7231925398996240449556) (lf 53332555767837) (lf 53332555767837)) (lf 3219847) (lf 963856087936237596)) (node (node (lf 11585104751532957909034) (lf 8043744303011894837332) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7852564549) (lf 8560199067492894195748) (lf 7852564549) (lf 7852564549)) (lf 3391821) (lf 102259682132008)))) (node (node (node (node (lf 1204357) (lf 138546787221544) (lf 1204357) (lf 1204357)) (node (lf 581699) (lf 122606552645640) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 9002812839971183280166) (lf 16577798375) (lf 16577798375)) (lf 3514795)) (node (node (lf 11745222795) (lf 981894681473007660) (lf 11745222795) (lf 11745222795)) (node (lf 131405666967755) (lf 1004411581708681284) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946281) (lf 1098999263142838360) (lf 62129856946281) (lf 62129856946281)) (lf 109962706837548)) (node (node (lf 270359) (lf 8855446057362144362542) (lf 270359) (lf 270359)) (node (lf 134705007206549) (lf 990883183660941320) (lf 134705007206549) (lf 134705007206549)) (lf 13872528070710125199448) (lf 85765531172892)) (node (node (lf 1417387) (lf 1080980472224153684) (lf 1417387) (lf 1417387)) (node (lf 778319) (lf 1062930883168370708) (lf 778319) (lf 778319)) (lf 3178789) (lf 1134992876326813724))) (node (node (node (lf 4630585349) (lf 1008926169741606952) (lf 4630585349) (lf 4630585349)) (node (lf 1026937276696404162) (lf 1004410478975811604) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388489) (lf 9002893911361545863218) (lf 132506789388489) (lf 132506789388489)) (lf 3539315)) (node (node (lf 12013756563) (lf 8855392013067104190508) (lf 12013756563) (lf 12013756563)) (node (lf 15101206729) (lf 1099000917913403462) (lf 15101206729) (lf 15101206729)) (lf 1990771) (lf 107214061633582)) (node (node (lf 417827) (lf 117653516156980) (lf 417827) (lf 417827)) (node (lf 53332287348821) (lf 945863679390810120) (lf 53332287348821) (lf 53332287348821)) (lf 14020102025498824900700) (lf 7822194192156302082076)) (node (node (lf 7583686701) (lf 963883575726948428) (lf 7583686701) (lf 7583686701)) (node (lf 876647) (lf 6567806592340562624548) (lf 876647) (lf 876647)) (lf 3375413) (lf 95661135872040))) (node (node (node (lf 13355835527) (lf 7895990184446622285868) (lf 13355835527) (lf 13355835527)) (node (lf 128107132035271) (lf 122606553071652) (lf 128107132035271) (lf 128107132035271)) (node (lf 16846250155) (lf 909834882774548548) (lf 16846250155) (lf 16846250155)) (lf 3539325)) (node (node (lf 1761431) (lf 1135001672419835948) (lf 1761431) (lf 1761431)) (node (lf 8043744303020015894674) (lf 1062972121699680338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007157) (lf 117661167542358)) (node (node (lf 125355399856260) (lf 1008926169741606964) (lf 125355399856260) (lf 125355399856260)) (node (lf 53332555817045) (lf 1098999263142838280) (lf 53332555817045) (lf 53332555817045)) (lf 2056415) (lf 85769960456220)) (node (node (lf 64324987412501) (lf 1135026961187029068) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990851) (lf 7453367401470543560740) (lf 1990851) (lf 1990851)) (lf 3178821) (lf 117653515960360))) (node (node (node (lf 11476787339) (lf 837764092583657516) (lf 11476787339) (lf 11476787339)) (node (lf 44535388921925) (lf 1004410480452206634) (lf 44535388921925) (lf 44535388921925)) (node (lf 1135039063399415980) (lf 990900775847395398) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 10939170856)) (node (node (lf 14698111115) (lf 981894681607225390) (lf 14698111115) (lf 14698111115)) (node (lf 51133264076821) (lf 1098959680723648520) (lf 51133264076821) (lf 51133264076821)) (lf 2023543) (lf 116561319755860)) (node (node (lf 7046766629) (lf 102262635069498) (lf 7046766629) (lf 7046766629)) (node (lf 51132995575837) (lf 8560090972305744085012) (lf 51132995575837) (lf 51132995575837)) (lf 3211529) (lf 85769960652828)) (node (node (lf 12550824091) (lf 8265123247394833252438) (lf 12550824091) (lf 12550824091)) (node (lf 16443580645) (lf 936838888352776228) (lf 16443580645) (lf 16443580645)) (lf 3211601) (lf 13422395432)))) (node (node (node (node (lf 1204359) (lf 113257751363624) (lf 1204359) (lf 1204359)) (node (lf 1630403) (lf 122608700391432) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1098969576328855590) (lf 16040911015) (lf 16040911015)) (lf 3309923)) (node (node (lf 1712271) (lf 1135017068803883052) (lf 1712271) (lf 1712271)) (node (lf 8781650092566125265038) (lf 122608700555332) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8657969257) (lf 9003074085033454960744) (lf 8657969257) (lf 8657969257)) (lf 1008900880973979692)) (node (node (lf 86441664369572614215221262) (lf 1135002771931463726) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1098999269653364884) (lf 882798990016725000) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8389615707) (lf 963856087935942684)) (node (node (lf 15906218149) (lf 1008923977697722454) (lf 15906218149) (lf 15906218149)) (node (lf 1827023) (lf 9003056024455457079316) (lf 1827023) (lf 1827023)) (lf 3309861) (lf 837764092583575592))) (node (node (node (lf 1220741) (lf 123153356161064) (lf 1220741) (lf 1220741)) (node (lf 1630279) (lf 122605479329812) (lf 1630279) (lf 1630279)) (node (lf 131957033566408) (lf 9002947954557074407474) (lf 131957033566408) (lf 131957033566408)) (lf 3252619)) (node (node (lf 46732801187861) (lf 8855401020266358947884) (lf 46732801187861) (lf 46732801187861)) (node (lf 1728595) (lf 1004423676739420234) (lf 1728595) (lf 1728595)) (lf 7718199347) (lf 117660831105076)) (node (node (lf 1466531) (lf 8053686324) (lf 1466531) (lf 1466531)) (node (lf 1549291054346977364) (lf 1098986069003108360) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 139104664527069) (lf 774704905868115996)) (node (node (lf 167133283991596) (lf 113257751363660) (lf 167133283991596) (lf 167133283991596)) (node (lf 1892581) (lf 765702102512386084) (lf 1892581) (lf 1892581)) (lf 3408183) (lf 927837185984806952))) (node (node (node (lf 891803995751956615) (lf 9297942734051098345516) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 127557309112518) (lf 1099000915631702052) (lf 127557309112518) (lf 127557309112518)) (node (lf 68727060930605) (lf 8117513256112264724548) (lf 68727060930605) (lf 68727060930605)) (lf 3506559)) (node (node (lf 1228948) (lf 1080959575597154350) (lf 1228948) (lf 1228948)) (node (lf 51133264076883) (lf 129757338239064) (lf 51133264076883) (lf 51133264076883)) (lf 66528305913909) (lf 13423370360)) (node (node (lf 88859811084653856798556166) (lf 1135030259721961524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51133398294605) (lf 7231862348601457147924) (lf 51133398294605) (lf 51133398294605)) (lf 8658067577) (lf 837755297698627612)) (node (node (lf 1387172460461703188) (lf 131949449314380) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1876069) (lf 8560172045895129923620) (lf 1876069) (lf 1876069)) (lf 3293509) (lf 8053489704))) (node (node (node (lf 13624500363) (lf 1080958476085542956) (lf 13624500363) (lf 13624500363)) (node (lf 59928551710789) (lf 122606955724842) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584211023) (lf 8707809069770579001418) (lf 7584211023) (lf 7584211023)) (lf 10939367464)) (node (node (lf 1279039888305635348) (lf 1135017068938100782) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 64327672045637) (lf 882795691481792520) (lf 64327672045637) (lf 64327672045637)) (lf 7986667575) (lf 1135024766928781398)) (node (node (lf 90068884478223274941366282) (lf 117661166649420) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 139103053766869) (lf 8117450179329202356244) (lf 139103053766869) (lf 139103053766869)) (lf 3195157) (lf 927827293198991388)) (node (node (lf 1532077) (lf 8855446079352376918102) (lf 1532077) (lf 1532077)) (node (lf 15906676933) (lf 990882084149723172) (lf 15906676933) (lf 15906676933)) (lf 3293523) (lf 119860189937704))))) (node (node (node (node (node (lf 90117) (lf 113254932774952) (lf 90117) (lf 90117)) (node (lf 2072749) (lf 1135026961187274842) (lf 2072749) (lf 2072749)) (node (lf 9003074085041038983332) (lf 8707854084876131860516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490139)) (node (node (lf 1417373) (lf 8264979109117012951084) (lf 1417373) (lf 1417373)) (node (lf 12249124504285802504266) (lf 1004411580500721714) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16175194319) (lf 9003002014245277368400) (lf 16175194319) (lf 16175194319)) (lf 123158389325864)) (node (node (lf 1279072873855819796) (lf 7896161322331974303790) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 134705007206611) (lf 90165859352584) (lf 134705007206611) (lf 134705007206611)) (lf 70926621122649) (lf 123158389522528)) (node (node (lf 8633913990596238000266) (lf 138551887888460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1008927827197329564) (lf 9002947938064399990804) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3375389) (lf 8265123215508996046876))) (node (node (node (lf 1597579) (lf 116556286296104) (lf 1597579) (lf 1597579)) (node (lf 11953868503918561476612) (lf 122610311200776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 62129454243881) (lf 882798991359115306) (lf 62129454243881) (lf 62129454243881)) (lf 3309929)) (node (node (lf 5570453523) (lf 1135001672419475500) (lf 5570453523) (lf 5570453523)) (node (lf 62128917192783) (lf 1004413780866187334) (lf 62128917192783) (lf 62128917192783)) (lf 132507192074449) (lf 95668450803758)) (node (node (lf 1826967) (lf 116561655005236) (lf 1826967) (lf 1826967)) (node (lf 47834326425623) (lf 909824986230177800) (lf 47834326425623) (lf 47834326425623)) (lf 16846250203) (lf 6420241642551826022428)) (node (node (lf 91277957943849737030778894) (lf 119860190183514) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 106390194929471084095537184) (lf 7674593222366639472676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3309867) (lf 963864884028997672))) (node (node (node (lf 13221798021) (lf 783720896652492844) (lf 13221798021) (lf 13221798021)) (node (lf 118210990497927) (lf 1004393987374891044) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1098976173398622258) (lf 16040960235) (lf 16040960235)) (lf 3506553)) (node (node (lf 14295474325) (lf 981879284820557868) (lf 14295474325) (lf 14295474325)) (node (lf 133605092925651) (lf 122609505861712) (lf 133605092925651) (lf 133605092925651)) (lf 16443662515) (lf 13087211574)) (node (node (lf 29139809902597) (lf 981901273039798324) (lf 29139809902597) (lf 29139809902597)) (node (lf 138003407790235) (lf 1044949469739221000) (lf 138003407790235) (lf 138003407790235)) (lf 1056891) (lf 783712105122873372)) (node (node (lf 92487031319405306755432466) (lf 981902372551442508) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925351) (lf 7305712384087305895972) (lf 1925351) (lf 1925351)) (lf 3359035) (lf 95665565057064))) (node (node (node (lf 145138219294724) (lf 927836086473228332) (lf 145138219294724) (lf 145138219294724)) (node (lf 99740291233316286277107722) (lf 1004413778718703654) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824868412175078228012) (lf 1098986069003272260) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 1008895937198424092)) (node (node (lf 6107144219) (lf 900822191732899886) (lf 6107144219) (lf 6107144219)) (node (lf 64327672045651) (lf 1062977070374420584) (lf 64327672045651) (lf 64327672045651)) (lf 139104664576213) (lf 131948912148515)) (node (node (lf 2751782949) (lf 1080981565829988406) (lf 2751782949) (lf 2751782949)) (node (lf 68725718605853) (lf 8707601874500905631764) (lf 68725718605853) (lf 68725718605853)) (lf 8657969249) (lf 1135017067730141212)) (node (node (lf 1531963) (lf 1008919574282502222) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 8707755005684329529380) (lf 7852630117) (lf 7852630117)) (lf 3162443) (lf 131948911968296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745384488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516151) (lf 1135039055815180400) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 9003074047650059616292) (lf 7047274535) (lf 7047274535)) (lf 3440993)) (node (node (lf 1171591) (lf 927851485944463404) (lf 1171591) (lf 1171591)) (node (lf 61028197556295) (lf 1004423675128807474) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 9003056058540317540434) (lf 16040714415) (lf 16040714415)) (lf 13087211560)) (node (node (lf 14832345237) (lf 8265105211006091182126) (lf 14832345237) (lf 14832345237)) (node (lf 134704470319253) (lf 1098968476816801800) (lf 134704470319253) (lf 134704470319253)) (lf 13872528070710259515480) (lf 774704900767809564)) (node (node (lf 7315234859) (lf 963886881912307796) (lf 7315234859) (lf 7315234859)) (node (lf 794719) (lf 9002956945263654748180) (lf 794719) (lf 794719)) (lf 3522845) (lf 8855446047466539712540))) (node (node (node (lf 1089541) (lf 1080981565829988392) (lf 1089541) (lf 1089541)) (node (lf 125908377215173) (lf 1004392886789505044) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 8560280135584721895466) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408241)) (node (node (lf 14161191059) (lf 7896161321232462676012) (lf 14161191059) (lf 14161191059)) (node (lf 15101206735) (lf 1004423676470984774) (lf 15101206735) (lf 15101206735)) (lf 132507124990160) (lf 1080959579020197934)) (node (node (lf 303139) (lf 138551887888436) (lf 303139) (lf 303139)) (node (lf 1108007568553951382) (lf 1098976173398310920) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020102025499227619436) (lf 900814493943431196)) (node (node (lf 130853629149326) (lf 131954818089072) (lf 130853629149326) (lf 130853629149326)) (node (lf 123709958095056) (lf 8560036937906308562980) (lf 123709958095056) (lf 123709958095056)) (lf 3309873) (lf 94566053412904))) (node (node (node (lf 4765048839) (lf 783720898263105580) (lf 4765048839) (lf 4765048839)) (node (lf 8486466157489704943750) (lf 1004411579561197604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 9003056040948131495986) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 5838921751) (lf 9298167914032467279916) (lf 5838921751) (lf 5838921751)) (node (lf 120410953375891) (lf 122609640079442) (lf 120410953375891) (lf 120410953375891)) (lf 16846315699) (lf 113263121031246)) (node (node (lf 88255274414894044026257412) (lf 1008923970718318644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9224371956933029609626) (lf 129749620555784) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950) (lf 981870486713958428)) (node (node (lf 1089973376418857106) (lf 1008926169741606988) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1990891) (lf 8560090981101837107236) (lf 1990891) (lf 1990891)) (lf 3522875) (lf 5100699688))) (node (node (node (lf 1269899) (lf 1080958476085526572) (lf 1269899) (lf 1269899)) (node (lf 1053955576127045770) (lf 1044957720237375526) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1135039063399416036) (lf 9003074065242245660740) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 94568939094056)) (node (node (lf 12550643867) (lf 927851486078681134) (lf 12550643867) (lf 12550643867)) (node (lf 64327135158293) (lf 747678904554258440) (lf 64327135158293) (lf 64327135158293)) (lf 134706416615636) (lf 1008919577168183374)) (node (node (lf 7046766631) (lf 963872580610654266) (lf 7046766631) (lf 7046766631)) (node (lf 68725987057741) (lf 7305712375291212873748) (lf 68725987057741) (lf 68725987057741)) (lf 3285391) (lf 981870486714155036)) (node (node (lf 11585104751532957909018) (lf 8265123246295321624660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852564517) (lf 8707773020082839044132) (lf 7852564517) (lf 7852564517)) (lf 3359055) (lf 1008908577555300392)))) (node (node (node (node (lf 1335429) (lf 954876376337989672) (lf 1335429) (lf 1335429)) (node (lf 614467) (lf 122606686879752) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863)) (lf 3162467)) (node (node (lf 11745222791) (lf 1008916279237279788) (lf 11745222791) (lf 11745222791)) (node (lf 131405666967751) (lf 1004413780731969604) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695761) (lf 1099005860212703320) (lf 62129722695761) (lf 62129722695761)) (lf 109964250415148)) (node (node (lf 221207) (lf 1008901982096457774) (lf 221207) (lf 221207)) (node (lf 134704470204565) (lf 1044926379994693640) (lf 134704470204565) (lf 134704470204565)) (lf 2056315) (lf 837755296490520604)) (node (node (lf 15906218155) (lf 116561655300180) (lf 15906218155) (lf 15906218155)) (node (lf 1843423) (lf 1098959680724205588) (lf 1843423) (lf 1843423)) (lf 3195173) (lf 783720896249823272))) (node (node (node (lf 2483200005) (lf 1080983764853276712) (lf 2483200005) (lf 2483200005)) (node (lf 954873085387358340) (lf 1004411578487455764) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131957033582820) (lf 8117459203021131530290) (lf 131957033582820) (lf 131957033582820)) (lf 3178869)) (node (node (lf 14161240211) (lf 954857687056285740) (lf 14161240211) (lf 14161240211)) (node (lf 16174948553) (lf 1004417079669555274) (lf 16174948553) (lf 16174948553)) (lf 7852679251) (lf 1135002774548742190)) (node (node (lf 1351843) (lf 119852807847988) (lf 1351843) (lf 1351843)) (node (lf 66526426882133) (lf 107758045659144) (lf 66526426882133) (lf 66526426882133)) (lf 16980599029) (lf 8043555121041219354652)) (node (node (lf 7583686697) (lf 981897974504865868) (lf 7583686697) (lf 7583686697)) (node (lf 942183) (lf 7231889378995314442276) (lf 942183) (lf 942183)) (lf 3391797) (lf 837765192095219752))) (node (node (node (lf 11208417415) (lf 8264925065921484406828) (lf 11208417415) (lf 11208417415)) (node (lf 128107132035269) (lf 1004423674189283364) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 936856480538820676) (lf 15772246187) (lf 15772246187)) (lf 3359103)) (node (node (lf 14429642899) (lf 109962840145966) (lf 14429642899) (lf 14429642899)) (node (lf 8929188018558074372242) (lf 1099000918718709842) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329415253) (lf 119860190797914)) (node (node (lf 1026915284114751620) (lf 119854821228596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332555817037) (lf 1062977062656868360) (lf 53332555817037) (lf 53332555817037)) (lf 2023663) (lf 109961632202780)) (node (node (lf 64324987297813) (lf 1080987063388209228) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990819) (lf 7748515306650433257508) (lf 1990819) (lf 1990819)) (lf 3195205) (lf 119852807651368))) (node (node (node (lf 13624270987) (lf 109962705944620) (lf 13624270987) (lf 13624270987)) (node (lf 51132727140427) (lf 1004411579963850794) (lf 51132727140427) (lf 51132727140427)) (node (lf 1135037413930598572) (lf 1062958370959065158) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 102265520603176)) (node (node (lf 14698373275) (lf 1008916279371497518) (lf 14698373275) (lf 14698373275)) (node (lf 64327403610181) (lf 747687700647411720) (lf 64327403610181) (lf 64327403610181)) (lf 8121147479) (lf 981902379597906006)) (node (node (lf 57727112224777) (lf 8855446063959214129210) (lf 57727112224777) (lf 57727112224777)) (node (lf 68725718491165) (lf 8707664924895688933396) (lf 68725718491165) (lf 68725718491165)) (lf 3293449) (lf 1134992876326453276)) (node (node (lf 12550758555) (lf 8855419057754612645974) (lf 12550758555) (lf 12550758555)) (node (lf 15638241477) (lf 8560226089090658467876) (lf 15638241477) (lf 15638241477)) (lf 3162451) (lf 113263120072744)))) (node (node (node (node (lf 1335431) (lf 963886874261880872) (lf 1335431) (lf 1335431)) (node (lf 1663171) (lf 122608834625544) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 8560280133385698639910) (lf 16577781959) (lf 16577781959)) (lf 3342691)) (node (node (lf 1704078) (lf 954857684640301100) (lf 1704078) (lf 1704078)) (node (lf 8781650092016033906830) (lf 1004423676336767044) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584161873) (lf 1080958479508570156)) (node (node (lf 1269911) (lf 131948911968308) (lf 1269911) (lf 1269911)) (node (lf 1098995421161226388) (lf 93464394285064) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615675) (lf 1008892084880736284)) (node (node (lf 1941677) (lf 1080981571735781462) (lf 1941677) (lf 1941677)) (node (lf 1843297) (lf 9003074038853966594068) (lf 1843297) (lf 1843297)) (lf 3326245) (lf 109962705862696))) (node (node (node (lf 1351813) (lf 1135030259721961512) (lf 1351813) (lf 1351813)) (node (lf 56630151012359) (lf 1004423673115541524) (lf 56630151012359) (lf 56630151012359)) (node (lf 1925227) (lf 945853784188928050) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 10182981046450943836164) (lf 963864886311043116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 50033618214931) (lf 1044957722653294666) (lf 50033618214931) (lf 50033618214931)) (lf 111830139851395719213236274) (lf 8053489699)) (node (node (lf 1351717) (lf 1008919572671742004) (lf 1351717) (lf 1351717)) (node (lf 1794139) (lf 936859778536783880) (lf 1794139) (lf 1794139)) (lf 16980549869) (lf 9297933718055750565916)) (node (node (lf 167133283991592) (lf 963886874261880908) (lf 167133283991592) (lf 167133283991592)) (node (lf 1925349) (lf 8117333094534983532580) (lf 1925349) (lf 1925349)) (lf 3424567) (lf 954858784151683112))) (node (node (node (lf 145136138895364) (lf 94561624293420) (lf 145136138895364) (lf 145136138895364)) (node (lf 127557309112516) (lf 1004396186532397094) (lf 127557309112516) (lf 127557309112516)) (node (lf 62129722466349) (lf 8560235113882099269700) (lf 62129722466349) (lf 62129722466349)) (lf 3539327)) (node (node (lf 1269787) (lf 95665565106222) (lf 1269787) (lf 1269787)) (node (lf 48933972369477) (lf 134155384815704) (lf 48933972369477) (lf 48933972369477)) (lf 68727329169461) (lf 138551888470140)) (node (node (lf 95668720124038) (lf 131949449314356) (lf 95668720124038) (lf 95668720124038)) (node (lf 68725718605909) (lf 7305649324896429572116) (lf 68725718605909) (lf 68725718605909)) (lf 8658067569) (lf 837755300651417628)) (node (node (lf 11437260579116744491030) (lf 138546787582028) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7315726437) (lf 8707745998485074772004) (lf 7315726437) (lf 7315726437)) (lf 3342661) (lf 138546787024936))) (node (node (node (lf 1286283) (lf 94566053494828) (lf 1286283) (lf 1286283)) (node (lf 59929625469003) (lf 1004423674591936554) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584210991) (lf 8707854105766852788298) (lf 7584210991) (lf 7584210991)) (lf 113260637044776)) (node (node (lf 10478164982626875818004) (lf 963865983540887598) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 51132995510293) (lf 891802890870751240) (lf 51132995510293) (lf 51132995510293)) (lf 16577880279) (lf 1080983768276009050)) (node (node (lf 96218878664843) (lf 119860189937740) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510733455517) (lf 8560172037099036901396) (lf 121510733455517) (lf 121510733455517)) (lf 3227925) (lf 8043735265026314502172)) (node (node (lf 1532061) (lf 1080981566367072342) (lf 1532061) (lf 1532061)) (node (lf 15906676901) (lf 1044925280483475492) (lf 15906676901) (lf 15906676901)) (lf 3342675) (lf 123158724870184))))) (node (node (node (node (node (lf 155653) (lf 116553870311464) (lf 155653) (lf 155653)) (node (lf 2072733) (lf 1080987063925211232) (lf 2072733) (lf 2072733)) (node (lf 1892455) (lf 9003001990056021557284) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 94568470102148) (lf 8855274919476792344620) (lf 94568470102148) (lf 94568470102148)) (node (lf 12249124504285802504260) (lf 1004413779524010034) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16175194287) (lf 990907372917162066) (lf 16175194287) (lf 16175194287)) (lf 131952334995496)) (node (node (lf 1286299) (lf 8265096203806836424750) (lf 1286299) (lf 1286299)) (node (lf 121510330785941) (lf 990882084149297160) (lf 121510330785941) (lf 121510330785941)) (lf 66528306077785) (lf 1135030262339436640)) (node (node (lf 8633913991695749628042) (lf 963883583377424462) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9298167940976811344028) (lf 945837291514511380) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3391773) (lf 8855419025868775440412))) (node (node (node (lf 1335443) (lf 1135023662652096552) (lf 1335443) (lf 1335443)) (node (lf 11953940561512599404548) (lf 127558314950664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642281) (lf 8707800044979138199594) (lf 66528037642281) (lf 66528037642281)) (lf 3342697)) (node (node (lf 10134659219) (lf 7822347323339725979692) (lf 10134659219) (lf 10134659219)) (node (lf 62128917192781) (lf 1004417079401119814) (lf 62128917192781) (lf 62128917192781)) (lf 132507057856721) (lf 837765199141748782)) (node (node (lf 1826959) (lf 117661166649396) (lf 1826959) (lf 1826959)) (node (lf 103367511432038939215151126) (lf 990889780730806280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16846119099) (lf 774704901304713244)) (node (node (lf 131403384971431) (lf 1080987069293920352) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471084095471648) (lf 7748380198661611896868) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3359023) (lf 981879282806915112))) (node (node (node (lf 1105927) (lf 783720896786710572) (lf 1105927) (lf 1105927)) (node (lf 118211393151111) (lf 1004396186398179364) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 8560280139982768406578) (lf 16846266603) (lf 16846266603)) (lf 3187075)) (node (node (lf 14295408773) (lf 9298140892434703007788) (lf 14295408773) (lf 14295408773)) (node (lf 133605361361107) (lf 1004423677142073424) (lf 133605361361107) (lf 133605361361107)) (lf 16577880275) (lf 109964250529850)) (node (node (lf 29140078338053) (lf 1008922871206674484) (lf 29140078338053) (lf 29140078338053)) (node (lf 9224371956933029675210) (lf 1062963868517138440) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1056887) (lf 109961632186396)) (node (node (lf 102266595197074) (lf 1008923970718318668) (lf 102266595197074) (lf 102266595197074)) (node (lf 1990887) (lf 7674647265562168016932) (lf 1990887) (lf 1990887)) (lf 3391803) (lf 1135002771930857512))) (node (node (node (lf 1138699) (lf 954857684640104492) (lf 1138699) (lf 1138699)) (node (lf 99740291233317385788735498) (lf 1004418176765280294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104396091627) (lf 9003002007648207601732) (lf 139104396091627) (lf 139104396091627)) (lf 1008892084880957468)) (node (node (lf 3959644179) (lf 8264979110216524578862) (lf 3959644179) (lf 3959644179)) (node (lf 51132995624981) (lf 1099005867393450088) (lf 51132995624981) (lf 51132995624981)) (lf 139104664461525) (lf 138546787221539)) (node (node (lf 22542605918217) (lf 1080987063388209206) (lf 22542605918217) (lf 22542605918217)) (node (lf 53332555767885) (lf 8707610881700160389140) (lf 53332555767885) (lf 53332555767885)) (lf 3162371) (lf 927827290380402716)) (node (node (lf 67623924949035) (lf 1080977168320561230) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693637) (lf 9002902910864219226148) (lf 7315693637) (lf 7315693637)) (lf 3195211) (lf 8053506088)))) (node (node (node (node (lf 1106053) (lf 131948912148520) (lf 1106053) (lf 1106053)) (node (lf 516143) (lf 14965997631) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 7453286337776762372134) (lf 6912794663) (lf 6912794663)) (lf 3473761)) (node (node (lf 1433743) (lf 954873083708735532) (lf 1433743) (lf 1433743)) (node (lf 100949364644900102929465358) (lf 1044957721042681906) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 1044956066809086040) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 138549404860456)) (node (node (lf 1810589) (lf 8855401021365870575662) (lf 1810589) (lf 1810589)) (node (lf 134705007206597) (lf 801731996492808200) (lf 134705007206597) (lf 134705007206597)) (lf 13872496543863466164312) (lf 783712100156768284)) (node (node (lf 59926403964965) (lf 981901280421822548) (lf 59926403964965) (lf 59926403964965)) (node (lf 778331) (lf 990873288056700948) (lf 778331) (lf 778331)) (lf 3359007) (lf 1008892086491807772))) (node (node (node (lf 1409359877) (lf 117655797940264) (lf 1409359877) (lf 1409359877)) (node (lf 117111478853765) (lf 1004393986301149204) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196226605860028456) (lf 9003001993354556440618) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3457393)) (node (node (lf 12013723795) (lf 8043735273822407524396) (lf 12013723795) (lf 12013723795)) (node (lf 16174948559) (lf 1044957722384859206) (lf 16174948559) (lf 16174948559)) (lf 132507124957392) (lf 1080971124630487086)) (node (node (lf 319523) (lf 113254932774964) (lf 319523) (lf 319523)) (node (lf 1108007568553853078) (lf 909834881834975240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14020102025499227619420) (lf 774704902915325980)) (node (node (lf 130853629116558) (lf 1135039060915486832) (lf 130853629116558) (lf 130853629116558)) (node (lf 15101313232) (lf 8707610890496253411364) (lf 15101313232) (lf 15101313232)) (lf 3326257) (lf 1135001672419213352))) (node (node (node (lf 79187223900077411688054791) (lf 7600842279266732589100) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 114912455614661) (lf 1004413778584485924) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040943787) (lf 9003074055346641010738) (lf 16040943787) (lf 16040943787)) (lf 3416479)) (node (node (lf 1237139) (lf 1080958476622889004) (lf 1237139) (lf 1237139)) (node (lf 133605092909203) (lf 1004423677276291154) (lf 133605092909203) (lf 133605092909203)) (lf 16309182643) (lf 116561655652436)) (node (node (lf 94569074278532) (lf 1080981565829988404) (lf 94569074278532) (lf 94569074278532)) (node (lf 9224371956382669815962) (lf 1044956066809085960) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056439) (lf 1008892084880834588)) (node (node (lf 29140480991253) (lf 1080983764853276748) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925315) (lf 8707664933691781955620) (lf 1925315) (lf 1925315)) (lf 3350935) (lf 113254932578344))) (node (node (node (lf 1400971) (lf 94566053478444) (lf 1400971) (lf 1400971)) (node (lf 1053962173196812426) (lf 1062972118746890278) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9298240007368016167084) (lf 8707773038774536716358) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 95668450738216)) (node (node (lf 14698127515) (lf 954873083842953262) (lf 14698127515) (lf 14698127515)) (node (lf 51133264076869) (lf 801722100888010760) (lf 51133264076869) (lf 51133264076869)) (lf 1135041812513980628) (lf 963886881576763476)) (node (node (lf 57727112241161) (lf 981886979388571706) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332555702301) (lf 7674647256766074994708) (lf 53332555702301) (lf 53332555702301)) (lf 3457287) (lf 1008892084881031196)) (node (node (lf 11585104751532957843482) (lf 981901275053113428) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6778560549) (lf 9002920925262728740900) (lf 6778560549) (lf 6778560549)) (lf 3408207) (lf 1080966172666970152)))) (node (node (node (node (lf 1597573) (lf 1008919572671741992) (lf 1597573) (lf 1597573)) (node (lf 680003) (lf 122606955347976) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 990883183661350950) (lf 15638257831) (lf 15638257831)) (lf 3195235)) (node (node (lf 13892706439) (lf 1080973873275338796) (lf 13892706439) (lf 13892706439)) (node (lf 8191291231262545068174) (lf 1004417079266902084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194665) (lf 9003056064037875679324) (lf 7584194665) (lf 7584194665)) (lf 954857689941966892)) (node (node (lf 221199) (lf 9298167915131978907694) (lf 221199) (lf 221199)) (node (lf 1098999269653364932) (lf 1062940778772611080) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8389615731) (lf 109961632088092)) (node (node (lf 15906218155) (lf 1135023667752697940) (lf 15906218155) (lf 15906218155)) (node (lf 1827035) (lf 8707854076080038838292) (lf 1827035) (lf 1827035)) (lf 3227941) (lf 94561490010152))) (node (node (node (lf 4630683653) (lf 119854821228584) (lf 4630683653) (lf 4630683653)) (node (lf 1026930679425286276) (lf 1004413777510744084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 9002902918560800620594) (lf 128108541542600) (lf 128108541542600)) (lf 3277173)) (node (node (lf 14161436819) (lf 9298113870836938735660) (lf 14161436819) (lf 14161436819)) (node (lf 16175079633) (lf 1004418179181199434) (lf 16175079633) (lf 16175079633)) (lf 7852679219) (lf 13423370292)) (node (node (lf 1368227) (lf 123151745384500) (lf 1368227) (lf 1368227)) (node (lf 66526963769431) (lf 990899676335603720) (lf 66526963769431) (lf 66526963769431)) (lf 16980599021) (lf 8264916049926136627228)) (node (node (lf 7583670313) (lf 1008919572671742028) (lf 7583670313) (lf 7583670313)) (node (lf 843843) (lf 7305676355290286866468) (lf 843843) (lf 843843)) (lf 3424565) (lf 109962840096808))) (node (node (node (lf 13355901063) (lf 8855220876281263800364) (lf 13355901063) (lf 13355901063)) (node (lf 114362699792580) (lf 1044957720103157796) (lf 114362699792580) (lf 114362699792580)) (node (lf 1941613) (lf 9002947964452679057476) (lf 1941613) (lf 1941613)) (lf 3383707)) (node (node (lf 14429642887) (lf 963865983540690990) (lf 14429642887) (lf 14429642887)) (node (lf 8929206034056095482002) (lf 122610311200856) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727597867093) (lf 123158725681248)) (node (node (lf 1368103) (lf 1080987063388209204) (lf 1368103) (lf 1368103)) (node (lf 68725987057755) (lf 1099005860212703240) (lf 68725987057755) (lf 68725987057755)) (lf 1958111) (lf 85767007682588)) (node (node (lf 1387137825643986964) (lf 123153356161100) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1597603) (lf 882795692824231972) (lf 1597603) (lf 1597603)) (lf 3227973) (lf 123151745187880))) (node (node (node (lf 11476885643) (lf 954857684640120876) (lf 11476885643) (lf 11476885643)) (node (lf 59928820162635) (lf 1004413778987139114) (lf 59928820162635) (lf 59928820162635)) (node (lf 1135039063399366828) (lf 9003002008747719229510) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 13423108136)) (node (node (lf 8043618171440365453450) (lf 1080973873409556526) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 48933972254741) (lf 765702099425329160) (lf 48933972254741) (lf 48933972254741)) (lf 8121147447) (lf 1008923977362178134)) (node (node (lf 7046766601) (lf 9298167921729048674362) (lf 7046766601) (lf 7046766601)) (node (lf 123709890978005) (lf 7748515297854340235284) (lf 123709890978005) (lf 123709890978005)) (lf 3326217) (lf 7896134290838605381660)) (node (node (lf 16845856939) (lf 981902374564741206) (lf 16845856939) (lf 16845856939)) (node (lf 15638241445) (lf 8707800041680603316260) (lf 15638241445) (lf 15638241445)) (lf 3227987) (lf 116561655005224)))) (node (node (node (node (lf 1597575) (lf 981901273039798312) (lf 1597575) (lf 1597575)) (node (lf 1728707) (lf 122609103093768) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 9003001991155533185062) (lf 16577781927) (lf 16577781927)) (lf 3178857)) (node (node (lf 1204243) (lf 981879282807177260) (lf 1204243) (lf 1204243)) (node (lf 1712209) (lf 1044957722250641476) (lf 1712209) (lf 1712209)) (lf 111225898279995991999184976) (lf 94568939716652)) (node (node (lf 1269903) (lf 8053506100) (lf 1269903) (lf 1269903)) (node (lf 9003002017000365523092) (lf 1062942977795899400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8255135803) (lf 1080949679992406044)) (node (node (lf 1433647) (lf 117661166927958) (lf 1433647) (lf 1433647)) (node (lf 53332555800657) (lf 6272640672762163413028) (lf 53332555800657) (lf 53332555800657)) (lf 3162407) (lf 94563100622888))) (node (node (node (lf 1613957) (lf 131949449314344) (lf 1613957) (lf 1613957)) (node (lf 12027736546106338197510) (lf 1044957719029415956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742795) (lf 990889780731117618) (lf 7315742795) (lf 7315742795)) (lf 3408249)) (node (node (lf 10182981059645083369476) (lf 9298122878036193493036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102158438002440724053245970) (lf 1062972121162809418) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16577896691) (lf 10939727924)) (node (node (lf 29140078370853) (lf 1080977167783411764) (lf 29140078370853) (lf 29140078370853)) (node (lf 51133398278219) (lf 111056580591624) (lf 51133398278219) (lf 51133398278219)) (lf 16980549853) (lf 900815593455075356)) (node (node (lf 1466419) (lf 981901273039798348) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 8560054952304818077732) (lf 1990885) (lf 1990885)) (lf 3473719) (lf 963865983540641832))) (node (node (node (lf 1188972292462395396) (lf 837764092583641132) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 50033081294923) (lf 1004400584578973734) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 9002956971651933814852) (lf 68726792233005) (lf 68726792233005)) (lf 89620666974236)) (node (node (lf 1946378259) (lf 109962840162350) (lf 1946378259) (lf 1946378259)) (node (lf 64327403610195) (lf 1044957723861254236) (lf 64327403610195) (lf 64327403610195)) (lf 112434676557187077582389332) (lf 113260637044812)) (node (node (lf 126455515504802) (lf 1135039055815114804) (lf 126455515504802) (lf 126455515504802)) (node (lf 51133398294557) (lf 7674584206371291693076) (lf 51133398294557) (lf 51133398294557)) (lf 8658067553) (lf 963880281889751068)) (node (node (lf 11437512784544503578662) (lf 8043744299713359953998) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7852597349) (lf 9002893903664964468772) (lf 7852597349) (lf 7852597349)) (lf 3162439) (lf 13422215208))) (node (node (node (lf 1417355) (lf 1135001672419295276) (lf 1417355) (lf 1417355)) (node (lf 51132727140421) (lf 1044957720505810986) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 8117513262709334491216) (lf 7449731119) (lf 7449731119)) (lf 117658683621416)) (node (node (lf 10478164982626875818004) (lf 1008901980485681198) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 64327672045589) (lf 909817289648668680) (lf 64327672045589) (lf 64327672045589)) (lf 16577781975) (lf 119859854639194)) (node (node (lf 6862972516324592599178) (lf 123158724870220) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 139103322218709) (lf 9002893894868871446548) (lf 139103322218709) (lf 139103322218709)) (lf 3277077) (lf 8265096193911231774748)) (node (node (lf 2072763) (lf 9298239994716249522262) (lf 2072763) (lf 2072763)) (node (lf 16443547845) (lf 1062939679261392932) (lf 16443547845) (lf 16443547845)) (lf 3424599) (lf 131954818023464))))) (node (node (node (node (node (lf 90119) (lf 117653516156968) (lf 90119) (lf 90119)) (node (lf 138550948757660) (lf 9298240000213807661152) (lf 138550948757660) (lf 138550948757660)) (node (lf 7449944167) (lf 8707908128071660404772) (lf 7449944167) (lf 7449944167)) (lf 3375457)) (node (node (lf 5301985295) (lf 837764096744439852) (lf 5301985295) (lf 5301985295)) (node (lf 44535523139655) (lf 1004418177570586674) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1098993765584666706) (lf 16040943791) (lf 16040943791)) (lf 131954482479144)) (node (node (lf 1286293) (lf 8855392014166615818286) (lf 1286293) (lf 1286293)) (node (lf 134704470319301) (lf 1044925280483049480) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955258445950943320) (lf 131952335061104)) (node (node (lf 1417261) (lf 1008919579651211342) (lf 1417261) (lf 1417261)) (node (lf 1135030266232520860) (lf 8117513229723985657876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3440925) (lf 981870488727535644))) (node (node (node (lf 1597587) (lf 981902372551442472) (lf 1597587) (lf 1597587)) (node (lf 11953940565910645915652) (lf 129757338238984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 1062942977796276266) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3244397)) (node (node (lf 10403094675) (lf 8265069181109560524844) (lf 10403094675) (lf 10403094675)) (node (lf 1513271052884099148) (lf 1004418178912763974) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 1085498367919587536) (lf 109964250431534)) (node (node (lf 122056126677134) (lf 123158724870196) (lf 122056126677134) (lf 122056126677134)) (node (lf 1108007568553951430) (lf 1044932977064558600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2072701) (lf 774704901438930972)) (node (node (lf 131403384938639) (lf 123158725066848) (lf 131403384938639) (lf 131403384938639)) (node (lf 106390194929471083827036192) (lf 747687704002871332) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3211569) (lf 1008900880973791272))) (node (node (node (lf 2617319431) (lf 6862972516317008347180) (lf 2617319431) (lf 2617319431)) (node (lf 8486466157489772093634) (lf 1004400584444756004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 8707854092572713254962) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 954848892909928580) (lf 8855446056262632734764) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 120410819158163) (lf 1044957723055947856) (lf 120410819158163) (lf 120410819158163)) (lf 16577880243) (lf 963877535123947578)) (node (node (lf 88255274378863047984037892) (lf 116556286296116) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8191345281055680184474) (lf 120952453791752) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007735) (lf 85767007666204)) (node (node (lf 133053390676130) (lf 1080981565829988428) (lf 133053390676130) (lf 133053390676130)) (node (lf 1892547) (lf 801730899531415588) (lf 1892547) (lf 1892547)) (lf 3440955) (lf 102258474123304))) (node (node (node (lf 5033517067) (lf 981879282806980652) (lf 5033517067) (lf 5033517067)) (node (lf 1053962173398212802) (lf 122606687289382) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104396091621) (lf 8707908145663846449220) (lf 139104396091621) (lf 139104396091621)) (lf 1080953531236483100)) (node (node (lf 3959644171) (lf 8855274920576303972398) (lf 3959644171) (lf 3959644171)) (node (lf 64327135158341) (lf 1099008066416705644) (lf 64327135158341) (lf 64327135158341)) (lf 138554908754148) (lf 138551552344140)) (node (node (lf 57727112241189) (lf 1135030259721961526) (lf 57727112241189) (lf 57727112241189)) (node (lf 68725987057749) (lf 8707628896098669903892) (lf 68725987057749) (lf 68725987057749)) (lf 3187075) (lf 954848888547278876)) (node (node (lf 11584834533905444192282) (lf 1135020364117508174) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315693605) (lf 8117477209723059650596) (lf 7315693605) (lf 7315693605)) (lf 3244363) (lf 109963645501480)))) (node (node (node (node (lf 1138821) (lf 8053686312) (lf 1138821) (lf 1138821)) (node (lf 565315) (lf 122605478772744) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 8707664934791293583398) (lf 16040927463) (lf 16040927463)) (lf 3490145)) (node (node (lf 1695887) (lf 963880282963492908) (lf 1695887) (lf 1695887)) (node (lf 100949364644900102929432590) (lf 1099000916571226162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 1062970465587003480) (lf 1974385) (lf 1974385)) (lf 783720904101576748)) (node (node (lf 270363) (lf 9298122879135705120814) (lf 270363) (lf 270363)) (node (lf 121510330671253) (lf 91265370996744) (lf 121510330671253) (lf 121510330671253)) (lf 13872528070710259417176) (lf 85765396955164)) (node (node (lf 7315234853) (lf 1008922878186094676) (lf 7315234853) (lf 7315234853)) (node (lf 778327) (lf 1044916484390453268) (lf 778327) (lf 778327)) (lf 3490079) (lf 9298167905236374257692))) (node (node (node (lf 2483101701) (lf 1135024762163740712) (lf 2483101701) (lf 2483101701)) (node (lf 125907571875973) (lf 1004400583371014164) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 9003074050948594499626) (lf 132506789404873) (lf 132506789404873)) (lf 3482023)) (node (node (lf 14161207443) (lf 8265096202707324796972) (lf 14161207443) (lf 14161207443)) (node (lf 132506252353737) (lf 1062972120894373958) (lf 132506252353737) (lf 132506252353737)) (lf 132506990739664) (lf 95668451344430)) (node (node (lf 352291) (lf 116553870311476) (lf 352291) (lf 352291)) (node (lf 9076798001593970114710) (lf 936856480001851400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025499227553884) (lf 7600833263271384809500)) (node (node (lf 3154485289) (lf 138551887888504) (lf 3154485289) (lf 3154485289)) (node (lf 843877) (lf 9002758795676143108132) (lf 843877) (lf 843877)) (lf 3162419) (lf 95661001654312))) (node (node (node (lf 11208351879) (lf 7822203208151649861676) (lf 11208351879) (lf 11208351879)) (node (lf 128106595147973) (lf 1004418176631062564) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 891820484265033796) (lf 16846250187) (lf 16846250187)) (lf 3506557)) (node (node (lf 1237127) (lf 9298239971626505338924) (lf 1237127) (lf 1237127)) (node (lf 8929206034056162730178) (lf 1044957723190165586) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9224480056519836713138) (lf 116561655914580)) (node (node (lf 125355869642914) (lf 117655797940276) (lf 125355869642914) (lf 125355869642914)) (node (lf 1810525) (lf 1062970465587003400) (lf 1810525) (lf 1810525)) (lf 2056431) (lf 1080949679992504348)) (node (node (lf 64324987412517) (lf 119854821228620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925283) (lf 9002812838871671652388) (lf 1925283) (lf 1925283)) (lf 3547567) (lf 116553870114856))) (node (node (node (lf 1663115) (lf 1135001672419278892) (lf 1663115) (lf 1663115)) (node (lf 8634058124478159274122) (lf 1099000915765919782) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152620) (lf 8117504250012521594950) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 107214061027368)) (node (node (lf 14698111123) (lf 963880283097710638) (lf 14698111123) (lf 14698111123)) (node (lf 64327672078421) (lf 1062930883167813640) (lf 64327672078421) (lf 64327672078421)) (lf 138554908639444) (lf 1008922877850550356)) (node (node (lf 2751766537) (lf 1008908577555447866) (lf 2751766537) (lf 2751766537)) (node (lf 68725987057693) (lf 801722103438393364) (lf 68725987057693) (lf 68725987057693)) (lf 3178761) (lf 1080949679992700956)) (node (node (lf 12550824107) (lf 9298140914424935563348) (lf 12550824107) (lf 12550824107)) (node (lf 15906709733) (lf 7748569349845961801764) (lf 15906709733) (lf 15906709733)) (lf 3490127) (lf 102262634922024)))) (node (node (node (node (lf 1138823) (lf 1080977167783411752) (lf 1138823) (lf 1138823)) (node (lf 1614019) (lf 122607492284424) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1044926379995103270) (lf 16040911047) (lf 16040911047)) (lf 3228003)) (node (node (lf 13892968591) (lf 109962706485292) (lf 13892968591) (lf 13892968591)) (node (lf 8781650092566125297806) (lf 1004418178778546244) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584194641) (lf 9003074078436385194076) (lf 7584194641) (lf 7584194641)) (lf 954870334929666092)) (node (node (lf 778267) (lf 1080959576134516782) (lf 778267) (lf 778267)) (node (lf 990909030104334484) (lf 1098969576328445960) (lf 990909030104334484) (lf 990909030104334484)) (lf 8389615723) (lf 85767007567900)) (node (node (lf 1417381) (lf 981902379933450326) (lf 1417381) (lf 1417381)) (node (lf 1827031) (lf 8707908119275567382548) (lf 1827031) (lf 1827031)) (lf 3260709) (lf 94561624227880))) (node (node (node (lf 4630814725) (lf 1080987063388209192) (lf 4630814725) (lf 4630814725)) (node (lf 1026937276495052932) (lf 1004418175557320724) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957033582792) (lf 936846584934170674) (lf 131957033582792) (lf 131957033582792)) (lf 3309941)) (node (node (lf 1220629) (lf 8265105209906579554348) (lf 1220629) (lf 1220629)) (node (lf 1080987069898670280) (lf 122609103208522) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 8255332403) (lf 117658683621428)) (node (node (lf 1400995) (lf 131948912148532) (lf 1400995) (lf 1400995)) (node (lf 66526963769429) (lf 1062957271447273480) (lf 66526963769429) (lf 66526963769429)) (lf 16980599005) (lf 8855211860285916020764)) (node (node (lf 167128854790184) (lf 1080977167783411788) (lf 167128854790184) (lf 167128854790184)) (node (lf 106994141370981130044981282) (lf 7674611236765148987428) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359031) (lf 95662612267048))) (node (node (node (lf 13356032135) (lf 783720901215895596) (lf 13356032135) (lf 13356032135)) (node (lf 127556839325892) (lf 1062972118612672548) (lf 127556839325892) (lf 127556839325892)) (node (lf 68727060930637) (lf 945863679793578052) (lf 68727060930637) (lf 68727060930637)) (lf 3408255)) (node (node (lf 1237141) (lf 1008901980485484590) (lf 1237141) (lf 1237141)) (node (lf 1744981) (lf 127558314950744) (lf 1744981) (lf 1744981)) (lf 68727597867061) (lf 131954818703472)) (node (node (lf 30239724216359) (lf 123153356161076) (lf 30239724216359) (lf 30239724216359)) (node (lf 53332555816989) (lf 1099008059235991560) (lf 53332555816989) (lf 53332555816989)) (lf 137455464202462) (lf 900822190524940316)) (node (node (lf 1387172460461703204) (lf 1135030259721961548) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 8929278100447367282850) (lf 8117450188125295378468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741) (lf 131948911951912))) (node (node (node (lf 13624369291) (lf 1008900880973873196) (lf 13624369291) (lf 13624369291)) (node (lf 51132458688581) (lf 1004418177033715754) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 8117504252211544850506) (lf 1957999) (lf 1957999)) (lf 13423370280)) (node (node (lf 1286173) (lf 109962840703022) (lf 1286173) (lf 1286173)) (node (lf 64327403610133) (lf 801730896981164040) (lf 64327403610133) (lf 64327403610133)) (lf 7986896951) (lf 117660831383638)) (node (node (lf 32438747504683) (lf 113263120072780) (lf 32438747504683) (lf 32438747504683)) (node (lf 139103322218715) (lf 882786896731209748) (lf 139103322218715) (lf 139103322218715)) (lf 3178773) (lf 8265069172313467502620)) (node (node (lf 1126002723126591642) (lf 9298140915524447191126) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443613413) (lf 9002947946860493013028) (lf 16443613413) (lf 16443613413)) (lf 3277139) (lf 117661166649384)))) (node (node (node (node (lf 1204363) (lf 1008922871206674472) (lf 1204363) (lf 1204363)) (node (lf 1613893) (lf 122609640030216) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 8117369126630537445418) (lf 15503777959) (lf 15503777959)) (lf 3211625)) (node (node (lf 3422724115) (lf 1008900880974053420) (lf 3422724115) (lf 3422724115)) (node (lf 53331750412365) (lf 1062972120760156228) (lf 53331750412365) (lf 53331750412365)) (lf 132507192107241) (lf 107213927415852)) (node (node (lf 1826971) (lf 1008908577555300404) (lf 1826971) (lf 1826971)) (node (lf 1098999269653250196) (lf 1098971775351734280) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16980599003) (lf 85769960357916)) (node (node (lf 3154468903) (lf 1008926176720978010) (lf 3154468903) (lf 3154468903)) (node (lf 106390194929471084095537232) (lf 6567788577942053109796) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3309863) (lf 927836086473162792))) (node (node (node (lf 11074183301) (lf 1135039055815114792) (lf 11074183301) (lf 11074183301)) (node (lf 12027736550504384708614) (lf 1062972117538930708) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742763) (lf 1044932977064869938) (lf 7315742763) (lf 7315742763)) (lf 3424633)) (node (node (lf 83418980840616371454885892) (lf 8265123224305089069100) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102158438020455122562727954) (lf 1099000918181838922) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846332147) (lf 8053612596)) (node (node (lf 24741763391493) (lf 113257751363636) (lf 24741763391493) (lf 24741763391493)) (node (lf 104576584825608357357895706) (lf 1062960569982205960) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980484317) (lf 783712102170083356)) (node (node (lf 32439284441139) (lf 1008922871206674508) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876163) (lf 8707628904894762926116) (lf 1876163) (lf 1876163)) (lf 3506487) (lf 1008901980485435432))) (node (node (node (lf 1188972292462395396) (lf 109962705928236) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 43435877294091) (lf 1004410480183771174) (lf 43435877294091) (lf 43435877294091)) (node (lf 110016824881924623630630988) (lf 990899676335767620) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 109964250284060)) (node (node (lf 1946378251) (lf 1008901980485500974) (lf 1946378251) (lf 1946378251)) (node (lf 48933972369429) (lf 1062972122370768988) (lf 48933972369429) (lf 48933972369429)) (lf 112434528969722038816768052) (lf 117660831105100)) (node (node (lf 1035923583015338118) (lf 138546787582004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 68725718605901) (lf 738671708655091732) (lf 68725718605901) (lf 68725718605901)) (lf 8658034801) (lf 1008916278163537948)) (node (node (lf 11437512784544503578646) (lf 8265105228598277226574) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7047258181) (lf 7674737337554715590692) (lf 7047258181) (lf 7047258181)) (lf 3260743) (lf 117653515976744))) (node (node (node (lf 1286277) (lf 900822191598682156) (lf 1286277) (lf 1286277)) (node (lf 59929625501773) (lf 1099000916034355242) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194347) (lf 990906273405534288) (lf 16175194347) (lf 16175194347)) (lf 119857706909736)) (node (node (lf 1279072873855819802) (lf 1080959575597350958) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 64327135043605) (lf 936838887815544840) (lf 64327135043605) (lf 64327135043605)) (lf 135805928259798) (lf 1080987066810892384)) (node (node (lf 8633913991695816810658) (lf 131954818023500) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 123709890928797) (lf 9002902902068126203924) (lf 123709890928797) (lf 123709890928797)) (lf 3293461) (lf 8043744272225569259548)) (node (node (lf 16980074669) (lf 1008926171352268890) (lf 16980074669) (lf 16980074669)) (node (lf 16443547813) (lf 1098968476817227812) (lf 16443547813) (lf 16443547813)) (lf 3211609) (lf 13422755880))))))
set_option maxRecDepth 524288 in
private def p19076 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e40e341cb8272072a0c2c1370309092e10c824a8493086412442478432091a135c21b04d509b610d826c864f0e5c1934329872e0ca21a6c39506990d261ca8348868f0e541a3434b872a0d2a1d5c393075532f610c8d4899630fec6984cad843a34a21eac3d51a5d2f3e09c8ce2974300f46584651826a32f22c5c041195905ee3ec817b09ef0804269cafb10d905ee4af84b10d7a1f6448e817b09d2251c2698afb10da07e449081c703822f3a0bdc95f123a12c436086bd0fb213dc05b80d9019a07242c580cf0242048c31b8ba102b605841168d27194e07d40bd82068b172bec5cf886d038207e449044f78ea2247427b8cd512ad13de27b820b0a2a15741b78129020616142c5864d0b9e16e432881dd096a14b25d2c1af036a256c46d848509592c0604d804f02bd0ea649483a910da1f6457dc1af036a35521d4cd610752020436086bd01b201f4653463782b6058420c81aa875308043a881f91242038435e87d91252257c06b8637174e29445818b3b02ea2fec20a8161001a005c00c804f1ac6049c07a8afb07522fe257dc0b7069e0c3c1ba825512ae0a742ae894f825233d231bc0d704021d4435e892912be18dc5798b3b174a253c1828953001a01045d0494f95f628441948b010642253a5d2ca1107522c124a9c4e9128e031c58580ab05ba2c0231bc6bd125218dc0068041018a13a44a98ba19676058420a82568c6f066c100875112be18dc5218bad174a2e845d483a9875235625d0c311061e254e5d08bae8c6f1f640ba80b704021d444948d630c6e35341b1836f12a6255c1ca83a89a9b08043a881f9124203846008a531a3a0ea44ab855d025233d414e8ca28c6f030459d86c10d7a24a4188830f04ae105468e8d4d032235945ed8637181535960d584851272115c4ad4d6396761b0435e80c7003205841dc8415046e095a5d0c63717412e964af84e9128e2ebc29482dd17522e9408580ab018d358635e81970299357e1f884331abb0f142734d5b81a203622ddc6410b7535661b789568c6f0bcc31b4d57890a12a26aac95b11b602346a9c2b3013518de01884df044e176431b4d51813e34326a7c57f0c6d35360278d4702bd352e1fc823688cb119423383d6834f155c0d381269a93015c20f824a9a8f024c0488028844f083c1134b8586fa0ea25bbcb7705ba0bdc1798b7496ef2e1417582e716ed2e165c282ff18ad35160468cc489fb034427e4c5b85fe0bac62d4d4381e23506044812681f7158419b83691a6e04a407d43a787160e9a69fc337066620a269ec415086934ee240847f07ad141e09483690716158468485071a73182c31fc6410c7d34de1c5812906d20e8a69ac415086534ce5be8c6305be3172686c20f006a02f4686822689fb0e5c27e8241065934c601d8199195534be1e3801d02c134b61c983a89a57010c11b4d29872a0e5c1674d27883a10642ab42d3843a02ac1694d25843a0b4a691c40900923486215805f1a3f188c2b9c6050ae5347609a841502b9346e2ac84d70a5934661ef842a875b122424383d68447083c11142af855e0eb268bc25b04ae0a4c1254d1587be089a5a9cb1502d62d4a689c0d10655344608d80d882a704cc0cb815284530f9411445d98c0a17622bfc6050afd053601d814c82a700ec0a94d0f87ee14ec2734d0d8bb616062e685809677107c59d4d0b817203f2684c3370745341e1fa83ef17b534162d785769a0708641cc8397049505e603381788b5f19142d74d019a02116422d89d69a03227c22b88ca82a304cc01f815098d734041f583e718d534065ed83e317b902d605a82d483bf082c0ef4cff8062089467ec05b19f715c42e94cf9807632aa67bc06f04d1169632a85a499eb0e2c1d280fb81f633ce3048cf18c9a1612651c08d0135057e09a815e968b01bc1354b3b826a328a597cb2f168a09e459d4cef87e210ca676c21901360144047824a99d701bc1364ce98a420b141a4460f8c22183a673c51d01d207aa1bfc39306fe0ea2672c0410469338e26680b5039102fe0e882ff013e02fa670c3e10291012e206804b047d337e0b28cdd828e336e02e8cd98b2615c6323857099af12142554cd5856232fa669c173028d15f60b88189028d15ae2eb856b0afa02ea668c22508c61754313c6390c4d178e2f186450ba1333e1f4803505fe08a224fc49f0aad333617580a1017d163609481190746163432a86069997165c314857c9993165c2b5857d0179331e01e8234998b12140d64cc38b6e195431d4cc18a3e0d220a7c3f5029d32fe1c983ac814f086c0534cbd882a014c0b04cbb81ae049a053c45300f209aa052c0a7014a049a65cc133029932de1cc848b0535328609c8ca0852f0e6414b45dd8c8a178a2b3c5670bb932d60998150995b085c65645a18c8a168230fc0d1024d17de2b585f68ad315a430f4cb187e632c2659c401195532c610b8253046932be1f883f317b932b61fe8313046d1676322859c995704cc0a9447581a60354014447188ea0eec2384ca9872a023c0458029058e0d241a3844f04d5329e06780cd0051329625583ef0959328e02b816089df02a40e444e989de0ef42744ca18152130c0e441478256051a4c3c2a50542261a64fc04f00a6049a4ffc9ff066e0ccc4f849ff93fe0cc44fa4c9d807a08da64dc039018d2e1e16d82ed170d) (ReplayFast.packedGroup 6 0x314014495f85820caa490c92101de0712490cbcf1242071a4abc451030524fe09482a50b9924e649c878d06e6275249cc36f06d61dc2490c4cb069124760df8ce68fb3032c3ec48db81520712436c1c10a591f661c7820909f206fc0ef87518b82152a1d4c55d07511afe27c81de8b0b0dbc2c246138ad2184a32cc0970cb11af603d807f194d1aee01e8d2a8caf047404d461f851e089a300c0d1065917b630085ec851b097423e828c898f131c2ab403f807e32aa30bc42b0bd315a42c945cd86de15741d241ed81c2146c0f64549872e187a28bc5ef0c2d14561608d1289a700f4119433f835206b42438182851f166c2ed42858a3a097419f4283810e0a3a132c525069908ee0cd84ae82f7020403e80288283022c04d40df88ae156c1b980e30a32097429785cd067d037606e893901be08143a840df91b6255c1b6812901be03740bd820303fa21b449080e101fe160c67885c30c120e942a1818903d904fe09080d881bf236c4ab8939053a24fa06ec91d01ba1af4100886d0fb22bec26940dd8d761afc46d895712be33443a881290aba0dbc1d2817b0cae21b43ec8141027e24e42ae812906de0e9430486290bd233c430385eb08ba2e9414280ff02060a0c29885490a2e146428a811501ba037c17f84df0c6617742c7800b04ca08ec1474cd1923a236c4ab8939127f0a7c49f8ca9811e026a5d2c55d06d611741d4c3a90749247614e817b11b6255c4af855d12720dac48e820103f621b44908189031e146c297864f0c92183c2e183a5021e07b248ec8db12ae257c1b587d902f6058c2ae875102520e9430586090cae16ec678862910da063c07f852f0226151c0f0891c91b732fc15a86bc89a71f6426981af174a34f446d848519492e16076834a8b9b173432749298a760c7a35ec6bd1251256e09483a48d7b24e44ad817b0fb233544ab8b850d7a257a5c2c2a50ac6115c1b58b85074a04a43a88201036a21b25c2c6090c1a18a4316852f0a9205c424e4af9811a06aa4a9c4e50a81196e67980fe8c9702dc06c4469811a196a0bdc92902f61f6435e864b12b60acc234886d035e328c46d494781fe33cc1d2464b8d7a256c1598cd70406192c46d46c18a3e0d2a35ec1b5040621b232dc4850355196624581aa8caf182467881f91242195607080fe8ca7065c0a6423187e608c2326c5f70bad192e0d7886c89ef030c06c43a98a5e0706314860882f724a427b891d075212c449487d902f605540b484d310da07e449081c703822bda323c3ef08650a66241829887530ea432387d902aa0804269886c8c8f24a432384f789ee1f62323c7d9075224a448e815711b605540b48afb160621b4323864b09d2251c4a98b0b00820bcc57c464781b20484323464b8d821af406280c11a8e191e0c881a889ef2bec0cb886c89a706bc0da88db1a8a256a1f1c5c303d50ea649483a90fb213dc3a8895f0fb233544ab812907c624840fc84d287c7146c0708cd512ae15741b783e30c9e162407f43e38a5a0f8c2974645811232a22c6c38b0b1919061078cd08c6f04d431b4639841e33fa31ac02f19bd141e19b85068c632ddc699462f8ac23422308c393170918161ca8d428c0700c468a4229841e08a20bcc44102f1173e0958ce0817f00d405f457d87c215f2132c21304c90e961c583a4847f084411f41e1841607820acc12d02b10986109826083bb082c0ee41db8416076a0f4c20903d1068e10681a2829304ac0a4414b8256052a0e1c1310385089610782248443083c11042bd842a0af211ec21104790cfe1c6833e851b0e4414645cb8b9e172a2e0c5cf0b81046630881188b1318442c445ef8c2217ba2e6c6110c0516b62e685ac8b3717342cd45758b9a15d22fcc6050bf10136317804c8c5b18bc31645b58c8216d22fec6410bf918a6326864a8c03193430045e98c9a17a22e2c64d0b8916ce32685b28c2b195430a45eb8caa17aa2e1c6550b8516de32a85b68c3718a431a45e78c72179a2d4c6390b5117fe32385fe8be3191c2f845a78c8e169a2c7c6450b1d002e322800a8be719142f9454b8cb6152a30cc6570a95185e32c854a8c2b194c2a544bb8c6212ea1dbc617076d184e30a83b68b1f184c1db456d8c360eda2b2c619076d04662c78118809b15b4026400b8aca002a2c2c12907160e94304864d0b0a038407e864b0a3614b430386550b8607440f54d2f80820c3c11b41e78412079a0f5c20903d507b610481ec864b0e3c192428f87220a3a131c21304c50afe10a82be87470e2c1d1439f87160e7a1d0c38b07412e1e17a8b869a57085c6a54cc1872a3302157c393055d327610b8c9c9a53085c6954d13872e344a683c3f31a0d0536099814c99ef086c67b40b5899a02d2675c21b19d5333e1078cce99cf0824673414f8266053a5a2c21b1689012e108804a99cb085c6724cc7842e331a674c39519d132be1fa8cae99c700fc65c429b87320a6a0bec13702f9060609b818082ff04dc0bf4235842e08d21a2c395068908ce10b8232846f085c11b4231842e08c2137c21b04dd09a610d826884cf086c13344ef827213ba14ac39905290a661cc8298859f08741674161826a05820aec13502b9060e09b8182838b04e40e241c98272072216ac21d05a90b4610e82d082b704d40ad432f872e0cba196c39706590cae1cb832a838f)) (q (ReplayFast.packedGroup 6 0x2b742a0833d0a52280c19a8a008adb048c6ec80d885a30c1c6e242238246162c06c421f9b0615b205fc123017e087c1118ddf1539088e56b812301b2087c05f82d715c6247455d85c5072e0e64188830b15ba32c4567827714aa0c845568cbd044629aa10fcae307260e5410f8add05a20424175c53f070d0b46572821f15ba0b4454e83e9017e0b5c5718397072a28f41758747043a02d46a88a8c8e8f087c56e82d1063602fa1c0c3b91b310bae0e9877485a32b8c69789ba843f048c06c8ae3043e2a741fc8cc715ae247455d85c51bb22b3c19e83211bb62ab4139824d158d087e1a780bf15c6247455d8393072a087c13b82d1018632c452a82eb063b24d43a3835712650bae57281cf151a25e418a42d1953a2b9416b8397072a28f418e8035199e087405a85db151a160404f81d1017902fe5718397072a2634567821d016a370c1688cad1b8a2a3451e8011013a12c41de8ae503a202fc56e82fd046e2a741f48d0c817f07441c983950d760bac1c08383153a149c07b83e909c2353c05f498d95c626346de8adc931b2634572891d1576171419e82e313d92636571891d157617141c983951b8e2b7419e8ad705b20c844f58aad073a2b1c4c6824d1bc1371e1c983951b8d37864de82771539377e18980d88a7314e41c9839506220e02697c3f91a5d27b61c9839513d62b5c19a89ec9bbb0e641cb85c506422ab465e8a6b025a247455d82130016011c51242eb872e0e5416b82ff05d62a745678d2b00220b426edc393072a2b5c4e58395066a273a6ecc3091b85114e1ca839900f2114c13743858a7a0e126ebc0b7137537561c98395134f149c1c344398872269a6e9c4550a61373e1ca839904d2099c00783bb046d0ffe1ff8cf892f30e5c1ca8dc0844728940b282228eeb32c452a45c58eea155425685c505660e5c4bc49dd856637322e2c55502460e4c1cb83950732247455d8dcf13be27741a98add1ba62a746ea84a707f217126eac2b31b9a27fa6e9c399072e09c456382b31309373e48e8abb07260e5c1ca825d13e20a7c56382b3132d37361fc8cc693ff155425449bb8246036248ec395073233da3bac39307321dd46e68ac7056e28941ca83971386048c1cc8ad701b2247454e8257006232f4535804700b615d42ed89bb15ba27fc6e189e905b62b3a4ffc2d70622089c1f48ae493770e5c1ca839313e20d941b689e901861dfa48ecad7072e0e541c989f1138627fc4f480c3061e1dfc1b68adc8eeb0e4c1cb839507321dd44ef891d13891dd66e7839707321dd415182a513611dd609180d91b9e158c1cb8395073233dc55d877504ba374c1a883571376030c3b44dd387320e5467b8abb0eea097405b839715ba04246e887688eeb02dc1cb839913620d4c56e81090eea3746071894e9b9f0e5c1ca839913c2271c4f9891d84ba33dc55d45c59a5e036228ec51d0b8a24726e6c393072e0e541cc89f113e60a8c4ee4dcb801a0ee411a4dc981560b526e3c5390701370e1cb83951b8537162608cac9b8702ac1684dc1843a02d26dfc3950732111e22382669b7b0e4c1ca853f070136ee451889f06aa227225bc4b70a36070a317c38b06ce13543178db99a72142a682c09f096a074405e8d050385361e0ba8d8695db10540b04ae995da073c0e88ae895db2bb40e98af69b6f147c1a24db5867a26f20c9c449032611ca6d9c44908dd09b6229826c847b1024024823c9b6310242154daf81a20ca26d6c037029536ae01c80c71b53007c0424da782c6051a6d2c5990bb200dc6984da3814612e415f4da18156326a326c64d0579367e04e8d0c9a3f017468f84289b3b041c0424d9b99f6089a6c2c0311b0936661e184729b2f111c5a24d9585fe35426c9c02f009235526c8c3cb09cd36166c282269b1f1304055830b1a49187e30f81489b1b012402f4d8b9b0a08926c4c04919b5361e24a84289b0b176c6c1c57500bd173e01781cf0b9d3606309842a9aff15cc02f4d7d861203626bdc43f0b1d098622082608bbf17dc2ef461787c2185c2e74d79839e35de0178cdb0b9d332e04f81cd199533ae2238cea9aeb0fcc6974d7387fa0c3464e464187ca19026b8c3ff02a513ae1f884ea9adf141406e4ccb817a332c2e74d6d8812012411f4cc98066332268cc4091a3135ae25c80a305793326664814885330ab414c4d698412146c30a44cb806e0884147c28f028d0cbe1e28249059a0cba263c4cb098d359e27a81bf03b914be28d852e9acb0ff46634d63856a0eaa6b0c2ab197d356615a8cbe90db154c254451986aa14642ae812910da17326aac05f19b20522111c0470062017c67d82229a9b03cc29283489a97022404580289a93038428d81ea98ef0d4c12e829f18ed350e27c80cb03c134ce0fd833e83db05dc0f6461986de03fa2e2c5c50c31342620a8d089a630fb41134d15838214c2684c161001a0212680c06d0109339e6738d01118d33fe09480e306ae196c1d14ce79a02281c22e89d299c30c0c1a64cdf88b214c2059c4f30a1502be05980af024d335e22d845711a11e261b5836d06a61e223c5c71b0e6a06d43c54cd1801a281600b808481d703ac09349819302281235fc0cb0d7d2f3e0368449030127960368180887310e44c0c9d9053e279221cc2a5130110de21b83b90871046606584f9023216fc0ef4afb8182) (ReplayFast.packedGroup 6 0x81c29f84630312219c43483570e49087e001821f0816064c2048405137600e40cd81070c3e29845028d02844300bc6aa421f800608844dd8193043e11042588a6e8a7306540d68bce8963059c1ca8ceb157e25e4569821507c204ac514802f008e017c2b785710b3a164c0ac8147033a061c2778bcf096228cc53f4441872a33ac55f897915a6085400183e10256055429c85e309de29fc25884410b1e28a42b78173005e363210fc193043e187e4dd84ef077a0f2c1cc8397197a02a44bc8393072a066c0838c9b0c3e0bac18a461f88de33944ee82588a7313bc1e58195094d087e11089bb0006066c0b88539043d13760ac859d0add087e1ca8ceb00060f840958979043e29945318a5b14ce0854259844113dd087e1ca8ceb00060f84095897909ba141453c8ab7159628841098441096600bc023821e89bb000c21586210c3602a427784b107960ef40838c9b05ae137429384728bef00dc30f42219376064c144800314b2066c13182210a731124253c06d03de060a131c397073228b2110c39519d629345228441025e0f744bc8a4f0966066c10a80a90b1e1874319810719360b5c5288505084e1374247852708e1064e4dd828900060e542498193149e33ac2c58539149a292452983df04ee0b8411085d10be6098c6508a46832726ec00184a70b1614e454d803709262b341f083f715aa0b6c11385db0b3614ec2be819314f5129e00183e113760e541118ceb094e17dc549803705c2089c2ed859b072a33ac1fb853b0afa064c53a44a7872a33ac1a7800307c2124c54b84a7006e08942ed859b0006124c1fb853b0afa064c53b4613820e326a2fbc223067a184c0018393072e0e541cc8257197a05c4404882704ee20c454c833507c21d1c50c8a5f02e200bc2fb461387260e5c1ca899f132e25ec13b8a99066a268a2c6c5750bc1159617082771b69140619089f4894f2b3413b8ab489270c2c6e1443982e2000a1dbc3950732099a144cd7100760a246588a3e851300ec191828914610c8e2008152851300ec1cc8395148233dc51a843d04260a2400183dd134e09e41db8439092a1b8c191443988aa27fa1dbc03b14821154144800307ba15542548399072a33dc51a843d0426269c24a86e30c26109a191c3b70aca189c2ec845f09aa0882144c397072a12cc25a8a371b8228ba01dccb10dca04241c9839507061b9451e80030aaa0e4c1cc831100761634253828915a62b2c560850508710a26372803b05120c8a01dc10900762b8c0cb8153010a0ee400b8d0286470c440018555072e0e642c684a70646091c1dc815286472a945578ab11552124c28289aa85131b941888109069e000c2aa823915c6001c191832115b62b642c684a715860a242498501135516362aa8393073212a415b428995b22834001855507260e541cc84a71586124c3b08989134a268407182890b19001e2aa8393072e0e541cc899d0eba26144cb89990ac2038c4a7829d094e001a571c30f04ad27b609783db1af51b96372819719c51b9e55e833d15a11b9665880030aa20e5c1ca8399134e28fc51d83db1ae229042a0852919ee28d4109843d04f61b9437389d1067a28dc05a8a2f096a0edc31389ec94070d4c5014add8606371256bc40b081217d2567c52909b92b1e1cb8399081610245354635808e18d255dc4011a512ab60858382885b137422c842c953b102c023816d02b12a361f08cd294fb0e5c1cc8049008e29ae5578cbd14d90e160858393072a0c441c24a558892060a51ec3051b8528ce220858e945b102c2048a25948632f452549ef8a0a36024f6c49508bd269e1cb8399081610245168cbd1465266e3b8835713a91dd61cb8399081610245318cbd15451d1e1cb83990816102431cca5f197a2a422fbc0471a4117d61cb839914ce32f455445e782e636322f1c397073229bc65e8ab08bbb0e5c1ca8dc88b8b01046954463872e0e64205840905f729a465e8aaa857f011c51142bb87260e541ae83691395098e19e8da2817f14ec0c9400987da36b2003c393072e2664151899a800b03dc4d34003923a2aec05f843d0e8e2a7413c800715ba0aec567833d05c2000c17d8ae509660afc004800504c6178c11442fb85762b3c0038add123a2aec19e8747153a0b8405f80031b462a3417d8ca11479000e13c843d0bea17dc2f385d704c6000c11442fb8e8e2a740038add05762b3c170891d15760cf405f8279087a00d405082290ba217742f982631b460afc0338a8d096229f40f781c68577001c56e80bf123a2aec3a38a9d04f20e5c1ca821d016a2a3415d8a3d006a0bec04f82290bb6160405e81d1039a2b946b88a5485770e5c1ca821d016a2a340038add017e1d1c54e83e5123a2aec13c843d1b86030418582d705aa2b9425883bd0a5208842eb85d50c36189c2708463039e061c01f8a54800f247455d82bb000e02fc3a38a9d07ca09e431c8a248577048c06c891d157602fc21e8747153a09e43ba85d10bba098c4c685c5060a2b3c56b82bb1bba00c45124775931a0b5c05f8747153a0f9448e8abb04f208823a3c393072a1d1c3ba8383021626ea4c6c393072a04341c147758e8e15b4567822315ca02fc22a891d157615441ca8add0a820b8c19e852913dd1d1e2b68acf04462b9405f8455123a2aec2e2855107260e5456b89bb061e))) (q (q (ReplayFast.packedGroup 6 0x3612519c3bb077228ca17fcbdb18162d8c5e682ff1a0929a60f98075067d29962aa81c9038e07c40568126941b28342464a6390de115c4304a5d80da06a252dc4f50a1528fe246808f01360aa444a4a33994632a42464a2d86fa15024f4c04913d12896680862c941b18b42f3806d03f60212502c865116a135c45949ff815e0b524fac25d18f527ce0ba8b528a1f13d428749ef93de2f5c13d8bd093df09e41408be690fb13d443e49e98062362a4e1c895136f226422b88888c5b02340d4460d8c1a18b424e410996c604246d549ab8062011c54e8d7f0b3d269e3d489a3901a117441f429185222d124d0c2a9091926760e88d94834b06740d2812f177d26661dd83b9034a057c00b81808c8b06cc44a44fb823a191208cc38f02310cb627d832c8c5f1564317499787b6361a4c8c0331995250e2ad8cde8c3304a430c45f785e6250a26fc1290bed0a361ab84de850b021c14640e981d20a124c2c3ed13090bde16b82f68b9b00bc54642bb86e20aea0bcc1290b9904be0978178931706545e7403b816e00ea14cc08f0531261601b822492f70bd4113494387d2089a418c33f02f90cb61e983d108ea00a4121832c902b02940634781881e10442ab476187e6331a317c3370c5d0dee1bd876083bf13d40ef477f80da01a603481aa8ec30b043b047758ac6115c68a893e8ec303b41a4432f8032034c197475d882e09223a3c553072e035419686e580a2049a326c08b024d056620581588c97192c0e681d31871192e5c181cf16d918e631c81cf039a2dfa31ccb6b03a630d2310c6211896074c5b84621839e07345cc461f9a4e327c0b041cb898e072a301c399011e049a2fbc357074507660df81d88bcf01b40c145cf8a9e150217bc2df05ee0bd45508dc5152d137e071849281fb04a407e4493825203fa22fc275050e26da220c1d303a2291a21dc397072a0db41ab89c2884f0e4c1cb83950ed21dfc1a98780800f088c00340a386420b644f44007816a084413183950732108422f83df1bae0a244dd81930926137c0038a5115b22b2c544812b006e12e4051858f0ba2089413c83b799ee2ada051c43b087a0edc55b400789be10846eb89bb092602d40c9845f0472095c2108289016a08440038a47149e110419084b901460b6c3264007884226ec14483df006e173c2e885db0ba617cc2ba8569084e001c2f38a1f142e165e1908d6a800f26ec17685970666042400345cf87260e5411382d7155a165a220ca11149e0b6c301442787be098c68c8427092a11022cbc2db05da2b3226fcca11375132e40d8335103d12c61cb839508c7130416a445f8246192c54c80b50aaa0e5c1ca8421051226ec0c98a4909262a7c54b832108be0c4454d891d15260cf4254849513e5117e1f08a99016a08e41c983970842286412b8173005e26644c583371a45110652b8173144d10b62b08cfe876707bc0d543af8542205205ac0b5043e1084216421f872e0e6451240b5816a178c371802f07c2098c2108441075e0ecc22f84b103a6087c2ea43b3816a178c371817307c2098c2c98569076610aa220c02f07c2361c0c786250b362a321d7c397073229aa05ac0b50dca0854371802f02e60f8413184211bae26ec1d7819308820c4c1d886030bb6174c2ba85691b0e29f402e4441884215546eb86e302e626ec1d7819309520e5c1cc8441197a162c5578257092a2642220c4210aaa12a45368495104102d605a85e3092626ea05ac6e302e60e5c1ca821d016a17542e785970c36073c25a83e1075e137c1d9c5050be90ec61cb83990c710ebe4dd8393072e0e541cc82d71b861b941d78cbd07622a441708aad15550ec64dd82d71b861b942c583b0875f26ec16b8dc30dca0ebc1d8c5e305ba17d21d7c9bb05ae370c3728393072a0ebc52f82e1155a29a21d7c2d707fa3272131c40b08121b8c21083af02e610b413143af881610241d985d515ae1d841d883af084210b413181cd039e26ec22085e3158e0e14231858b0e8e0a040c784ca885b048c1dac64b05110ece091864b0812102c21089bb08820ecc65085e2876710841448263005e2b1c4dd8ad70ec20ebc1d983b50a0a10b43018747031e051c2cb861b159e118c187898c885b0ebc1d985db0bae174c2cd861b0ad210b40a345d5872e0e643ae43b18812102c1d885f488bf05cc0a443b1881610241d8861f0bc50ec63b0840908160ebc1cb839507621b942498dc5060e13044d387471b3e0b521d8c2230761108e2b88578817b00cc05e43b18ec20ebc3a383b108460c443ba89a688470ec43a382b90ec2102420583af08420c5c05b828904c617dc0b986e287631d1c3b083af07620e4c1ca8421131a118c41882890882098c56380370bee25144a186210502108c1aa85d50c4e117a418c3af0eeb028468647618812102c16b87750bc637143b086e505b61d1a3bac40908160b7417786e508c628f44dd476185ae10242058dc50dca0b646b984628ebb2a0c65e8a5c8dcb0e5c1cc8a65197a2a9a371c3970732286c65e8a128c430ebc1ca8399044a09e467b87748c3f10242058d6f0be912c60b985ce8883087c0c989bb0512000c202840b0812098c2f1844114c22974681804502e235e450944418072000c1cb8399197a11040ca806d1b3911062048a83039e154408f81f714e60e4c1ca819b020e) (ReplayFast.packedGroup 6 0x1ec03f8105110a21ac1f1851b091a180c23a8aa710f103b608181b301da08140fe849d0e46214c42588470ac604a4152836d01c2251a24ec3bb03fa179c1dc862d151a069a1d4c00d02c10c0e09d8ae915e2073459540ed820606cc084816f02c605c41dc8477075203b4391885910a6212c2ad8457127e0a9430640ed8776153c23b848b168a1274519829d01da21bc46588a30ac604a41b683a50c1233c414680ff0202231406d80b903a60d3429788b506062b5a076c3bb09162d141dc854f0b2a0e241c380ed069a069c1828303162a2bac58b81d314c516561dd8b450a5e165444f88a701be22fa2cac36f02522d345a78a6b07e2298c0e98b50893b1c943c5873b14de1cbc396856305460dac24e862b0c5214c426b87388a5f03b41a543a983f601ec082810d020e0f8c541884710b2214c1d4884a87c702340d38d3283b7076c43c41b78a9e0d3c1b4854109ca22c2087c0b90201040e3d4810907760ee41f1870b0a5e1e9c08187ad03fa179c08783d90772067431681b7034e169c53e85930056051a081c7950f520eec1ec83b90206051c2ca85a9036e0674087cd610919040e4a980330f5627a4080c101021e040a4f4c4d70ab6161c2c4863f0c9e346c298854713d1254e1b9879c8a5f04243d483e30e16158c094852f03fa1e640708953092633c430483a5054a1e724a9c54f069e0da44a9452f8e161e543d487ad06de1eac26b8ae487c707ec102810d020e1e643d687950f3a27f41d4c4570ab6146c152836b075214bc5ca810f0c9207341f14b639a7214225adc7511acd2bce05c80fa95cb1dd43ce41a78a9e15542a98293034d2b5e5aa8b63162d250e0df8c2083830dbc0bc81c11285129e56b81d3039a30bc2538c4c95af2e6c5b381cf0bce07bc5b94a6b86de05e4679810293fb34b43d349e9892a14222c2c55d0b091d76536805709161d724ecc5b71a85268e01e8d169307205c572883685ff2f945ad81d1178506961ba8d2c821306940a682ff0211116622c845b13050bfe1f983f107760ee421b822f14660aa4128848d011a27a456b81a90c5a28342f3802b0072078c0f781fd13462c2c2a482ff19ce271c22e8a0b066a27f24e3c9d9066a271a4d1c9a314d52b5e5b1810500d634224f4c3f307760f640da8a6b0316116422d881103fa179c4f48aca94d70fc41ec8d071612302c5fe8be305e629aa567ca2511eb1ff40d788f4944b06c40da87b493d32ecc4f48bb493e703cc0fb4109829a06941dd83b9021227cc2468a3313ca0aa456b49f3821205340d283bf0772155404689f315e62b3c4cc8a2495e702341df83b90aaa28940ce81bb0b5615cc1dc854f0aaa154c4cc82931596069c53e802b00c527ce084814d034a0eec3fe8acf1332179c0fe89f3135b26b422e897e93df27bc5f58bdb04ee300a4f9c9f3180d2b9614f880c95af1ff4567cacb02ea2b3c6034a6d80ae057a4bdcaf302d62c1a084c14d034a0efc1dd83b90aaa29b4571810905521234046897b144b06a45068127001a00f40688d1692f706d41ec83b90aaa26641498acb15ae049c53e802b007a00e45ed8ae512f633ec0314109836a06c43da8a6d01320ee42aa848b021200f415b8a7d0466049c1bf8a250527014c0b0410995c606d40d883bb021218b42f381fd100211646038b09175a26ac5ed410994da06d41ec83b913320a4c5658ad717c62f6c0248d8505ae0bb417a810918052dae22c845b10212d8e2a785550aa619440d34b0b960605a45d34af597fa062c5dc4ae596c212545b14ae397f612545fe4ad7892a2b3e0c58bbc8b7316cc2dc4a5d81222972565cb09158f062c57a4ac195d22c2a534cbf503162eda516c54f145906a608e8a69035103b607980ed040d2ac62da8586941b0eec1dc8a3305522832049c48b01252ab6046848b056e026a553c7d9117126862ac84d70a1513765fd816b174d10363288126834b06940a684dd07760ee443588cd086e28cc12882a9091a2a940ce840d0c5a135c2f381fd119d13761df83bb07721ea4466886b1466026444a84dd05520ff42468aa50c5a179c03681fb03e602142a488bd801a345a26ec40309ba08ac0ba88b109b23022320c08f0552026a26ec403161608ac26c88b0845f0ac451941a5829a190411783bd07760ee451982b1013209444d08291033a06945528a650c5a179c03681fd03f607cc0428ce714c6152401c84dd081a135c57487ad117a05a419a8ba6881b0fc4585840d02d22eba26eccd7114106961f883d91a0e2c246058bfd17c600c41798049044e36142e881690b4206945d6440d87e232bc5f28baf006201246c6840d09b906960d28bea845f29b41df83bb077226840468aa50c5a179c03681fb03e602142a4800d045e345a552c54f0aaa187c546c74702c126861dd83b913412a0e3ca81b3108529be39684570e75190621b86408e8f003453e40938eba091c00b80930e8e0cfc0f981a88c83053432049b7833e1e4a320ca6d14de1254583854f10be1e6c0d9816910922eac2458999177a10fc44b864107fa00f460482b70466135c51688988c8319044db4a6d9506125c5364a83980e126c5fa4a7f80720362320c527180e100c5ec853d00623004140864092a7254c3d042938526015c1244a7d80d604140424a6f980e2c240ba879a94db12545f94a6b8092)) (q (ReplayFast.packedGroup 6 0xac0bc8515005612142418179045e119c10281fd0ea20a1428c885e850b153c31084e510a61cd444f878b0a8216ac1bc82848a3300ac0bc822f03fa121423387510f360ef40e383b902ba224c424887310fe22340ab81bf09b2358c29e8c108a2b3564464422f805612141dc815d02f208bc6ac889288071364502422f877610c415788530f4e1d441fb83fb0c9e23242d4872e82f300ac24283b902ba120c1de83bb0a9e11dc117817908ce07f427281c70a820de413384030a2a215c3d580dd114221ec45488871186055c0df825d1819145642f8561071621cc43f85cf1121100e1df83b9086208ac2018cb919c6179a0bcc3a9112e0ea442f802b090a0ea4241839b0f16212411783c1077e0eec2a9817903f6233c2b0839b071611dc28a887311d621fa28ac54f069e149c29786bd0c0a09aa0bcc8cf0b4e1cac26b856102f2146424983351122145444745a786de0dac396437b8a9e11dc2d3837b0f490ea601583a90ea123de3cb879911d713d4451c51b1ad2192468d422f873600ac2418485045e082c45182050ea21e2c44688eb112e0e7e2b08337073e182c31f88f709b2217a47bc50b09ea21ca475c36506d21cb2451c39b077205741de84e90ea21e2c44688a311d623443d580dd10f6136c0ab88f7183a07ec1c448f790f603740e38887037e3042475c561066e0e7c42f887d8c1618fc26c850b092621f2451c36506ce228a2a3c39f0927182c304863f0c52142c2a38d1a84170e2c23b884f10ae2114421833709b2158410584f50a16190c31d860f0c2a34dc39181fb040a211c28d8858845f0e6c015848307de12841d4878b045e1e6a1d4c02b09420ea21d0c4930741239e4d7899509b224aa2f6c9e510c10a16453889f110622fc074c0e90bda0a12467c899035e2002462c8f311d60a7c4744867831e219a430c86115e922f626d80dc8c1b18343244867984a06245fa48618312063c61348338ffe205e0d788f6845f08bc25747f5960605c45a447d982e2058c58945278a4e36ec1af836b117d1e2e449888b053e2222399cdb9073d195632a87328ebb135c26a88648ea30acc21884ae8e8305bc5fd473397e6058c609472f962e27940cf8b1e8cb705c45ff465582e205ac5d1464f82ea05a40b78baa8c97062458e462189ca28b230cc1771285183627a8d68871b0e3428e45cf89ea1472298c56108ba135c1b585308b570d3c1b885cf09ca22ba117c3ef07f6128411745a78f5a1e643cb87a70f46146c2ae87d8896f158426b85a680570ef41dd83b900560fec25b85ab0c1a1234047864114ca3584238820503fa14fc30c87fc8bcf356c45e45ab896e0eec1dc8a3f0c1a00aa2d3c36f1a2a05e225bc4b70b56156c24585a68b570eec1dc85ab03fa19042468aa50bce18b22d5c4710055070626b81c0896f12dc015451d841614720ddc621037616ac60446398c962fdc5ae81d1178918ae54181b503621eba249ccf3092516360248d6d0b1a0172181c3031581024e3ae80928c3306bc48888d911c2239c47f8741027a06fc1b68bc88c1b0eec1dc808d08e208140fe85950bce003431b862c8b5707440e98bca8b5321a426b88ca8b4f0adc519455b944a1e6c0d98848896f11c429f8d2c893b082c27c87511a850f8e58381cf164d0ea61fc83ef04b508be117817502e22bfa17fc1290ca908be5f9816f1685076e2b183a6837718845b041b78c720bfa0a2c12906da196c1d3402b878200aa087c06b15f504260178d890b9903b601b80ec82072e3c0e68c3e81db0a3c4c2402b821203b40c781890056058c0b78102805704240768189031e0eec1dc854f005606dc6b0848d0b2a08bc0068039028a179c0f981fd0ffa0eec5a287c90e2a1fcc3f88801094e156c1b980df09a21fe4298834b06ea193c3fa8589021d05161dc81610c5900ae08480ed07760ee40158145091a28cc15487fc828b06240c783bb0772153c0ce848b03762d1440b87d70b5605142b981a70b2a00e425383a90e3a20342f381f303fa076c1c48ce1070d0ea60318b1c834f01ec08283e2805704240768189031e0eec1dc81b1005612344f287bf0f6e0a9461282a90f6900ae046848b07760f641dc8a33053a0adc0d3862d035228342f3806d03de0f8c015803903fa0ea425b85a715de127459445a787760f64023805d0ade15c42ce859302b2052425383f1189207345cb44b796ca303c24ec1cd013e1f540a4870f0fb616440948ba50b5e12da1d4c71710221f2c40581c109a2129a0d3c3b91332069c53e800d0c6d076e1a5883306c227d2081cb1d13322c52076c10907760ee4081816302de03b40db8d61091a02340ed8595001a003c01c83a903fa058419f43a990d6169c10341db836e0eec1dc81db03fa179c2ca83a90c59076e24581b707760ee41038b4503b612742ca800d0072169e0b0862d15d607bc0e68b0c8b2b021453e806d034e18b224ec48b10de298c4318861162a037c0d380f310cd076e245872f14de1cb458a8b3f034e09740798732836f0eec1dc807b020a04341f183ab05561232076c0ed118e076c10281fd0e6e221409481b701c2124c678860914660a741d285611199076e07681090206058c463886b119e157424e873703b60a7451941db825205e4535860b0c1207342dd8cf10c32044c0ed449d877e0eec1dc847703f6) (q (ReplayFast.packedGroup 6 0x344c06c82cd0c2502e642b87ab10f6055c06e88b301721ce410281fb11a213a40bf84db041502e606e887b116604a41b480b9022207f444381bf0d2a161c2da81d5023305bc587411181ba22cc46884e909b63062043c3a70906024c23b8119010e08140fd8111066e214c45387a710ee21a44658883041a0e4427a81570ab20b22088c087074e024c23f81fb02fe08142748403090205740158cf90415021e1d38119012612040ae848308ee154c04383370666079c45b4087810e1cd4391870b0e4e1c942b0815709ea1364285863b0b6e359c0f08729022207f4317873a810f0c94434884310c61e5442d838b0ac234dc094820d010e055c27a860b0c0e18bc2dd85a50c2a071c0ee81a303ca2172192c4d901720c940fe848d10a61e9c43b888302ae07642dc8d66891b13642b08d3715e6182c070863f14b621c2192c4d909d20c9442987a710ee055c60c43258ac234dc1b4887c8233024c23b88af109e1e8443a886507161584106815709ea046410281fb116a2204164c51b16b50466049884f10ea1e840ab8483114a021c015848108fe0c942a9873102320cd445581e79ab636846894119825221d427a8093109e08342b0838b10ca153c23b8553092622d40fe888101c214740df8d6703ce046445685b7074622ac31d834f0592142c49084ce874f03ec0498855119a231c45883370ac21ea443c886b02ae13d426c850b0c8618ec30785b71a6e359c39b81fb11090dee1e283cb09190c2e090809a841730a45ff8c1902c626da0e3c1fd10dd03ee105830b01f6024c2d385b30186071c19a8d5b0c09071e04985a70c3213d4185862b040a179c26b85b30c1a0e2c2af81fb01f611dc0e3850b06aa18ec1bd8d690cb5079e0df860b0c0e16ec2e181e6861703ec049802b0a9e154c2d3863d0b6617f430c862b0a8e179c0fe860d074e0cd4302855b0586034468984fd01b21444182830b088615021d3c1290abe143c1d3460d8546156c32086208a1f157c30586070b7618fc2e1850f084a1e4c3cc80e1037e079e6b3819f03cd151e26b836f0eea183207dc0fb0417024c66a855a81f703ec0fd8205012611dc2d385470b66179c315855f07160d9c10581b311ed03ee049869703fa169c2a385b30bfa18ac05c820b01f606cc07087988d2f169c2a385b30bfa179c2af83370252124c315469581c2342a32dc1b3108d18f634781b30cd518863cf81b31099100e3ae840310dd186642281b30f2d117669c845c8c1b1e740d9884a8c0b21440d987a289270dbc26b8493074517f638581b30e45179e3d681b310b1103e20784328b9f352c09345b38f4e06cc42945ab805e336c2e645a9888611ba2d3c85703661eaa2a3c84f03661e82059c3a70166182a2a2c01500460212065cb91092a2e3a059c63f01961344059454393b218ea267c4d1099d14c606280848a4f0a7404d451187ae133610e8219064d0e7e09c821d099a0f5a1bfc69d0d3e0f5a192c6950d2e0f5a065c4f90196153c2a985fd0b760c92196c5531a2615246ad82cd00d600e419641a983a22f1a049c4850912122c015855319f210cc0d488950f36222c049839f112634b4300888f111214441bf837d06ea1cac44c80df1121144644b885f111a13641d483330a210e7e2428489005610cc0d488950f36225c21285150d260eb4245888b19f2154c151839f111a0b0c44783350a331d043fa439f873e0d9c1b48899040a1caa0d4c08d0912122c0d38aa50b2a06a4006803d0a92092c12b4515826e04d431644dd89ba05c428a4325864a1afc15c81bd099d14560b18c168a23196c64942c38586344a22ec5110a8a14321d4c53d09d10a164338a68838f135c2b0854682f3158426c83650e6500ae0158485077a0eec0bc828508ce07f40bf81c70a32117428a8527035e0ea222ec43108ba14be0d788d28a2b1464142802b090a05e428a852e89cb06fc27a81d70a6216c408984e48a63075c2d885b30b8618f40f585430a1114be1de81fd038e0eec0bf820508ce10c429787bf0f661ec438686110f761edc26c80b906e2076455881008a330ef414281fd038e00ac24283bb02fe119c0bc85190862205c293c0dd0f861f9429387ee8a3305e40158519035e14c421887c88a6305e428c83bd050a07f40e3802b090a0eec0bf8467086214be0d787dd0fce149e0bb81bf0c32063c0a68bb08a3300ac24285190862234a28cc1790056121414281fd0a3215841c58467027a10c423b88dd11c613d40df851d11e2149c0eb85b10b6616dc31e8d6702d61422293c54f09a213642a0837911d9146621887b48753356448942858056121414283a902f214560d784311ab223ca22ecd590fa90ea60158285086235643fd428582f200ac24283a9050a205c14283a90ffd0a161d481790056121422e81af11a605e422e81af075200ac242828511f113962db81de850b0a140fd845d02f206bc1d4802b090a11dc2b0838b11d22374471860d0a610a160bc845d035e0ea4015848511f205e422e81af075200ac241848507361cf447488c5050911761d487c902f200ac1d4851508ee11740fd88cf0ac20e2c3ee84f50fe214c43248d690fcd117601583a90a2a05e424188cf0fe211743f984e50e29145624287b4886310c43a882b307f2096a272c29f096d0a1622e84b6845f136426b882482f3) (ReplayFast.packedGroup 6 0x17922dac3ed1b4d107e0178085030e3372136c043196501e603c826c84930ab40468cc500ae0922015c02b194907460e881d3039e2da2124c41f0491145e0fa895683a32d640e88bc089ab0f0c1dd8434898b239c262892309ae264a206c40d1989024600b809102c23312262c4d5117912fe26484c50aad12f625f84bd0aad018e0c8846880c30ab4654400180c6000403041ed848e07b426dc41b0aad08be11780dd1046136c4204463863e118c18b44c18a36145c14142cf89820b3a2d9c51b0a2d146628c8c688b531a44349802888db0ee41e1846c8b4f153c25445a58a9e12aa2cac00700050f961f683e488ef115423b428388fa0a0a2adc0310bed112e20f8a6c8523112c148454b9336273a2a3c2a505421baa2a1c44b04cd0bd63188b7705ea0b6c5c5451d86c20db44f5451999160ba45cc43af9306147415283ae8a231464288817302ca306a20cc41902b914c61f08d928a3b202c1518802885b10b44bf426180ce098228ccb11160a059c5a64511980205b45d4450f833e133a286c64f0fb225ea004cda50011141e05082e91a19052e017805b19b2052a1f2c3e507be301a27ec3e107ce0fb463344e1811a2c02267c16d135512360b2848c898712d42704011802236a2253c4b309c1121e0b2848687430db409483a088eb11d44be449f8ffe1fec19a87f689270a7c4c4448d808e0882243c04707ce088223bc3e518d500861ab89bc8027004c010808488eb261c4d240fd81c60d5c07e444d8cce0d5c37d40ed87da03b2216c2a312ed103e4b7817711f9100e10c821704a90b1e07782c68413082427a81bf0a9617042e583a783be044c0f54245848a01620bfc6d502fe1b2a1cfc3f708d50dfe1bf893914110dfe49c89db1272280a163c2c706990cfe26181c8852b023c14a42c786960b1c1c4424381160162065cae301960734121432d805e3372192c36d06a61e12161c4f309ea258a081c10317f5090e61f8495188107b620b824683cf130c16141d58ac603ea0e3c6d90daa0cd436841a7825229aa0bfc29f0d9105e61b983631395043e27a81788167112c135401b80d63502007c01b19aa021c01580b3091612142448487011a103c67c846f02fe1654552800f00720cfc0fe8d2d021e1ff43ff8b6b0fe21f2438a88010fe6135c06f81d50ff20dd4274410f8c9e2d4c0c7897a816733540438d59159d006e015801b091e103c059810f011a145419682428223192c584410f8056123c67c8641010e06d40d885530cda1f0c3df866f0f720a8c3d787b109ea04442d487b702f21eec0f38335021e1ef2088c0870056022404c81c70b520a12059c01b091e2ab451280868037021c015801b0222103c05987070e1220f40d789170912023419681a703da1652059c02b0036044420780b3011a1454196802b0036044420780b3048712240d385950a8a07b600689a2816700ac67c80870a9e155405981ed035e236409e82430136047430f864f12f5090e47084f50d5a1aac2a9829d013223fc0bc890703460cd4087890c83db00ac67c855303da0c9441585a904850c966898d5b06fe0c2412d4243866a079a0f6c7e309ea1f5c3438685005633e42a9829d013216a440681791042079c19a882b021f18042a48d5b0486043a0f3c0870bda113443041c7889a0602088c641010e00ac2a785550aa61214240847f0566279467c8b01038e044424f828503ce03740f6813d1596062e0b48bad03162e720f6c81910720a7c40741e7805633e41598087090a11fc4f2854f0aaa154c04d81c70222127c210837f03da06bc0f3890b11be235c48284f3027a13641998acb0a1a05a42a141e7810e06bc19281e683db04742a781ed10521f543f0881f09e634fc26c850d0c7616dc35f81bd037e07dc3f5437f9a26356c055861283db07b419a8337103507b60158cf908fe12140f3401b80362ab447a8086816720dc0d78910803700ac2408435090a021c41980b30056154c300848109060864124800d002e006c53e81ec8167120c240848502ba00ac67c847f010e153c4f2837f074e100c19a8475095e026c08e8477073e10b40598473118a2d1429f81af06961fe2059c3350caa02cc33a867707ad11de102847288eb0cd404384a110c1100e3fd81af11e502ce2b0812901650e9e3ee81af11b90e7e38a81af0e790dfe3fb81af11dd0cbe03a8126865b154c19684cd075905e619b8178864b0cdc19a890285ff0dbc2b084d5066e141c69b84210c1212bc3148dd285930c5c18f84c109cd0b0e1cf831a841711fc23941ed890615542a98d3b08ea0cbc2e741e78bda021a0f2c36f03da17242c482fe83bb116c63041d598160624253417f8912069a07dc36d129d024e0ab8d42810f024c04380fb119a071c44b4093812635640bf4093810e00ac2a9809308fe12040ea81c711261a4c348833507ae0b0c44741d5812612040158cf9010e071c21a81a30f35071e159809b0242022427b853101b1024e0158cf9010e03ec049855310aa231c20787a910f2055c0e38335112a22e406884fd1a26356c27b895f02ba0c1439b88c10c9e0d5c58841c781f61ea4015840f19f2068e28c81750fe9021e0438d59010e05fe07d8cd51129044612d86bb095d02e601c8236810f0e9c240847f012600ac2a9815d19f2021c46488b306fe02e419888bb01a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5600e83b5002a054c34183c70d52008c0d987008047008c0e34015822a009c00a83d1077e085c10e8331066a1bc43348315062e02dc27384070dfa03f42c385bb078e1ac434580930d8504560138661022a1bb40a986f50252087400a8217062e02dc18a83d1077e1bdc27381c70ac2101c37980e306ae33d410b821904c9054e00a8d2c822b00540ee811481e72e1c5bc82df18b1009e013815301e608940c0817f0ddd06061128015066634b43814027802a085c10e802682a700540f181159a5a1bd205fc2d916e900561da8015022a071a011c21704320acc12a40159ab2008c1da801502fe03cc1be80bf02a61b5c36d8457030209746b086ca82a705fc1da80150da60dd4079c6d906661b3a011c17f0d9100560118015021a03cc101808481e71be414a81530dea0434330821b043a0f5437486df070e0a7c0798442852b054c0e3422586620cd437841e38dda077619b86f68303086410d821d18f20c84636417f842e0864158825482a73354368409782de3632013c0c3062d007608a86c902a60454013801d077e008c1e68217002a05fc2d480970dae11bc0ee40978046009c00e8015022a05fc2d482170436054c62883cd012e1b2c12e843903c6060c611846902ee1a9a0bfc11502fe054c10b8219189e086c6288115012e1b2c1438c5303021b4c36b82b706ee1b6c05f845718c1025e10c809705321a9c36b81b30ced06060418115043a085c0a98c570436314410c833b04ba0cf43658c5f052a0aac101838682a706042228115078e1a9c0a98023002a086410186db02fe1b5c05f81b308ae2ff46398b4b07da0124041841e82ff080c36d821b04023564112865f0daa05fc0fc86b50b0a1b120c0c445022a0f1c3538153004e00741df8023079a005410d85a9030206c443086d708e63564112853f03fa101c36a817f0d961b1407486d2888b04543644153877e054a201c31b0a7a0c5a08ccb0b02c604620a3c3ed028d045610c821704ae100c159811485d32e4c1748c8681d30d4c07443d58432086c1548294878f0f542a2801d078e05840c8862c86ef0ddc20343d5811a008c04183d51a65110e35c85850d8d10e610d821d0d8a03cc3694407843608746db40978916086410d809705350f966428c5f05ce32421dac219043a36ba1d3c097196d0e963898721009a1c421b2c12906ae33d20fac35306da0d943bd418588a207d40c241d19b462f4a095c1d102550ce622184450aad0cbe33d867918ee19fa147c3ed051d0cae40e8813100a31dc40f42fb97262d7c0e78b6e859b0eec6c842bf8bd60a0a156c4fd07ca2f6c1ed8bd8851f00dc1478226852f0cdc198882c84830b1c1c34073811e01ca069c2190482034c19582cd07ad08c604681ac844b023c24182ad052d083e09483570749082604384a8825704ac5ee407980f2196413441eb84a608c2090c121018a0362084c173021107a60cf8a9c83bf11b432341d99456110452c41d7811a18b40d5812709120a4a038c17d00e20cba0a4c3cf078211ca09dc4cd0656049c0558d4a825704ec0e88c31039a2df208bc3c3077610ca08ac3c7077e10ca072c3c9078210ca05fc3cd077e11aa05dcd3b09510196032829d00cf049404d4065958a045c0958a9b017e294c0eb8289006a000c13183df041e089c08a85d100ca165457080e500ce2ae42298dbf14f627b456f4067817e294c13c81d880cb04ac54d8555024a0e541cc8155017601941348ab904f2019c56f853914f5045e05f8a5303ae0a240958a9b05ae045c174814915c1045608a8a22817704ac54d80bf14a6075c14480350176083c09682bf00150456562812b1536075c00183df017e294c1448035044a075c00180bf14a60a2408a85db0aea04ac54d803502ea017a0ecccb115bd075e05f8a5303870fd40a941499b8a2b32095c0bf14a610040218123046a094c1da40bf825610e400180bf144604542d5412b82562a6c0c68149155506361cb8399049e03c20a4c12b1536247455c8ba1158a063456f81490732117c0958a9b17422b140c6849715bd06360958a9b17422b140a4891d1572048c6e686bb049e2aac56a8287031a0c846be8acc831b0e4c1cb839913be26c415289e0829304940a483e707c22b7c00184a50135052605f818d144600bc08a8cdc8257288c08a83ed006e02fc0b78cdc822f0bcc56a4115872e0e64023804905f5039e1908d6c817f039c08b811507ee02fa08ac115022f062453d411595c204540e980bb01ca061c036812b151605242d781c303c6045a0a4c1d300660fac2c88149031b05bc511412b80da061c0f7811794aa039a08ac187147601b4089c0391b39039e0c78ade8177028404f80ba81cb12d425980bb951625e4566404d837e13d428d855909ae0e9c2d8863b0c9207640eb89a10a1214b4295803302560bc41ed834f0a46171c6a481eb03d20454089811701ca039c21f818d03be08242de85c10922101c2bf817302ce02ec2bb857b0af2189c2ff846106d60ce42cc858f001612ec190804c8b3334b433282010d3115fe01981470b3215fc05d452389ae146c0df83a70b62076405b85bb03be032406c43a78b6e170c1d342479a7612b2078c413048d03be07880ee84cb0a7412a407380e609aa077c0ef005103ce07982648a43148429183d68b930f0c23745b98be2) (ReplayFast.packedGroup 6 0xd6c4df4195833e06520f4c395149e29242b28a4c833f26ec0038393072a067c4e580c3137e0d6c10289d6833f26ec0038395018608140ccc19906ce0d444e8419993820d544de4195800e1cb43b781b50e2d064e0038393072a06244eb89cb06c61db20c4c1590ee60d543b5415986ae0dbc4e8412d800e0e4c1ca831c81cf2b4c0e98a4e81770cf417289bc8147019c5208a2b039e28ba033c441151e073452c405d85461dbc1ab89cc805b001c1ca82bb004300b41b48020805b1dac1a887668017001c1c98395073226cc4da83570ec9001e1c9839901762474003800b005a0a045498abd04fa2acc15b82511546287455b804900620bb402d85750bb634c40f4402d8016001c48e80bb07260e5c1cc818d154600b4129827f15662adc1ce8dd7146a107c55a832113be0a844fc402d8ec2001a005c91d01760e4c1cc827304ee002c15b824904fd002e13b827b00162a7c0cd82770016001c1398a9515320944548827b153e0fbc05d8397072a11bc1e5802d195a2a5c19e80a2805b001c13d827700162a7c1f780bb08de0f2c1e1834f19de0c7c2ee83148017001c1298066800f247405d83930732001c1398277032a002c54a82b71432000c0ba8555024a0e5c1cc8257047232f405a81ad008e262c538819f03122a740168a488017065405d800b00ce000c05a81550aaa04941c98399056e093450d804702da06b44c58a730312067c5258a9d005b0a24073859e8017065448e80070aaa04941cb839500162884016859505a2055450f81ad067a0c844c58909033e2852016ca21000628a4282802d0ada287a016c397072a099a005c195123a001c00181990b2a064c168802d02da04b4024821300ba15bc2b3859d047a056412f819d001602844c5819f14ed06660ca83f9123a001c00180bb1bae26ec144841f07ba06641118397072a2964527850504cf0cf42804223809205c4017805d0b1a15d4190862515a614146d8419994a204240c38db306f9065648e800704ee09ec05d834f0aa20e4c1cc827f153e0adc1268ad9155e088c2a084450ada2b42073c5730799001e00180bb01ce0a045498abd07be28740ba800714ea11244c58195033a11bc26783f7016a2afc02482f91b09001e001817507be143c0c480b5000e29340248abf05120bf46c240e781760e4c1cc80e7056e373413f40e78332039c2248a75143a000c0c481e999622932073c00304fe2af41268a1d154612540ba80e68333000c05d81e904ce09345518199092a2af20ccca1d07f211bc0c3810903322932133c49b156507a650e800304c602ec0f48a4d07c205cc21486250b3617340c3826707f211ba0f4c003017610040ba81e904cf09fc073824d154507a60cc846e81cf000c55e83db01ce2ada05dc55508a202ec25440e78006098c214861d0ace039c2b68ab4817711442aa84ad03d20e641ca80bb04ce11844ee8a9288c307a41cc83950176099c228800304c6123c1ef8a1d006205d421486230ae6017422fc047009202d2228c1e907320e5405d826708a20a045498abd04fa12945594451824a2e8404d41e984e609ec13b845103d2117c2528761153d117e2aa84ab0493373454a41e988a209dc13985550952000c6e68a9503d232c452441e9943205d4131848f07c200bc0c48a711316092454880491a3d062601781890afa04242c881e9016911460928d52889b2aa41268a9886fb29e40c48a508177019c05d8181820e26ea05dc3c3079e0f2c05d837d07260e543c482b3030111161c98397072a0cf419089f706d627c20f4c59d03d10f761ee83e114b102ee48e827f01760a0455e8277153d0a06140827b152509fe222827f04f62aca222cabd04e62b2205dc3bb079e0f2c5d080ba85770e4c1ca82bb0efa1db41ac878285770e4c1ca82bb05b226fa221c43b084d10e619b8d3682a30fd40a8403f880200fa20fc3090b89105e160832888170ddc06c405580aa1b92203c56312b50f5e1e483c108690f561e484150826016401443d1857e160a169c30505a50f36016805e878f105c26d4015802a148205dc015017503be00a80ee848f005412343bf802a352a1dac01515f50eb600a83ac82f700540bd437d802a11921bbc015194d0d0600a84fa8053005401440a7802a0f5a03cc14f196212a2034c0a700f2150c03442ef89920d0416a41e7877a079a0a9c2ef02a50dd601b85b484930acc1244147806e051a074c06d01d10cc600a819d02d6351a0f3c3c503cd0bd60b985aa85d30e3c24e42df86d61dd216cc3710a390a660b98530852b0f4c0128d2502fe1b32132c3d30782139a12ec5470dc20a8c36e422584f62cd210ec2af070d05ae28a816a843704cc09a850c8433113437f416b8d461abc10d82190d4a04e409981350d4219b40df804d0d66080c347813d09ca05ac5cf421b84361acc35082190d4a1a8c33681bf043a04f4101868e843b04e40998135173e05a457b421b8d5e135c350421983f607e4009421787820f4c27641e3802a026c045817a83bb27544dc82a31301014600a830b01360364028808915f5071e69f84ca830326a43af8363133d059e20583e102ce10aa0bfcb770c620bd4174415385e60b7462c411585de0bb416c8c5c81fb0d341a3851f071103a60c8851681270a7c07440278ac2137a011cc1f039e30b200ec2b50955)) (q (ReplayFast.packedGroup 6 0x144033803b005e001c032812307260e5c1ca80dd01b202dc51e8069013a13dc188830f14b22b4c02f8239064209544a4894b0e920a742b080b581c60d92034c02f07260e5c19b83331295019e017800700ca048c06e8505000603646ba8397072600bc02880dd00ce1f5419a87d080cf00ec0348397005e037409184d100ce027427b800700ca036451e80b70a0600ec1cc8155197a095414e80b502de04b205ac02f000e0e4c1cb83951292252c6e88748813b00bc1c98397128a0cd44a0409784aa104c2194079877a10ca033c00700ca0bdc0338aa114820b6c51e8ad280cf0bdc003806505e60b745188a3d152d01460178393072e2494493833501b9012e1f4899c805f048c01780bb01b1011e1cb8395142e370450f4035800e3754032402f8326019c0b2800700ca048c06c819505ae0c3c0238035005e29645278a4914220fa401882270ba2176c2b385750096047a017c12301b2001c032830f00f2286454b8049005e025c02885e0812f0c842aa8125009608fc52f840502ba0ecc46d407985ae0fb401b812301b2089c2e885670aaa049403c809d11b613bc0f783c50356057203cc2d707da00dc11385db00a315d404b4035824603640038065032a0c3c023819302ca00d45478a4701ce2a04017804919fa156a023c12301b2001c0328195061e0b5c0c98165006a011c02f805101ce2a040c085d480bf2a8451481810bc5014609c812301b2001c032830f00be286454883b102a215d4312807901460944028405f87d60b5c01b82270ba615a402f810b030202d400180f915da2982085c6e3143603e403cc0030a0a059a02fc2d7006e089c2ed859b0aea011401b800700ca042c098807902de017a03cca270dc6063c1ba4047824603640038065032a0c3c0c98165072e0e6452c8a491496284410f8031197a156c02385db0aea01e20cac007131a01920c9c00700ca0e4c1ca8a51032628e408583831442001c03282d7061e2a640ca85f5030300bc0c08d30832b001c032830f15320b5c510802f006a2a241ca83991a6217442ed85a10aea36340a88173027a299c0018aed11b613bc68e801703de0f2c0ce8a7904de04bc55b419382ca2b6c0e98a50830333ec0a84165800e01941c289ba82a300bc023816500bd047e10f804900b5019e003806505722b7451e8066807702ec4dd40359376001c0328385006a00ec08f815114a2001c0328151030235d452441819422001c0328a3d149e0b74018855b0ba2176c2f985750b2e087c0aa804700f301e402f411f82a2296201dc1cf000e01941c281bd01ce001c0328385021604c4573800700ca0e4c1ca818f02de047c1c14035837a00d40e7800700ca042c0988385007504c6003806507260e54175403b8006098c573818f01ce17342f48996806b001c032803b147a04c452784b914a2001c03283850076296400183dd142205d40038065147a293c10a82630a0a10ac30e86230b1e176401a855b14ae34bc524416d852e20e2096ca4f0642087a08fc00700ca0b5c187828f154102f621180bc81f30e5c1cc8413049503de190804b0bbe35aa073ca29039e285a05dc1510075028e1cb839901e102765108a13143e012e190804a80f301a45088163142501a60b4816f1485019e1ca8397014637040738a3680bb0fac0e784c2806b10f421f8a4d08a62912016c17102da2842005c287156d001e00382010406064a003c0070726002c49a805d07fe0e541cb80351b8200b41c980070016272c44f839919ee1b9c0c7806880bb0e541cb80351b8200b41c980070016272c1a78551073215044eb8cf70dce14a455f833d15a500d60168551069e00d42a0819f03260174033855519f20fd42544035805a0e4c003800b072a227c1cb80bb01ee0ffc07c8d8f059e12c416882d7013a01e452b8a49145600d42b5822881f302ec1ff8393072a001c00589cb073233dc03480f9067a2a1c08381cd146d03e65428107039a28d205dc3ff072a0e6407c8cf7017503e600884b081770e4c1ca80070016272c44f806900f304f4405402d805a0fdc68783cb0a7611ca034ca4d067a293a016c395069e0e5c0168193033e32c40338dc101860c62033c0c3014500b61c9800700160e5402e84670732111c0338181101600b41c98395000e002c4e5889f00ba154408f813d19f228ac52680c5067a0214527806d12f211a452281f7081d019e0058393000e017423383950732111c4e5889f072e202c67c813d00ce29346e0833d01cd002e05d8213032a03e402e80070aaa04941ca839900161cb438b847d0e7e04b40348079035a04f40aa8a4d0516087a05dc395000e076c0cc8399044602ec0a681d919ee07a20ecc397072a370c4bc82cf03b102ee003834f0aa20e546e78abb0d7629342a08dc50b16293c05d8a2a8447088c1a8889d027a2022111c89b027a20120cac1810329084e09184f683b724cc1a8892e832b03e4213800703261dc42798561072a1dac09681fd0eb20e343aa40f9872a001c1ab889d01ee00b421d8123025a273c4048335027a03640628cb914a101760038395137602dc0ca80f70016064c096821300ba110c1ab89cd02520e544e7833503b6182467880f901c207f44b642138726274c23c89d50abe0e5c4e284f3072a272c4b0838d03fa25ba0cfc00707260e540cc89cb13ae) (q (ReplayFast.packedGroup 6 0x4620884fe8017002c0c3800f002202340d684150ca22bb40b0800d014500460c3800b003a017c21b8641022e00ac0a78d1d13ca0444008818100f60434082807f031e06f202fc05f03bd0046005801d022e061c4f28d1d086e3354015814f022206040b6818903fa01c414e801119a221840688145107a0cd44154189803a002c21b8cd5030e053c68e811713ca04440c081d300e20a740e0416d906e06c43df4071830e002c00e811713ca10dc0a78cd51a3a04440c08070803b061c00e8075811a01d404d401d8016061c00e83ef031210bc0c58107040a356c0b684728317007400584a50616061c53f80a283130074005818702cd00760c3800f0956002c0a782b309aa279468e8111003a06060b7818a803b061c007801d0956002c04c82b309aa27940a7818114fa00e4688416982de05a45d441818a92127c430417d861603620b0c10500cb01940b0405f80be191a0bbcced04a9059e1f784d5086a017c2394165877e026a0afc5610ab2281a0a4c3e907da11dc605409d87e2027427340e781ce11ba093c0ad00a102be29289f28147006c042402b82d606c40d786848007000c125402381463492005c00b005612bc011807b00fe04140d480af02660dda057c00b005612bc01181050352043415a82b300c2062425481fb0a9e12041488b85052602ba015c023030e01ec03f8105005606a4102814906ed00ae011800b030e081401540238046061c005800f095102be28680068047002c0c481870ca6262c0af853f0a7614d40fe801319a200446b181650566128401980af02ce049c28687150fe21ed43fd87dd0fce0db40df817700462f220b2c00b1ac601846cb81890cae059404d8b0106960efc286803d04b6001a0afc00b0312194c22a818719a20e040af850d00560a7415982b5024e200438a87fb096e1ffa015c4ad0056082a0a2c1b5030101c60e9818700220c2c32b8603001e0ebc0e081fd015e01c2005c189159e002c01e8189030e0c8c3208a7d00a614340e9814503f6081403d810d020e356c0be8471037a0ac40d4837710c21a0433e83350d1106f61d583af050905160c38a7d002600441df809b0a920a7415881c103fa06043f6883d101a20dc38e882b01c215840a2418183621ecc3db87bd0f861c343df80e10abe051619a81448017002c0c3814c801706245678257030206240fe8205030e00440e28cd102b6143466a807103ae0aa40098099040a07f40c3800f01a2092c1e1841b01d627940de851f10c2072c00580d7062e00b60e3802c83af0aa410281870022334400982570a6a0814075824b01a303446ad801b076a326a038c1d3040a061c008801303fa0c2c32b809b00e2180c1df83af00720a1429f853b07560ebc31c418183122b3c12d829d05620aa404c81d7030201ec03f8105020e00bc12b80031ab60ddc1e4824a80a7014c0ad41818312061c668815b0a1a06040d887b30e1a1efc3e287b70a3604a45d241d784b60ac414e8187031207ec668815b0a1a074c0e0c18703821c7441e883f106e269c25b41c183621f0c38687bf03821f120e9c7af03621f5a0e5c1a9003603d20c7c37703510446088818f158d06f629b803283530264017419f85620eaa0c4c1870312023431686370e8e02ea0ccc3b501b10626074806d030e003c0468189035a33440c94189833a05ac082807f0311065659d825680eb0acc03a419380760582092c2fb024a06a45ff418d808e34920c4c377021506063f687c10e3a20dc0f2883e82db0f2c27f80e682cf10740b0416587720f1412340a9815200a202fc53500bd005600a834482a3154c255413b81ea00ba098cbf11902073c61b405180a20722096c343089e09ba093c85f0a5e1f22092c2fb03a60734621412397022fc40e68c36823f225c44783351125042e046802e80a7014c027802e814b157c21286bf1986142203ac485011a351403a802f014a0a4c25483b9078600ec29a847280eb11a40f9807514aa060c26a8d5681f3270c22c89ac80ab09ac134844f0691000e001805481d7000c1e340e780060ce2038c00300e1038e001813a8177000c0eb40af8006072a052c0030819006e001801a8147000c25f409d800612f2034c00303d9019e001881480cb000c326405f80061e02028c003098d012e00180ea808f000c057403b8006349a01bc003197500d600180a48067000c2ab402f8006049a016c16d1045002e00184bf13fd001e3f987f10f6a1fec3f380930ff100163c4818880070494002809b000e288401d8a51005e002c54c844d04a60a64001400b944200ec528802f07da12342fa80490059001e510803b14a200bc003800301462aa4024800b17422a641f6802d82de0882005cac30076294451080070006028c5548761153200b41ca839919ee002c4bb402d872a0e6413883b6800f00bc22f81731aed0016028819500762844017800700ca0b5c02f83eb000a286401b8d310bae186c0168a3d143e129c09184f7006900b626880051432283c18d82b90096011a002c03b14220fac16b802f000e01941878301141e287c01984b30142001415e832114361b8c0c6800304c614140168616800b0b5c017800700ca0e4c1ca85fb0be616043198ccd000a129a02fc00700ca28a4188830d141e286401d8a1107da001c0328a2915ba287c017850680a3) (ReplayFast.packedGroup 6 0x2352012c025066a25ac3b48585139101d6080807512020cd447d4075825a0dac19a890e800b01d4002876d0f1e0d7c3c1412d92721e441b68a0880eb01d40bb41218736048203bc077025902a609c80a88333001c342415d866e05720cac37905a9000e68882571ab6000a06ac79510ca0354435418f86620eb40d54097812e096a0bcc36d06a61e1a01ac035038905de0bc81768313062418e418b926a0cd4498418986a60db43a541858e361c7c19a8718809f2cec1d3804e830730b42828c2a83032ce40e78b2082ef275c1b08a0082db271c4e94169874a1c7a0b2c1950a19035621280d482a720043ff87c90ff612dc38a404d8e221c7c389870f009a1c82086c5610a15034e23a80d3054a124a010c02102d20432027c44b02b61064027829a824301842ae856314150456161896909f227ea059c153022a02cc17c8164816704540598c62821b0084090810c82a70f940a98c6505b632220b4c10d06b20dc43c1416789de072406680d882cb0b8c62b40d58a32316c5c482e716f5025606a80950489057e26b89d682b314fc49440df8f961fa438b88110b0a202a033c80101be1fe2020c04100cd055e637832118f9054603683768097012c3d340b58ac602d202dc03100b504ee225825481432cec1938329083a0a4a04fc09f014230ea079cc3d171a07345fc40bf970e03cc17880be82430b643be411f854a0a8449d411b97de0b9c5fb40ef81de0d32056c00b015904661dc8d5c8213077408440ad82d619ac0d9869a806b02b401a41118f36225c2128894821300944ea4105896a27b207fc38708c503de0fc813a80a301440e281f9001d03c6166839e81db31540768bf681cf24b449b82a3126903864aa829f127900ce01982310309034e216897c80f30f1403c40b385c2321a00ac2c5002902c600588490c8a1e6a052c3f701cd02761dc85c8810f13e4052407586da0562034c3cb03cd018e00581b880c3157c0af404b82221eaa01ac0b1005d00363f0883b0faa20e402687ea800f0034101806100c63564003800d010e00d409a83cf02660f4c38286810dc22d14041866306e605841c4838700960acc1eb404b82a2169432b830b12be0d3416980d8806b018c043806108423564003800d009601f40408191032e102c1bb8469016e3474034876100ea0a7404c84a3035200d4033817b03f2090c04e80f5047203c44af82c109e20c541a781010166034c07080ff0c8603dc41d4101922a237c48988d7009a239207fc0b301a603842df864301ee259c4ba81571acd03de2ac84d70a1103862c485ef02020a0c3bb40d38f1a278c1e881008167083449d895901ba247c1c8847d050615642d940758096356400681e301820e244c7897d0ebe1fec1b8816080d30ddc2058063056610c4217814102a2195c1da80e3046e05da00ccc8d17f231c40848b46800f0034101806300320f5c0068061010601f4040876103220ddc2348d1d000e0a742518099013a07e40d480db01b202dc0338035076a03d4121823901e2257c16084f1062a0d3c03a8561129e01a43ab8763009a1d4a03ac38b00ea1d0c3c887790eb6083423e855d098101d609480ff034e160c4f382bf123101a606e8561129e1d12003c063001a06442348d1d00320f5c0cd865300c213545a280830736078c2d28241058e00140b081f9000d00963b889db0b0a25c200cc063085e003403e82b30c82194c0cd81510b4a12ac23f80b3001a0064040807d01060acc0a086570616190421880d9004a0ed4034821d060a0d32034c34b000a05841974025846e326c0bb8255004a034a031c063026a04cc2868075056619d2031c061001a0384041807d01020ddc07b83b50182022c0fc80631aa600bc0cd80f50b4e21b4254895f00d2106402c40f7801a01f4040840a81c3012c0068087095e01f4040809900ce102a043c19b0019011e18b804708c5007600e831e80eb08ec0064065842e0a52025c083001b002c006807500ca021c20a86510095021e005800d01ee1e6a032c00d0016351403287930f2e01d4005800d040a1c2c0fe87990f561e54030879f08fa0384043816681c3038427a800b001a19ac157809b0f4e1584579838d0f421e940908379068103de1858105095d0196006800b0f5a019403ac2b30f350196005800d0f2a1eac3cb804d0f3207ec38584f50f36002c006866b055e026c0a0830b0f4e022417f81990f4100ae1498064801b0034015404b8cae03da00cc2b309c2026a006c13500ea2bb468e800d002e0064045846902ca0acc042804b1a7900ae03a814f00ea002c0b483d702da0ad404c802b023e334408d806b01b204641da8144823f152408f811882db05b40058087095505a6159816882db01d425281698616006c08980d880eb01d40b480530e8e056a0b4c00b0a1a33e41fd820882cf12b40b384aa82c701ec03f802882c305a45888163160902460ba81711605012e1dc83bb01220a4c025818282bb158426c845d087105164468893066e225a088c3350f4500ee01d815c820b096c35d803d0209043601089cb137e0d743b6402183ea0082049c7cb0f8e1f343ea87af01261f4a01cc03900cd042e13a8287054e16e4130410589ee028a07bc10b160102365d18bc517be2fdc5f782dd01ed01c60ae8dcb02b500ae03d807f020a063a00ec2ef0635)))) (q (q (ReplayFast.packedGroup 6 0x33c0028d5b0ca6001c00d809b008603a40c9883103fa0054154801d00f200440078032802b0a7400384370a1a00fc00a40438136036406780cd1a2200146ad80070c6e00ac15882a9003a01e408b826b0033006410380af01fd006620181950031007606c80cd1ab6095c00180eb003a14cc08c402b9ab6001c21b850d035600ac24f8611007f0aac0d28066805710dc43081110205009e0ac8470803701a40b340198d82011a00ac0f902a50016002807b00fe030c06c840b061605ac099813501062e842868199036219aa002c027000e010c05b80d7018a03041878309002a0eac04d86570112022c04783bf015204d41e783c102662d141a382350146061c0cd801b049e36bc015800502c20062002c203000900660038019014a055c35b4019826604d409b81a7010e012400c808d18062eec5f3825d02150066196801907ce325a015c03f0056029463f403f826604c4042825d0431006e09981350a1a1a040cc865d075e01c200cc3eb0659005602180c1018a006400a80c911b500660cb803e802b010c1848057049a36bc1298641061e067c115829d0182031406b80b7004e001c04c80370036028c06d81870322012c00c805900c200ac6a680150316080c08081b312aa0dac4ae40618a1a05540c88099000e03dc10181f901ba0054080803b00c2060c0d9851303422534174891a80b31f543e587d703aa1c3a00cc01903460162025c0a30336064400d80991b5e001c02580910a1a03dc10181f9002a01dc04a8075025a06cc04f816d04f602c405e816f17d102c60b8850517d902560d381750161024600d829d012201140148681033219740ea86788123028c0cd8191030e0a7404a80b51a9a080c0c2800d06da037a025c0a3053a012c04887410179005628a8af9031e1224148801481972ca458481cf16ad02d60e581ff000902560d380b1010e000417a82110812032a038c0b50cfd01663e5870f06e60db43ed86110fa9015e02180c5061e0c2406b8ba10646331c1e080a30322006c1da8099006e036c003805700b234b415b865900e1015e00380570a1a34b414e82b7012a127c025c20300950296073811f01c1027e052809f180d02960528c99039e3122052c1730149032e5e48bbb18063014082856e8057062401540c9827207c4050c3bf006d02560508094817b0f8c5aa40b1980232540e78c44810f30cc5f081cf18e9021661e8c91039e2fe2026cc15168e18d45fc404b83f2003406f83a10099010e06c80cf019a012c20080430195012e06c80cf019a04fc6ad8027010e08b466a86410136094c02581f902f600d410d86710cfa1a0434483350249012e09f80d9019e34446ad8007010a01b431b80bb0a1a02c402581aa8163059c1bd812680970494005804a814b2d2c2828b56813f2ff42828c0a810f036406680cf000e331c01e83b907820a4c205817b14ba02c2033c7f30ffa1c5403387f080571d344a883611269009e6b2831301b203340678087004e09940b14027861a021c1898d11004e33a41fe84e6804f021c186819f000a009c1898d1101b2033419f822d07fa001c6af8cb5023203c401585110faa06bc05e4087804e0c4c688830d060e138c6608611040a0364066833f1ab61344003820304da02940fe80f3013e032405e8087106e25944638973027a06fc5e4408788b623243d38877116e021c44140f3926a274c40589d512c227144b78087837e021a04fc09f06c2002c45f40c9801621a205ecc03172a0734623409f80161cd2013c31301b2033c06683fd013e009c0b183d309cd009e04f80bd004e0c4c116830d073634446ad812d07360ff426880070232357c65a802b0a220614420883d05be203a04fc205004e037418683131a220c1c66084e301b203246ad822d07fa001c65a8203014a027c079810d00162282086c10d0e7206f438f410d854a101c30586090b7633c4086800b10f622ec27c81e102aa0582086c28d1069027e1cd809e81e7002c46640bd804e0e6c189822d061a0ff405e8d1101b2033419f8cb509ce03741e98ce901e6102c03d837e817b009c1cd83131a220364066833f061a0c1c66080dd0406081413680f3013f05e42a5402787fa0c4c183830d045a009c04f8335073634446ad84d1000e139c08c83d319d2102c03d80051abe32d40158511105620bc0c282df100d027e1cd8d1101b2033419f82d7000e139c08c8d5f196a0f4c674802b0816137403d800501e6027a013c313045a0c3418382d709c6009a04fcb8d168e2fe404f80bd0001032e099817b1955009e6888cc10ac20364066833f1ab60ff42688007040609b4052820501960454091810d0c86183c013832501e60e8c094874e804f1dbc01389cc82470cd400588b881973444102820304da33041cd8007036a032c0c48b8d168e323c5fc809f090e0f9c60a8cc91a6a109464640cb827e149c0918253019506d61018d5b066a06d419a8205040604fc6ad80070a4e06e400580ad001e06cc205877f10a106f622d813d180506e619a856107361f7c413818509ea2d8c10741b5884a201c41387a306a6116c5ca8c471322300a0d7c8371016115c41d418b8316037203bc03b00ee014a0d6cb37044a2cb2052c09d09fe02920d5c00b0f29069e5828b51039e2c920bbc22f190504b649c812d13b5040606e8101066a) (ReplayFast.packedGroup 5 0x14341dc83bb0782092c5a281e301c602ac2a68cbf01de080c0fc83af070600840bb80928007001400181eb000a000c2698009000a36ac1588009000a000c55d829d01b2033c0668d111ab6001400580130d7600f40ad80290a1a01b401688610039002e0ce816b017600f40a8400980060014004811d00823442004c0030132001401780cd019e02040bd83c1046d000e0038003086e000c00d8005000e02640a680391ab6036406680091a5a0ea4005800f00a2044401181bb01aa0372004c00b028a04440d180148007006c001825105520ac40028dab029e00140038d5b01b204fc688865100f2045c02f84eb02ce06345a2801102fe03f40048383004205843e740038006001400d8daa803b1e543ce87a10f2e1e9c08787aa8007006c154801d056200140038d5b027e000c1e183c5013a063415682571ab632f4688800502ca2d1407e83830042002c02680bf0f4100766718cf90772000a00dc01b000a026403e80810072102c6ad820300c9006e1548007000a026403e80810072102c1e483c10866000a000c031000215d42b885db0b26089c0a3811a8033001410184e8802f0b2c07e40158f561e543d0870b02ba1e9a008c14918d500260958303001206da002c00501860036003807f00f6020c056840a8013012400c40058012066c00280d7018a028a002c007000a00240cd80268013001400380110102005406b80c1001200dc0d483bf0782039410d80970035002600a801103f2236c10180c101ae02dc0c88197010201f40c3800505ae001c06d811d0cae03d414e833b034a003400e81650c82039403c81171abe0f5412883b5168a029c20b804504860f6468e819d002e007c00c800916122c0c57e82790315007e16b802502962f545e88bb31782007c0c5402585ae2c845998b19165a062c09781ad0b460c142fc8da31661005e46d82d7000e005c015801916122c0c57e8279004900ae46d82d717aa2f445d98bc1004a007e09789ef0b460c142fc81d0802f001c0a18017044e00642e885db0bae032c2d085ad0c36018c00f802504f2115c5a0805d16450096084802502be03ca00fcb1b025e2cf200ec437056e1964286803b0686013a006c05901be00340b4812101f5006e33a80a08033016c0188d9a802f05bc0c04015802205f40fc82031ab600140cb808100fa001c04c803508160f041e9816b01ca086c16484e70cfa19c40cc86890d1a19cc1a7838f09e606ec24c847b1145004600380110112022c00a80ad0769005609f8011802201ac01b801100d600143298d5b00de01b400f8017000e006c04d863700560ac4154801d00f20062008c11301b2)) (q (ReplayFast.packedGroup 2 0xe240558017016600840b0832a80030004004c0051b56000c0be40018012061c0018005000e026c651865700fa0204047813f0466066c0cb82ad040632fc00c80c700a613141c480d30156143402a8c5501da000459740098006096c1918259000a001c04d8ca30616195c3208141010204fc22580b90b16) (q (ReplayFast.packedGroup 1 0x1c1f98003000a026c05c813e800f000400384370002000c002800704aa104c09d8cef040632fc04d8ced01ca045c32b86410282070c09f80d100e6) (ReplayFast.packedGroup 0 0x1020e0034000c0010006328a000c0090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19076 : (runProg 6 (evenMask 217) (s19076,get4 s19076 0) p19076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h68 h70 h72 h76 h88 h90 h96 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u96 (R u92 (R u76 Z1426 76) 92) 96)
  have u84 := (R u96 (R u92 (R u76 Z1437 76) 92) 96)
  have u124 := (R u96 (R u92 (R u76 Z1439 76) 92) 96)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s19076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5276 u36 36) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5865,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2577 113),Z7287,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3735⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z5356,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨Z1941,Z6412,Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z7826 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4238 u84 84)⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R (R Z5479 u102 102) u124 124),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨Z2167,(R Z6758 u68 68),Z2167,Z2167⟩,Z3082,Z4712⟩,⟨⟨Z1072,(R (R (R Z5759 u36 36) u102 102) u124 124),Z1072,Z1072⟩,⟨(R Z2395 u102 102),(R Z7153 u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3420,Z5179⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5295 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1733 u36 36),(R (R Z6012 u68 68) u108 108),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2647,Z7421,Z2647,Z2647⟩,Z3797⟩,⟨⟨(R u1 Z415 1),(R (R Z5388 u102 102) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2033,Z6568,Z2033,Z2033⟩,Z2888,(R Z4314 u90 90)⟩,⟨⟨(R u79 Z751 79),(R (R Z5530 u90 90) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2191,(R Z6808 u68 68),Z2191,Z2191⟩,(R u127 Z3162 127),(R Z5072 u84 84)⟩,⟨⟨(R u24 Z1133 24),(R Z5780 u36 36),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2476,Z7178,Z2476,Z2476⟩,Z3517,(R Z5201 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5312 u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1799,Z6168,Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R Z7625 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3861⟩,⟨⟨(R u76 Z489 76),Z5409,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z2110,Z6632,Z2110,Z2110⟩,(R u113 Z2946 113),(R (R Z4416 u90 90) u124 124)⟩,⟨⟨Z877,(R Z5566 u90 90),Z877,Z877⟩,⟨Z2327,(R Z6862 u68 68),Z2327,Z2327⟩,(R Z3224 u128 128),Z5099⟩,⟨⟨Z1248,(R Z5801 u102 102),Z1248,Z1248⟩,⟨(R u113 Z2529 113),Z7217,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3579,(R Z5219 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),(R (R Z5331 u90 90) u102 102),(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1894,Z6260,Z1894,Z1894⟩,⟨Z2776,(R Z7761 u108 108),Z2776,Z2776⟩,Z4168⟩,⟨⟨(R u15 Z621 15),(R Z5440 u91 91),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2141,Z6700,Z2141,Z2141⟩,Z2990,(R Z4606 u102 102)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5621 u91 91) u102 102),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z2357,Z7050,Z2357,Z2357⟩,(R u63 Z3270 63),(R Z5154 u36 36)⟩,⟨⟨(R Z1366 u28 28),Z5825,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2545 49),Z7261,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3651,(R (R Z5243 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5280 u84 84) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5871 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z7291,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3759⟩,⟨⟨(R u79 (R u72 Z328 72) 79),(R (R Z5373 u36 36) u102 102),(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1984,(R Z6432 u108 108),Z1984,Z1984⟩,⟨(R u127 Z2850 127),Z7839,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4246 u84 84) u124 124)⟩,⟨⟨(R u70 Z715 70),Z5494,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z2171,(R Z6762 u68 68),Z2171,Z2171⟩,(R Z3093 u28 28),(R Z4724 u124 124)⟩,⟨⟨(R u24 Z1077 24),(R Z5765 u36 36),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2400 u102 102),Z7160,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3456,Z5186⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5299 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1737,(R Z6028 u68 68),Z1737,Z1737⟩,⟨(R Z2670 u36 36),(R Z7482 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3823⟩,⟨⟨(R u65 Z440 65),(R Z5395 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u72 Z2063 72),(R Z6584 u108 108),(R u72 Z2063 72),(R u72 Z2063 72)⟩,(R (R Z2907 u88 88) u128 128),Z4356⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5549 u36 36) u90 90) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2237 u108 108),(R Z6816 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3194,Z5076⟩,⟨⟨(R (R Z1176 u88 88) u95 95),(R Z5785 u36 36),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7184,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3547,(R Z5205 u84 84)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5317 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1814,Z6196,Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z7630,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3873⟩,⟨⟨Z512,(R Z5413 u124 124),Z512,Z512⟩,⟨Z2121,Z6648,Z2121,Z2121⟩,(R u113 Z2955 113),(R (R Z4556 u36 36) u102 102)⟩,⟨⟨Z888,(R Z5572 u90 90),Z888,Z888⟩,⟨Z2344,(R (R Z6875 u68 68) u108 108),Z2344,Z2344⟩,(R u63 Z3238 63),(R Z5109 u90 90)⟩,⟨⟨(R (R Z1285 u90 90) u91 91),(R Z5806 u102 102),(R (R Z1285 u90 90) u91 91),(R (R Z1285 u90 90) u91 91)⟩,⟨(R u113 Z2533 113),Z7223,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3595,(R (R (R Z5225 u36 36) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5336 u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1919 u102 102),Z6280,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2794,Z7767,Z2794,Z2794⟩,(R Z4184 u124 124)⟩,⟨⟨(R u15 Z634 15),(R (R Z5464 u36 36) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2145,(R Z6731 u68 68),Z2145,Z2145⟩,(R (R Z3014 u90 90) u124 124),Z4628⟩,⟨⟨(R u24 Z976 24),(R (R Z5650 u91 91) u124 124),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2361,Z7097,Z2361,Z2361⟩,Z3320,(R Z5159 u102 102)⟩,⟨⟨(R Z1469 u30 30),Z5838,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2549 49),Z7269,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3672,(R (R Z5249 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5284 u84 84) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z7331,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3763⟩,⟨⟨(R u79 Z340 79),(R Z5377 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z2006,Z6536,Z2006,Z2006⟩,⟨Z2860,(R Z7845 u108 108),Z2860,Z2860⟩,(R Z4274 u36 36)⟩,⟨⟨(R u15 Z727 15),Z5503,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2181,(R Z6775 u68 68),Z2181,Z2181⟩,(R Z3097 u28 28),(R (R Z5060 u84 84) u91 91)⟩,⟨⟨(R u94 (R u70 Z1110 70) 94),(R Z5771 u36 36),(R u94 (R u70 Z1110 70) 94),(R u94 (R u70 Z1110 70) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7165 u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3488,(R Z5192 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5303 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1759 u102 102),Z6132,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2685,Z7596,Z2685,Z2685⟩,Z3841⟩,⟨⟨(R u65 Z449 65),Z5400,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u72 Z2074 72),Z6600,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z2912,(R Z4364 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5553 u90 90) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2243,(R Z6842 u68 68),Z2243,Z2243⟩,(R Z3203 u30 30),Z5081⟩,⟨⟨(R u24 Z1186 24),(R Z5790 u102 102),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u49 Z2514 49),Z7189,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3563,(R (R Z5209 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5321,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1850,(R Z6216 u108 108),Z1850,Z1850⟩,⟨(R u113 Z2744 113),(R Z7743 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3879⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5417 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z2131,Z6668,Z2131,Z2131⟩,Z2965,(R Z4568 u36 36)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5577 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2349,(R Z6880 u68 68),Z2349,Z2349⟩,(R u127 Z3255 127),(R (R Z5113 u90 90) u124 124)⟩,⟨⟨Z1298,(R Z5810 u102 102),Z1298,Z1298⟩,⟨(R u113 Z2537 113),Z7249,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632,(R (R Z5229 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5340 u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1925,Z6312,Z1925,Z1925⟩,⟨(R Z2803 u102 102),(R Z7787 u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩,(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u79 Z659 79),(R Z5468 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2149,(R Z6747 u68 68),Z2149,Z2149⟩,Z3018,(R Z4668 u124 124)⟩,⟨⟨(R u24 Z983 24),(R (R Z5678 u102 102) u124 124),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2366,Z7104,Z2366,Z2366⟩,Z3352,(R (R Z5163 u102 102) u124 124)⟩,⟨⟨(R u94 Z1479 94),Z5853,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2569 113),(R Z7273 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3690,(R (R (R Z5268 u36 36) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5290 u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5992 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z7391 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3773⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z5381 u36 36),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z2028,(R Z6552 u108 108),Z2028,Z2028⟩,⟨(R u24 Z2877 24),Z7852,(R u24 Z2877 24),(R u24 Z2877 24)⟩,Z4299⟩,⟨⟨(R u15 Z741 15),(R Z5508 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2185 u108 108),(R Z6783 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u63 Z3127 63),(R Z5067 u84 84)⟩,⟨⟨(R u70 Z1121 70),(R Z5775 u36 36),(R u70 Z1121 70),(R u70 Z1121 70)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7171,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3495,(R Z5196 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z5308 u84 84) u124 124),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1765,(R Z6152 u108 108),Z1765,Z1765⟩,⟨(R (R Z2699 u84 84) u124 124),Z7617,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,Z3854⟩,⟨⟨Z478,Z5405,Z478,Z478⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,(R u49 Z2932 49),(R Z4400 u90 90)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5557 u90 90) u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6847 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,Z3220,(R Z5086 u124 124)⟩,⟨⟨(R (R u24 (R Z1206 u8 8) 24) u32 32),(R (R Z5794 u102 102) u124 124),(R (R u24 (R Z1206 u8 8) 24) u32 32),(R (R u24 (R Z1206 u8 8) 24) u32 32)⟩,⟨(R u113 Z2525 113),(R Z7197 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3574,(R Z5214 u84 84)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5326,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6232,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2768,Z7755,Z2768,Z2768⟩,Z3885⟩,⟨⟨(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R Z5428 u90 90),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u68 68) 76) u80 80) u108 108)⟩,⟨Z2137,(R Z6684 u108 108),Z2137,Z2137⟩,Z2981,(R (R Z4584 u36 36) u124 124)⟩,⟨⟨Z940,(R Z5583 u90 90),Z940,Z940⟩,⟨Z2353,Z7043,Z2353,Z2353⟩,(R u63 Z3265 63),(R Z5129 u102 102)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R (R Z5814 u102 102) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2541,Z7254,Z2541,Z2541⟩,Z3639,(R (R (R Z5233 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5349 u91 91),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1930,(R Z6332 u108 108),Z1930,Z1930⟩,⟨(R u63 Z2814 63),Z7806,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4218 u84 84) u102 102)⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R Z5472 u36 36),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨Z2153,(R Z6754 u68 68),Z2153,Z2153⟩,(R u63 Z3037 63),Z4692⟩,⟨⟨Z1046,(R (R Z5755 u36 36) u102 102),Z1046,Z1046⟩,⟨Z2380,Z7133,Z2380,Z2380⟩,Z3413,(R Z5170 u124 124)⟩,⟨⟨(R u96 (R u94 Z1528 94) 96),Z5857,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u113 Z2573 113),(R Z7283 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3704,(R (R Z5272 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5277 u84 84) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 (R u94 Z1541 94) 96),(R Z5868 u124 124),(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2593,Z7288,Z2593,Z2593⟩,Z3739⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z5359,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1948 u6 6),Z6416,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u127 Z2840 127),Z7829,(R u127 Z2840 127),(R u127 Z2840 127)⟩,(R Z4240 u84 84)⟩,⟨⟨(R (R Z697 u6 6) u30 30),Z5488,(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨Z2168,(R (R Z6759 u68 68) u108 108),Z2168,Z2168⟩,Z3083,(R Z4716 u124 124)⟩,⟨⟨Z1074,(R (R Z5760 u36 36) u102 102),Z1074,Z1074⟩,⟨(R Z2396 u102 102),Z7157,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3451,Z5183⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5296 u84 84) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1734 u36 36),(R Z6016 u68 68),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2654,(R Z7448 u108 108),Z2654,Z2654⟩,Z3799⟩,⟨⟨(R u1 Z426 1),(R Z5389 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z2038,Z6572,Z2038,Z2038⟩,Z2891,(R Z4318 u91 91)⟩,⟨⟨(R u79 Z753 79),(R (R Z5544 u36 36) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2204,(R Z6810 u68 68),Z2204,Z2204⟩,(R u127 Z3164 127),Z5073⟩,⟨⟨Z1155,(R (R Z5781 u36 36) u124 124),Z1155,Z1155⟩,⟨Z2477,Z7181,Z2477,Z2477⟩,Z3524,(R Z5202 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5313 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1800,Z6172,Z1800,Z1800⟩,⟨(R u113 Z2727 113),(R Z7626 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3863⟩,⟨⟨(R u76 Z498 76),(R Z5410 u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z2112,(R Z6636 u108 108),Z2112,Z2112⟩,(R u113 Z2947 113),(R (R Z4464 u91 91) u124 124)⟩,⟨⟨Z878,(R Z5567 u90 90),Z878,Z878⟩,⟨Z2341,(R Z6866 u68 68),Z2341,Z2341⟩,(R u63 Z3232 63),(R Z5100 u124 124)⟩,⟨⟨Z1260,(R Z5802 u102 102),Z1260,Z1260⟩,⟨(R u113 Z2530 113),Z7218,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3589,(R (R Z5220 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),(R Z5332 u90 90),(R (R (R Z167 u8 8) u12 12) u36 36),(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1896,Z6264,Z1896,Z1896⟩,⟨Z2778,(R Z7762 u108 108),Z2778,Z2778⟩,Z4174⟩,⟨⟨(R u15 Z622 15),(R Z5444 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2142,Z6704,Z2142,Z2142⟩,Z2997,(R Z4609 u102 102)⟩,⟨⟨(R u24 Z971 24),(R Z5640 u91 91),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2358,Z7051,Z2358,Z2358⟩,(R u63 Z3272 63),(R Z5156 u36 36)⟩,⟨⟨Z1447,(R Z5833 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z7263,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3661,(R (R Z5244 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5281 u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5872 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z7292,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3760⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R Z5374 u36 36),(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1989,Z6436,Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z7841,(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4248 u84 84) u124 124)⟩,⟨⟨(R u94 Z716 94),Z5495,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2172,(R Z6763 u68 68),Z2172,Z2172⟩,(R Z3094 u28 28),(R Z5057 u84 84)⟩,⟨⟨(R u24 Z1080 24),(R Z5768 u36 36),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7162,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3458,Z5187⟩⟩,⟨⟨⟨Z35,(R Z5300 u84 84),Z35,Z35⟩,⟨Z1752,Z6104,Z1752,Z1752⟩,⟨(R Z2671 u36 36),Z7483,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3827⟩,⟨⟨(R u65 Z441 65),Z5397,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u72 Z2065 72),Z6588,(R u72 Z2065 72),(R u72 Z2065 72)⟩,(R (R Z2909 u88 88) u128 128),Z4358⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5550 u36 36) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2238 u108 108),(R Z6817 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3199 u30 30),(R Z5078 u36 36)⟩,⟨⟨(R (R Z1179 u88 88) u95 95),(R (R Z5786 u36 36) u124 124),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2504 u80 80) u128 128),Z7185,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3550,(R (R Z5206 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5318 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1817,Z6200,Z1817,Z1817⟩,⟨(R u113 Z2738 113),Z7631,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3874⟩,⟨⟨(R u15 Z531 15),Z5414,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2122,(R Z6656 u108 108),Z2122,Z2122⟩,(R u113 Z2956 113),(R Z4560 u36 36)⟩,⟨⟨Z889,(R Z5573 u90 90),Z889,Z889⟩,⟨Z2345,(R (R Z6876 u68 68) u108 108),Z2345,Z2345⟩,(R u63 Z3247 63),(R Z5110 u90 90)⟩,⟨⟨(R Z1286 u90 90),(R Z5807 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2534 113),Z7224,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3596,(R (R (R Z5226 u84 84) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z5337 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1920 u102 102),Z6284,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2800 u102 102),Z7768,(R Z2800 u102 102),(R Z2800 u102 102)⟩,(R Z4190 u84 84)⟩,⟨⟨(R u79 Z647 79),(R Z5465 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2146,(R Z6732 u68 68),Z2146,Z2146⟩,(R (R Z3015 u90 90) u124 124),Z4634⟩,⟨⟨(R u24 Z977 24),(R Z5674 u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2362,Z7098,Z2362,Z2362⟩,Z3324,(R Z5160 u102 102)⟩,⟨⟨(R Z1470 u30 30),Z5843,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2550 49),Z7270,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3680,(R Z5254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5285 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z7380,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3765⟩,⟨⟨(R u79 Z343 79),(R Z5378 u36 36),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z2009,Z6540,Z2009,Z2009⟩,⟨Z2871,(R Z7847 u108 108),Z2871,Z2871⟩,(R Z4276 u36 36)⟩,⟨⟨(R u15 Z731 15),(R Z5504 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2182,(R Z6776 u68 68),Z2182,Z2182⟩,Z3124,(R Z5061 u84 84)⟩,⟨⟨(R u94 Z1111 94),(R (R Z5772 u36 36) u124 124),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7166 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3489,(R Z5193 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5304 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1760 u102 102),Z6136,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2695 u84 84) u124 124),Z7601,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,Z3842⟩,⟨⟨(R u65 Z450 65),(R Z5401 u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u72 Z2075 72),Z6604,(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R u49 Z2920 49),Z4366⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5554 u90 90) u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2245,(R (R Z6843 u68 68) u108 108),Z2245,Z2245⟩,(R u94 Z3210 94),Z5083⟩,⟨⟨(R u24 Z1189 24),(R Z5791 u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u49 Z2515 49),Z7192,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3564,(R Z5210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5323,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1856,Z6220,Z1856,Z1856⟩,⟨(R u113 Z2745 113),(R Z7749 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3880⟩,⟨⟨(R u79 Z551 79),(R (R Z5421 u36 36) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2133,Z6672,Z2133,Z2133⟩,Z2971,(R Z4572 u36 36)⟩,⟨⟨(R Z915 u90 90),(R (R Z5579 u90 90) u124 124),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2350,(R Z6881 u68 68),Z2350,Z2350⟩,(R u127 Z3257 127),(R (R Z5117 u36 36) u91 91)⟩,⟨⟨Z1308,(R Z5811 u102 102),Z1308,Z1308⟩,⟨(R u113 Z2538 113),Z7251,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3633,(R (R Z5230 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5342 u36 36) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1926,Z6316,Z1926,Z1926⟩,⟨(R Z2804 u102 102),(R Z7789 u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z4206 u84 84)⟩,⟨⟨(R u79 Z660 79),(R Z5469 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2150,(R Z6748 u68 68),Z2150,Z2150⟩,(R u63 Z3024 63),Z4676⟩,⟨⟨Z986,Z5702,Z986,Z986⟩,⟨Z2368,Z7105,Z2368,Z2368⟩,Z3357,(R Z5164 u102 102)⟩,⟨⟨(R u94 Z1481 94),Z5854,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2570 113),Z7275,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3697,(R (R Z5269 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5292 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5996 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z7392,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3774⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R Z5383 u102 102),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z2029,Z6556,Z2029,Z2029⟩,(R u24 Z2878 24),Z4302⟩,⟨⟨(R u79 Z747 79),(R (R Z5518 u90 90) u91 91),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2186 u108 108),(R (R Z6788 u68 68) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u63 Z3128 63),(R Z5069 u84 84)⟩,⟨⟨(R u94 (R u70 Z1122 70) 94),(R Z5776 u36 36),(R u94 (R u70 Z1122 70) 94),(R u94 (R u70 Z1122 70) 94)⟩,⟨Z2454,Z7172,Z2454,Z2454⟩,Z3496,(R (R Z5198 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z5309 u84 84),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1784,Z6156,Z1784,Z1784⟩,⟨Z2700,(R Z7618 u108 108),Z2700,Z2700⟩,Z3858⟩,⟨⟨(R Z481 u12 12),(R Z5406 u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z2096,Z6620,Z2096,Z2096⟩,Z2935,(R (R Z4413 u90 90) u124 124)⟩,⟨⟨Z864,(R Z5562 u90 90),Z864,Z864⟩,⟨Z2295,(R Z6856 u68 68),Z2295,Z2295⟩,(R u94 Z3221 94),Z5087⟩,⟨⟨(R (R u24 (R Z1207 u8 8) 24) u32 32),(R Z5796 u102 102),(R (R u24 (R Z1207 u8 8) 24) u32 32),(R (R u24 (R Z1207 u8 8) 24) u32 32)⟩,⟨(R u113 Z2526 113),Z7198,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3575,(R Z5215 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),(R (R Z5327 u90 90) u91 91),(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6236,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2769,Z7756,Z2769,Z2769⟩,Z3886⟩,⟨⟨Z618,(R (R Z5429 u90 90) u124 124),Z618,Z618⟩,⟨Z2138,(R Z6688 u108 108),Z2138,Z2138⟩,Z2984,(R Z4588 u36 36)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5584 u90 90) u124 124),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z2354,Z7044,Z2354,Z2354⟩,(R u63 Z3266 63),(R Z5136 u124 124)⟩,⟨⟨(R Z1362 u28 28),(R (R Z5816 u102 102) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u49 Z2542 49),Z7255,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3641,(R (R Z5234 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),(R (R Z5350 u91 91) u124 124),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1932,Z6336,Z1932,Z1932⟩,⟨(R u63 Z2815 63),Z7813,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4222 u84 84)⟩,⟨⟨(R Z693 u6 6),(R Z5475 u102 102),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z2154,(R Z6755 u68 68),Z2154,Z2154⟩,(R u127 Z3056 127),Z4698⟩,⟨⟨Z1052,(R (R Z5756 u36 36) u102 102),Z1052,Z1052⟩,⟨Z2381,Z7134,Z2381,Z2381⟩,Z3415,Z5173⟩,⟨⟨(R u96 (R u94 Z1529 94) 96),(R Z5860 u124 124),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u113 Z2574 113),(R Z7284 u108 108),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3706,(R (R Z5273 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5278 u84 84) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5869 u124 124),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2594,Z7289,Z2594,Z2594⟩,Z3756⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z5360,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1950 u6 6),Z6420,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u127 Z2841 127),(R Z7833 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R Z4242 u84 84)⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z5490,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨Z2169,(R Z6760 u68 68),Z2169,Z2169⟩,Z3085,Z4718⟩,⟨⟨Z1075,(R Z5762 u36 36),Z1075,Z1075⟩,⟨Z2397,(R Z7158 u108 108),Z2397,Z2397⟩,Z3452,Z5184⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5297 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1735 u36 36),(R Z6020 u68 68),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2665,Z7472,Z2665,Z2665⟩,Z3800⟩,⟨⟨(R u65 Z434 65),Z5390,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z2044,Z6576,Z2044,Z2044⟩,Z2897,Z4322⟩,⟨⟨(R u79 Z755 79),(R (R Z5545 u36 36) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2212,(R Z6814 u68 68),Z2212,Z2212⟩,(R u127 Z3166 127),(R Z5074 u90 90)⟩,⟨⟨Z1168,(R Z5783 u36 36),Z1168,Z1168⟩,⟨Z2478,Z7182,Z2478,Z2478⟩,Z3536,(R Z5203 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z5314 u91 91),Z88,Z88⟩,⟨Z1809,Z6176,Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z7627,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3866⟩,⟨⟨(R u76 Z500 76),Z5411,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z2115,Z6640,Z2115,Z2115⟩,(R u113 Z2952 113),(R Z4476 u36 36)⟩,⟨⟨Z881,(R Z5568 u90 90),Z881,Z881⟩,⟨Z2342,(R Z6867 u68 68),Z2342,Z2342⟩,(R u63 Z3233 63),(R (R Z5105 u36 36) u90 90)⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z5803 u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u113 Z2531 113),Z7220,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3591,(R Z5221 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5333 u90 90),Z194,Z194⟩,⟨Z1897,Z6272,Z1897,Z1897⟩,⟨Z2781,Z7765,Z2781,Z2781⟩,Z4175⟩,⟨⟨(R u15 Z630 15),Z5450,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2143,Z6708,Z2143,Z2143⟩,Z3008,(R Z4617 u102 102)⟩,⟨⟨Z973,(R Z5647 u91 91),Z973,Z973⟩,⟨Z2359,Z7066,Z2359,Z2359⟩,Z3317,(R Z5157 u102 102)⟩,⟨⟨Z1465,(R Z5835 u124 124),Z1465,Z1465⟩,⟨(R u49 Z2547 49),Z7264,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663,(R (R (R Z5245 u84 84) u91 91) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5282 u84 84) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5934 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z7324,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3761⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R Z5375 u36 36),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z2001,Z6440,Z2001,Z2001⟩,⟨Z2855,(R Z7843 u108 108),Z2855,Z2855⟩,(R Z4250 u84 84)⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z5496,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨Z2179,(R Z6766 u68 68),Z2179,Z2179⟩,(R Z3095 u28 28),(R Z5058 u84 84)⟩,⟨⟨Z1083,(R Z5769 u36 36),Z1083,Z1083⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7163 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5301 u84 84) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1753,Z6108,Z1753,Z1753⟩,⟨(R Z2673 u36 36),Z7485,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3829⟩,⟨⟨(R u65 Z446 65),Z5398,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u72 Z2066 72),Z6592,(R u72 Z2066 72),(R u72 Z2066 72)⟩,(R (R Z2910 u88 88) u128 128),Z4360⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5551 u90 90) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2240 u108 108),(R Z6840 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3200 u30 30),(R Z5079 u102 102)⟩,⟨⟨(R (R Z1180 u88 88) u95 95),(R Z5787 u36 36),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z7186,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3551,(R Z5207 u84 84)⟩⟩,⟨⟨⟨Z113,Z5319,Z113,Z113⟩,⟨Z1845,Z6204,Z1845,Z1845⟩,⟨(R u113 Z2739 113),Z7632,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3875⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5415 u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z2125,Z6660,Z2125,Z2125⟩,(R u113 Z2958 113),(R Z4562 u36 36)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5574 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2347,(R Z6878 u68 68),Z2347,Z2347⟩,(R u127 Z3253 127),(R Z5111 u90 90)⟩,⟨⟨Z1296,(R Z5808 u102 102),Z1296,Z1296⟩,⟨(R u113 Z2535 113),Z7225,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613,(R (R Z5227 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5338 u90 90) u124 124),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1922 u102 102),Z6288,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2801,Z7774,Z2801,Z2801⟩,(R Z4194 u84 84)⟩,⟨⟨(R u79 Z648 79),(R Z5466 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2147,(R Z6735 u68 68),Z2147,Z2147⟩,(R Z3016 u90 90),Z4652⟩,⟨⟨Z980,(R Z5675 u102 102),Z980,Z980⟩,⟨Z2363,Z7100,Z2363,Z2363⟩,Z3345,(R Z5161 u102 102)⟩,⟨⟨(R Z1471 u30 30),(R Z5845 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2551 49),Z7271,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3682,(R Z5255 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5288 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5972 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7388 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3767⟩,⟨⟨(R u79 Z344 79),(R Z5379 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z2025,Z6544,Z2025,Z2025⟩,⟨(R u24 Z2872 24),Z7850,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z4286⟩,⟨⟨(R u15 Z732 15),Z5505,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z2183 u108 108),(R Z6777 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u63 Z3125 63),(R (R Z5063 u36 36) u84 84)⟩,⟨⟨(R u70 Z1112 70),(R Z5773 u36 36),(R u70 Z1112 70),(R u70 Z1112 70)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7168,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3491,(R (R Z5194 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5305 u84 84) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1761 u102 102),Z6140,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2697 u84 84) u124 124),Z7604,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,Z3847⟩,⟨⟨(R u65 Z452 65),Z5402,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u72 Z2076 72),Z6608,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u49 Z2921 49),(R (R Z4384 u36 36) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5555 u90 90) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2248,(R Z6844 u68 68),Z2248,Z2248⟩,(R u94 Z3212 94),Z5084⟩,⟨⟨(R u24 Z1195 24),(R Z5792 u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2516 49),Z7193,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3566,(R (R Z5212 u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5324,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6224,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2753,Z7753,Z2753,Z2753⟩,Z3881⟩,⟨⟨(R u79 Z556 79),(R Z5425 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2135,(R Z6676 u108 108),Z2135,Z2135⟩,Z2977,(R Z4576 u36 36)⟩,⟨⟨Z917,(R Z5581 u90 90),Z917,Z917⟩,⟨Z2351,(R Z6882 u68 68),Z2351,Z2351⟩,(R u127 Z3260 127),(R (R Z5118 u91 91) u102 102)⟩,⟨⟨(R (R Z1309 u28 28) u30 30),(R (R Z5812 u102 102) u124 124),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u113 Z2539 113),(R Z7252 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3635,(R (R Z5231 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5345 u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1927,Z6320,Z1927,Z1927⟩,⟨(R Z2805 u102 102),Z7793,(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R (R Z4214 u36 36) u84 84)⟩,⟨⟨Z669,(R Z5470 u36 36),Z669,Z669⟩,⟨Z2151,(R Z6749 u68 68),Z2151,Z2151⟩,(R u63 Z3025 63),Z4680⟩,⟨⟨(R u24 Z989 24),Z5704,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2375,Z7131,Z2375,Z2375⟩,Z3359,Z5166⟩,⟨⟨(R u94 Z1482 94),(R Z5855 u124 124),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2571 113),Z7276,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3701,(R (R Z5270 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5293 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6000 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z7394,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3793⟩,⟨⟨Z406,(R Z5385 u102 102),Z406,Z406⟩,⟨Z2030,Z6560,Z2030,Z2030⟩,Z2880,(R Z4306 u124 124)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5519 u90 90) u91 91) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2187,(R Z6791 u68 68),Z2187,Z2187⟩,(R u63 Z3140 63),(R Z5070 u84 84)⟩,⟨⟨Z1129,(R (R Z5777 u36 36) u124 124),Z1129,Z1129⟩,⟨Z2465,Z7173,Z2465,Z2465⟩,Z3498,(R (R Z5199 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z5310 u84 84) u124 124),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1788 u36 36),Z6160,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2706 49),(R Z7623 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3859⟩,⟨⟨(R Z483 u12 12),Z5407,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z2107,Z6624,Z2107,Z2107⟩,(R u113 Z2940 113),(R (R Z4414 u90 90) u124 124)⟩,⟨⟨Z875,(R Z5563 u90 90),Z875,Z875⟩,⟨Z2300,(R (R Z6858 u68 68) u108 108),Z2300,Z2300⟩,(R u94 Z3222 94),(R Z5092 u36 36)⟩,⟨⟨Z1235,(R Z5797 u102 102),Z1235,Z1235⟩,⟨(R u113 Z2527 113),Z7199,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3577,(R Z5216 u84 84)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z5328 u90 90),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1873,Z6244,Z1873,Z1873⟩,⟨Z2773,Z7758,Z2773,Z2773⟩,(R Z4122 u84 84)⟩,⟨⟨(R u15 Z619 15),(R (R Z5433 u36 36) u91 91),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2139,Z6692,Z2139,Z2139⟩,Z2986,(R Z4590 u102 102)⟩,⟨⟨(R (R Z965 u84 84) u91 91),(R Z5585 u90 90),(R (R Z965 u84 84) u91 91),(R (R Z965 u84 84) u91 91)⟩,⟨Z2355,Z7046,Z2355,Z2355⟩,(R u63 Z3267 63),(R Z5151 u36 36)⟩,⟨⟨(R Z1363 u28 28),Z5823,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2543 49),Z7256,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3642,(R (R (R Z5237 u36 36) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u72 (R u70 Z276 70) 72),(R Z5351 u91 91),(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1935,Z6340,Z1935,Z1935⟩,⟨(R u63 Z2826 63),Z7819,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4230 u84 84)⟩,⟨⟨(R Z694 u30 30),(R Z5477 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2155,(R Z6756 u68 68),Z2155,Z2155⟩,(R u127 Z3061 127),(R Z4704 u124 124)⟩,⟨⟨Z1070,(R (R Z5757 u36 36) u102 102),Z1070,Z1070⟩,⟨Z2386,Z7136,Z2386,Z2386⟩,Z3417,Z5174⟩,⟨⟨(R u96 (R u94 Z1530 94) 96),Z5861,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u113 Z2575 113),(R Z7285 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3719,(R (R Z5274 u36 36) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5279 u84 84) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5870,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2595 49),Z7290,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3758⟩,⟨⟨(R u15 Z320 15),(R Z5361 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1978,Z6428,Z1978,Z1978⟩,⟨(R u127 Z2847 127),(R Z7836 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z4244 u84 84)⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z5491,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨Z2170,(R Z6761 u68 68),Z2170,Z2170⟩,Z3092,(R Z4722 u124 124)⟩,⟨⟨Z1076,(R Z5764 u36 36),Z1076,Z1076⟩,⟨(R Z2398 u102 102),Z7159,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3454,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5298 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1736 u36 36),(R Z6024 u68 68),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2668 u36 36),(R Z7481 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3813⟩,⟨⟨(R u65 Z437 65),Z5393,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6580,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,(R Z2906 u128 128),(R Z4332 u36 36)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R (R Z5547 u36 36) u90 90),(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R Z2236 u108 108),(R Z6815 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3177,(R Z5075 u91 91)⟩,⟨⟨Z1174,(R (R Z5784 u36 36) u124 124),Z1174,Z1174⟩,⟨Z2479,(R Z7183 u108 108),Z2479,Z2479⟩,Z3546,(R Z5204 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5315,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1812,Z6184,Z1812,Z1812⟩,⟨(R u113 Z2732 113),Z7628,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3868⟩,⟨⟨(R Z510 u90 90),Z5412,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z2116,Z6644,Z2116,Z2116⟩,(R u113 Z2953 113),Z4492⟩,⟨⟨Z887,(R (R Z5570 u90 90) u124 124),Z887,Z887⟩,⟨Z2343,(R (R Z6874 u68 68) u108 108),Z2343,Z2343⟩,(R u63 Z3237 63),(R (R Z5106 u90 90) u102 102)⟩,⟨⟨(R (R Z1283 u90 90) u91 91),(R Z5804 u102 102),(R (R Z1283 u90 90) u91 91),(R (R Z1283 u90 90) u91 91)⟩,⟨(R u113 Z2532 113),(R Z7222 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3593,(R (R Z5223 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5335 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1918 u102 102),(R Z6276 u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2790,Z7766,Z2790,Z2790⟩,Z4178⟩,⟨⟨(R u15 Z632 15),Z5451,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2144,Z6712,Z2144,Z2144⟩,(R (R Z3013 u90 90) u124 124),(R Z4620 u102 102)⟩,⟨⟨Z974,(R Z5649 u91 91),Z974,Z974⟩,⟨Z2360,Z7080,Z2360,Z2360⟩,Z3318,(R Z5158 u102 102)⟩,⟨⟨(R Z1468 u30 30),(R Z5837 u124 124),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2548 49),Z7268,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3665,(R (R Z5248 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5283 u84 84) u102 102) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z7330,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3762⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R Z5376 u36 36),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z2002,Z6448,Z2002,Z2002⟩,⟨Z2859,(R Z7844 u108 108),Z2859,Z2859⟩,Z4254⟩,⟨⟨(R u15 Z726 15),Z5498,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2180,(R (R Z6774 u68 68) u108 108),Z2180,Z2180⟩,(R Z3096 u28 28),(R (R Z5059 u84 84) u90 90)⟩,⟨⟨(R u24 Z1089 24),(R Z5770 u36 36),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7164 u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3465,Z5189⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5302 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1754,Z6120,Z1754,Z1754⟩,⟨Z2679,Z7488,Z2679,Z2679⟩,Z3830⟩,⟨⟨(R u65 Z447 65),Z5399,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2073,Z6596,Z2073,Z2073⟩,(R (R Z2911 u88 88) u128 128),(R Z4362 u124 124)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5552 u90 90) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2241,(R Z6841 u68 68),Z2241,Z2241⟩,(R Z3201 u30 30),Z5080⟩,⟨⟨(R u24 Z1183 24),(R (R Z5788 u36 36) u124 124),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u49 Z2509 49),Z7187,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3553,(R (R Z5208 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5320,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1847,Z6212,Z1847,Z1847⟩,⟨(R u113 Z2743 113),(R Z7736 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3878⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5416,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z2130,Z6664,Z2130,Z2130⟩,Z2961,(R Z4564 u36 36)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5575 u90 90) u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2348,(R Z6879 u68 68),Z2348,Z2348⟩,(R u127 Z3254 127),(R Z5112 u90 90)⟩,⟨⟨Z1297,(R (R Z5809 u102 102) u124 124),Z1297,Z1297⟩,⟨(R u113 Z2536 113),Z7226,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3620,(R (R Z5228 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5339 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1923,Z6292,Z1923,Z1923⟩,⟨(R Z2802 u102 102),Z7778,(R Z2802 u102 102),(R Z2802 u102 102)⟩,(R Z4196 u84 84)⟩,⟨⟨(R u79 Z657 79),(R Z5467 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2148,(R Z6746 u68 68),Z2148,Z2148⟩,(R (R Z3017 u90 90) u124 124),Z4660⟩,⟨⟨(R u24 Z982 24),(R Z5676 u102 102),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2364,(R Z7102 u108 108),Z2364,Z2364⟩,Z3351,(R Z5162 u102 102)⟩,⟨⟨(R u94 Z1478 94),Z5846,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2568 113),Z7272,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3686,(R (R Z5256 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5289 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z7389 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3769⟩,⟨⟨(R u79 Z346 79),(R (R Z5380 u36 36) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z2027,Z6548,Z2027,Z2027⟩,⟨(R u24 Z2875 24),Z7851,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z4288⟩,⟨⟨(R u15 Z734 15),(R Z5506 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2184 u108 108),(R Z6778 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u63 Z3126 63),(R (R Z5064 u84 84) u102 102)⟩,⟨⟨(R u94 (R u70 Z1119 70) 94),(R Z5774 u36 36),(R u94 (R u70 Z1119 70) 94),(R u94 (R u70 Z1119 70) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7170,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3493,(R (R Z5195 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5307 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1763 u102 102),Z6148,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z7613 u108 108),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,Z3848⟩,⟨⟨Z459,Z5404,Z459,Z459⟩,⟨(R Z2077 u102 102),(R Z6612 u108 108),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u49 Z2930 49),(R Z4398 u90 90)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5556 u90 90) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2254,(R Z6846 u68 68),Z2254,Z2254⟩,(R u94 Z3213 94),Z5085⟩,⟨⟨(R (R u24 (R Z1203 u8 8) 24) u32 32),(R Z5793 u102 102),(R (R u24 (R Z1203 u8 8) 24) u32 32),(R (R u24 (R Z1203 u8 8) 24) u32 32)⟩,⟨(R u49 Z2524 49),Z7195,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3572,(R (R Z5213 u84 84) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5325 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6228,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2767,(R Z7754 u108 108),Z2767,Z2767⟩,Z3882⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z5427 u90 90),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z2136,(R Z6680 u108 108),Z2136,Z2136⟩,Z2978,(R Z4580 u36 36)⟩,⟨⟨Z922,(R (R Z5582 u90 90) u124 124),Z922,Z922⟩,⟨Z2352,(R Z6883 u68 68),Z2352,Z2352⟩,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z5128 u36 36)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),(R Z5813 u102 102),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u113 Z2540 113),Z7253,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637,(R (R Z5232 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5348 u91 91),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1929,Z6328,Z1929,Z1929⟩,⟨Z2806,Z7799,Z2806,Z2806⟩,(R (R Z4216 u36 36) u84 84)⟩,⟨⟨Z671,(R (R Z5471 u36 36) u124 124),Z671,Z671⟩,⟨Z2152,(R Z6751 u68 68),Z2152,Z2152⟩,(R u63 Z3031 63),(R Z4688 u124 124)⟩,⟨⟨Z1025,(R (R Z5753 u36 36) u102 102),Z1025,Z1025⟩,⟨Z2377,(R Z7132 u108 108),Z2377,Z2377⟩,Z3412,Z5168⟩,⟨⟨(R Z1499 u95 95),Z5856,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2572 113),Z7277,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3703,(R (R Z5271 u36 36) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5294 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1712,(R Z6008 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z7419,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3794⟩,⟨⟨(R u1 Z414 1),(R Z5386 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2032,Z6564,Z2032,Z2032⟩,Z2886,(R Z4308 u124 124)⟩,⟨⟨(R u79 Z750 79),(R Z5528 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2188 u108 108),(R Z6792 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u127 Z3153 127),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R u24 Z1130 24),(R Z5779 u36 36),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2475,Z7175,Z2475,Z2475⟩,Z3505,(R Z5200 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5311 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1789 u36 36),Z6164,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2707 49),(R Z7624 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3860⟩,⟨⟨Z484,Z5408,Z484,Z484⟩,⟨Z2108,Z6628,Z2108,Z2108⟩,(R u113 Z2943 113),(R (R Z4415 u90 90) u124 124)⟩,⟨⟨Z876,(R (R Z5564 u90 90) u124 124),Z876,Z876⟩,⟨Z2319,(R Z6861 u68 68),Z2319,Z2319⟩,(R u94 Z3223 94),(R Z5093 u102 102)⟩,⟨⟨Z1236,(R Z5798 u102 102),Z1236,Z1236⟩,⟨(R u113 Z2528 113),Z7200,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3578,(R Z5218 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5330 u36 36) u90 90),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1875,Z6256,Z1875,Z1875⟩,⟨Z2774,(R Z7759 u108 108),Z2774,Z2774⟩,(R Z4152 u36 36)⟩,⟨⟨(R u15 Z620 15),(R Z5439 u91 91),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2140,Z6696,Z2140,Z2140⟩,Z2989,(R Z4600 u102 102)⟩,⟨⟨(R Z966 u84 84),(R (R Z5586 u90 90) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2356,(R Z7048 u108 108),Z2356,Z2356⟩,(R u63 Z3269 63),(R Z5153 u36 36)⟩,⟨⟨(R Z1364 u28 28),Z5824,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2544 49),Z7258,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3647,(R (R Z5241 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),(R Z5353 u36 36),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1938,Z6348,Z1938,Z1938⟩,⟨(R u127 Z2834 127),(R Z7823 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4234 u84 84)⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R Z5478 u102 102),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z2156,(R Z6757 u68 68),Z2156,Z2156⟩,(R (R Z3068 u91 91) u124 124),Z4710⟩,⟨⟨Z1071,(R (R Z5758 u36 36) u102 102),Z1071,Z1071⟩,⟨Z2387,Z7144,Z2387,Z2387⟩,Z3418,Z5178⟩,⟨⟨(R u94 Z1535 94),(R Z5864 u124 124),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u113 Z2576 113),(R Z7286 u108 108),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3726,(R (R (R Z5275 u36 36) u84 84) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19076 ok19076)
