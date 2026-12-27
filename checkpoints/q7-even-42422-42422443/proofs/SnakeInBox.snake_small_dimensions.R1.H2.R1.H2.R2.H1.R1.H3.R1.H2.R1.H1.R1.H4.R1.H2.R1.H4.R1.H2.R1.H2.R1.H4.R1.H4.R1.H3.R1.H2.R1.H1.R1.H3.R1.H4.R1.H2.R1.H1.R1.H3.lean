import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s25234 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878301993364799516) (lf 57349) (lf 57349)) (node (lf 100617059377319) (lf 105564391342144) (lf 100617059377319) (lf 100617059377319)) (node (lf 12396716473473078771728) (lf 1004410480183771174) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13872496543863466164280) (lf 1098976173398310932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11342520455) (lf 13087801408) (lf 11342520455) (lf 11342520455)) (node (lf 11289920815357025861650) (lf 1080959576134516782) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 70925010313297) (lf 1004413780866187334) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067577) (lf 1098986069003108388) (lf 8658067577) (lf 8658067577))) (node (node (lf 936828446616682632) (lf 11275468816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9224227824150620029098) (lf 119860592590926) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 62129454227529) (lf 909801896485879816) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162419) (lf 1044942872669356080) (lf 3162419) (lf 3162419))) (node (node (lf 85837127663781805736280084) (lf 6862972507520915324956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1004411577950584844) (lf 1630279) (lf 1630279)) (node (lf 62129722499121) (lf 1044912086343516172) (lf 62129722499121) (lf 62129722499121)) (node (lf 3228003) (lf 8117504244514963456060) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597575) (lf 1376291) (lf 1597575) (lf 1597575)) (node (lf 101166412513416) (lf 16912810108) (lf 101166412513416) (lf 101166412513416)) (node (lf 1089990970752647314) (lf 1098983323848310826) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2072701) (lf 1044943972181000212) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 131952334995528) (lf 13624369291) (lf 13624369291)) (node (lf 134153036562610) (lf 7600923351756606799930) (lf 134153036562610) (lf 134153036562610)) (node (lf 106994141370981130044981282) (lf 990906280049344592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1098999263142838308) (lf 3227907) (lf 3227907))) (node (node (lf 14161436819) (lf 8043600150440423374864) (lf 14161436819) (lf 14161436819)) (node (lf 1581245) (lf 1135039055815114848) (lf 1581245) (lf 1581245)) (node (lf 7315742763) (lf 1044909887320358920) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 1098992666072973360) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 864776896133988380) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729796874311) (lf 14965669908) (lf 57729796874311) (lf 57729796874311)) (node (lf 1153054011731804368) (lf 9002812825677532119052) (lf 1153054011731804368) (lf 1153054011731804368)) (node (lf 3506545) (lf 8117504248913009967172) (lf 3506545) (lf 3506545)))) (node (node (node (lf 4630683653) (lf 107214061355054) (lf 4630683653) (lf 4630683653)) (node (lf 12684976269) (lf 7084387489496965791790) (lf 12684976269) (lf 12684976269)) (node (lf 51133398278219) (lf 909832140035276850) (lf 51133398278219) (lf 51133398278219)) (node (lf 141304224719037) (lf 1099008059235991572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3154255887) (lf 981897981551394894) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651925142) (lf 105561169920064) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7852597349) (lf 1099008064269221996) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 936842186350526506) (lf 3522833) (lf 3522833))) (node (node (lf 12416376969) (lf 9298023783451228373008) (lf 12416376969) (lf 12416376969)) (node (lf 1564855) (lf 860285394489851912) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 7453376393276635529224) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 9003056040948131495986) (lf 3162443) (lf 3162443))) (node (node (lf 1318945) (lf 927827290917290012) (lf 1318945) (lf 1318945)) (node (lf 1053962173398212802) (lf 129757338238996) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157)) (node (lf 3416479) (lf 9003002010946742485066) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 107214598225974) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 1080959575597318190) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725987057693) (lf 891820491177246788) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 134148203610148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 44531361882121) (lf 756690508969115664) (lf 44531361882121) (lf 44531361882121)) (node (lf 32439015923739) (lf 105561170116672) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892455) (lf 828737101985120264) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 936849882931986480) (lf 3309861) (lf 3309861))) (node (node (lf 12550627475) (lf 1134986279256850448) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 1098983321566609416) (lf 565315) (lf 565315)) (node (lf 7449927759) (lf 76968230027276) (lf 7449927759) (lf 7449927759)) (node (lf 3359063) (lf 8117504242315940200504) (lf 3359063) (lf 3359063))) (node (node (lf 417827) (lf 927841590071377974) (lf 417827) (lf 417827)) (node (lf 8781650092566125297862) (lf 122608834625572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8121147495) (lf 1098969576328445972) (lf 8121147495) (lf 8121147495)) (node (lf 107212047974416) (lf 9003056064037875679324) (lf 107212047974416) (lf 107212047974416))))) (node (node (node (node (lf 548869) (lf 10940022812) (lf 548869) (lf 548869)) (node (lf 127005875314855) (lf 1376328) (lf 127005875314855) (lf 127005875314855)) (node (lf 131955422773392) (lf 1062972118746890278) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615707) (lf 882808885621522452) (lf 8389615707) (lf 8389615707))) (node (node (lf 756683911430455428) (lf 107215269396544) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 12986944728738600452128) (lf 990900782491205702) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 8658034785) (lf 990902974870536228) (lf 8658034785) (lf 8658034785))) (node (node (lf 1204243) (lf 1134999474738790416) (lf 1204243) (lf 1204243)) (node (lf 1548349) (lf 14630469718) (lf 1548349) (lf 1548349)) (node (lf 13282160193960349040712) (lf 1062924286098178056) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326259) (lf 945864778902454320) (lf 3326259) (lf 3326259))) (node (node (lf 103914654638221) (lf 783712103512260636) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687883271) (lf 990896930777956364) (lf 56630687883271) (lf 56630687883271)) (node (lf 111225898279995991730552880) (lf 9002758782482003574796) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 3178857) (lf 8707809062073997606972) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1335443) (lf 11275624544) (lf 1335443) (lf 1335443)) (node (lf 127555698237576) (lf 138549740404832) (lf 127555698237576) (lf 127555698237576)) (node (lf 14832787653) (lf 122608700391472) (lf 14832787653) (lf 14832787653)) (node (lf 68727329235005) (lf 1098989367538040852) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 9887580933094851559428) (lf 1597526) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1499191) (lf 864793391090106426) (lf 1499191) (lf 1499191)) (node (lf 1876163) (lf 1044950575089516626) (lf 1876163) (lf 1876163)) (node (lf 3408135) (lf 882796790993518630) (lf 3408135) (lf 3408135))) (node (node (lf 151734483853330) (lf 102264245534736) (lf 151734483853330) (lf 151734483853330)) (node (lf 139101174472861) (lf 1004379691844468744) (lf 139101174472861) (lf 139101174472861)) (node (lf 7181262891) (lf 6936804508817045258248) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 1044956066809086000) (lf 3522881) (lf 3522881))) (node (node (lf 1564833) (lf 864776898415689756) (lf 1564833) (lf 1564833)) (node (lf 44535120437257) (lf 107764957872148) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679219) (lf 7674692288364302270476) (lf 7852679219) (lf 7852679219)) (node (lf 3309941) (lf 8707908145663846449220) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221601413) (lf 1080959575597277230) (lf 13221601413) (lf 13221601413)) (node (lf 12617859212) (lf 8855274920576303972398) (lf 12617859212) (lf 12617859212)) (node (lf 138003407855819) (lf 1044940128856637490) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527037) (lf 93461709930532) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 9731956875) (lf 1135020368882270286) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 119859653066816) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 630578717843881992) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 8117504234619358806058) (lf 3293461) (lf 3293461))) (node (node (lf 1319049) (lf 1134986279256653840) (lf 1319049) (lf 1319049)) (node (lf 70922862534705) (lf 891817738707189768) (lf 70922862534705) (lf 70922862534705)) (node (lf 1639378441600868452) (lf 9002902895471056437256) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342667) (lf 7305793459875714990136) (lf 3342667) (lf 3342667))) (node (node (lf 4362346513) (lf 864786797241565230) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 122606686879780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1675405039932162148) (lf 8707908114877520871436) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3441023) (lf 9002956978249003581520) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11208417415) (lf 107214866546746) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 11677646894) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353243) (lf 1004417079266902084) (lf 16980353243) (lf 16980353243)) (node (lf 2105567) (lf 936849882931986468) (lf 2105567) (lf 2105567))) (node (node (lf 82209907356971112272592904) (lf 702640711539064848) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94905178124558541550665754) (lf 1135012667536113728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 909801896485748744) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 1098979471933243440) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 783718704608559132) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 122604941901836) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 909804095509004300) (lf 16175194343) (lf 16175194343)) (node (lf 3539287) (lf 8560235107285029503032) (lf 3539287) (lf 3539287))) (node (node (lf 160531180961796) (lf 1135007172930797622) (lf 160531180961796) (lf 160531180961796)) (node (lf 8781650092016033906830) (lf 122609505796132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986798647) (lf 101158828245012) (lf 7986798647) (lf 7986798647)) (lf 927848735286345744)))) (node (node (node (node (lf 1106053) (lf 95668787241006) (lf 1106053) (lf 1106053)) (node (lf 8486322024707362447522) (lf 131952670539848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033618214931) (lf 882810541734133802) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599019) (lf 945859281344233492) (lf 16980599019) (lf 16980599019))) (node (node (lf 5033517067) (lf 105561169879104) (lf 5033517067) (lf 5033517067)) (node (lf 133603213631667) (lf 864791192066850870) (lf 133603213631667) (lf 133603213631667)) (node (lf 843877) (lf 1062972120894373958) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 1044949469739221028) (lf 8657838145) (lf 8657838145))) (node (node (lf 5570224147) (lf 95667175669776) (lf 5570224147) (lf 5570224147)) (node (lf 68723839311901) (lf 138553095848026) (lf 68723839311901) (lf 68723839311901)) (node (lf 131957033582820) (lf 8707628889501600137224) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277113) (lf 1098987168514752560) (lf 3277113) (lf 3277113))) (node (node (lf 990895282853224602) (lf 7084369465202851627036) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 126457663250626) (lf 1062972117002059788) (lf 126457663250626) (lf 126457663250626)) (node (lf 141303419347177) (lf 882782497342357516) (lf 141303419347177) (lf 141303419347177)) (node (lf 3342697) (lf 9003002003250161090620) (lf 3342697) (lf 3342697)))) (node (node (node (lf 872488965) (lf 138549740724348) (lf 872488965) (lf 872488965)) (node (lf 10994736881380117200906) (lf 7084369475098456277038) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2007261) (lf 120959097602096) (lf 2007261) (lf 2007261)) (node (lf 114852675792889672121417788) (lf 1098992666072973332) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1206980094371930116) (lf 16107044899) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 93694038668630720082395158) (lf 131953878499386) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 1044956072647655516) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 9002812839971183280166) (lf 3326217) (lf 3326217))) (node (node (lf 5838659603) (lf 837748703581650960) (lf 5838659603) (lf 5838659603)) (node (lf 16980091037) (lf 122604673466376) (lf 16980091037) (lf 16980091037)) (node (lf 15906726059) (lf 7674692286165279014920) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 1099008059235991600) (lf 3227973) (lf 3227973))) (node (node (lf 1564827) (lf 1080949679992668188) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 111063492804628) (lf 1663051) (lf 1663051)) (node (lf 16846332147) (lf 8560172032700990390284) (lf 16846332147) (lf 16846332147)) (node (lf 3424633) (lf 8117504250012521594950) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4764803079) (lf 95665565229102) (lf 4764803079) (lf 4764803079)) (node (lf 15839232140) (lf 105564793733166) (lf 15839232140) (lf 15839232140)) (node (lf 8191345281055680184474) (lf 882810542673657912) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513900345000124) (lf 107756703318052) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11745222795) (lf 1135026965952036954) (lf 11745222795) (lf 11745222795)) (node (lf 1515703) (lf 138551351017536) (lf 1515703) (lf 1515703)) (node (lf 6778560549) (lf 7748263089678137262088) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 936846584397054000) (lf 3359007) (lf 3359007))) (node (node (lf 1269787) (lf 9664462864) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288176160) (lf 1004417075240370184) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 139104396091621) (lf 8117504215927661133832) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490127) (lf 8560172056890246201400) (lf 3490127) (lf 3490127))) (node (node (lf 10805813393) (lf 95668786692142) (lf 10805813393) (lf 10805813393)) (node (lf 100948774286038799349235726) (lf 14965669924) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980549875) (lf 103358119837716) (lf 16980549875) (lf 16980549875)) (node (lf 107214061027363) (lf 9003056057440805912656) (lf 107214061027363) (lf 107214061027363)))) (node (node (node (lf 1122313) (lf 107214866661434) (lf 1122313) (lf 1122313)) (node (lf 62125695688721) (lf 138550143057966) (lf 62125695688721) (lf 62125695688721)) (node (lf 138553297944732) (lf 1004423676336767044) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056415) (lf 909830483788398628) (lf 2056415) (lf 2056415))) (node (node (lf 82209907429036952849055752) (lf 8855139796094808195088) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103916399648923) (lf 786504) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 1044909887320129544) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 1044938474622779440) (lf 3309867) (lf 3309867))) (node (node (lf 33537051025421) (lf 92369446305820) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 860280996711710732) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 1062926485121302540) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 8117450201319434911804) (lf 3408225) (lf 3408225))) (node (node (lf 1315106069256880132) (lf 102265856458810) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535523123217) (lf 122610311200804) (lf 44535523123217) (lf 44535523123217)) (node (lf 135805928259766) (lf 111055640854548) (lf 135805928259766) (lf 135805928259766)) (lf 107212048171024)))) (node (node (node (node (lf 1597573) (lf 105564391891008) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 14631108698) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512451469747699730) (lf 990896932791222314) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 1098981670956531732) (lf 16846315707) (lf 16846315707))) (node (node (lf 13624254603) (lf 1597512) (lf 13624254603) (lf 13624254603)) (node (lf 16443220147) (lf 131953610063926) (lf 16443220147) (lf 16443220147)) (node (lf 876647) (lf 1044957722653294666) (lf 876647) (lf 876647)) (node (lf 141304157569216) (lf 1062964968028782628) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 12013723795) (lf 6863008529720864587792) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 16107110512) (lf 12685107357) (lf 12685107357)) (node (lf 131957033566376) (lf 891787497708060680) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506491) (lf 945870276460675120) (lf 3506491) (lf 3506491))) (node (node (lf 270359) (lf 102265050841116) (lf 270359) (lf 270359)) (node (lf 1035941177349128326) (lf 105014500835348) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9445818464107210014928) (lf 990868890009862156) (lf 9445818464107210014928) (lf 9445818464107210014928)) (node (lf 3342701) (lf 7674737355146901635140) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1409392645) (lf 107214061240366) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 819750795464851502) (lf 12550758539) (lf 12550758539)) (node (lf 12617996332616565440534) (lf 882810542271004722) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067180253) (lf 1044956066809085972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537279629) (lf 983107) (lf 10537279629) (lf 10537279629)) (node (lf 135802102669491) (lf 927847081589669952) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990819) (lf 1062977068226936936) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 8707854085975643488294) (lf 3293453) (lf 3293453))) (node (node (lf 1237127) (lf 7600923328666862616592) (lf 1237127) (lf 1237127)) (node (lf 516151) (lf 122604673597448) (lf 516151) (lf 516151)) (node (lf 16846250155) (lf 7674728314962298044424) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 7748569357542543196210) (lf 3162439) (lf 3162439))) (node (node (lf 1826967) (lf 10469769244) (lf 1826967) (lf 1826967)) (node (lf 12175328513094792527882) (lf 120952453586964) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880243) (lf 9002947933666353479692) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 8117513259410799607882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 878307492667850806) (lf 4765048839) (lf 4765048839)) (node (lf 91276186993368266130636814) (lf 864786794020339758) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1810525) (lf 882810542942093372) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 115454224236580) (lf 1056887) (lf 1056887))) (node (node (lf 13892968591) (lf 131952335061104) (lf 13892968591) (lf 13892968591)) (node (lf 1515689) (lf 105559559422016) (lf 1515689) (lf 1515689)) (node (lf 16443613413) (lf 74769206771720) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 846777889042399280) (lf 3178789) (lf 3178789))) (node (node (lf 10537361555) (lf 9298086833846011674640) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545760) (lf 1004423672310235144) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1135039063399416036) (lf 8707854069482969071624) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227987) (lf 8560181064089500958776) (lf 3227987) (lf 3227987))) (node (node (lf 12953329809) (lf 837769597523804214) (lf 12953329809) (lf 12953329809)) (node (lf 114912858300559) (lf 105015977410596) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072821) (lf 120952453365780) (lf 2072821) (lf 2072821)) (node (lf 878301992559493136) (lf 9003002015344788996178) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 1188989884648439812) (lf 107215269199936) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11216124835161333678096) (lf 981880382721572910) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 778327) (lf 1062972120760156228) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 891820483057057828) (lf 1958111) (lf 1958111))) (node (node (lf 114908697043081) (lf 819747500822282256) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001260109995) (lf 119852807929928) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 74770012209160) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 909834881834975280) (lf 3457327) (lf 3457327))) (node (node (lf 33537050976269) (lf 1080956280015552540) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 860288693293219852) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8855513644349823500462) (lf 909804095509135372) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 8117459208518689669180) (lf 3514795) (lf 3514795))) (node (node (lf 10846928735012479320070) (lf 105564391145536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192777) (lf 134153237332004) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528306077753) (lf 127550328537108) (lf 66528306077753) (lf 66528306077753)) (lf 107212048367632))))) (node (node (node (node (node (lf 90117) (lf 878304192388087836) (lf 90117) (lf 90117)) (node (lf 96218610196615) (lf 1080969474960392256) (lf 96218610196615) (lf 96218610196615)) (node (lf 132505178595473) (lf 945860936248999974) (lf 132505178595473) (lf 132505178595473)) (node (lf 13872528070710259417144) (lf 936849882931986452) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731907717) (lf 927848738507571264) (lf 9731907717) (lf 9731907717)) (node (lf 12550856883) (lf 9298239972726016966702) (lf 12550856883) (lf 12550856883)) (node (lf 53332555735073) (lf 1004417079401119814) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067553) (lf 936857579513495588) (lf 8658067553) (lf 8658067553))) (node (node (lf 936836693155233932) (lf 92368641196048) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227824150620029082) (lf 13825212494) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 936823494652755976) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 1062957271447273520) (lf 3195187) (lf 3195187))) (node (node (lf 85837127663781805736280076) (lf 7084333436405832597532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 909832137485139980) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454063665) (lf 1062926485121433612) (lf 62129454063665) (lf 62129454063665)) (node (lf 3260771) (lf 8560226102284798001212) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1204363) (lf 1376419) (lf 1204363) (lf 1204363)) (node (lf 127555698237606) (lf 138549740404822) (lf 127555698237606) (lf 127555698237606)) (node (lf 1810643) (lf 105015306240048) (lf 1810643) (lf 1810643)) (node (lf 68727732084797) (lf 1098987168514752532) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 13624500363) (lf 13087211592) (lf 13624500363) (lf 13624500363)) (node (lf 16376070322) (lf 864793388808405050) (lf 16376070322) (lf 16376070322)) (node (lf 1892581) (lf 1004423677142073424) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 1062977062656868388) (lf 3260675) (lf 3260675))) (node (node (lf 945853788618670227) (lf 819734303461523472) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12953559197) (lf 14965792788) (lf 12953559197) (lf 12953559197)) (node (lf 7449960523) (lf 1062924286098276360) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 990907372917112880) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 8043645193033766928412) (lf 1319067) (lf 1319067)) (node (lf 44535120453641) (lf 122607492284436) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011597586640) (lf 7231952416195958210572) (lf 1153054011597586640) (lf 1153054011597586640)) (node (lf 3539313) (lf 8560226106682844512324) (lf 3539313) (lf 3539313)))) (node (node (node (lf 4630814725) (lf 981891932828155950) (lf 4630814725) (lf 4630814725)) (node (lf 15906349227) (lf 102266258800686) (lf 15906349227) (lf 15906349227)) (node (lf 67626206978123) (lf 1004417078058942514) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224653533) (lf 91262686642212) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 5301739535) (lf 113260637192270) (lf 5301739535) (lf 5301739535)) (node (lf 9076653869361651826838) (lf 1135012667535720512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258181) (lf 1099008066416705644) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 990885382684278826) (lf 3178773) (lf 3178773))) (node (node (lf 1237129) (lf 9664266256) (lf 1237129) (lf 1237129)) (node (lf 1564847) (lf 860290892048072712) (lf 1564847) (lf 1564847)) (node (lf 1639371844329750628) (lf 7674737322161552801800) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3195211) (lf 9003074055346641010738) (lf 3195211) (lf 3195211))) (node (node (lf 2214830097) (lf 8855364982673246896156) (lf 2214830097) (lf 2214830097)) (node (lf 981897982089117834) (lf 134153237331988) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867109) (lf 8560280119092047478796) (lf 68727597867109) (lf 68727597867109)) (node (lf 3359103) (lf 8117513262709334491216) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13355786375) (lf 100066497658934) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 95665565270062) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567320846489067610) (lf 1004411581708681284) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105595) (lf 1098976173398310948) (lf 2105595) (lf 2105595))) (node (node (lf 26940249612301) (lf 6715317483540607893520) (lf 26940249612301) (lf 26940249612301)) (node (lf 67623924949035) (lf 1135012667535917120) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274567) (lf 846751500763037704) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 945857082320945200) (lf 3326245) (lf 3326245))) (node (node (lf 14698111123) (lf 1080943083460100112) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 1098953083654496264) (lf 581699) (lf 581699)) (node (lf 7449927727) (lf 76969035333644) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 8560226100085774745656) (lf 3424599) (lf 3424599))) (node (node (lf 1368227) (lf 100066833121334) (lf 1368227) (lf 1368227)) (node (lf 8191291231262545068174) (lf 111063492804644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8121147479) (lf 990885382684229652) (lf 8121147479) (lf 8121147479)) (node (lf 10939924496) (lf 9003074078436385194076) (lf 10939924496) (lf 10939924496))))) (node (node (node (node (lf 155655) (lf 981891931620196380) (lf 155655) (lf 155655)) (node (lf 100617059360903) (lf 113260972589128) (lf 100617059360903) (lf 100617059360903)) (node (lf 131955422773392) (lf 1099000915765919782) (lf 131955422773392) (lf 131955422773392)) (node (lf 8389615675) (lf 891816085010481172) (lf 8389615675) (lf 8389615675))) (node (node (lf 1138699) (lf 1080971125838446656) (lf 1138699) (lf 1138699)) (node (lf 16308986035) (lf 864791188845625398) (lf 16308986035) (lf 16308986035)) (node (lf 12987084341976450695200) (lf 1004423676470984774) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034753) (lf 1062960569982205988) (lf 8658034753) (lf 8658034753))) (node (node (lf 1543675923) (lf 6862972500923845558288) (lf 1543675923) (lf 1543675923)) (node (lf 35738222026781) (lf 786518) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004680) (lf 1098953083654012936) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359031) (lf 990900775847247920) (lf 3359031) (lf 3359031))) (node (node (lf 121508719730829) (lf 8855220867485170778140) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217785703672605851654) (lf 1004423672578670604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192107241) (lf 9002776796880513089548) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211625) (lf 9002956967253887303740) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1597587) (lf 131952670957680) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 131952670605424) (lf 1400875) (lf 1400875)) (node (lf 16443482323) (lf 108864469516336) (lf 16443482323) (lf 16443482323)) (node (lf 68726792364093) (lf 945870276460675092) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1206973497100812292) (lf 14631329882) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 12482838586) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 1044957723190165586) (lf 1876131) (lf 1876131)) (node (lf 3457287) (lf 891803990382477350) (lf 3457287) (lf 3457287))) (node (node (lf 151734014066692) (lf 7600896307069098344464) (lf 151734014066692) (lf 151734014066692)) (node (lf 1548445) (lf 74771018711048) (lf 1548445) (lf 1548445)) (node (lf 16040960235) (lf 7674674271766769500168) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1062970465587003440) (lf 3547567) (lf 3547567))) (node (node (lf 1826977) (lf 10469572636) (lf 1826977) (lf 1826977)) (node (lf 57729259970569) (lf 122608700391444) (lf 57729259970569) (lf 57729259970569)) (node (lf 8255332435) (lf 7748479264659274694668) (lf 8255332435) (lf 8255332435)) (node (lf 3342709) (lf 9003056050843736145988) (lf 3342709) (lf 3342709)))) (node (node (node (lf 107761535877253) (lf 1080971124630487086) (lf 107761535877253) (lf 107761535877253)) (node (lf 15839232170) (lf 837765196256067630) (lf 15839232170) (lf 15839232170)) (node (lf 120410684874907) (lf 1044957721042681906) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 97859890708516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9731956871) (lf 13087211606) (lf 9731956871) (lf 9731956871)) (node (lf 171531867463734) (lf 12885688384) (lf 171531867463734) (lf 171531867463734)) (node (lf 7315693605) (lf 6789032397843495747592) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 8707854088174666743850) (lf 3326229) (lf 3326229))) (node (node (lf 1515681) (lf 113259361976336) (lf 1515681) (lf 1515681)) (node (lf 96716463925156082222497824) (lf 1004411577682149384) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 139104396091627) (lf 7748542312855034740744) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359055) (lf 7453367412465659838520) (lf 3359055) (lf 3359055))) (node (node (lf 6509830161) (lf 95668786495534) (lf 6509830161) (lf 6509830161)) (node (lf 1695823) (lf 105014769303588) (lf 1695823) (lf 1695823)) (node (lf 1675407238955417700) (lf 9003056020057410568204) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3473791) (lf 8560280156475442823248) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 11677728814) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 945863686705791044) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 990893079265738788) (lf 2105535) (lf 2105535))) (node (node (lf 82209907429028706310520840) (lf 85771570872336) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 94905178124558541550600218) (lf 13825065032) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 936823494652624904) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 882808885621522480) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 819747501627588636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 105012755988492) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 936825693675880460) (lf 16175194319) (lf 16175194319)) (node (lf 3277149) (lf 8560280143281303289912) (lf 3277149) (lf 3277149))) (node (node (lf 160535408844834) (lf 864793394311331898) (lf 160535408844834) (lf 160535408844834)) (node (lf 1712209) (lf 115461539381284) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 103358119936020) (lf 7986667575) (lf 7986667575)) (lf 107212048089104)))) (node (node (node (node (lf 1138821) (lf 107214062026798) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 11275272264) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 63228026183699) (lf 891817740988891178) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980599003) (lf 990895278289027092) (lf 16980599003) (lf 16980599003))) (node (node (lf 9597722763) (lf 107215269593152) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 9298023804341949300790) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 876645) (lf 1098987173548294214) (lf 876645) (lf 876645)) (node (lf 17249050865) (lf 1062963868517138468) (lf 17249050865) (lf 17249050865))) (node (node (lf 3422773267) (lf 783705506442493968) (lf 3422773267) (lf 3422773267)) (node (lf 1423172670715281436) (lf 16107044960) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1080992019110461608) (lf 9002776794681489833992) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359035) (lf 936859778536783920) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939724) (lf 100066027552796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 113263053914246) (lf 1099000914021089292) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507057856721) (lf 891789696731316236) (lf 132507057856721) (lf 132507057856721)) (node (lf 3178861) (lf 9003056046445689634876) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409359877) (lf 878301994572759086) (lf 1409359877) (lf 1409359877)) (node (lf 12550791339) (lf 819750794525327406) (lf 12550791339) (lf 12550791339)) (node (lf 2007237) (lf 122610311200816) (lf 2007237) (lf 2007237)) (node (lf 139105067245805) (lf 990907372917112852) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731940491) (lf 16107462768) (lf 9731940491) (lf 9731940491)) (node (lf 93696104730989123407855638) (lf 12483231802) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 1044957723861254236) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 7453313359374526644262) (lf 3178765) (lf 3178765))) (node (node (lf 5838659591) (lf 9297996761853464100880) (lf 5838659591) (lf 5838659591)) (node (lf 1564735) (lf 74771018842120) (lf 1564735) (lf 1564735)) (node (lf 16040943819) (lf 8560136001704948105224) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 9002893911361545863218) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 1134992876326420508) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 122609103093780) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 8560181039900245147660) (lf 16443662547) (lf 16443662547)) (node (lf 3449251) (lf 8560226107782356140102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 107214061633582) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 7600923345159537033262) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1004410481391730744) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513899808129212) (lf 108856349163556) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 13892706443) (lf 131952334995552) (lf 13892706443) (lf 13892706443)) (node (lf 12416639145) (lf 927847082797678656) (lf 12416639145) (lf 12416639145)) (node (lf 15906709733) (lf 8117197971152999383048) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 990889780730806320) (lf 3473695) (lf 3473695))) (node (node (lf 3959660571) (lf 131951059927056) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268019740704) (lf 945860934235734024) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16175177957) (lf 8560226073697495678984) (lf 16175177957) (lf 16175177957)) (node (lf 3539279) (lf 8707746009480191049784) (lf 3539279) (lf 3539279))) (node (node (lf 12953329821) (lf 1080959579355742254) (lf 12953329821) (lf 12953329821)) (node (lf 100949364644900102929465358) (lf 105015306240036) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007283) (lf 111055640756244) (lf 2007283) (lf 2007283)) (node (lf 878287698908119056) (lf 9003074071839315427408) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 1188959098322862084) (lf 102265520914490) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 62126769446929) (lf 927837187193028654) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826911) (lf 1044942878508122180) (lf 1826911) (lf 1826911)) (node (lf 2056383) (lf 936852081955274788) (lf 2056383) (lf 2056383))) (node (node (lf 79724190736521) (lf 702640714760290320) (lf 79724190736521) (lf 79724190736521)) (node (lf 103916399583387) (lf 16107044936) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 1062924286098046984) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 1062952873400696880) (lf 3326251) (lf 3326251))) (node (node (lf 18143888187405) (lf 11275567132) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259681833026) (lf 1004396184787566604) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16040911055) (lf 1098955282677137420) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 8560172059089269456956) (lf 3440993) (lf 3440993))) (node (node (lf 1368103) (lf 1080966176425508922) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 127556167467044) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528440393833) (lf 114354578391060) (lf 66528440393833) (lf 66528440393833)) (lf 1080953530431176720)))) (node (node (node (node (lf 1138823) (lf 107215269986368) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 1376352) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 1004423674591936554) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 891820483057057812) (lf 16846250203) (lf 16846250203))) (node (node (lf 11476787339) (lf 13086933064) (lf 11476787339) (lf 11476787339)) (node (lf 16443220153) (lf 138550679928886) (lf 16443220153) (lf 16443220153)) (node (lf 942183) (lf 1062960575552520266) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 1098993765584617508) (lf 3162371) (lf 3162371))) (node (node (lf 14161207443) (lf 819734301850910736) (lf 14161207443) (lf 14161207443)) (node (lf 16980091067) (lf 138554572243056) (lf 16980091067) (lf 16980091067)) (node (lf 1925227) (lf 936823494652854280) (lf 1925227) (lf 1925227)) (node (lf 3522875) (lf 990906273405468720) (lf 3522875) (lf 3522875))) (node (node (lf 270351) (lf 864776895194464284) (lf 270351) (lf 270351)) (node (lf 44535120453701) (lf 122606686879764) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011731837160) (lf 1044912086343614476) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3285391) (lf 8117459212916736180292) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 11678277678) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 819750796135940142) (lf 15772115115) (lf 15772115115)) (node (lf 12618104422856248672278) (lf 1004410480989077554) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139105067180221) (lf 1062970465587003412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537246853) (lf 16912449571) (lf 10537246853) (lf 10537246853)) (node (lf 135801968418983) (lf 981890277923422272) (lf 135801968418983) (lf 135801968418983)) (node (lf 8929278100447367282850) (lf 1062977070374420584) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 9003056034351061729318) (lf 3326221) (lf 3326221))) (node (node (lf 1499287) (lf 864770299064221712) (lf 1499287) (lf 1499287)) (node (lf 516143) (lf 1004393985495842824) (lf 516143) (lf 516143)) (node (lf 15772246187) (lf 8117450172732132589576) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 9002947954557074407474) (lf 3211591) (lf 3211591))) (node (node (lf 1564815) (lf 131951865233436) (lf 1564815) (lf 1564815)) (node (lf 12175328519691862294538) (lf 122610311200788) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846315731) (lf 8117513225325939146764) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 8560235117180634153034) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79187223900077411688054791) (lf 107214598111286) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 91277957943850287122169870) (lf 9298023799943902789678) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725987057755) (lf 1004410481660166204) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 120952453464100) (lf 1056879) (lf 1056879))) (node (node (lf 7600842263877932630150) (lf 131954482544752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12953526441) (lf 105561170034752) (lf 12953526441) (lf 12953526441)) (node (lf 15906676933) (lf 765686706262409224) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 882806686598234160) (lf 3195173) (lf 3195173))) (node (node (lf 10537361547) (lf 981863891657768976) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231151776) (lf 1044940126038065160) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1957999) (lf 9003001974662858768392) (lf 1957999) (lf 1957999)) (node (lf 3277139) (lf 7674755362948341383224) (lf 3277139) (lf 3277139))) (node (node (lf 303139) (lf 864791195288076342) (lf 303139) (lf 303139)) (node (lf 131405666967751) (lf 107764957872164) (lf 131405666967751) (lf 131405666967751)) (node (lf 2007269) (lf 129749620129812) (lf 2007269) (lf 2007269)) (node (lf 878304191582781456) (lf 8707908153360427843666) (lf 878304191582781456) (lf 878304191582781456)))) (node (node (node (lf 1188989885118226438) (lf 12885426211) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1369155863667154960) (lf 1080959575597514798) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 778319) (lf 1098986074036666436) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 936856480001851428) (lf 1958079) (lf 1958079))) (node (node (lf 114909770817677) (lf 837761899331797008) (lf 114909770817677) (lf 114909770817677)) (node (lf 138001260109979) (lf 8053850184) (lf 138001260109979) (lf 138001260109979)) (node (lf 9076870068535266164902) (lf 801715503818375176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 936856480001851440) (lf 3506479) (lf 3506479))) (node (node (lf 51129237020685) (lf 92369446699036) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 882810539720867852) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1974385) (lf 936825693676011532) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 8560181066288524214332) (lf 3539297) (lf 3539297))) (node (node (lf 10847144912193109418018) (lf 12886278208) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750363153) (lf 134155384815652) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872528070710259515496) (lf 129749620228116) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1135014318145765392))))) (node (node (node (node (node (lf 155653) (lf 878307490923020316) (lf 155653) (lf 155653)) (node (lf 127005338443943) (lf 105564391538752) (lf 127005338443943) (lf 127005338443943)) (node (lf 16107839694) (lf 1004418176765280294) (lf 16107839694) (lf 16107839694)) (node (lf 13872528070710125199416) (lf 990893079265738772) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 11342520453) (lf 107215269314624) (lf 11342520453) (lf 11342520453)) (node (lf 12282388627) (lf 1135002771931463726) (lf 12282388627) (lf 12282388627)) (node (lf 70925010313249) (lf 945864786217418822) (lf 70925010313249) (lf 70925010313249)) (node (lf 8658067521) (lf 1044943972181000228) (lf 8658067521) (lf 8658067521))) (node (node (lf 936836693155233928) (lf 1080956279210246160) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9224227824150619963546) (lf 131955220676686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108807751488355205487820872) (lf 990866690986508296) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227955) (lf 1098986069003108400) (lf 3227955) (lf 3227955))) (node (node (lf 103914386186381) (lf 783712101901647900) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687948871) (lf 1004413776973873164) (lf 56630687948871) (lf 56630687948871)) (node (lf 111225898279995991999184976) (lf 1098955282677268492) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3309923) (lf 9002947960054632546364) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1335435) (lf 1376323) (lf 1335435) (lf 1335435)) (node (lf 127554691580040) (lf 131952670539872) (lf 127554691580040) (lf 127554691580040)) (node (lf 1728709) (lf 105015708942384) (lf 1728709) (lf 1728709)) (node (lf 68727329366109) (lf 945866977925742612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1155085) (lf 138551552344136) (lf 1155085) (lf 1155085)) (node (lf 16376103090) (lf 864793389479493690) (lf 16376103090) (lf 16376103090)) (node (lf 1925349) (lf 1099000918584492112) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 1099005860212703268) (lf 3285391) (lf 3285391))) (node (node (lf 1243008891726479364) (lf 9297978747454954586128) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980123837) (lf 107764958093380) (lf 16980123837) (lf 16980123837)) (node (lf 7449960491) (lf 1098953083654111240) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 1044950569250865200) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 864776896805077020) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 122607894986772) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990771) (lf 7674674273965792755724) (lf 1990771) (lf 1990771)) (node (lf 3178869) (lf 9002947964452679057476) (lf 3178869) (lf 3178869)))) (node (node (node (lf 9463472261) (lf 107214061436974) (lf 9463472261) (lf 9463472261)) (node (lf 15906201741) (lf 7600896323561772761134) (lf 15906201741) (lf 15906201741)) (node (lf 138003542139083) (lf 945860937054306354) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 990883183660941348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3154239495) (lf 1080977171206242382) (lf 3154239495) (lf 3154239495)) (node (lf 9076653868811560468630) (lf 113262583201856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258149) (lf 630578715964833800) (lf 7047258149) (lf 7047258149)) (node (lf 3227925) (lf 1098971775351783466) (lf 3227925) (lf 3227925))) (node (node (lf 1515671) (lf 79171280240656) (lf 1515671) (lf 1515671)) (node (lf 1581121) (lf 882810539452432392) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868458) (lf 8560181037701221892104) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244363) (lf 7231970454783723536440) (lf 3244363) (lf 3244363))) (node (node (lf 4362346525) (lf 819750800967778350) (lf 4362346525) (lf 4362346525)) (node (lf 1053955576127045770) (lf 134155384815636) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13724936103172250681444) (lf 8707854071681992327180) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3383707) (lf 8560235120479169036368) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208351879) (lf 107214598504502) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664260774) (lf 1135002771931070510) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1567305453124927516) (lf 909834889686761540) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105591) (lf 882806686598234148) (lf 2105591) (lf 2105591))) (node (node (lf 44533509398541) (lf 6862891436130552741904) (lf 44533509398541) (lf 44533509398541)) (node (lf 94902964506261946789871642) (lf 1080969471739166784) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7047274535) (lf 882780298318872584) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 1044936275599491120) (lf 3162407) (lf 3162407))) (node (node (lf 12550627467) (lf 9298239956233342550032) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1099000913752653832) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 846753699786293260) (lf 7449731119) (lf 7449731119)) (node (lf 3473751) (lf 8707800052675719594040) (lf 3473751) (lf 3473751))) (node (node (lf 1400995) (lf 100066833203254) (lf 1400995) (lf 1400995)) (node (lf 8781650092566125297806) (lf 122609103093796) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147447) (lf 1098971775351734292) (lf 8121147447) (lf 8121147447)) (lf 13087408144)))) (node (node (node (node (lf 155659) (lf 107212853477404) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 11274993736) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107839632) (lf 105014769352746) (lf 16107839632) (lf 16107839632)) (node (lf 8255135803) (lf 909830483788398612) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885787659) (lf 105561169854499) (lf 2885787659) (lf 2885787659)) (node (lf 16308920467) (lf 105565330604086) (lf 16308920467) (lf 16308920467)) (node (lf 106390194929471084095471648) (lf 1044957722384859206) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 945870276460675108) (lf 8657969249) (lf 8657969249))) (node (node (lf 3422724115) (lf 7084333429808762830864) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 14630518874) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789404841) (lf 9002758780282980319240) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424567) (lf 1044943972181000240) (lf 3424567) (lf 3424567))) (node (node (lf 846764701413228684) (lf 783712105122873372) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 98531217821732469624815622) (lf 1044940126306500620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192107217) (lf 828739301008605196) (lf 132507192107217) (lf 132507192107217)) (node (lf 3228009) (lf 8560280145480326545468) (lf 3228009) (lf 3228009)))) (node (node (node (lf 7158066364012550996100) (lf 131954482937968) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994520702000933650442) (lf 138549740404856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16443400389) (lf 111063492804656) (lf 16443400389) (lf 16443400389)) (node (lf 114852675792889672658419804) (lf 990906273405468692) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1206980094371930122) (lf 1335392) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 30239992635415) (lf 1135009369000837178) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 936839987327270950) (lf 3211529) (lf 3211529))) (node (node (lf 1243008891726479364) (lf 837748701971038224) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 2072765) (lf 105012487421960) (lf 2072765) (lf 2072765)) (node (lf 16846266603) (lf 7231970428395444469768) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 1098999263142838320) (lf 3178821) (lf 3178821))) (node (node (lf 1269911) (lf 927827290380369948) (lf 1269911) (lf 1269911)) (node (lf 57729796874249) (lf 108864469516308) (lf 57729796874249) (lf 57729796874249)) (node (lf 7718199347) (lf 9002857861673805905932) (lf 7718199347) (lf 7718199347)) (node (lf 3252619) (lf 9003074065242245660740) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 95665565057059) (lf 1105927) (lf 1105927)) (node (lf 15839084684) (lf 9297996778346138517550) (lf 15839084684) (lf 15839084684)) (node (lf 138003407790235) (lf 1062954527366152242) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131228) (lf 101158828245028) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11745239183) (lf 138551552344150) (lf 11745239183) (lf 11745239183)) (node (lf 12953526455) (lf 131954281152576) (lf 12953526455) (lf 12953526455)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 9003056036550084984874) (lf 3391773) (lf 3391773))) (node (node (lf 1515657) (lf 9664380944) (lf 1515657) (lf 1515657)) (node (lf 96718788228421268288241712) (lf 909832137216704520) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16175177963) (lf 9002920909869565952008) (lf 16175177963) (lf 16175177963)) (node (lf 3440975) (lf 7674728341350577111096) (lf 3440975) (lf 3440975))) (node (node (lf 6510092321) (lf 11678318638) (lf 6510092321) (lf 6510092321)) (node (lf 44535523139655) (lf 122606955348004) (lf 44535523139655) (lf 44535523139655)) (node (lf 1675407239156768868) (lf 9003074034455920082956) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3506559) (lf 8707854109065387671632) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13356032135) (lf 927843788759089210) (lf 13356032135) (lf 13356032135)) (node (lf 35737416622097) (lf 131953073193006) (lf 35737416622097) (lf 35737416622097)) (node (lf 139103053766813) (lf 1004418178778546244) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056439) (lf 1062950674377408548) (lf 2056439) (lf 2056439))) (node (node (lf 82209907429036952849072140) (lf 7600761199080276983824) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 94905178124557991190806554) (lf 704584) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638257863) (lf 945830694041583624) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 936852081955274800) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 837761900137103388) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 122604942032908) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 945832893064839180) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 7305793462074738245692) (lf 3318163) (lf 3318163))) (node (node (lf 1315106069256880132) (lf 102265856262202) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53331750412361) (lf 122609640030244) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880247) (lf 107756703318036) (lf 16577880247) (lf 16577880247)) (lf 981891930814890000)))) (node (node (node (node (lf 1204357) (lf 100066833752118) (lf 1204357) (lf 1204357)) (node (lf 8486322021408760414342) (lf 138549740404808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12470512453668972421186) (lf 1004411579963850794) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980598971) (lf 1044938474622779412) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403029131) (lf 1135014321366990912) (lf 10403029131) (lf 10403029131)) (node (lf 12685090995) (lf 12214403126) (lf 12685090995) (lf 12685090995)) (node (lf 942181) (lf 1099000917913403462) (lf 942181) (lf 942181)) (node (lf 17249050817) (lf 990907372917112868) (lf 17249050817) (lf 17249050817))) (node (node (lf 5570256915) (lf 783705508053106704) (lf 5570256915) (lf 5570256915)) (node (lf 12953559227) (lf 983136) (lf 12953559227) (lf 12953559227)) (node (lf 128108541542568) (lf 828737101985349640) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391803) (lf 945866977925742640) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873420) (lf 7084387479601361141788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035941177349128326) (lf 12818087956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303419347153) (lf 936825693676109836) (lf 141303419347153) (lf 141303419347153)) (node (lf 3244397) (lf 9003074060844199149628) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483101701) (lf 878304193596047406) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 100067235512366) (lf 11745452171) (lf 11745452171)) (node (lf 134155184259268) (lf 127556167467056) (lf 134155184259268) (lf 134155184259268)) (node (lf 139105067245789) (lf 1044950569250865172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537246859) (lf 16107044931) (lf 10537246859) (lf 10537246859)) (node (lf 93696104730989123407757334) (lf 138550948364346) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 1062972122370768988) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8117414160427787976742) (lf 3244301) (lf 3244301))) (node (node (lf 5838921751) (lf 864770298124697616) (lf 5838921751) (lf 5838921751)) (node (lf 532543) (lf 105012487553032) (lf 532543) (lf 532543)) (node (lf 16040943787) (lf 9002857859474782650376) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9002902918560800620594) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 10469687324) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063694914) (lf 122609505796116) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16443662515) (lf 8117504218126684389388) (lf 16443662515) (lf 16443662515)) (node (lf 3506553) (lf 9002947965552190685254) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2617434119) (lf 1135014320159031342) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 864786791738638382) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029609626) (lf 891817741928415288) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9335178535360133824700) (lf 111055640854564) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745222791) (lf 13087211616) (lf 11745222791) (lf 11745222791)) (node (lf 12953526441) (lf 927847084408291392) (lf 12953526441) (lf 12953526441)) (node (lf 16443580645) (lf 8559919828922833928200) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 1044932977064558640) (lf 3490079) (lf 3490079))) (node (node (lf 6107144219) (lf 9664659472) (lf 6107144219) (lf 6107144219)) (node (lf 869299194305118368) (lf 1004418174752014344) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16980517101) (lf 8117513223126915891208) (lf 16980517101) (lf 16980517101)) (node (lf 3293521) (lf 7674737348549831868472) (lf 3293521) (lf 3293521))) (node (node (lf 1319057) (lf 95668786888750) (lf 1319057) (lf 1319057)) (node (lf 100949364644900102929432590) (lf 122607492284452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549861) (lf 114354578292756) (lf 16980549861) (lf 16980549861)) (node (lf 878297594512916496) (lf 8560280157574954451026) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 9740205138888510980100) (lf 1080966176089964602) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369129474381430800) (lf 927837188803641390) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 794719) (lf 1044957722250641476) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 990895278289027108) (lf 2023663) (lf 2023663))) (node (node (lf 114908697059469) (lf 9297861653864642740240) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001394393259) (lf 983112) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 1098953083653881864) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 1098981670956531760) (lf 3359023) (lf 3359023))) (node (node (lf 33537319477261) (lf 92369446420508) (lf 33537319477261) (lf 33537319477261)) (node (lf 1459205866317692932) (lf 860285394758287372) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16040911023) (lf 76969035464716) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 7674737350748855124028) (lf 3473761) (lf 3473761))) (node (node (lf 30239724199943) (lf 102265856655418) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750412305) (lf 129755190755364) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528440393785) (lf 115454224236564) (lf 66528440393785) (lf 66528440393785)) (lf 1080971122617221136)))) (node (node (node (node (lf 1204359) (lf 11274879011) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 16107503728) (lf 128104447402121) (lf 128104447402121)) (node (lf 16309248211) (lf 1062954526829281322) (lf 16309248211) (lf 16309248211)) (node (lf 16846119099) (lf 1044942872669356052) (lf 16846119099) (lf 16846119099))) (node (node (lf 13624270987) (lf 119859854393416) (lf 13624270987) (lf 13624270987)) (node (lf 12617973938) (lf 864793387868880954) (lf 12617973938) (lf 12617973938)) (node (lf 942187) (lf 1062972121162809418) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 1044956066809085988) (lf 3187075) (lf 3187075))) (node (node (lf 12013756563) (lf 100065222246416) (lf 12013756563) (lf 12013756563)) (node (lf 12685107357) (lf 16912449656) (lf 12685107357) (lf 12685107357)) (node (lf 8255283307) (lf 945830694041813000) (lf 8255283307) (lf 8255283307)) (node (lf 3277117) (lf 1044949469739221040) (lf 3277117) (lf 3277117))) (node (node (lf 221207) (lf 105563585773596) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 122606955347988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1085498367919587536) (lf 1098955282677366796) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3457393) (lf 8560181070686570725444) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630618117) (lf 13087653934) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 819750797746552878) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248573974) (lf 891817741525762098) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719085) (lf 1098999263142838292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 702640716170477700) (lf 16912769148) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010591510958326464662) (lf 105559559307328) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 1099005865245966440) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 801734195516145706) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 864770299735310352) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 860280996443275272) (lf 1581247) (lf 1581247)) (node (lf 1941613) (lf 8560172030501967134728) (lf 1941613) (lf 1941613)) (node (lf 3424585) (lf 9002956961756329164850) (lf 3424585) (lf 3424585))) (node (node (lf 1826959) (lf 10469965852) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 127556167467028) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 8560235083095773691916) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 9002956974950468698186) (lf 3375485) (lf 3375485)))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122137102) (lf 11677532206) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53332555816989) (lf 1044940129527726140) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007727) (lf 127550328537124) (lf 1007727) (lf 1007727))) (node (node (lf 1187857) (lf 1135039060579942512) (lf 1187857) (lf 1187857)) (node (lf 1531963) (lf 1135012667535835200) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 74770012078088) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 891813885987192880) (lf 3227941) (lf 3227941))) (node (node (lf 12550643867) (lf 1080943082923098128) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 1062954524547579912) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7584211023) (lf 9003056017858387312648) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 8560199078488010473528) (lf 3293523) (lf 3293523))) (node (node (lf 319523) (lf 100066833006646) (lf 319523) (lf 319523)) (node (lf 114912858267791) (lf 122608700391460) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 134148203511828) (lf 2023543) (lf 2023543)) (node (lf 864780748316999696) (lf 9003056058540317540434) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 1188989885118226436) (lf 12886237248) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1466419) (lf 95665565466670) (lf 1466419) (lf 1466419)) (node (lf 1827035) (lf 1099000917779185732) (lf 1827035) (lf 1827035)) (node (lf 9445859000902036996286) (lf 1044942872669356068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 114909770817673) (lf 864783497096069136) (lf 114909770817673) (lf 114909770817673)) (node (lf 138001260044443) (lf 138546787385416) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908841) (lf 882780298319003656) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 945863679390810160) (lf 3244337) (lf 3244337))) (node (node (lf 51131384569877) (lf 1134999475544096796) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369543813) (lf 1004410478438940684) (lf 15369543813) (lf 15369543813)) (node (lf 62129722695761) (lf 945832893064970252) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162467) (lf 9002920938456868274236) (lf 3162467) (lf 3162467))) (node (node (lf 10847144907794593103878) (lf 927847087629516864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843385361) (lf 860285396503117862) (lf 62127843385361) (lf 62127843385361)) (node (lf 113643749955258445950943288) (lf 134148203610132) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 92369916755996))))) (node (node (node (node (node (lf 286725) (lf 107212853280796) (lf 286725) (lf 286725)) (node (lf 100616656707719) (lf 1135012670488936512) (lf 100616656707719) (lf 100616656707719)) (node (lf 14027440272) (lf 1004423674323501094) (lf 14027440272) (lf 14027440272)) (node (lf 2056315) (lf 1044936275599491092) (lf 2056315) (lf 2056315))) (node (node (lf 11342585993) (lf 105564055797824) (lf 11342585993) (lf 11342585993)) (node (lf 16308953267) (lf 7084387493895012302902) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695248) (lf 1004418178912763974) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 8658034801) (lf 945866977925742628) (lf 8658034801) (lf 8658034801))) (node (node (lf 936836693155217544) (lf 92368641392656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227823600260169882) (lf 13825409102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 1044909887320260616) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309875) (lf 936857579513495600) (lf 3309875) (lf 3309875))) (node (node (lf 121506572230797) (lf 95667980976156) (lf 121506572230797) (lf 121506572230797)) (node (lf 47834057990151) (lf 1004418175020449804) (lf 47834057990151) (lf 47834057990151)) (node (lf 111225898279995991998988336) (lf 8117315066942334484492) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3342691) (lf 8117513251714218213436) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1597579) (lf 1597608) (lf 1597579) (lf 1597579)) (node (lf 1044936279962468488) (lf 11275272288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 2007251) (lf 107764957872176) (lf 2007251) (lf 2007251)) (node (lf 68727329366077) (lf 990902974870536212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9887580933094851559428) (lf 13826023502) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16376103096) (lf 8855301948771138011194) (lf 16376103096) (lf 16376103096)) (node (lf 1990885) (lf 1004423677276291154) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 1099008059235991588) (lf 3293443) (lf 3293443))) (node (node (lf 1243008891726479364) (lf 7084387473004291375120) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 16980123837) (lf 860264503768612872) (lf 16980123837) (lf 16980123837)) (node (lf 8255266891) (lf 9002812823478508863496) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 1062964968028782640) (lf 3506497) (lf 3506497))) (node (node (lf 1319055) (lf 8855301932278463594524) (lf 1319055) (lf 1319055)) (node (lf 57729796874309) (lf 122608163454996) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679251) (lf 7748461250260765179916) (lf 7852679251) (lf 7852679251)) (node (lf 3277173) (lf 8560280149878373056580) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221568645) (lf 1080959575597105187) (lf 13221568645) (lf 13221568645)) (node (lf 15906349197) (lf 837765194645454894) (lf 15906349197) (lf 15906349197)) (node (lf 121510733373595) (lf 1004423675128807474) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 1062940778772611108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5301985295) (lf 113262784872526) (lf 5301985295) (lf 5301985295)) (node (lf 1515577) (lf 12885606464) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 630578717038575624) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 9002812842170206535722) (lf 3277077) (lf 3277077))) (node (node (lf 12416458889) (lf 1080943082922901520) (lf 12416458889) (lf 12416458889)) (node (lf 35738222010417) (lf 1004410478170505224) (lf 35738222010417) (lf 35738222010417)) (node (lf 1639378441399517284) (lf 8707754990291166740488) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260747) (lf 7305757431078695960632) (lf 3260747) (lf 3260747))) (node (node (lf 6509830173) (lf 837765199477293102) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173196812426) (lf 105014500835364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1675407239156768882) (lf 9003001976861882023948) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3408255) (lf 8707809073069113884752) (lf 3408255) (lf 3408255)))) (node (node (node (lf 13355835527) (lf 1135014320695902262) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 113261375242286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1567320846287716380) (lf 1004413780731969604) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 909828284765110308) (lf 2105583) (lf 2105583))) (node (node (lf 44533509398537) (lf 7084252365015470014480) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550665770) (lf 9298239982621621616704) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6912794663) (lf 891787497707831304) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 1062950674377408560) (lf 3211559) (lf 3211559))) (node (node (lf 14698111115) (lf 1134986279257047056) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 105012755857420) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 882782497342128140) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 8117513249515194957880) (lf 3490135) (lf 3490135))) (node (node (lf 1466531) (lf 1080963977402253366) (lf 1466531) (lf 1466531)) (node (lf 8781650092566125265038) (lf 114362027737124) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986798679) (lf 97859890708500) (lf 7986798679) (lf 7986798679)) (lf 927831143100301328)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 11275075656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1728595) (lf 860288695306485802) (lf 1728595) (lf 1728595)) (node (lf 16980599027) (lf 936852081955274772) (lf 16980599027) (lf 16980599027))) (node (node (lf 5033271307) (lf 105564055994432) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 864791190456238134) (lf 102816619585683) (lf 102816619585683)) (node (lf 12987084341976450596896) (lf 1062958376529264710) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969217) (lf 990906273405468708) (lf 8657969217) (lf 8657969217))) (node (node (lf 5570207763) (lf 783705504831881232) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 131956025983066) (lf 68723570860061) (lf 68723570860061)) (node (lf 132506789388457) (lf 8117333079141820743688) (lf 132506789388457) (lf 132506789388457)) (node (lf 3506487) (lf 1062958370958917680) (lf 3506487) (lf 3506487))) (node (node (lf 990879889489084556) (lf 9297942725255005323292) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486173319) (lf 1044957718492545036) (lf 127007486173319) (lf 127007486173319)) (node (lf 132507192074449) (lf 846753699786522636) (lf 132507192074449) (lf 132507192074449)) (node (lf 3309929) (lf 8707854098070271393852) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1089541) (lf 13087604856) (lf 1089541) (lf 1089541)) (node (lf 10994736874783047434250) (lf 6863008546213539004462) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1810629) (lf 115461539381296) (lf 1810629) (lf 1810629)) (node (lf 114852675792889672658288700) (lf 1062963868517138452) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1206980094170578948) (lf 1597536) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 65424633258023) (lf 12483035194) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 1098993770618060882) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 1098969576328527910) (lf 3293449) (lf 3293449))) (node (node (lf 151734483853316) (lf 8855274904083629555728) (lf 151734483853316) (lf 151734483853316)) (node (lf 16980091037) (lf 74773166194696) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 7305757404690416893960) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 1099005860212703280) (lf 3195205) (lf 3195205))) (node (node (lf 1269903) (lf 85768350007324) (lf 1269903) (lf 1269903)) (node (lf 12101532530700077023240) (lf 122608834625556) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 8560199086184591867974) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617319431) (lf 95668451344430) (lf 2617319431) (lf 2617319431)) (node (lf 129754989936780) (lf 864786790799114286) (lf 129754989936780) (lf 129754989936780)) (node (lf 9224371956933029675210) (lf 1098983324385181746) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131196) (lf 103358119936036) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 13892722831) (lf 119859854442586) (lf 13892722831) (lf 13892722831)) (node (lf 12416639145) (lf 12885884992) (lf 12416639145) (lf 12416639145)) (node (lf 7852564517) (lf 7305541231908302716936) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 882803388063301680) (lf 3490077) (lf 3490077))) (node (node (lf 101165808402568) (lf 119856431841296) (lf 101165808402568) (lf 101165808402568)) (node (lf 96718788228421268288241696) (lf 1004413776705437704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484331) (lf 7748569334452799012872) (lf 16980484331) (lf 16980484331)) (node (lf 3457359) (lf 8117450199120411656248) (lf 3457359) (lf 3457359))) (node (node (lf 1319069) (lf 927837192024866862) (lf 1319069) (lf 1319069)) (node (lf 43435743043599) (lf 12818186276) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 3221520404) (lf 16980549875) (lf 16980549875)) (node (lf 3539327) (lf 9003002014245277368400) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7305658333200028598407) (lf 927848738104918074) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62126769446959) (lf 11677925422) (lf 62126769446959) (lf 62126769446959)) (node (lf 16980353181) (lf 990899682979577924) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 891816085010481188) (lf 2056431) (lf 2056431))) (node (node (lf 82209907429036952849072136) (lf 702640713149677584) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103916399648939) (lf 14630469704) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 990866690986377224) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 990895278289027120) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 864783497901375516) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 1004393985764278284) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 990868890009632780) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 7674728343549600366652) (lf 3375457) (lf 3375457))) (node (node (lf 1315106069256880132) (lf 12483625018) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 62127843434569) (lf 120959097602084) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 108856349163540) (lf 16577781943) (lf 16577781943)) (lf 89619862126608)))) (node (node (node (node (lf 1335429) (lf 102265857007674) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 13825802318) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470404365078690807826) (lf 909832139498405930) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 1062952873400696852) (lf 16846315739) (lf 16846315739))) (node (node (lf 11476770955) (lf 589859) (lf 11476770955) (lf 11476770955)) (node (lf 16443187379) (lf 12214599734) (lf 16443187379) (lf 16443187379)) (node (lf 827459) (lf 1004423676739420234) (lf 827459) (lf 827459)) (node (lf 17248952513) (lf 1044950569250865188) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570453523) (lf 9297942718657935556624) (lf 5570453523) (lf 5570453523)) (node (lf 1548475) (lf 16912449632) (lf 1548475) (lf 1548475)) (node (lf 131957033582760) (lf 882780298319101960) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473723) (lf 1098989367538040880) (lf 3473723) (lf 3473723))) (node (node (lf 990895282853224588) (lf 837755297430192156) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 126457193447558) (lf 14965571604) (lf 126457193447558) (lf 126457193447558)) (node (lf 141303419314385) (lf 945832893065068556) (lf 141303419314385) (lf 141303419314385)) (node (lf 3260781) (lf 7453376426261984362564) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630585349) (lf 878307492130979886) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 7600878309163263246382) (lf 15772016811) (lf 15772016811)) (node (lf 12618104422856248672326) (lf 134153237332016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 139105067245757) (lf 1062964968028782612) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731940485) (lf 983075) (lf 9731940485) (lf 9731940485)) (node (lf 101717107957927) (lf 12885491776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 1099000919389798492) (lf 1990851) (lf 1990851)) (node (lf 3260685) (lf 8117504232420335550502) (lf 3260685) (lf 3260685))) (node (node (lf 1237139) (lf 105562780467216) (lf 1237139) (lf 1237139)) (node (lf 516155) (lf 74773166325768) (lf 516155) (lf 516155)) (node (lf 16846250187) (lf 7305793433487435923464) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 9002920932959310135346) (lf 3342661) (lf 3342661))) (node (node (lf 1564823) (lf 119857237147676) (lf 1564823) (lf 1564823)) (node (lf 12175256455500754599946) (lf 122609640030228) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880275) (lf 8560226075896518934540) (lf 16577880275) (lf 16577880275)) (node (lf 3539321) (lf 9003056051943247773766) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4764917767) (lf 878304194132918326) (lf 4764917767) (lf 4764917767)) (node (lf 25841409253391) (lf 864786792409727022) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956382669815962) (lf 1062954527768805432) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872510601273245884) (lf 114354578391076) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 13892706439) (lf 138551552344160) (lf 13892706439) (lf 13892706439)) (node (lf 1581241) (lf 9298086860234290741312) (lf 1581241) (lf 1581241)) (node (lf 15638241477) (lf 9002641686692668473352) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 1098976173398310960) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 138548129792016) (lf 6107389979) (lf 6107389979)) (node (lf 1153027620231151800) (lf 990896930509520904) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16980484325) (lf 8707809033486695284744) (lf 16980484325) (lf 16980484325)) (node (lf 3162451) (lf 8117459206319666413624) (lf 3162451) (lf 3162451))) (node (node (lf 1581217) (lf 1135002774884286510) (lf 1581217) (lf 1581217)) (node (lf 114912858300615) (lf 105015708942372) (lf 114912858300615) (lf 114912858300615)) (node (lf 16980549861) (lf 115454224138260) (lf 16980549861) (lf 16980549861)) (node (lf 819744752043212816) (lf 8707854110164899299410) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 9740205138888510980100) (lf 105564055601216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369155862660497424) (lf 95665565384750) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 778331) (lf 1062957277017636932) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 1062952873400696868) (lf 2023615) (lf 2023615))) (node (node (lf 114908697059465) (lf 783718703803252752) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816351084699) (lf 16912449608) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781927) (lf 765686706262540296) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 891820483057057840) (lf 3408175) (lf 3408175))) (node (node (lf 51129505521677) (lf 92369446502428) (lf 51129505521677) (lf 51129505521677)) (node (lf 11953940559313576148996) (lf 1004400582834143244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040714415) (lf 846753699786424332) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 7748524327043827548220) (lf 3490145) (lf 3490145))) (node (node (lf 56628003266567) (lf 1135009371954053178) (lf 56628003266567) (lf 56628003266567)) (node (lf 62127843434513) (lf 129757338239012) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926621122665) (lf 120952453464084) (lf 70926621122665) (lf 70926621122665)) (lf 89619862323216)))) (node (node (node (node (lf 1335431) (lf 11275624520) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 1376376) (lf 128105521160329) (lf 128105521160329)) (node (lf 14698569875) (lf 1062972119015325738) (lf 14698569875) (lf 14698569875)) (node (lf 9298289549712696230074) (lf 1098986069003108372) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 11476885643) (lf 13087014984) (lf 11476885643) (lf 11476885643)) (node (lf 134153036562610) (lf 105565599039546) (lf 134153036562610) (lf 134153036562610)) (node (lf 876579) (lf 1004418179583852624) (lf 876579) (lf 876579)) (node (lf 3219847) (lf 1062970465587003428) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 7600878292670588829712) (lf 14161240211) (lf 14161240211)) (node (lf 16980091067) (lf 113256140816462) (lf 16980091067) (lf 16980091067)) (node (lf 7315742795) (lf 990866690986606600) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 1062963868517138480) (lf 3350935) (lf 3350935))) (node (node (lf 188431) (lf 7600923335263932383260) (lf 188431) (lf 188431)) (node (lf 40136939708425) (lf 12818186260) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837136) (lf 7748434228663000907788) (lf 1153054011731837136) (lf 1153054011731837136)) (node (lf 3482023) (lf 9002902928456405270596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 927848737299611694) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 9297978763947629002798) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 1004411580500721714) (lf 1794139) (lf 1794139)) (node (lf 141304224719069) (lf 1099005860212703252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925158) (lf 1080969471201968192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7315726437) (lf 1099005867393450088) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 882798990016774186) (lf 3490065) (lf 3490065))) (node (node (lf 12282159239) (lf 864770301345923088) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 105012487651336) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 9002893888271801679880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3457353) (lf 9003001997752602951730) (lf 3457353) (lf 3457353))) (node (node (lf 8191210140627507527822) (lf 138548935098396) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 127558314950676) (lf 120410416439435) (lf 120410416439435)) (node (lf 16309182643) (lf 8707809035685718540300) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 8707854105766852788298) (lf 3391869) (lf 3391869)))) (node (node (node (lf 10134560903) (lf 927848737836482614) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943849737030778894) (lf 95663954657326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 68725718605853) (lf 1044957721713770556) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 129749620228132) (lf 974959) (lf 974959))) (node (node (lf 26939175837705) (lf 138551552344184) (lf 26939175837705) (lf 26939175837705)) (node (lf 33539064487979) (lf 1080969471202164800) (lf 33539064487979) (lf 33539064487979)) (node (lf 1099008067021611204) (lf 801715503818244104) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3260709) (lf 909828284765110320) (lf 3260709) (lf 3260709))) (node (node (lf 14698127515) (lf 79172891050000) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 1098953083654234120) (lf 1597507) (lf 1597507)) (node (lf 7584210991) (lf 9003074032256896827400) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 7748569360841078079544) (lf 3342675) (lf 3342675))) (node (node (lf 352291) (lf 12215189558) (lf 352291) (lf 352291)) (node (lf 113813078204559) (lf 108864469516324) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147507) (lf 990883183660941332) (lf 8121147507) (lf 8121147507)) (node (lf 878307490117713936) (lf 9003074072938827055186) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 9731907719) (lf 12885450816) (lf 9731907719) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 1135002771931267118) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827023) (lf 909835989198389318) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 1062957271447273508) (lf 2105473) (lf 2105473))) (node (node (lf 720655664502898824) (lf 92368640999440) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7010609527555859234970) (lf 131949449314376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66527500755017) (lf 891787497707962376) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 990899676335603760) (lf 3309873) (lf 3309873))) (node (node (lf 51131384569869) (lf 6715398554930970476572) (lf 51131384569869) (lf 51131384569869)) (node (lf 125357547602052) (lf 891817738975625228) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129722695729) (lf 990868890009763852) (lf 62129722695729) (lf 62129722695729)) (node (lf 3195235) (lf 7748569363040101335100) (lf 3195235) (lf 3195235))) (node (node (lf 10847144912192639614982) (lf 105564391260224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192721) (lf 1004400584578973734) (lf 62128917192721) (lf 62128917192721)) (node (lf 13872528070710259515448) (lf 990889780730806292) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 878297595318222876))))))
set_option maxRecDepth 524288 in
private def p25234 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b440d0405b8d52016a353c6ab00b5003e353800e8d471a8c00746a18d42003a34dc69b001d0bb619b82ec85cb0cdc17242e9866e0ba2175c33705d510de23c8436887711e421d443988f210e221ec47908790f4623d83d087ab11ec1ea43b786ca0eda1ddc36507750ed61b283b488370d9c20d50d588ea122a243c475090d122623a8488a173073485c50ad867e42b22d1c47d0b45377e0f28dde86b30b5c1ac505989f24162833c1cb20cd40fe348903ea0ab0db482a505786da415a1bbc5bf06ed41261b69048a0330d8480c50d3899607c281ec3372079412e1b6904aa08f11f4823500b8686402a868c0491ff509961a1826484d70d0c13543e988fe0fa2227c47d089d0f261b683c887870db41e143c186da0f021f1c47f07c50f8623f83e087cf11fc1f342bf86820afa161c34105850b161a082c4860f0cfc1834301867e0c0217fc33f05fd08560f182148423078c108421783c6085a210c36f0841083e0f1820e872f0dac1cb42bd86820af2160c34105813f9e0688fe68527079c149423f83ca08fa1cac36b07290e461b5839087270dac1c943c586da0f121e3c36d078d0d5e19e835686ab0cf41aa445788fa115a229c47d08a5114623e845088ab11f422a488b86da222a1ccc36b07310ca60e98328a19f01247ff50cd8ada1682865c10500ca084a3b3c7790ecd1c363d9870ca19315b42cd50c784660bfa862c1d50209430e39a87a8a183043484f50bf83ae0d6a85ec6c90f510e6603684f9073142ee06a80d100590de61b08378a17311d4348848a9ddf37dc77781791b3142de1a180cd201542d60e2830b02a60602859c167019206fa858c4d30a293ad60e68eb4a15f07540a750ad8c2a0c02247c475091d42ae2778514a14b072c85250a98ad2159c25d50a7868204ec15e50a588ea1a2424590a38bf642863b987b18f661ec284fc361008204ac8378378a13b056c05a818ca1371a4c2aa864e9d6b11d4348848b20820d426efc36d0a7612ea6c3cddf1b0e05e475a4303867e0c0a84cc1a3035a053a379c71f0de506e60d581b9029d425e8469095839e06b40c85093a122018410a509189ee13cc33e508f84660c0213fc1e104fd42360e7814e94b309c452c41978d26065a357c76d0d5d422e09d82c2a1130dac2768394a10f078c277821086b30cf40eb832506b10c1619f8304a10b0cfc30a830484d30d0c1345083867a074c1aa50818986142a83fc1df011a08b283ec2650aeb15d42b884ba86eb0d841ba507b83be02341184d8d8756130c1bc4ccb999634540708d8c999703940738ccaa0f32c3c58d845b162541de01e907589920dea39ac76d0e6941ce087803f202a41c6808812a8d931db4364506f8e6e1b2e38f86caa0db12b4257861e9fdf13e47f7425b8abe0cec13880c104b50ca6194906b8d2a0d6a834c685069d419e23a868d07fe1232832c1d906b5418e263803503d9418626386270a8d417e265852103be02340f8822f0dd61b6282ec36b08fe0e62380c091045d041e3dc87008203041c0d381009f5b417426784cb1f59417673f84c71d010dde090842085670ce41594075806e0ddc03a86ad0e5d40fe19a903ea0b700dc1bb5059856e3fba82bc099078541560af815b0785414e1ff83f312951bd63e286f4a0a31dc4366c7c10d99413e308860f0975413606681048427078c109504b81320f127f7c1e31fdd0d7619e835c88db184c236865287cb11fc06c83e4a09302641e350478c2e1074229504586621952821c475039a40fc24690418e4e1dde3bc8776a07f07341a9503d8c1a055c17441978ace19f20cac1950346065a815c4a12056151a81dc1ed207301dc3ddc6db0d5b1eec35650378ada167a81ac0f9017940ce028807883df076c36c81eea0631a4c326502f8f2a1b72816c6250a8d40ae3c987b90ef940a631285ca83e3076c01d81f0a04f147c2a150258a42150a811c6e50f2540862a3901f8e621e563d68794a03b189c2e5501b8af610223a0c7410f721b621bfc02700260dfa80cc4cd00820dea80bc10f0259405626781f0a02704b4808c6df0d8f1e6c363500f8ad6167a805c56d04d1168e30984528a930db480545458a92124c2a2459d8b3a199c2d1500d8a3e151a805c53b01460f12802c7010f721e921f2c57707c9099e1a182668caf11fc2bb83e88cab19543318656801300240019004a01304ec168814e8eb711fc1f247398f721d0234ec69d0e71001e003800109ca07f23a1c7390f721e22375c7b90dd51cee39d87428d4b1a943ad5007801200043c5c4e307151a7e34f878a8e771a7c39d50058a3e0ee2373c6e70f761c0a801c5470e821ee43c950018f761b9a7ffc36909ae0dfa131c34304c53ff637387bb0dd91b963dc86e49ff70da41bf47058e0a1bbe3d686ee9ff31dd435ec79f0d793fde09f813d00593fd609c813700590d6e19e835a9fe7030413680ee9fe3167c26985a09fdf01b410a4351866a0d427f3c66b0cce08d4133488b82b6057c1e3484b83c60084258821683db076c0f647f58fea222c3ef8271106d1fd67f3884b04da1fd27f4cfe91fd63fb657883ff12853fae1fc83ef16053fa6589895307f62bca7f3c26f04e61f52663c06500d206fa48ac26f04e62452662ccc7198a00c401a8d60998b331c66c803b1989331e0198039007e331a7f2c1cd069d) (q (ReplayFast.packedGroup 6 0x15623a7c6650cea166a32dc0c30eca1d843a7876f07aa196c8d241d783ae0d528d9c0790f7607b28d8c1690c3a114a8c0c683230146be06480cb005946b60ad81592357020c03f802ca1eb43d41a951a982a6182c1745085863e42128d3c5ef058946960e583fb091d0ad62f581350569468e2308182a3431b8c36a519f9e1a0e7c780519583b246528cec32120c9197e3b987750f621e7432f8602a3371c6c86a465f8cbe16127fbcff7005a0a1416049c387f20fb44e149b187e626c28ccc1c702aa1174877d0ef21a9465e2f282b4a32b0c841aa51338bc617fa08dc11f023606fa835ca2113de44cc4b9435b86420d6a192c32520d5464e0ae83190319464619f815d037d463e2bb80d907cd0ace09a82b28a332b8456083ed15a9145e28b84a30a311b0634681cb0d81463606a820b04d1448e0e5912301dd45e62bb9178a317098c0da82c4a31309c42c35187827a0af28c2c74f0ee9460e0ac818ea3034354863862ea2ff030c0608a74a1af1a0c86b517da17609a28bdc36f06da11428bcc0d904d145de0ae8190856717ac159512ba2561d323a9c6ab0ea545d60b181bea2e711540d7875aa2db1994333916c8def1c5437b5171809e1394845516f846a099a89bc20104ca098c33a9136a2db08041349137836a0b0a18ac315226d437e06c90dea2d71aec39b51698d3e1cba8b3d0c721a945960d78104a2c701ac27a8396a2c315542cf50eb839a43aa8afc0c9020545760b48302a2b71d8c3b9515986a2060c3678726a24b44941bc46c18aba030c36050378d26155481b5137a26e08cc1ad81a3034e44d28abc66f220945563b7848ea0cb1a5c832513182a644c28a9c15902b600b2898c30f226141ae0ec906aa2a3199433686528b7316e433e41d383a6453e34b835aa29b1a7c36d514b91160fa28a4c539047d451e34d81eea28b03042af86c0a28708cc88281af210945060a9830b030544fe188868506a144f60e1913903030c3c0c0513b818209b4076513988c21a0c24651378466198c3338305035e441289ad1050cde0c12899c1532263182c175512f839a1a4424747238d0a1c8a896c6970b411c8e1a886310f4e1c8a39fc73f0ee91c7e38f8784a2571d8c21e512982a6060c36687710911449e0f691258dc61cda891cff9091d448604381d5221a447e0da814ea23b3fdc161511b818e0f5288cc61d08ad445e0eb82db85b60d7288ac59d048e0402889c5530975444605b80b30059443e1c185e98bd604d421e41818c16054c19b84610d06071c23a876f0ee21c4c36687a705d60ba40c081830c6218bc816808d0a4216a408685430f261bac08386d7045e09fc2f485630f014436043910b83aa03fa884c3ff04e643aa883c13b058144161198266a20708fc12651018456093287fc0610425435e86b848ca1fb13bc10950fb89f20e5a2a3c4cb21a640bc2a35067838e419a87cc1cf031d43c687890f78e4e1ddc24750f58d7e1c9a879c0cd04cd43c63488350a0cf419c877d051030543b606690e0a1d71a441a89041091943a626a8514a1cf15741c183d4a1cb0e0c1d7508fa11e02223d0c7770f41438e066823321c315b413350df8aee099a86ec4ed0a29436e11580a50a7a093286cd0d521af18c4863c7a70ee142ce39387772171424e39a86d28de71bcc36a508f80ba017c0df508b801e1b4a83ec1d706b91e8e0d087848d8303b42c386c10f4541d62b583e6a0e739442668e60a0d31a0c82dc46121a9410e38c868308c21ddc86a503b8ada099238dc71b0ef540b631784c70c6140a61a0908aa02b0d0c83e4ff383c6424a03ac36100e93f9601a903a89171a242454d8d898e40a23e7c4cf20391f36263902c8f970cd482147c9867e431a3e3c47d2165184601b8d8c832f18440cb47c58686423a3e0c33520d11efe0ed90728f730d8483a47b386c2416a380c5290e011eb634b859e8f170d8c3c5479f807e40523bcc4cf03d91db626281ec83d3076c0f44353866a0d4a118c1df046108be0ef822e8ea307247f9448d88ea12321c6c36307190ad619c82b483ff07740ff41fb83ba07ea0fec1dd03f907e60ee81f884bb0cec12e4259867609621dcc36507710ac619c82b085cf0cdc173425f8676097a0f5c1db03d508b60ef822c85030784140472b866a3f921a7c335069d0d3619a834c86970cd41a5437386c20dca1bdc36106f510661b3841887170d8c1c5441586ce105220bc367082d0f4e23d83d28d571cac35547298e561ca238dc72b0e351b0639586c083431de40d046cf8ef21b3a38fc7790ea11afe3bc86be8dc71c7c37146bb8e3e1aea358c71f0d611c2638f8708801f1db400747558eda1d5235cc76d0d711d763b6875c8d4f1e7c353479d8f3e1e723a7c79f0e9d1cfe3cf873e8df31e7c37c47638f661d8a39ec7b30e791e9e3e087be8e2b1f0438a47818f8a1e02354c7c50d511d863e287608e971f143a547138f8a1c4a385c7c50e151e6e3cd87a68ed71e6c3b5471d8f361c72388c79b0e211d163d687448dfb1eb437e46b58f5a1ad236bc7b90dad1a6e3dc869a8eaf1ee43ab46618f9619823e1c7cf0cc11e1e3e386608f0b1f3433047838f9219823c0c7c30cc112863c184a08eff1e04250477d8efe128236bc77d09411b563c384a08da71e1425041a18daa0682368c6d303411aae36b81a08d53) (ReplayFast.packedGroup 6 0x31340f64affa402318427191bf0432309c628857f0bf207ac8a685068dab1c3c9008b2d0b52307457f8bdf191e2dfc9008c8f17621b545ab852116ce304a57fcc1d15fe2fd40218b5316ba46fc10c8c5703da17e436d869f21012bfe60e839d169a2bfc5b88b3495ff19ec33591bf0432166c5e78bd70afe17e457f4b2d8e1e30749008b2d17be323c0218c0c965b0e7461e8b2d17ea2d8602191ec965b47941ce84e306c20cfc1a08343169a2fac2d38b2d042e12b42578293004608fc5ca8bcb0082077c290909306f12cb61ce8361067e0d041a1804d003600740308293166a12d4308823f0e5a2f2c0ef8b2c969b010c615470fa4020cfc1a0870f177a312461e8b4d003a018414985b518f6324c5b08b5317f12d361a08343042e13845a68bdb18ee07ac626c6db0d3e14242bf8c26969b31345a68bf4989b0d041a1821709c22d345ca804106f21cbc34f85090afe2f3a5a6c043169930f69008c39187a2f4c62680430eda138c36d869f0a1215fc6114c49867e0d041a18c4918f630e42da82930532008c00e8217095a08fc1254c49a4020e741d58bdf187a324c6478bb105322d5c5b3824a977b0cfc1a08c7317e632f462480430b6a0a4c08491cb17791c3e3878c73183b30745f94c45812e08fa616c18b049530760218cb9181b07b437087350f712d0604680aa8e1f2d0460e870f175200fc5c6470fa402010c3878c2b191d2d36892876c8e1f010c610920117622d5c5b38b4d0a4230342bf8c13073a1c3c0f64b4d8daa16b45a64b57808630849008c7f073a2d5a615c39d23d92d360218c21240207b437086db0e6a1a7c5a6857f23d630aa5a6c509073a324c2138c848dab010c1b08c2103c22d3436a4c21a4020d041a184e109c6085c0308b489763147c021920103da1b8436e87350f2a0de42a1839d176130769008bdb17be2fd41ce84e3179e15fc284878d0f2a30748138be2983b2d9c8128bca968348045a08c6117be323c5bfc3ab008648040f686e10db61abc34f8b7f176315fc6154b7f86820d0c28484e1042e013403c4b4196822f6c5b8c037074a01441bc87370d6201e25a0c3a5006a2d023ddc7bb0ed92d9e19f834316b714ec051823e96af07b436d8c2d0d3e15fc2844b5380860eac5a04b4d8dc61db25a0c05123652cf601a876c965b138c1b18b4c82af2e649008157097a135c26e84db06860d04251821700c20cfc252801b047e129c00e8293165a01345a08b3d17be324c647842f240600d464483c70c4a47e463f4b4197e632f42128ca90f7e2ef259ec33f068608fc5a08bcb184230742178035167a30643b691c51b192d06271836303be2d4c5fc8bf5167a148436b8b4116e12d4e0ef83a509c60d8c01a8b53189e33042128521195e07b42d691a096a7077c2718363167a1db436c8b4d8d3a1b5c3c585290a420f2c1e28c9a96831e946c64b3d8b52169c2128c44965b2d845ae8b4916b62cd459e8b410a420d8c27181db0b521b5c36c81ea8e1f4534284415797320d041a1815709de085c37dc0111ff5055e0ab90d11ff600bc0238425085e2d6c5968b27166a2d4c5ab876d021e05ec809460d84e609c45284349926e2444137895284bb12b41e24157a03611e40388b9924020cfc33d81bb066606a40d8834106860cf48688ffb0022004c00a802f084a10bc9018217031e12b425784ef047e0f1c1498b6707d22d345bf8cb1156e2aac52e8a9515de26ac57585eb026a055c30681c50aca031c5d886fb0e1e1e1412e834905692dfe0d481b1031e32246428b7f088226da658c383074a2c0465484411961406e0388b99240206dc0d481b121a2053c2179203058e063c5848aed1616406c4da8b7f08ba0e946584bad879a252a5bfcb7f175a05ec644501b80e206ec0d483410686421c867821b16f203fc61280df129931062578292982f146c82547bb8f7601e25d8c47b018e06825c6c10d239d2e0e1e58b7581ba406a5b8c42f17dd2d365d88c7f182e2d345f18c4106c6077c0468051021a48148dc4b67971a2d9c5bf8b7517062c9c5b58b7106c60784086805101221db4902c00f0dc1480e33981b1084a10bc229520186820d0c8ffc4f900da085a8fec03f239d47ee2979048a3f3132c0f6902f201947de00d80bca3eb010c2689127a24e0dea5e3c6e303d92e665e38b98a3e71b6437086dd0e721ae43ca83b901560fdc2a151f183da023c37086b9015d47be1eb8548a3db44940f651eb873a0de28f4c063072d2ff604780ae978f2ff45e3803f20e246e45e34c03836e06a40a74bfd821e043460191e517f9479e01f812aa3cb0cfc1a08121824216fc14951e389ae470a880c0a5220147863ca8540a3bf07a435a80aaa3bb100c08251d98b5204348ec91db8592475a8ecc27f0e0e1b2409551d7825642f42e451d5897e15fc2a151d38a4241ea8e8c2df05011ad635a86dca39f04ac808876ca39b00fc8e5c12b202207b2840c39d09c642028e4c4ed072d471e0f685c9238b1e6c36f51c3808e3fea8e0c5a90b9146fe1a0834300c2083a8c4c55f231146f6201907491830cdc305878090df07940f1826485db21bc460860d02ae0bb28ddc697222d16e62de85b88c63182c31845b3851a048c2d982a2a2df00b485d916ea37300fc0f451b789ba43428dac26704d208dc10284ba8ecb178c2fd47618a62))) (q (ReplayFast.packedGroup 6 0x47ae29d83c6990b12fc64291dba29a07b28e8c0e10202250a8e7c57b0809472e07080b0a38b15ec2064b838a3e400c8ac8b830a8546861268251062e08fa8acc08f015541c60a58145037d01e60058078a00f138c1d280510715400e047851f077132a680381790f521b2480b4c9b856e085263dc29504a131be1d6857d0a1131462eb864e96d7129425183d7072a125e00d83c483f7023c28f9003077107e608b8281092e07b2092c12523ea04940fc815718722dec5d481fb055631446378c7b007e07e45b58c3898f7133c6544c6f975246e462c8c391752043401f86e10d9204b40be8c6f08620a920fdc10d007e1b9c63d81fb18b207a408686d90dc2041c364827f025a16b40be8c6b085631ba0fdc03f021a055c64d81fa8dcf133c2d481ed04fe125e08386d883f7125c36c81ed092a124413f86e703f5125e3728107092d32a614d8c7a993709046544beb804608fa5ecc1c522b12f4e16c82a2979705341514b6b821a472a3cbc1170f2d2936268804303d91e5e2d6841a85970aac16547098d1617fc1a987290f6d04960fc8bdb16d646840928b948e0f1e6c3cb412597b22f4c0d481b1021a0104152870702da064409286c3020e10ac64d8beb179616b48e84707821a2f640ab833f0686326c5e582df0e0e16b45f58bcf04aa41c44c0470797b2043464d8bcb05be010414087070e121b24526812d17d641c60be842b17dd326e64d8bf5099241c2526cbd90e6e1d7c20d8a4d238a1ee45fa51c5887e191c8fd8bef08822f8a526c157067e0d0c19e87b917ea326c5e58bcf05be09545268981062229028d0c1f917b62dac5e98b950082091c5fa9127a1261cdc3dc5125899a0104849873706f5424e08686fe983b110420d4b4d89da47a224bc1fb093609fa0fccb4d092e2f6c0fc8bf905322e545ec8c1d20e301041bd87370d9641c280ec41b0ebe1bfe365812a83f32d3424b8b6b17b607e45ca833f06820a4c08486e9808208b611686c7025508b6399901883f347945f585a7096a32f45e581f917ea1bfc11685cb0f4a1d5c20d843f20922f8c04885290dd108b625a8cbd17960a3425b8157067e0d0c5e7824704aa2f643148bef045a02445f191fb203a0c34188846b1301407619f8343067a2904187846b130508b60ab825506c2079c0ee833f06860cf41168a41061e260c05a80bb172a00b4020812d009a1a6c361422d82ae09541868311045a1bc45ca86c9008204b2374c6eb197a2f2c374815683f307e437fcc1317291ba6849822e83f32e548f28beb0b4e40743d485cb096a32f45e5828d096e47945f581e702ae06dc0d486270c4a2f645f7829503162f5c5e782550dd207e4022814e8dd332f45e58521011608bc80e86f083f3055c65e8bcb04aa01042d3802d009a02f480e80dd0dd21bfc0fc91db04e9424e12a8bcea10f1b940fe4497969a125c2668bda892f2d348f2833f06822f6c5fc85b5052604245f58b950082130c2648495092e055c0ee833f068216d4149801d05322f645f98b6b17ea326c5e590710d861d5c20d843f23f62f8c048869b00b247245ef5071825a05f42188bee969b2d3426884cf175200fc60e90712371406e087901aa1030cac1535033802a008c05e502586f6407c2a1501b8086472a60ec10918392d365a6901aa03b1cd480c4b5d89a62d7280dd1e518d62ea4657c03f195e07b2803c5a7203933065e387aa997b0cfc1a18c449973013c1d58078996317e42e44caf8dc21b245a94ca9982209546134c9b867e0d0c2988c44992711041dd4c8f83d632268178542990b138c2be8c8498ff138c63f4c858742142263fc3a118af160c284473b879a002439d9006964f2c9c01b803116f52c9e5a2803d164d3136271850898931cec1dc4c3d84e2150a615c10f202e172c22f841a973318ac8fc4611867e0d0c5bf4157973218440ab4c21896a08fa356c6ad0db607a260ec10f067e0d048f282930b6a32ba609c10d021e2f4c8f28bea981b02340478c1116ce31925dec1ed0dc21abc0394b7f84a20924298823e96bb164c288461186820d0c843821b043a300a0abc1570c221b5636a84c509862f6a36acc7309a22fca308c1571732184436a8b4d18e52d5e021837a8e1f12b42ac46d59732055c30886d516ae2d7402181ed0dc21cd43878b4987561eca387c6d50c22010c0f686db0d3e17049008341068630845a480610e1e085c25184ad054e2dfc2bd8bb1865a15625bfc5070a1217e41ce8c549693010c0f686e10e6a48048f58b4896bb07ac5cc920102ae318427186db0d3e2d7428385090bf20e94628870f16892d7636d869f173248040ab8c6109c617041a083430af62d7428583a5168a01843878217094612b42ac8b71865a0a9a5aec6e10d5e2e649008c610bf2140c628870f168a00d48194b2d965a1eaa5abcb9902ae18445a68c7b03d6109c3708ba918d61b2401f8b53821e04aa5a6c043224d2cd63c88b2d8dc607aa308c6d517b62fcc9008bdf073a0d041a18611166a0184387821717ae128c2568b2d0f1e0dce39a8372965b0e7427190810a1217e42bd8bf90bb21562308c4e300a20e741b086110e5a1a741c583cb0e5e1a7c39b86b1006e01dc28480dd07ee15ec2048be695ff1ccc2d4879b0b911c3e10c91be8dab1c3c90086d518c231cc5ed8c7709c62bfc5a283a5006a) (q (ReplayFast.packedGroup 6 0x103c21a41138262130401e837b0e661dac3cd8b2308e611f45db836f06ee2e8c08981770bc617220bbc43b0ed21d8c355878302ee121423240578ea6130401e837b0e661e6c396869d06ca2c8c239847d0882110c5db836f06ee2e8c0f085a9238217cc2fb86d70a460ecc3c28767138210dc21d839d00ae0e2a4e0c47f163e11744e0475388fe13942718b9b07322eba2d2c47d08fe10945db84410b4a2ebc5848b0107062bba2d2c47f0b490f4e3a983d2882310441c3869a965f0fd40619122965711fc27284e318020e6463149c388fe302c1cc8c94936311fc03a8b750a111f366038399191510b60938bbb1766023c4d88757172e131401d89ad0dc21ae439a80af06f605fc5d58ba7085a0a645db87cd174526c636c8b97135b13140f847cd88821e5a3dcc47d08fe415a3d0c05909ce0e2a362c5a70d8a405a3afc0f9080d198633c866908fe101c33084048d471a943514759a142180a382c5cb0ddf05b43ac422d8b52172a093cbbf024e31d43828cab045a010408786ee8e0b08b40938c7508fa0dbc1bb8c4b177e010489346ef8dde1ee2093c425195610cc65f8127193208b429e86710cd211f42178cb30c9a11043128b10876b147c22083b48d6f11fc19d422d845a1adc2198c748d6f08b40938c99084e10c46558bbf1966043c02084410d6e0dec24a901c8d6f08b42138cab177e010408786ee845b1adc6598423177e32ac08786b7196610bc63a8041045a32fa35bc6b7171e32ec3828c750ebb136c868470588b20dc463a8cbf08fa2efc21a804120320dbc1bb87372126312a35bccbb0d6e32cc5df870508fa05b40bc84710c96317a35bc1271932023c3af8bbf02f602bc35b86c70eb91d7e01c8bbe8ebb00e40bd812e824f049c65586ff88fa11fc1e183c1004612d421046ef8dfe1cda093c47d08fe049c82b8b8e824f049c5df46a78d721b840f643c988fa11fc051853b0791049e09383891975049e353812718ea10cc2178cbf0a7a02943388669035606cc659818f0c9a18944df41278072043c1b3812720ed1a9e0bd8cb302da1d740bd8cb30d4e1bba3aec47d0eb318842384705885e108c2188bbf18ea32ac65f80412032043c09346f18f62180a377c42f18e91b4623e84168d8b42f42e546a788fa11fc82b83c107860e245c7851b095a006c65d905d191a0d8c264902120ed1a8620b8434824f41bc09346618b3606f40d584db2386434407f45e78f4216220ccc199091d16961c983910ac700442518ffa88ef11f4084810f021a2e1c5bb85bf0841105e1b78376871311f423f837d8a5e0f0219dc06307250ba630e8169060907de28f81ef899240920d0c1e3044505ce03690fa82df270c4d889ac818b0b4c161405ba2d21422007c16f001e03140238cd9021e169c017801300b634041e3843f08361d7c365817280b7011c66c802f00b505ce80b817b034103160b787bf018904ce02c81fc818b03140b784cf001e169c023802f002607b436c8757083610fc1e38ce9088204ca062c00f02de011c08784cf0b4e00bc0f686df0f36172c0628629026503162d384cf005e011c08781ed0dbe1e6c2e586210b921b8435c800d06fa031467085f919e210bc677862519e615642c98cdd19d6039405540c5808e043c08b8cdf052a338a007c16f008e00bc28d800f018a043c66c8ce90ef21b6439c8115026710bc67740c582de003c2d38047005e00440628cd919d2076c267808f03de12b428d83670eae1b5c34d841907124832062c16f001e011c01780c50f7e05ba08ac08f19250316680805ba4320682007c51b0b4e011c017801106ce14bc29d817304fa045466c8d0919ee043c26381df011a32a4007907b045e031402d86d6818b011c3c985a480b70d9c3ab869b0836106409980c503ee0e2481e871500b504560b9827d005e011c29d852f0a36169c1b381db099e0cec0f6810f022a1b6436f8b2f165633cc66d86eb0dae1e6c3e7905f20f6172c2e485630c161a042f087870e2a0ba20b9c04702e60cec08b810f19bd0cee2678011005e011c2d3852f0a7607b436f879b0b92172c34086dd0f2a076c28d83670db21b5c3ab84ad0836106423b8609072e105c3e6833b085e343a19dc5e703b6023482f869b0676158c09980c503ee0e243538660882f34446a3808d07121a6a0b9c011005e011c29d852f0a36169c59b8cd91666342467b8cfb021e131c0ef808d082e0b84007822f02e61e542d2c7cd034310bc6824173821e169c1b387590d8a1dfc3508419202e04cc06281f7071205cc368400f895a146c1b386f10dde1d74007877f08320e240d0441785021c148e941a1872e33fa0b7c047005e33d40878d0b02de357c90a920e82df011c9098d4d1a16076c67a810f16be2d8c1be802f002e004c1b483670a5e0f1c21f921b0dd61d5c20d8417093a12542d29209097634d41218d13011a41ec117869b018a34340998d5d0eda1b84364812d02e605bc0d087190b55486e0238cf5021e00bc36192150259484e0238cf5005e484c90cc08f021e05ec220812d0d861ce43ab83bb242f127420d45ab8b5616b4174521582f6484e2178d5a9a1b13bc2768d0d00b235228f9c08f0a3e47ca908c12d0d8e1ada368c6a70da1483e80990d2a41b0e5c6734bc7978e1d22905c179202d48260bc9207a02607b2900c52f0789) (ReplayFast.packedGroup 6 0xd7264cc759091d324e10080c4991f1ae48ac40b1894a128c33d8c5f01fe1e140668578815b179430140038162000c0564c8d80c64222641d0a1091d31d60ae830298df033413145858eea1e742c24c5f834606bc07f4c5783a2063202dc05b06f102be096800d015d1ac608686b0989709c42844c1d894e128c15b8c9b003a0a4a60ac15902452ef601a8bbc9817132c64741f98b5a07e2603c03b241d3016437916e980315d48da4bff84e245125e2c4c1196111962638464977f12fc6374bb7898e32a25d9c0312395196e1f8865a8d830fdc3604ba7838e468a5d2d1bf1fe52c262748b08974700e49054ba1807a0dea5cec1c922750fbe1f790e69677072c884448b88ea122a285c4d10a15081e10e8b3a827f04fc1034661a19e1982062c13b01892e6e18791a8971f071489f4b8d838e44e25bbc36120ed1c060ef87008f3f076c3cf472b8d221caa5bac0cf23790d6634a835896c7068c0d7810296bf005c00c90a89693130c5a44b3b89aa42aa59bc4e909d619f2599c0970126099a595c15f08a52c8e25884a90a212c7e0d681a5031d2c2629584d309752c06278839495f3019c0df4897912e25441f88b02912f0fec1f6894a87fb0ff41fd83f912a50ff64a883fd1625081e10382c28f972b4c1f88abc8f432be43d08897074a1f2a3d0caf90f4234e41d08d3c95f32c0444b8af90f952c063d08d3695f3225c1d68f988f971f2c7d148978752225a4e1c39d074e3a0a4e0c9c1073a0e6c7e849c19f6e0e9c7da49b189ca07f244bc3ab073e3eca3e5c3ad07463e723d0c7a11aa60e746a147a1874e0e6c6a2478588fe033c0df47838ade12ea3bec6910f951da60508447078d1d9e0ea87c723561d4e23e91748e773fd40a74733838e060a38fc1c522811bee34491328da70f3458246c5807e1b12358c5a904fd1aae0878c1c88331d5c20c4527807e481a282c47f0ebd07863449198822b110490b811482ef078423f817683c313f409891fd021e043429385050b7e0782325d01123cd17265a08c148b8b11fc20345a5807e4822293c47d0212043c21085048a4700fc0f644ff808a025c81a449b84860a72242c4c523b6148a0f0c47f0a4d06e627184e509fa06e40a684850262138c272849b1656124401981e103da1b843648b53084a141224fc17d0c521b1224dc49f09c613940dc849108fe126c4e184ff0b4a0e64860829717fd169624f84910372138c272849b138613fc8608297187d13fe27184e503720eac0a684848937127c02081e1092247b4248849b09fe471a293cc3f07322ffa282c47f180a0e64643449f89fa04c20dcc1b9093e1b4427186b7190e1d4c282810f092204ac36386df03da078224fc753093e141601f81e0893f1d4c27181b90d6e30fc5c681e0890b11fc5a583991675078623f81e086e7013c8d9413180ae049c5b48b9706e62f040988485098a04c42198526826304c43ae8baa890b015c5b483731782049c2828bab172e010c5e28485098a0de423e91fb17660d9426281db0ea61cb424f86d68a0b19845e2848508fa015c5b48373178247ec5d98365024e2e5c26281db0ea62ed4282877d0d3e2e84291c4c518ad141623e805716d20dcc5e091fb1766127e294824517390dce02b8b6908fa11fc282849f178a12142918127172e13140ed875306ca1dfc3ca837302622eac217866117762ed4312857d0a7d0dce5cb81db0a46127c5e28485024e1d4c26283650da61cd41b98bb50cc22eac285c04306f10dce2918753178a12141b2877f0f2a15f429f83730c4a2eac2178bba893f049c285849e8a4f2d845d545238a3e14845d983c91739142e098850a893f2e5c093849f0a1710cc5d54505a0ae2eca24fc4c516c10dce1b986d2890b11f42d385a9176e105c5d14473837a06ac08244658c4a1712221c5a70b9110b60278fe4826304c41ce8bae80af015c1c48057079210a6052824c8827192c2384411879a1e82207caa704e229021e7c73920050ece272804f03f90e361d0873a870f0eac1ce83a719061adc5a841e189ca138c0bbcbc907322f82089c1cd0d2242cc1a9405780ae2ecc089817703c22eac01e812709860e741bc872f0d3e1ccc3cd87370d76023c3a9847d08fe10c42118bc5176e169c1c385050b8a15ec310840b08e203740b680a8870f2eac01e84c3073a0de4396869d011e0d943a9847d0bf22e940a68b3100a2401c1c68aef112e10420f0c66102ef049c5da83cd074211fc57541139766015c0938baf022605dc5d581e11782136c1bbc47f0df60e4a0f0c47f07322e6c35b8b31009e00c42148bb703ba023c1b28753097e147c0f086d903da2e5a0f0c69b08261b5a0bbc127175e04c401e84c308fe0e645cd875306f61cbc34f86b71662013c03a89b101c22ed2098c47f07560e4c0318b308227049c23f8baf07322e6c3a98b2308e61adc598842f1756044c2188bc4822713040278031011e0eac1bc872d0e6e1cbc37287390d621a7c0ff81fd07760edc03b850b0a121794063855f0a4e03842fb871f07a9015e093847f085a2eec5d98bc5098216945d5803d06f61cdc3588057175e0e6435b8b9b19722cc202bcbc517762eac260803d06f61cb439c808f014a06ac0d9818f00ae0eec2938523093e12741db836508fa0e741e7813115f2130401e837b0e5a0e1c089869a8263)))) (q (q (ReplayFast.packedGroup 6 0xfb41eac5e5059229da0aac0a5016219bc3fc87f714fa42a44799199038a05544b3868506223f944af41c185b213a405280b10cea24541ea91a90a221cec2b78ad5210231d4062813b15ca0874622824b0612053c0e089130d1223c44ae83fb154e09cc1368a8313162b7c52448f19226243c1fe893712ca24444788adf125d2446137891098eb0b648d484e90a221cec0589081094e2afc81982170442011405e809704962b9e18b8fb4934f269c138898295cb19bc33a8317050645541814ae195ce09c452d4a7d8cde29f24adc5e505921bc20aac15502a6256a56ac32d18a12a9e56a8ae7154e269c56fc46122512b56138899d14b646f45204a8187fe2b3253ec32b2346258a53ac1cb14e929de3458cba94eb1a241fd8c9894c71a241f68cb8947b07147d286f10bca248a449c89304da214a1f8d17f147a09b45488ad507e22b0251ed17f147a298c53a90a114ed29ee3f787f1215120e641c826d10f1258e1958963049529b61ff8a6194da09b45664965922e09bc4b2496383ca311463a84ba92b724c4893895a92bb47dc530490f926a243c4a349139226258c13992149227244c4ae4a5994fa09b4570496395be09b453d490f84de243a48ac963122a2b941368a80922b245452c4963a41e258a90ac27114ad484e0e6905e9227244c137893ca41f245449f51f784e609c45274abf802247da530ca6104da2afa906c95f12ce11844794199818e0662905c32b03192b664578ad9114d48261ce8c4ca40f143c2a9859ca24f0c5c89351e7865a09428f0c68115c53ece2308fb29a8f13642ac48d98cf619e408c8d46911f0cac128434f8d1e0d3a39fc09f21790ebe39f83ae8163021c058484f91b2223c137884ea3b71a2c1a74999861a26628e9c5d90ca1265e1868996a2eb45d455b51cb883e115a8e0c0cf07c51bc634586f0a37f032c03751bd82a63f928dac66f04820c0c85e5039806a40e40f451b3827e3fda85ec535047d2b6e3c28404910b19bc333832d15b6092c628864f03ca42f42e888850042196a8d4c4d5217907460e880b901fd32c62788390834b06946584adb865a2b6c8d1c5350495466619685d12135448e0d29122a31707941264adb8af20f5456d517595e609bc52e510d849e0c0c11f4adb89e6089239dc4d321790f5633d866f0cf2199c59b90bd094a15e2058c3d5016202cc05b81d505b241ec39d90bc95b30fb444c43d583aa0f5408281b505b2053a441c983133e264473c899a8e9b295c56c8ad3018e220a058c1d5221a032c3a680b1217a2212548cac115b62b547b18a90910b19ec33786790cce22127cbc67b0cde19e43338f968a6714cc1e24cb3819e1012442c229044a0b4c7cb4883957a2b4c7b18a8e8333178c0cc474d82020f562c7907a83330e0c1ea874d0e961d8c3b78199196520de42c8837110621e473c8884a2df19ec33c9169812a024c0df508780ce0e526a6c5e30706353421e4f97a122085a52ac4e909e6089a529c149037d28c64868a53146229548438a5694ab3e5c52a5025a04a1c828b3c1cf05b2425c0c88085010205640ad802d22cb079c14e515d834645928aac1ad058145165658ac507da2ada8a0c1af060d44260d291088def07cc13e825f0dee0b927f2c4611fca2e9a63ac28b18e91d6680885e30eb144fe0f281e303ce462a89dc3ed0706123c8c2911a9cf3031c1f68f629383270473c513983c60882899c2d1050d44ae0e583f5091d11a623490469f3b17647ce512785164572891c1b5020944260da8102a1ff085c11050e7861a32a2865c1e303ce0afa85ec4e90a211e0e01a90391679196e2b987828cb3030c1c1865b07aa10f43a5865922a942ce1458302a1430fc47b14135826a32ca849c20300dd422620e844e8b7f079c1b785bf09753ebe1689106850f0a1c8834e859d0a0e7c73e4f9781863d8a302c1e503c631ba300c6050cb218026a0cd411f5e0eac7cb508794a60fb4527507d82be063a83dc2d9045141de810859ca0bf071c473505d818e3d8e09a8f62a0af182c1734fb3a2ce18c27b1c3830bd63eca7aacf631eaa0e747a65051821e149a4e0c9c11f560e847cf503da1fe432a81ad1f51f4540962f288c0a04315ac203501d94d60fd453350118d12123a7fec42308ad074e19181d29fe70b5c83e443b826a10ea7f2d05121a93ed614982a29b6f36dc2fc8db88bb70fe42ed4fb3a2560f524e1c9c31d213e96230831119553e7623786509f330b3c1534e83859202b273dc201059e088a73cc9c11f49270e4e18e7a8b0b140c0e685849abb0e0c2f1843c9aa71a342474d4d833e0f526a4c3ab074a39e22edc5030b0b1a342c2848e89bf176c26f4d47823a06fa39dc4ab09521cea6a2c035167a0e9402890389a87421c36c4d3f87f61a2469c4d3da3c21b7269cc1cb091e34de7fc80e88267139c0994b4189aa0a9a353c03b0d4e2d0269ac74107753146337866718a1344e1ca80d504c5344667d806d0aee2c02687c2ef0545343650182c913cd342e034821499f701b41094cf7a30a123a670cd491aba0e7469f4cdf80d60e5a66dcd7b01be340a0fecffd03f933668b58b768e7f1cfc2474cbf8d123262378c34f0de21c9265dc1cd193132e60e38c9899670e0c21e4ca9839a32a2058c0b1196306d407f4caba17241043954ca98d2243dc3954c9b83b2) (q (ReplayFast.packedGroup 6 0xa1c42c84bb02aa136c26c8a6d21022574206848f0bb61dbc389828f0522103c5cd89a68523072c136834714923ecc4c5428f9cd247d47a6413f8162199c88b87f5018e14ac33d86790cea0fc416980c50276441c09f8291219608241478b090af208a4042802d02ca034c52943f1818e1cec19bc2d90fed0cd63a6895485cf0cc4236425f8d12320c37d409b8cf619e429a823f0e7e026c0df4155912a09cc57040c781d2093429a8251062e08fc04d873f16b608ac18491e705b2223c8c58667222e02c42ad8675018e0fc419a85f50af615ac2fd868102aa0cdc30582e7134a243452b8ad3226211ec38b87150df21e1c12f85e503e6031447842e78d0215ac33391170cde11d4173876f0d521164230845b08aa268a354c1cb11061232173c60b0d02156c33a8713118244c417385e504fa441c4c841558d0215ac33391170ab619d45508995154a290406183f503861184246876f0dea097c0f980c502aa2a1a2fac913134e1184207913102a61c643bb86cf171a039439943358cce445c058866f0ab60cd413681c904e61a1437b856b0bf61aa44c48a4714e644c4305847b0e261c5439087bd0f0e476c2fa862f08b2117c47446a98ad6009c2ad8759039240743548461130d1aa630584750d0a1aa23acc56b0d0a072416c867b0cf219d44c08a4508c20fd4246877b0e521cac1648a2f02760a1c0df90a90a1e052483d45fb91de1d642fd46f784e609b44898849108e262c52481812262054c2308b8d0e320394367873287e3199c88b82e595a209b453840c781d209341158251062e0c248f382d9111e199c88b80b1112215ac17280c711ce24f449381c7208644c2063c0e9111e0b648f3825106120c5c126822b112215ac1728667222e02c41f8856b0cce445c2ad81c1018e1bdc4a8846111d51bde4a8860b0d0a11d490986a9891a1dbc3b8877b11821e9c394862f0bea1caa063c55b0cea2394496892b12162e34063876f0ef61bd4394825f0e5607cc16480c512310fc634288ef11e648344989213233644c2172c667222e02c42ad867511ea0fc44b08941122e256449981c702a611d419a80c705ca1c8439582c9124a031437b910685cb156c33a86f50e261aa412f82e503e60ab40628924912302c43339117069122362aa91e6900b201413687fe9113369406f8d2a90a3079412443f187e2259a0ffc05903fd21361678ae48eb321343ac8b8c909b22241368851109a06045254889911a22440c08aa890ef1a0482d484591c6239c18789268f0317441524155908a2a8a074c0b102aa21dc0748667222e1fc43c048459482030454e8f6315411fc63f8884504da2222487c68b23c1243606180c114e523c6547826d147523be52c895e91db011405e48e988aa29e2471c30d0622239244acae104da2a0a3efc52b0ab11f2e18b830481d3199c88b815510ee15ac3ef888305b2072c3e58689014a02c424787750d7a238c44a80e891c715ac06180c1107e1e0246cc1cb20212256038822891070fd4533826d15891f7e43b856b0162070443b87cb02aa02c4344878111061f7c449c1cd091d220e3b7874b0ee61d8c2b5855b0f021fa43f08d4d0fd521de058815505b2068433391170fea19d483d87f7008a04ec8d9814922dd216629588378aae12ea3fbc229044601847cb462d8f4e18b23eec8d900591f5e11482230102085a3e5c0b102aa199c88b89150f6a1e0633a82d920f6088c0d080811f2e0a1c3c047b591261fe23c0c56b2152101c903475987ea2c1a3a6cacf0cb309b453745fb935209b44c645199a6e12321f8ca8504da2ba21eac66f2332155456a90a883c31a243ac41c1912e250a0aac667222e0b6405886750382162c287856702aa0a1c8658ae516be42a4622802704960cac05e415583c205540e0850f0b1613f4337866707aa4664196909b0ca6092c2e0845903ca42a442c88891126179485243d5816213a416c81c10b16143c0aa81e107aa15ac337855b0a321a041f88839157a2a2c43b8ab908ea44ac19c85e521521dbc3c088c10c122a748938aba87e313a40e0858b0a1e05540f0856b07e2156c32c855b106e29f444189a087e302c427482d90382162c287815503c20f5428c856b0ab617ec06083f10cb31f2c3a643f182da1a0405283fb07e117ee2b5855b146114662b580a5112a2b8c5618a5b15ae29f434483ed01820fc669c807104422afc10b43d58ad6156c8bf8519152107860aa81c10a1e162c27e866f03c20fc48cc832d049607941ea90a887e313a40e0858b0a1e05540f0826d09fa02941f883d514fa17ec32c43d584da20e441983d5108919664bf898907aa26122fdc68b039215ac2ad831112b628ec51b8fe5033a28cc1f6865914710fc651f8a7f14ca0f562f282c914e907862b5855b07e105560e0850f0b1613a4058866f02aa24fc48687dd0fbe29f485488e723322504340856b127224d42ad893d038e44ec49d41558382143c2c584e909fa02c4337866702aa1a2c0f09199065a426c329824b0b8211640f290a90fb217942fd87b50eee42e453d41e18a1e02c42b585670b1613a427e80a50cde23c40f087d712c61f6456c83d50fe11f5e47488ef11da1fdc47141e18ad619bc0e28311147a0b243eb87d9123e246c49190a907da11840f091291242449c48c48f19292258449289590fef) (ReplayFast.packedGroup 6 0x2bc41fa8aea949315348894a47814647aa522ccc7042d29065208d491d0929066838cfd073a33fa51fc4ad094a14522ddc4cf238d16de2dd85b70cf928f626d8ffa8b6313bc10a45af8b6216bc33e4a3b843642aa51cc4d30a2128de2aa859c94670c2415348378a9e20da518c2d90a2d1be613986f894571a345154a2f877e0fa2515c1cb07fe123a4e9c18f00fb0294092407b80fa000403d490593ca274c482826d1405284e27a867c93e72cdc2884985930a145a4f6c39f1e0927964f2827304de23da4f2c9c904e223f24e1c17304d215dc658481f8fee207a4d4c86f005a42ec0308268934f28144838273145526960f1826a93470204849435183920d424cac32b0329263687a80ec8b6704ec0a744b7896e12e42d9802c9313259c1f04985844213bc288497f895e421a4b6c08900ba018c1f34967872e019c3ad496580c602224b1c1af0172315a4b0c46f0ca9257e33786630b352576622824a92b30cb432a49498d1614d60e68534928319bc331859e927f1434287904e8d5b134480d412f81be1ab40394129825e0014094493b8a3e475249cc96912f209bc4b74933861a25b2498c17b02fe37aa497c9ed12e20c2c4fc492d92de281c18789ea92573ca4785839d1dfd249e57e8abd062226ba492cff50ecd248e0ea91ad031924867aa871b1ea20e6c7ac491f80722eda2fdc4d10bf5176e29e85da921f1a24487460f8c1e466239dc58b0e75246e2b2911a923317b4899491789f233ea1e9c47b07a505be0b78915865a176415349139dca3b6c1ce8edc92230f6c580490d84de2732485c0f90b3905be0a6816e91eb25cc4f7830b13f523a64748feb07da2c12479c09f05ee23c608e816a85230a442ba48ef80c62c02474cfeb1625239e26d91c2912b01842bc416f82de22548f3858d02012396196909a912b05bc0ea867b1129238e06680fe89e713cc10846f38a521bcc38048c193b20c2c4b5489f93f2284c16489dc912b040462f81a515b51cfe39f8a02912327e43be8a0e910b287c441c9fb0592277a43cca0113ca0b245134859839a071c4b7484f999e0e7466a484d87560e7c7db46e78dce2bca416cd751b9e05ec72d481b80b2422a409cff5215d1fc608784cd213d1ed62668ea48f0f00dc0fb4783821e427a3bbc2a7056e0a92328c4cf1e6117ee26484c31d45161626284cb09a23ea22bcc4f30425159e83984cf09a23c122adc55715a90a1e2d385ca83330a1c77d81991a2d0a1e143819907363462143c7771a3506661d183a91ded05be14385550ace0664196816e8a270b4409d90ae833313a4269851282df159c29e83250cde199c2ad816f07d603d407d84050aee0f6c2ab80b7016643440cc85790bf619442e8865b109e1e1c41488190b0a20aa2fdc3250aee159c2bc85730c8e17ea39fc9f3061625e22fdc2a5054e079c3da82d11fea08448df4579905a204c137881a833315cc2bb866f0cce1fdc8e983250c8e11642b382a5054e079c16382d1028a08448df8199113e1df443c416f8a56159c19280a501ba19ec33786790cce45742ec85fb0ca211642ab8245210a434442687f10f4221642bc909122ea1e0c39f8af115561a44399816e90b30334862484d819e4312425c84b1a363c741d58efa9097212c1d383ad1a2d212e69083a91e011fc62788d110fe12126891915d020a1e148434847809e2ef23fbc7f71a4234641ce8d168fef467c1d283ab1ded1e1e4e589f904de28423c1cd1b1cae3c743c387828fe331bc2bc47eb8cde199c3278c510ba242a2399c30b0e651fa66868a2a8fbb28044bb830b13e11ef62b7904923811ed60f387dc8f0f01440278eaa8e2b02348ef45db89923eb22b3c7150ada159c2ed86670cde0cb48f380b30496193c0f2823f07aa21344258087016615b41108225052e163c8ae91b48eef0e7c78347599db63b741cf8d148e9b3c0c787839f1a451c56043874d0aee033438a474d810e1d322fac7590bea3c041cd8f0c8eb33bec783839d1e391d362ed88848e7f2b3456583f9156d1cce0a98bd88e373d5438bc3a707423d22362c4cf02f61b122c2c3f90b09176e2ed856d0aee03340438715880a431237cc68f06a51bde2688b608dcf0fcc57546a9821a1b9a2c3c68f0b0d176e2aa85da8bf70cbc33786671f3917d61d083a71ded176e295808705b229542bc80cf218a2d7483d4535a1ee40fa236c39f1b6510de0e6840f8d2243c21f8c5e3086d0cde119815d063a0c12148c32d04660a2c856428f85260a92146c233062e092a143c32d0cde199c2ec864e83330cb401688590ba20a341524155971a1c6c898413f82c6472a063cae7054d03160a682248163031c3339117016219d409f855303320b4c86580c50fe20a3a062c13f0ad60554333911711060312074c0850451031614886750332031409f856b018e154c295856905a6441c1cc90cb02aa16342c58667222e03a4143907b15ca12ec8e18027107242f47aa89c304920a644e085f920690a4609f81990cea031c2a982d32196199c88b80b10f6a0a3e14390a88333031c09f858b066d0556063813f0aa6162c2b58667222e02c42ad867505b20cdc14390cb14f642a40e087b50fd21f543f587e10d12066209fc0b10cce445c48988910396031c29583f10cea031410482d3220e09f4865813f122a1a243fa853d0ab6))) (q (ReplayFast.packedGroup 6 0x246a593c30d0c61242e1a287b5169a242c2ce8b2588060cea485cb4d121616540ea8103019e0cea485c90b164a275c19d4b2581e619ac1b5809923f6091c492814d22c92496041892491df11840e390d685eb14e417a823e8893112421a482b8ad623ba408c82b102209bc40c452b8a5614b433e4b0993f609b44e64b079f4a2382387c4a30e1d2c0e4fd8273120115d62ba84bb0a62099a574c52b0a6243ca299d1790a662ba257ec32b05492bae0d3866704cd2ba62a482648bf716142fd8e7f097e39f2573d1790a912986530895295cb00f41bc4ae3a29a26b2570c2d715bd271625a89c495bf0c840eb4ad58646420a02dc4c309ca016a55cc56d016123e647e82c911f12aa61288097049527962b58b0093af033c2b584030eb50fbe06183ef230a28aa4e7c13b1a15271611b9014934b0f5c1cc498f948e437c1e1425d96d60f5c7fd8011002609741ca498b87ae0e524c0c3cb200d24c610082688307054c18781828e3312bc25385148d9f44c40a981550e320fac3678103014a2e9a2adc5b905250a4625385588337156c14841638b4e043c8eb40f182c6107c22840eb81d6066c078490d865a1f7a181c1ad060523de34b83568c3318648594327864e1a5240dc6971935179e138855f0d1a28ac1ff85e684ff220443e802c822f045c13f47cd8a5e0f1a3dac9fb121a28723afc4b309561442376c4c30f69029e01d81ed0d6a029a36ac4a3072d10a625684a50a210f4e0f289a487630a1415e433389ae4372071d1530319001e09280e3000e10a2117c3d71919038e5ed8c2700fa2dec07180df168a08bc1a1833f16b631940038c770a3e055c86981fd0db215fc372873918e604cc8018c6107963232117c343067e2d6c632800718ee01f45bd851f184e038c1388bdb03fb132c64490d281c701f45bd8343067e2d6c632800718ee2f6c869803b191e1b8202ac03500e5014e1878a9e800f001c613833f0686014c3af8531048a08fc5bd8bdb007607a436c86e10d921ae402a80e3187107d6272850881c70d0c19f875f16b6319404783650612055c0ee81a906820cf45d4909d02f20434053869b04da07d44c84055867e0d040908c6b17462ea2029cc2717b6001c19f834300a630445ad8531048a319411f8b7b011e00ec184833f03520d0c19e8ba9213a05e40f4898313020c3402a898f04e615544c540558dba1bf437086b904ea0c2c0534053861208ac03e8248800f309c0ab8c59048630443af8007168a013c1238b7b164e12445ed4007984e316400382430ebe30441238b7b17b607f401d8c650e021bac36c81e8800f055c0f9800705b2088a003cc590f9a309c0ab8c7318b2090c3af8c1100a6319438086ed0dd6400436c8bdb000e1db2029cc0d014a309c0ab8c7309ca2c9419f81bb066606a41a08343067a0ec45b38c110ebe271c4e289c917b61b5401d876d09221b6437086db00b2015402986eb0d721a7c630822f0a4a038c06e8103014e0fac1eb81c502a60f4c4e740e39392241447b89e50aaa038c28389d705921a2c81291da83fb2d9c5ed803b181a055c61381fd00b22d3463041fd9822055c3af81fc8f9b091c5bd475f82ae0954608438d85a240a21c3c56520b90dfe4988d6302fa363a02bc05717e10d8e2cf8fe883bf077c046869a8373077440d405788fe0e1c3af837f024e015c64586b716b205dc262847f075a06e421683ff07ee2c0a02bc37f024e0e1c02b836318e21ee464b847f0eba32d41c6875f880a328a1c6c38d1909198623f8a828373015c1b18c710f72325c0dc85090f121e4434e86e303da2cf40008b590d6e322c3c583cd0cc2328a1c3c05706c631c40248aa906ff0d8c63890cf00ad0d8e1b18adf16b10d8e02b847f0ebe0e1c37b405786fe31c402b84cf086632da02bcb8b06c62d641bf8c710f9a478c02b47cd957247321bfcb8b06ef00ec26881ed0dc21cd45d04363971600ec1b18cb7099e0ddc64b81ed0dc21cd41bf8c7115aa0de21bfc47d08fe0f041e184a506fd0dde1b18cb7099e2e2c04783650f9a00ec0ed81ed15c61b621b1cb8b0076076c61980df06ee322c1b18ae1192e023c05587cd0d662b8e34d8ab917752b8623e847f0792306c35384cb06fa32d21bbc37718e22b7e2688ad516c10dde26e83768f9b11fc02780510f992b5623f83ab073e049c5418c8a870f11fc651838707360ea40938c8b191a2d62569cba121860a1a55dc4cf19820a1a55cc10f021a311c3688ca6955319e43348a3d0b352a9e08784938b4e106a248c08d03fb2a9c249849103fa08ba553c1ed154a1b6424c86eb045d2a966a181ec95471a5c2cd4aa188c2071c8c046f99456410437c4a91a1521682547c1c721dd2a0e276839082cf059c5414a65808a2992545c1d906a92a1e30b84bb077a1152542c1690c3a0c0a538c36d09b229c2541c163005929fe8e181008c3705a488c46178c2e186c25d4a7d899e18a41434479819e0f9a23ac47908ea2c2a44bc0a1078d070644b81c094f704248e64a798092026405e4a738a5a14bc2274a718a5e12ea536c03f0ed9299e1ef908694cb02640164a59894647a252bc09301321d6a52ac4d70b5b13b47fd8011072d09fe2d6827e8d2b1a541ab43bb8a3e0eea03bc03100ed10f66a9915b0879294e346848c9497189c26385408de7077c37941c18382) (q (ReplayFast.packedGroup 6 0x306a0ebc39d1bd906768e08ad881870dac1b683eb07f60fb43fc91c1118d008645788270186220401081cd0d060b641b4836f04be0bac0ce830906220c34153843106460bb40eb8e5b1e463bfc3568df686470db41b788ab184e202a176c36906de3d3c7b38e050d5a39aa175cba71196231c1f6848f0ee61dbc39e87630e26443c1768864833b073416c836906d60674164895b0e2e32a20cec68305b20bac86a876f0ee61c4c0ce88610eca080489b85b310e10bae1b6836f08b21184455880b1002113c3368c92833b1d8c39e8ba704a61a0c1af90d50ede1dc4389874b0f4e0bb442f83ed070635746a683f118a2067c0ce865d0ac2215c1e8902d05d616ac37942ed974e0b641b6836f0eca324c1008e7b17b244dc3368675214e09a427e8071045609f40d78c5708ae0bb212fc1cd0d060b64451889b04be43543b9876f0f621c4c191841919560b2442d8765040244dc43485b3a14e08ac13e905688330c240eb82a70b821bea010c34505b216cc01087e1114620e4191c25f02263ad4164830d10b61d94434402185b216cc19180210fa61fe40898eb505920c343ec87650fb5008616c85b3064610643418021096246941fd87750ef61af43948b9d0ea22e3c1a880a500e20c2418682a7053a10c44ca8803050643fa20cc8530faa1a0c8d283fb0ef6252439482c906a220cc18687fe86470b641a28683064615ec3fa84fd0b661fec42988410fa21f542f191a514ea10641648843106618bc3ffc76510691fee16c87fb0b67008425881d5010e16cc87f47f5868a0c8c2bd907b010e1fd43fdc26d0fc91fd616c84b10fae1d9483d80870d061f443ea8835234a18bc20c88428ecb0c5c38dc283053918be22d87710f4e0d141af8181061a201431785e78b82311a20cc7d106be0db41b7861b187220d40c087fe86472c8c3fa808720f5097e22c845b08c222745bd88068187209c16c88af018607340e3802b15aa203a061c82705b2030c40781cf04be0c8c015425f8186209c45288cd11be0b64457825f11ba2c8c281841918ca1fec2f383ef0ec9097e061880f039e237c46685e3115e1a2441388a504be1c6c53b848f18ca0b243b987750ff6219c39e86bd201201c487287510ecb23245d388548e370fac1f688d11191097e061880f104e229446688df05b222bc1b4836b09fa1d942e0880d0e360fac12f480d839e22bc46f8689104e229463282c90ff62edc43391a520121dd403886bd0ea239ec42a47658186203c62388268187209c45288cd11be0b64457836906d6030c53184fd0a061c6c46e83eb2376097c01585c1146632a2061c8af11be1a2441388a5119a0b641b4836f101a31943fd91a50ee61ec43b285c1086a116444082c910ce2cec46e8c610186101c0388ba1034e16ca59dcb3b06123e62632c8df03aa021c804886705922202406c689114a140c2fc88dd237600ac1648867027620346308b6b810e42ba406c4fd06d20dac03883ab074a42647cf843116d645ec4064c61914a1fec8d287750d7a2edc3a8883f10a931662b2913a94c7071c2f1836b06da298c53a81e111921fec1f591c0883307341b4836b06de24847b48e0707d6043c0948a7703c21b0c2ef841898af0fb48724c5186d20dac1b783171cde3ddc70586ad1ed9311e16c9080987311ac5bd4bdb8ff2231c0608bda86330c648bb4c3386d20dac1b68d4091572dec455462d8c5a1dc2455c45b1155309e30d88029837033c1f4470384e62202317c6090d0a18ba0ffc1b30cf9045e15581170e0640040ff4c118072476247bc32111ed075e18481d6981b076c01d808f228d075e1a381d70055124601d849097e300d45f1c4cb191207b2181c6831fc90afe14182bf057a19b418147b389921eca2afc55f0aba231c5edcba710a507fe27381fe977719b4327483f81862e9c20340c383961a445db848f0eea1af43b987b10e7a030c038883f206e2eec46f84fd1d06219c5ecc2d30402088241fc83f04da215434985550162167a41fc36906d6066444c40c38ea223445ec8693206e155441f859f018602c40774bd991a2215446488a5177613f487288cc977715b446f88a506d20dac3d085a1029a199464989210592219a5dbc3eb07ea234445347d388b2118422d87d291af176432a48d186d60db45c546cf861e1b3a015c02b0042009c00c827e91032b8444048cf8d2e42fa3f6c6971fe51f4e3e98b7b0fd90c8e1918354901b235c22e88d09017202c22f8461119d202e406845b10152ea66e38d5b01be3cb214fc283053d18c61878630974f15dc1b5836d01b20fa25d0c36b06da15ac1f44b8b8ad60f825bdc15f22f52dae1b4836b1f4e34ec1d28f9a8b0f09cc2c3465781b2195a5b0c1cf03212b4e2668ad290fb21f450d4b5f9fde45e25aecd0f054d2d660e79190969b073c83e440388060cec0b9917896072c0c50e4b4587fa2822580d179160209a2592c29b04a115d626c8574961307dc5f149d793f209b44e5440395c2100c4e8cb09120127362cf85a109da42c2492c9d104da280248dc18d02ba2dfa485cfa512e121f64b98fa5144120ae27a91e8875f1a3428183ae88072b843da8b251056100c0ea8b4d06d616742d0912d0cd60cec06789d7020602648fd887d1249100e1a2890b0f6a2d341c0882b0b420fac2018a1b039a1a4450b89cd19ee) (ReplayFast.packedGroup 6 0x104e0d9805708fa104a42acb6518fa0e7c64a4853836610c402b41158e721d5c08a485190a2010401b8b3090a32eac0198b468927124c634839f16a116ee01d85ba89270e6c1d18b4687770eec0068492845b133c1164843806a2aea420c521205520ee2d385a910762fb241fc51f0a422f941e48bcc907b07ac36f86dd0f361e542e5849d20c120ee3688bd49073140c4bd427f84fe26ca41bc4c300820dea41ac39d0ded204e8298d52836706cc196832b102506ce22c81ab036620d40c88812906b19c433491d29067255c22d894e905f2b2422d8ad09057288422d8a18904f006c044481388fa20263f18b17161a117c4dc47e38fc626fc22d89b68fc711742308b1082ef013c02881768e47169c2d48c6d0da230ea224c2d10585111622284488bd7481c36087e10b3e14343e8443b8d26458213fc997133506862f5843a8053053448940258d2615541ea859e803f0a4c14a82e8802f005c16d832d1179005e00b81a10fc609b416d83211025005e3f182db061200a400f8025002e0cac1908317017a202413f886b2316070c305853d0e4611844564819861220560e4895a855b079c0f182ac902700a400f8025002e09fa407c1b10352274a035c06b15f120363ec818e901747ec1e385370ca5201e0e79099031920162c984049007035c01642af88d60aba400c06306d916b626d85ac8fff133c5968bc48ff7043c20d47f9896613bc276806f00591fd6309864e870f260c4c8899f070e26822bac331032913c62788a12803300642ba47f3803220da3f7c01922f91fae00c89c48fcf006453247e580322a1a30bc0190c2d059e00c816681c7006407147e180322a423edc01913511f6600c91528fab006449f47d3803244723e8c01914911f2600c89228f7b0064409477980321faa1eac01907a91d9e00c91b28e9700648b3465b8032196a39ec0190ecd1c5e00c91aa8e2b00648d647038032301237dc019235d1be600c8c008de700647fb46ed80324442360c0192151197600c90148c5f006482745b380323fd2016c019005912ee00c84ba8b5718942a24589807e16a42dd458785a2429a2bbc4c900e915c633785a083ff06c40ff4565895612cc28a40218d0a00821f9c1c707e50c0e0e3830285c307241704561863e450a2afc1cd0df1146606a89a2812f025c8da447b8ada24c223cc03b0ef10ec626886ec827b04f41d8440f8032094c0d090ba8817072c28c43f38d063eca1e9c03b0e290d6e3de84788673056490543078d163a0a171c0cf0eb50b86136835285bf481459e42db9046079c16c829c855f057c5b041a19076078c0f28c6f03410ab685388148343068441d855f0ac2102a0d0c83b055a068430283f305b60fd42b087f2834320ec0d086050fc50686157883b03c6079443782630cce069c0d0835b1031068641d82d903ca078c437866f0cf2199c81d8343095627cc0d042af855a072c41d82e104e6103c41d82af05c209cc0f381e51da20b7c76042e18ac222ca157c83b055a0abc0f381e303ca21bc81d82630cde450443a42db8abe078c0f2903b11890abe0e58273081e157c0f2830907a621b4428824b014a14f436042ad9076157c46188290ac2234c2ae847b03ce078c0f2860510de098c3f783f30cea199c33780bf035e069c89f830710c621cc15682db110d0ab619c81e703c60794139868f03923b447608ead05c20b8c15682af0f4515860f181e520750fce41d855f0ac20fcc3f745619076157c1ff83f711850fce1f987e687a7079c0f282ff060206bc33783d28abf03642bb83d28a6b079c0f2831b215909ae2b8826a8a0300640ea850100fe46ac888915e8a03006408090c501964442258c1c710ed066e00c819a815b1a2405644a980322dac09b813922224482247c0cf23b910662c685950b5d0fc60b983ef905640a21f6c4d1098639721e8c79f007e404a1b7cf191e4237cc3df8e5686db011c04441b989ce06e21b5c37f1ddd0da66d48f8102f6383a1afc1c7038a070c49e435986b234b41d28f7286b30e7c1ce8d32864744140d787c885d7159473c425f8d2214d20fdcf09073e3bf209ac4e7021e06e2076c68321a9030e30a831f213500ae2f282c90bfd009e0b7859e80432c9c86390b8803300840158019004e097c41740278032009c3fc81350042235445180c30d22224c3ba879d0d7a0734465862111b62c8c2af83ef0b0e16245ed850101de03b40fd8071074a30ca12fc019004e1fe401088d51146030c34888930eea1af43108555107e214c5ce80a523cd009e09a84a9003212c446a88a301861a4444987730ec60734465836906d620bc04380270fee214c2888c5916ea231a0cec6930aaa05bc2cd41358032235445180c30d22224c3b98763039a232c09a882f010e009c42980b118b2097c4634027974e2f6401341358032008446a86210ff21c0c13688db105e20fc4294027918e443c4324019915222bc09a889900320fec3f24019913204d40108621004e00640ce846f086202f444682ea85db15ac2cd42eb86d20dac1b78b23081a1e844e0814d124236dc2fc8fa315a63f120cec02106d20dbc2ec8434826b0dac1b6813507d6067209ac135115d00ae1ac802a826b0084344835902de00ac0e688930ee61d8c12f86890bc6229c44c8c59026a20f442e80cd1262209a12fc36b06da))))) (q (q (q (ReplayFast.packedGroup 6 0xa2401646c38fb204c235bc6b71b0612fc6c046b7898a132c6e4467d8102073c3ec81908c97192c8dc46799caa396c72c84a11ae919c60bd803980721b82334c16708a5198630b844e815f199433a859e807300e436486b9015d172628f8c3c8b8b12b411f4387870e266a179c24d05e609422dcc4cb099e39022dbd1b116b516be01d91588aef147c69a400380724844001456fa05213ac28a455b85f2093a29bc515147e06fc19f823e8943043c0bd8039022a1b0c09643bb898e147c1b284410b4e1dfc25087450d4a0eea295cc7b221a141618b910282cb05940b0802c89e313c42ce90cf23c60402278c75d09b629fa273c3fb04bd124e0d3911e88ff0d0409d813088fb07540668130847b08f40b2913488ef13445ab406980d201940984473835e4154445856f07cd10ae305830f15410f16167876687870f141e1853708a501ae26581ea80af015c035441980ae13c2209c05708310f2602b852a872b015c5ac438980ae41c21c2c0570ab50dde02b89f286eb015c8b4437180ae16da1b1c0570b5d0d8602b8a4485bf015c84741bf80ae2cda0dec0570b7106e602b91908237015c08d419780ae065a0d9c0572121062e02b8ba482ef015c33e413180ae06fa093c05700d60e5203ac58117e101ce00680050155015e0398057172d01ce8fa818a80af015c098818b00820dd202bc05700ea214c5fd4057824e01d40d9817703161334396836100e620ec02b8bf7107e06e410e8bc903ba0b7a0dcc0751076062c266872d02620d8423f8a0b141a20741c286d680af04c403a869d00ae01cc23e847f06fa2f941e684111792087450b412780ea1cbc34f81b302ee062c2668057024e31fc5e841b38d6e01ca0bbc07517c104c60c5804100ae01cc23e847f07360cec4298c952032449439b8c3f0d96105c5a98c8680eb015c0c5807308fe2934370873506e20e6c19d88532032325202bc075031605dc093847f00e60cec1ce81310366015c2188423192a321c09ac10f0dd101d603a8bb50366015c2118c9f10a632943df8be880eb01cc23f818b06c219e40de847d00ea214c1b1838906ee06e464e8b911782330c1e4803d099a307c13386ff078202340d58cad0a3630242d381348373062c8fa883f031601d4429847f06c60e241bb81b916ee1cc43ca84c9239e150a0dcc18b09920d840398679037a11f423f8b9316d211dc5c2804107922dcc13386ff078614840d58b8701162dbc2d381b886ef01d42098377031647d45b64377831633641bb441380ea062c5c88bc119860ddc8b59018871311fc40243778316023c01e847f092602aa0bbc1b300ae10c4211818b02ee1bdc5cb4177831605dc1b8c6f703150d8e0c5847f00e6323403a8b81007a101c20280dd0af6164c6488b7703ee1cdc64086bb079217220d5c061043a43f20c5c85710a606cc02b867108fa11fc0c58075080a06ac42e832b10b506ae0c5807516fa2eac01c81b300ae108c63681ab0f521b245d1901718b605b420941ab831601cc23f84050b26049c4298c7d0e462f140a68c5283170d8c6338c6903162df403986b718c60f340de81ab08fe040c61480e51295062e1b88c6900e606cc02b8669035611fc614814d18a60d748a283470316316a1b8c6790cd2167c6348c7906e21604614437198d211fc03986b718c60d8c3698c6686c71ee41c48c690cf206f433481ab08fe040c1b142df89ce1b5a03ac50500e701cc03a885717b901d60398b3900ea049c3308be1073e2e5c0d980570862108c0bbcbfb0fe22fb203acb9706e210aa039c07500e61bdc1b881b300ae0eac1cf81270862108c3308855190e1efc5d7407380e6215c5d5407380ea00d40ed80730366015c23e847f06ee0df442b8b7d18ce0d940478431084631f463684cf021e11cc093817705bd11ce23f847d06fa319c1b2866118c6014460643778366015c23e8431085e108c5be8c7918fa3eb463690d30e46043c36f8c070f361c1203ac1b300ae01d42178b46850f1ce435c8795170501d60398377165101ce0d9805708fa10bc0398b39168e13440218b310862108c5b28b55021e01d437086df0d921e6c143812c80eb01cc0d98057085e2d1c5268b3880e711cc0d98057085e01d4093817700e631a45f4804307561eea039c47300ea06cc02b842f024e05dc23f8851026210ac59e86e10d5e01cc249c0dd080d10ae0d9805717ba130c1d5878317da10ac3688bfb10be2f5203ac1b300ae10bc23f866100ea2f745f48be10b8a1014028839f01ba164c2bb8bf680eb06cc02b842f08fe01d45d58c69080a164c21884231f5a32bc63640758cc206cc02b8075073e2ebc21186ad190d01d6268849300ea03742e28bb50366015c3c18c9f08561b44652885f1885124e330800b00a2427c5d7407589a201d2239c7b90366015c2178473169e319c4318be488e70fac33c866908fe11cc24985a11fd1124e1f581b300ae10bc3308865168e2f746318051092630a407390388317062c20948658cc20fac0d98057085e219459c8b4b09a2010c24991ec90cb11cc43280e710c62f42432c66108fe218c5d68be090c70ea437b447387d611ca430c6db0d3e3132143c6ef050d0dce01a837290bf1334860485d8366015c217842318fa316c5d58b7d18f2247c636485b91ca11c2258c1810961215e0d9842f00ad) (q (ReplayFast.packedGroup 6 0x442c47184868cff079c07b88c30e7a027c38a88f08a03079c2808285004d0bbe12682ef04a118662a4824c8acb009c0ea813b0aa6079c2a688490aaa0d0448c82d1050a0a0c36085010b2a05dc30f87c70e2e42ba282d0cb0fa512a6013813b03aa021c169814e8197433c1144027804e032c0439139095107467358f4f1eae20d47b5402783a215540658027065a0b6c28280b3016e03e43de4505911a0742278c11d02610e1e124838716fd123e50d8ca913f51226144829c870f0be414e41d183a202e41c34487819208fa1f9c2eb11960f3443c83f308710c0e2308af685d70c0c17541d183a20e1a21cc9eb13b20b244fa43878196206c1c1c8850a51074619582db12c61f240e84339838a256c37885e313c50c0e4968311061627da175c97d126625ba159c28905fd032e16c8a1b05b2032a158c8870549068630c8b5a833b0c2c55640cb81961a4c2aa82b1017202cc05b81a105b6067418d82b3216e20fc85585b109aa00743fa816a856728fc2aa831b12b90ac6065855504a2068619680cb819602e40d09065058e14a2065c14d0342032c080859304a1068606581d5029a123c0d080a50172433c12090ed05620fac07a8309058e1fb4092838902a20c0a158c0cb03421594123814d03aa123c51f904b017214044a0813f0fc60c2416387ed102d06860a681d5019628fc080910b11c6164c06485048217027c11f40cb9046053406580b3016e16cc0ea848f058e0acc0d090e3216e042c8db90d1183a0a92085c1a121c6032c87682450ada166c33f814d019a43141f580b3016e16cc0ea80b9058e123c1599065068615244af82eb090e1dcc38690b703e6270c435838706b22144086810b125a0ac446042eb88b21f8c4a5844f0ea60a4c21382a483430b1c0a681d5091e032c05980b70b660acc0d084f10eba46dc86880f50f76092c15284a507120bdc11f41a1858e05340ea848f019602cc05b85b30566419405c80a5024a0ce4244815122ba0fac18182eb10d60e1c897897510a2043c08587730ec6068421c838313c1122607d87a110d50ce61c0839300ae457417583eb225e32a43b989750ec617a44c142b3817202941848241048e445487687bb07d603ec0a8919d0605032e0a681d5091e0b1c080910b18be238c1f580c90672032c2178433084a0f0c22887e311b6419442c82eb054a1224654827d0ee61c344ba82b3130727a4188896a92eb25d41888a2291b705340ea88e3091e04041f582c7061232a48ce82ea86730cac0c640cb829a442c06581d5091e0e4c02586fb02120ce48ce8387858e21ac520864b10a10bae43589ff13fa276c17589c8860732a446d8303070d25ee7fe8470891b1a0c316848c9297116484487e292931f540bb48c381fa03dc098431b863618542ec88c2927f0c3c1f9421382fa149a034c9cf03aa01a423e82128317078c3368849031524f603482128793057c1e449319db60e6c76e4923862232a2489c61511850f260d881ff02ba0f221a6c68b0699059619f81648367055c0d9416582ca1b4a485c16708a1237e17d811d0525115630e845491bb059c44b48db95862b5c5498add05d6296a46ac68321b1234e1418fae8e67280451389f112ee1a2c39948958082358222acffd08a921f62b688948a5321f44fd441191960f341818878879b25ec4b582c912dd016e021805a82c700cc0b140918a5202441e68c490821234626e8ffa919b286c21b89fa8ac708442b1820e919727a450382c9145923265788af71356118457890eb156d231e27585f0918b001c59f83ab1869230e349864e917b366c6c8839d1b2522be67c83a91ca1186630c8dde915b33e4729839f1ca11f8672e8e53073a394233cc6791b9d075e6fc81d71bdd009e34980268aa31a4c2a887e0915701046e7465189961942454c8490581229e4249106914b06f41b18bd290631a2485191a4905317c41b8c36306e1205e65589fa8ffb205c418882907e61ff2451d0ab234d227634486811641176e26684d10bb63a9a44dc09907d1226614a8122912740146c644a1850a1bea210ce031ebe36947ad84a11ec1046e08d8420910f048421a43c98792187a440c6930b3521de0a5818e90eb06a40dd80fe8ae3198c2b8436183660d8207dc0fb01ea04c2439c4c50a4d21c60d3900890b721240bb484f86860994133806510c911b642d884f075611b2436c0570725186e23884230c3521ae4fc8a151216283a434c9f91952283a433c97302aa27ba432c1b3042921760bb81b31092085242dcdaf1b620e94666485785b2124a42ac14d0445214e2d984b686e30dc421a485190a23874678839f1c41214642883ab073a339a428cce5074a386a424c5ef0bda12ea391c723109234bc1cd8d2c90930e8c1d48f6c907f0d0c2d9847c90771f54329481d9a523d141cf8f46900b06a40dd81048fe304140dd8848831b073c0c647bb8cd619ec2cd47b9800e2d0c1d58c5c8e5b1ee4699872d1a611ee63dc8f7b07463e0a3dcc7b90e5b0e841d68d2e86b30d643968f6c8f730e947ba47a9814248023c1c2db0d261de42cd477f83e6055c0de82bb079212ea3b3c1af0e8b069c0c8472f86c606f4152472d9ef60eac69747239eea34c41cf8f6e8e0b18f41b146ff8066127a0a0c14702820dd236bc2cf23fd0ade15b91fe8da7050c0a481308da3) (ReplayFast.packedGroup 6 0x13cc03283e89007034c40143fd87fa3fb457949e387ce034c3e646a18d420a9227dc66709f527860d987f28c5b1da431649d589ca2a924e9c3b1099e13147d5419d833a2b0a3faca290fea2802174c15f08a10ac6152843505d20ac244bc52f112d25a673a8dd102f635da464c94b11910c0614188d30cda0c02426cce1109a3e7c1d28faa8a6b09b44b444578a3e2f8a1c1c61708ad02be0138017054202bc1c182ed946e1554349802705da101a1c1c0af0a6a089c47b83828a6b009c00b85352051231e480880787f6286a31bd02911091876184848e8ab70f7409344b18c6e43a2057c027002e02bc150c9d5100d02be11080af214e40a4141856f0cda135447284b0849f3bfc68f839f1e1502be0578221062e0cb425840af84420a7460180af0b1e165c15088c702ee124c8058593147e156c12782f913a5156e0578a3f1806163c2cb82a1118e05dc2ad8493004e40cc203838507d21874824455b8b26163c2cb80272392004400d801d017a156c1c249db8c5e193a4ecca95156e0b2457a45658d2615942cf48898d2620ea403c32b100d01be2d9806e9033212481440af844223dc27e80270926402c4ec80af0b16134c2c8856f139a27440cc889f111102be11088f7004e02bc814881893b3009c00b8025044223dc4ea89d909a615bc1c149d9804e005c4ea8025044223dc0579029070512c62bd882113de28844128a1f143612c44b949d7835e0f9a4eac0bb016a27162d9908c892f1514817806a82c717e4260816287230e441c984ad092d222644489c5128520661288901143e27ec40c89de9077009c00b883a9213009c4e847d58faa40c247ec943156e09b452e4683a0ee166a316c3d9026103b6341862d01d923ee48488fd061a23ea4e9cbeb0709187e17c861e9137024c44d49c59db6271468a48878146221a481c8fd12062c1c48449c791fa23841888908938b0ea477041ef8a4207ba4e0c09d078d26fe1df802c936f286c5108973127e27ba4d9c09d02610a860de8363054126a620f8b2a934710c415345d58b9e175425d477d943627ec4b98a1908ba1df24d0c37501791eee2b687ba933f275c47f4997940a09b44ea4991a15615ba4b3c9671505260e69e81ec92e333240078d1c8c3f14e430f47d38fa625c24bed16307d125e627683e8920f009c20348f991f2241a4bac3e712c7035c87e48899996222477045f1837e12ea2e6c8490585171e0bb84190be112562e684950b8d046e238811b0869252e57b8ab7062226aa499cfa723ea3a72185cab515a20c2c4df493195e2044c55b48e991d20e5a496cab1159a0c3458d48f1955e0c3458b43f7926e0fdc56248e9a0da10622b3c63d0c66216a179c2f30ace47d445546378c6e06fa46fc189030a04c2278c341230e046608c84f091b72dfc17b82489183282450e8503143d22a65048a1d07f2286a451c42f078e109422946e791d21b9a44ec33b23d215cc171489584aa124240dc3e307c2463c0d381b50135159e2b3881a8a6714cc8d0426f93d609bc4e348238086208a3bcc7791405216e1a0885a911b3e046da81791c59221e299881090df2d7c8c7483f85ee308414944b5889610d211bc237096920e64f789fb061a288241ac32104a1209e01e8894904700ec01f8d6690370bcc8fa837b1cc22bfc7254817880a0fa4408ca47150a2d6a373c6e715e1198620e86608feb0c344f847ef924e097c4cd47eb86222a723f1c60510211f4e41c89788f93196c1f347c79c9e1bdc775416f95d243cc0b785588f77463438147798a062812254c4a3095a2ec2048c4a90dee3bdc77c8ea91df6024475f45ef841a17ba25ac20d09750a4625a82908e2b3c048fa8e5c8e0f12d42538bb08bdf098400c45ed8cda105a29ac5ed0bde1f443a740198c0a0062071c2db01c5062e332818a80571a2c015419b8a6a066a37cc86f0fdd1bce25287ea8d83181437c465d8c0a1972343c687113919fe0e39068847b034411e447d868611f228cc1390a31197e2de88de8c0b181400b41b383e606ca1b2c36518191626343865e825f00d409743af87f20eba2c3d0cb0de5159616d87788a03043472544178aa6009c00b87d10d8213ea174c2e9082d12a67298e551c86395c0488e4885e73c147678e510b1237b2178c9311dc106ae02280bd00d3004c413402780d20b6c01382f1035615342a988491f5d01a603482470357009c17882f3004e0bc425482d1027606ac26a82a281fb2b44230899c80d301a407e80270a9a0694178855305a20b12034c02700d20bc4179c74f1f5d0b1645481e3057903f607e85530a9a009c17882c503c6053485342c5829a229a07ec02700d20bc43a7814d220d01a617884a9004e0d0407e8c5f034a06ac25180690b0d06ae451851481fb12a401381ab0b2603dc07e8a3f08fe0b14126810b85e6042a162c4a905e242dc85584d5179506ae16284a922120bc401385010356469c8584501858a12a42a990ab216d0b16254802722120bc405782c5068213bc5b18068890f0934177823e88931c1c2a042f18a02009c09d856506820bc422480270a0203e428944498aca1c543a78501004e04ec2548341049a121c33f84ad18be01a422447158a0215942548027147e04ec1a0871505e30bbc07d82f105ee092a38ac1d502760d0424380f92011121e0ea824d0cfe))) (q (ReplayFast.packedGroup 6 0x21c041809b03aa05bc13781e7079b0af416084f72079079e0f384a084df009c8ca85170a7a0cb41f983cd113e21e446587e9062e09bc2fa43f3924221aa1f8c1ad0a7a0414043811b03aa009c23f810307d60c24369833d067e1de419683f2835b0d6c8ca8105023606b40a1834111860d6c1f8847d004e021c04d8438835b0d6c8ca8105010e046c0a1847d004e026c0ea81ad037603dc0b784398f6a10e20d6c105010e046c013835b03aa1b4c33d8103080a06b420183e916ce093221cc5170bea28220d6c8851849046e62f8087036206bc0d683090136075401384390a7a1c1c25491e916c6101418b832d0ffa27cc39e811a8873009c62f8087035a145c0d881af0136462c39e91e7101211c4460893286b705340824165824e0932082c1d501ff009c07f81008137041405c809a8273053c2178b1e820b04e404d80f901e6009c03f81050866075421791c3094612ac8f484390dda0d6c37382a31016046419688091941026e09c8105086607548e188e7094a0a8c04d810301920334243409b8272239c12680f7238612ac251808300fe0754013814302ca10e48f48405148e27dc04d41a585d6069221cc14324061cf20d2c0270ef210e446583cd0d9e21e209cc1a503aa04140a78139026e1bb425590d0834b075408281a5029d04160a6810490b30e5414a819102b20b441494105820a02e4082842f18be21da429c6fb1d46131c75246fb898a130425f8ea6820b10940a6814503aa214c0808105209a4574024875d21a2129425586fb1132048c144895c90a70fac16882d705b205340a2842f058e10cc0ea802710a61d7486880f5094a21643bcc77910d1216618482a50496195465e82eb051a213a429c1d5004e03fe65980fe8ef3214c42c8ca913fe28143bc81e090a7283c5138977140228942818338909f04c408c809e847708ec125483f8ea600b21f6c3ed1ca2131478043c387861142354c9e50b4118367828ded1d9e1aa472843498c1a0d2241ecacb12a209b453543d381ca0f4a306c60d14c120ce0d7897a9053336c72b477f8efe2062409c46112ad153e31e86330a9e136445388190b6a278227dc66509f5202e0a682a68fd720cc4a8472d94061cb43f5477f8efe229a104c2090efd1f2604e87c880f31abc03c473f8c4e1cfa1accabf06b1027e04f883e88d711ac4d446f38c0a1bca3f9c017004e22ca3eec017004e22823e9c665105112e625c88528eff079c3bf473f898e20f2014c0290fed154604c880a88ab05a422a43578aa216721aac35715d60d521b4c36911191cb607380e519a5141644b89b30f99082e8c6820b0cea14122c4d09d1235158e0e5905e87ef0fdc566452d837619ec3ad43e5874a3ec21b7c95715a209cc58d428f851e090c16c812709b60b441968bb1121a14b4212840d07fa1a641b7884f12090a3e09388e705b2145c168840d07ca0b6409384db058e1d747fd824900220054298855909e62d141478d951e3a37cc77681790fa50a3e5a2853d120a269c4f4917903360a3c39687dd0e7e2164281858910250f9616c82a5024e1d74168812709b609242b18ffb0466004400a8c41042901967f7865700c90f8e1f2891707c51fc6401865b0eb50da650683688fd7347c0708d988f0b080c381409b81360fa23c0cf791f1a0e747b843b193a60ec474084c11cf9192e4a18ab704e62bca321c80307cd18e65f582928b7f3c0437b8e5c8af347d477f446d9df647d472b4263846a098a147cb0122f225fc1c9823304860a3a093c14d024d0f6e26285a486b3005c81987e684ff3c444f68d24824f28c4093416f8f0a21b2093c12713fa05143f587f7058e05bc12280b9072615e413f832585ae14a213fc9fd024e1fdc3f5814502de0914425840507b6029409280fb048e155c2a7827f0a9e155c12382db0bb210d408f86ed071e1fcc2df878084ff0b6c31c864310b628520b7ca131095049e518812713fa1fac3d0816f0e1e07543f8416f93fa1fac0938101048a1e841c983250af21ed2093ca3115c21fac4fe816f06b2091c0938a4120f6214402587e304fe042432541278fd6091c093435982de1fac4fe82db03aa41ec236824501721c3c05980b701ea16cc4718359142204c450b82d11272084250bc0b9237e1bb40b082ea9273437c20248e387261ed2236d07b0fd607540b789fd11c611b4093cc5f03aa21d40d287850e1e049a0b7c7eb20f607540b787b488db21441ac8c5f031a11b40bc893882df155c0b787ea942b176415282b10cbe190c39785c69427075443a8c5f15b5270e6e791f51bd91fae5188a128727437c3f540d59386035406c83928fd71fac1cc84a31a25284e57089fd081a1e840b9884b044a2c0a508c33f05d5206e5ad881a941b05f40bf8d6a8e8b18cc31e837688e70f9c239874480df01bc01649fd946227f2505cae716b504be6a88db51e363adc747804f025d098e207826293f327e46fb4a039e3636d406f8d5093fb41ec50449f999de037c6b7419b833615820b7c16f048a238a4fbd0df148e195a4fac2d9141127ce148870f09b229c43ef83e893e302d405d802c8daf1b5c48b49e991fe27e41398a108af31b5c11243e387c60f8406b85788fd7437c1cc865d12fe098a279c46f0ae909be49f826e84ff1bec885419d84fe06743f582dd061e09fa032c917041e) (q (ReplayFast.packedGroup 6 0x1f9c8248359083e16cc60a41e980ea349c03090fa80f701d4693807b11ce3cca03dc0511e82398c52686e10e6a102203ac0511e82398c59e86e10d7201d41d583a51e663cdc03d8f430eba16bc6d0407b9cc601447a08ed7167a01de36e8795127501d60288e631e822cf437086af00f50156114805504a61b5a02ac27704ea15ec208405188523684731803b00a21b840f440519dae10a46d0844d1a4e037c73186af00ea3cd4028805480eb1d5435c80771e663b5c2148da1089a349c06f8e6307320f2c23e8f3b0b5a3d0c8698bb30b0201d436e84010a3a1bf43ca827b0a8a0c44550447d80ee3ccc76b84291b42113469380df1cc6097423e40779dae10a46d0844d1a4e037c73184d1149a1b8435786b90e6a121c2448f3b00ee3cd4036816e80ef01441cf807689130ea457244879b42398c23ec5af1e6d11362148da109de398c10e91e31e6613440f886e10e6a42c45bb8f428853113421484739cc6433c37b8f32885310a479a806d09de0e5a214c39f08511136693821d088f018421cc045011110a68678f32874b0eac1d283ad1e663cd412e8f3a8833131459e83a510c110461a2828e881f09544e54409906e3802203c75d1b41101605086d2831306242ad88de87e7401c2bd83cb08110e0e305830f11dd0dde1c1843306ed0f36349859886ef0cc44b0437581e62202173c3cd188e0b9c1bb91e685cf0b9c8d4842909aa0cc416d80a5219e0dd409283c886eb0b9c05a80bb09aa14441e6833107e6087c0e7909506ea06421f9c2e709aa144427783cd04420cc416d83cd017619f21bbc2e70662155c1f986470c7a18cc51c873b06ee13ac0ff81a903210fce1c183f30176012c1e68331043e0a9a1f9c3311ffe052c15343f188e6412a1e8c66517750f361738516879318fc31a83630be10e0e3ae84f285cf009c17384070aaa0cc42b242e788de15ac2aa869305ce0cc416d86550ca615d426a862f0aa213b43b383e886eb06bc0ac87f886b7132c4c14325808a03e416f426f84de0dea182c03b23e10bf60da897c85af1a4c26a86330a96162c38285f084b30c0415f822b03e60962160c2d3040211ec09e88710563021420742ad91ce049a137c823104d08e676d91f51c99079e78291f51cc103ae7fc80ea83ab0cb43c141ad804e24020c9c0272041063600d8013011301fc044416f89da262a0a8c907080905160a28593146105160a281510eba01f20a8c14502ae07cc19f83430a7a05444738a3d002605bc2aa822516fe0cac4db416f82a2051419e8433051d05460a58145067a0fac16382d90c3a19cc0d8861104920544051818d12f505460d481b1067a18440c9806914221ee45044145828a164c206401d802a0074044414b8aaa049a06dc05d01b505160a6801e8213261c475826d1339007e00f8109236e049c2ca84130b1a101c16c91b7024e155421880170fa2153414d82c705ae14a405d8b6102b2200c44583c909ea0fa2084c01f081a155416c8431132a0b1c192401f85b205443ae81270b2a091c2c6872f054a09140848777080e019486f91fb041e007400f410985a205443ae812705ae1654123858d0e5e005c2a685530976091420382650aaa0a941f582c702de105c336814b028a0ac4316845907d206bc182897b052605b408481ad133e213442883d1148106b63fb889082df0a941ee84190cbe0e220a8c40d0a9a054416882d9029605140b7840700ca0f643168505096a0e220b7c40d0a9a16342ca8555080e45e416c82d7058e05bc0d2c9950a5105be203814502960b6416b82d107d60b1c316861d054a09242c4816f1066213a0b7c249054a1cbc17c863882a310342aa82c7085e265416b82d90a5104666aa800f19a5041636a8ffa8207136c09340f5837a187c0bb40f38cce19bc32740e3862e08e412440cf88320e5a066c2db150a17141c1409b87d2028404d81fe819318cc31e85c6816f176c7d6409b889a0f1a043c9af086e266a041c11905ee0e1203fc087013601fc0ea808301720cac07140b381aa27da04dc08701720412043c0c9016603e40798087010601fc04d813b03aa0d041ba814d016e078c016811905820f3433a826704820a7205bc0870552075427882ad0e2d02ce289809b819202cc079807f019a0b6c052809b03aa02dc376812502320a7205bc14d0167032405b80b3019a0b6c3de89f5019202cc06682db016e16cc04d81d5004e0b6428b80f5100a033a07ac0c9004e101407a82d90a2e026c09380b3019a0b6c05b85b3014a075412581250262054414b8ae109be174c2ec865b0d32040c0328a47089a06cc6ef41038456009c20283eb22f2205c08181a482a304c408d806522f2213c152411b948e111c25a410385fa171a07bc9110fed033e8ae816f0f4103360669195019a0324052809b016602dc09280cf010e032407c80f300fe02dc0668309014a026c01386d30a2e054419680f708220fca07bd1e9113a12b425988dc819f026c01390af0f7a12cc89c875f0fc6337c40f40cd829a0b1c184802705b20b5c06690c5019e1b9c3bc40cd85ae0b64184802707d60b1c3bc40c9820606d41ad80f705b603248578717019a12245bf410383aa040c08d910b01ee0b6c01381ad0bb2101438791e913e506b61ad80f7054d046e12880f7820a046c1ad81ad07e203dc06681bb036a) (ReplayFast.packedGroup 6 0x18c711827500be017402680270af62f0c4738e41025e37f44af900b03fe12942178e3d206207ac6b98abf03a6237c70c862b03e30b944ab41eb803602948d0412f898a07d43c487910f1a1a7437187950f1607c48138543079635cc60b8e28801300247118275050e00247118275008e06cc6ee8027002e15ec4738e4112be04bc6b9824d03fa146c28f8e2911ba028c451412f8012388c13a88e71c8204bc290851f1bca38a427f8241055e291a097c0091c4609d44738e411bba15ec6054009836638fc6ee84c5001207ac6b98e1f007626b436c86e10dba1ce435c8795050e239c0978e40850f06cc473859c801337f46ee81b31c7e07ac70f875d1c82167412e81511c520f2c49d87930f321ce437180090ed909d66ee8e1f036638fc2bd8043098a1db48a6920881c303844a1426584ca1bdc6ee426587520e9c67a81b31c7d07fe0d98e3f073a470c70f41eba3ea37720d9d1e31bba47d470f412f84ba2e0c71440ed844606cc3eb40a183d602842178431000e03b48fa8b9481db47d460986e917f1028607680230036004c28684d30b16164c2c88027002e3fec21d854d0e0604bc0ff81c114ae034c3ad80a3077e0284124832b10122e2460c8bef07a630c2050c0a1080a0e2405741ff8b2603b400984d31ff607ac00391f517cd07ae2c98027002e16442c588a50bd504be2698a3b0efe085a076c58b0b26164401380170bd603b40f5875d132903b62c98591004e005c2f5858b0876143426981ff09a6162c2c98591004e005c2128ffb002204bc3368677019e03b413a89d708a503b62a685930b1610ec0138809078e03b41f081c0825f134c2a685930b1610ec2c88027002e04bc40483c701da07044b38b8a83ff0dc433b8007025e47d44048bee83d7203c1b8412f8c2e07fc82340ed804e3c6c07684d314763adc0a68d510b1616440f589cd1f6204bc7d0839f11fe1cb41228ec904ca103a0f5c0ed09a628ec0a681eb025f1d7409741eb804e162c2c88ca1002e17ac1b18fcf1d1e133c0f586e10e6a0a1a076cca10b161644013801701da17ac1b181bd054503b647b80270b1610ec65084d300da181c855856f1ec214f447c88cb10f2072c46a80ed06121704153428788ee3e8213ac4af208e1ea43304271921e074c3434041821a05f4020812d20de0dea117c4d905ae1d1210cc82b143507a606a918e82670364369405b9eba3acc02d8e668227455c3e2405380a60b6447a40539466014c2ec830a820b05f408940e780fe157c47540e595520f1203dc07f0819014e02989991339014e188805280eb278c1be406d8b22134c0df851480a3135428840038a2e42ac05740019cc6014475880011e76000c7a084e500ea349c01a83ad00d901d603f805100063d040008f3b00ea0e9c1d08f331e6a2154400407580ea398c01f8e0080eb014475880031e82139473180011e7601b62428ed680073b5c731806d0006478c0288eb11a4e000479d80e71cc616b47a184cb108d000e73180011e7601447588f3500b23b5c0018f3323c6349c07383a32071000e1cd86f680033b5c73180031e86132c00086d90a463802000c0011e6e01d40288eb10dca04cc79a807787ae0e42000c0771b4201d473180031e86132c0288eb100f629340f68f330002433c7a0893b204626c203dc0771b42000c7a18e630dba1e5449d8f41219e01b203bc0031e86398c265803b21a61b6437082870db901d673180031e86132c03a8da121a61b8436e86b90f2a01dc79b85c90b5d01de0288eb104aa3b1c4438317141501d60288eb104aa3b1c03a8f370482221a03ac0031e8601d47a080771cc6000c0358f4280eb014475882551d8e398c0018f430996433c7998a4d0dba1e5403a8d2701f209044438f37238a409a03ad0cf1e6601d479a839f08e501d673180511d62433c7998a4d0dba1e5412a8ec700063d0c26591ef1e6e409c138884680070144758800300ea09541228ec680eb014475880e51a4e013c03d859309a6398c03a8f330086134455284e10a21039603d8e6300a23ac403a8f33149a1b6437286eb00060914763825502661c0479a822f1e6d01ee73180511d6201d47998a4d0db21b940018f4100f6349c0a6824504463b1c201825502663cd203dc4e5149a1b6c34f86d90dca13441d583b3189610b203ac75d0007398c6d0805100ea000c79984d1149a1a9c3708ec70d7201ec243400380ea10bc7008f3f084a05ec79e810f000501ee121888680eb398c06f8d2711ce01b68fa8f3280a301447a08ed700da160c79d80750af60374206406d80a23d0473184c500da3ccc52686db0d3e48240b98f3480db01b47a180751dae239c69380df080d01b67318ed700a23d04262806d1e6a01ec79d8b3518fd01ee03d8e6300a23d040368f350832349c023806103c6313c0728da103fa148428f8ec71e6e050c0a485490146291c1ec883e81cb398c0288f4100da3cd420c8d2700f6018402381e321a212947008275007e115c79b406d80f601b479b851f1816398a036c06d00ea3b5c12e8f3b01ca3684024810480f7398c0288f41098a3ccc52686dd0db61e5434f902724123cdc79a86f700a23d041d389a51e7501d67318ed700a23d04262807b1e8615fc03a8f33149a1b6c34f920903d23cd203ac0751a4e0184023808904320a8a13ac0f90132)))) (q (q (ReplayFast.packedGroup 6 0x6c2079c03104a2001c6e881db0062385c0dd8e0901e6470c26e80010556382c271842f1c26109470883bb1c1a129416b42ab8376382413bca59238503ce0dd8e0909fa01fc0188e171c1e15f4219842f0002384c32a862501e6255c1fd8b1684cb00c412841e1885e3822018c0311c2a078470782278b2601ea0f0c1e1006238543ae91e307d604046f58d6519c6037c2d689430746382a018c1e111ce089c3ae8d651bd6338c06f8031075a383c12e8e0d1ba216bc35a89ac806337ac3ae8d6519c6037c182803100f6383a018c3eb0b0600c2113c75d1aca37ac70588e719c6037c6a28dd083c338240ddd1f51ba106de03f83fc83631064705414f8102053a0d4c55506e9064e2b58265171505960a6884a822708cc17f81af0225055e00380491341049655488ed04a103160c9840c80fb29b436f879b0bf2189424a4079899e01e201ec4cb06e5001e03e815703e6001c062800700fa01fc01e867b0cd60d0c19e816f1209001e1a1807f007a0cf40928905000e135c27e86730cf619ac217843311ca05940dd859e82cb01f4163807f007a001c0d8834106860cf41f590d110ee09dc193890306be265c19c81e11249049616c807d80fe001c0db81a9029e478c01e800702ae07cc33d866b06860cf4111890511ce166a01ec07d007a30da03ecbcf173e133c03e8c2323ca32bc617407d979e2e7c267810d239900f62198007824a001c01e831502ae01f40b28c2509fa07cc1a08bcf04461db436f86db0e221a7c5cf86ad185e479461182ab05962774281835913cd059603e831509fa001c5e786f7029a231203ec07d06d2089c0b2831509fa055c0f9833f0cf619ac1a1833d044601fc482859b0a9a01a411f436986d201fc1b8416582ca0c540ab84fd000e07cc1a1833d058e04941118227080601fc48281ff073a0d645718bde82cb0ddc0b28c0e86ef0c540ab84fd03e609540b28223044e2de45eb84030922016462a416582ca0da618a84fd0cf619ac013816e844f0c5427e815703e60d0c19e8227015e21d4482431586d20ddc1a1833d00fe0e441a481bb82ae07cc0dd833d01420c521c8c07f06860cf41a4857b06860cfc09280a5049a2d6c003803d23ea2c245fa437d810202140164377800e47d45e74371867a0d0c1a44369800e47d45f943598af6055c272800709860d0419e88830a0d0ce60e4895b067225aa1aac04f03bd07860f089fe81e72bdc57980f307990c9e4b7853511c10c7e0be81791b8d0c564e8900b16050c2e3148e3a860b009c4a142fd898e11242e542ad818e37540198d02846f0ab428783c9046d0b96257891904290b8e052807107d6474216bd04b01f20f6453c888b0da5001600281ec856705b40944079807e1e7c8e680790dc1002e8e6800b17790026265800884df12bc13742ad81422222143c67505f90a060698a2e82c30584159409f823a027a0e6c1cd00fe158a043c7ef010d09de19e8a1084eb1904258426f894e1982132c4ed12cd08de16d89da83cb079411b41ff80fe23f209cc555027107ae62384310e9507662aa91e7065a1e0c41d80a508b22a3a061c50f0aaa0cfc18f80c3107608ec1e441b3859e1d920d2c5a10142167a0b7c5a1028a166a09cc2e703a904be0a8859c824f009c0e04107878e1f241e04103a2f2054207fc433024d032619088cf0192250c190853d15e603fc57883fd081a072c3468107020602941228bff06aa2972081c4590205048657b845b15dd041e578868d0396294c3b887750f4e1e748c48a5d062a2b5434a8aab135618c457b4103832a0da44d540ff824e040c3ae80c9064209241fe840d0a6215641bb89ab085e0da2064c321004e0764545812702060ab486880fe818f00d401f8cea8117022c344868b1579022e57d8691158100be2b9875b036a069c0d783e1071e13b427c82e30a5a12cc25684a3029a1734017808b05be007402280c7225a0c9c38740c7896612bc25684a30192155444280c708620692064c0c70192351a017c4ad094612cc2e681072386088c017405b959a2c641648a98805f0b7c01781210af6016c896888480b717ec097805b1cca3d446d18f4b1ea647cc3b6405b8bf609bc39b87310dc61e5402d902703da39b202dc05b074e3d72097cf651eb607dc7a6412187fa23047d191f51d2103262b380c8820f011411180888157088c00e408b89f213b41114073a2f213e48c74067839e04e202ac2a316ba0482018c101128d0006000807f00620ff4718404da08e1f92018c00100f5002604790d30aee147c182845f0a8d00060048cf51bfa01546b980df00620134720857b1bba16e486986d90dc21b7408386b90dfa09dc1298bf10d4e01cc055849d0a363794045823f05ba0bbc140800080ab377402a8e1f025e38a4867804d001233d42bd8066825f002467a804d0b7200d40f686dd0f2a39042bd902680cf38fc2ce841904ba388a02ac00919ea01342dc803503da1b743ca8e41004e15ec5e18863204e38c471486f707560e7c71f8e2309da05bc8f78cdf00ce2afc46f824a809b01346b98ddd001233d43ae8e1f04ca293471886e10b261cd45a48e3e809b0024026805501420892026c04d00ab002467a8dfd01be06b2026c00919ea37f4013857b014238fc6ee8419167a388c36e86fd01be0152004cddd036638fc00480611bc2) (q (ReplayFast.packedGroup 6 0x8044ec8a95156e2bd40f984fd060e1ebc38582b515d9008e05680850102008430280d10fb2006407180a1044608142b681390fa2008c09b84b681a3008430280ad01da034400c80e3014206d40428223040a06bc04084b70fa103b600380210c0a02b400c80e321c2021404086d302ce23cc24d40c381860474164811e81c702b40428081003246ec2bd807f004218140718201043a43242ce812f0d260fac86f80d9045603f42d982330212030c08e811f059203b208fca9f133a2b2c0aa8ad0823b2a244c98a9702aa2a6a061c95501862c52076c0210c0a02b404080850032038c10e812f01b2432434980fd0b66042401680ed02ce047408f847110122f4c7b384331cd638143568f4e8213001c0e786c281fb3f9c01040ed800e0084056801901c60874099812e81c7008400c80ad010a0204302900b044606bc0da80d10a1a143c37984b70975016e01182628033245403f80e312a62b8456681c9004202b400c8ab101fa24b41b780ed1376042458290df045644c4389872100b61f02076c32b01d9042601080ad00fe00640718ab10796254c45888b51fd244f458940e3922a2b8403f80ad00420064071864b126e1a3c07e891d12520dbc18681090b8225542f28503059217f43db87290e562542084c07f12520c3448e80ad188e2f4c475827d038a2e6c3898721069e0b244aa40198c0a0a3418b819b04660a44387823d02c20e4c28c802d054e021442b801881c709cc5708acf004202b407e80e3065a042415341398f0a1be2084cae1004202b403f80fd04e62a342e885d70d8202fc06c83f7158a192c2ae8f63158d03f664982010cea0884134813d0561038e5708273151a1794139807f15c22b2c54080e32102170432585031061038e5658ad1153e014c4ce80e302a605541c190db20cd02b6056807f15c22c0a056c7ed01fa009c50f8021120227ec50d8a0903961a2c1fd91a50ef61ca4056810923b60b1c09c8a210352054486f81a5045608cc1958866835315b48668ff1132106960108027015a286c50f8a0912020fec08489fb03961a2c8d2877b0e52476c16381391442246409d856d231a437c8bc822b04660794433908d0aa610e41284139923240dc2aa832d0f06054486f917916820792084c0ad004215b408485610272014a084c30913f60084510830d13de0a0c19140ad9436287c07e8a09004e24044fd868b234a1dcc3d883fb004222144ef8ca9015a00ac18484fd0b8243340d481511442437c186823313dd03f6010856d01fa46343498665004e15ec30288251042240450d8a2102120b1c4698faf20520b944f78285041a1eec3e88a0907f644f44b980bb111d042601389010d2628844fd86630a520cdc4f7830d091e201c50440fd8d26198c0138021110a24044fd8a1b144214a419b8a0913de0fec87340e381fa2b2a061c9bd15662c7445c88b7227902c6059815080432b84155829f016215ec01387f3066a038c061830503e2060408481a50a7a20f418884611956008416482d6834b009c14f80c3016215ec3f9830503e2060408480e3066a167441e83eb08c208dc5c682c90ede1dc416b87130d9a24fc38f90b5173610ac2638c108187009c41e8027034a042414f833501c61a2c2bd87f3016207ac0f886930186014c136815303b107ae14f8027066a038c0d28109038a143c28680a10af61fcc2308fa50cfe1dbc3b8823b0e261b34136842b1736060c85a85c31821038e01380e30212069614f8181865607aa076c9a30e95038e071829f0cca19b42bd87f303021d3c2a6855310920b640764181804e20f414f850f0a1a028427e8027066a07fc0588665034a0fac2ee8937038615ec3f98689234a32fc163818105fe2b420c0c87f10f61fcc0c040e383fe009c49b887f10f60cd42bd87f3053e02c416781f10d02038c050850d0a1e20f48d28181830208ec54f40e3804e0cd414f80b10af61fcc16781f103fe24dc52880c1107a1a04013893710fe21ec2bd87f3234a060483d82d9153e01c40408085062e34fc14e80a50512038c016423b862e08ec25d85d305160a92136ca4304da24a2182c5550e9e0b3a17fc0270aaa1a4c167860f065a1e0c8f38aa901860b9c81988ed053a088415d829285af0b5c1368a43036628d216bc92903662472167c0070aaa1a4c4a4859a8597440489842ab80fe0d2214fc9090f6908de654823704da1a441a2802713a20c440848a6f11b21dcc3d8829f0bce17fa14fc5e314d108de1a2802713a20b2c27e8ab9055632a453b912f061217742f28773123a1ec430085c1046e255c1868929059e0a7a11bc0070a1a028401380170d26065c11b42cb804e0b2c4ab85550d261a0a165c345004e274400b907b05b202040428ca91f4a0524184830d11d6427414e86d112510aae32c895484cb05440f0c0c507d106ee003807f02920b7a0d8c56b231e25d2079c0f31c2a06ec70490cf04c903ce6e881bb1c1201fc0188e1701e6338c0f08e130556383c1658d6521a6002436c8e0d0d3a09740d883f31c150b2e1558e0f03c2384c6e880f319c600d40188e17099606ec704876d0db21b7434e879521a246dc25280010c4a4034706825d2096260470542ab9ba203cc6718b3d01e600c470b8ce31ba215f436d869f177e12645f841e1837607820d8c0f319c637440dd8e0904ba) (ReplayFast.packedGroup 6 0x28ac18480530ede0afc18086f5040208ac12d8986826b26f403f88eb0d160b044c389ab01820d1400c83fb234a10dc3b7830900a61bd412c4005899e169c53e84410f4a1eac3ab86e3000a106a075c0eb11b1045e39482a080bf2afc02f811682570fa432b8962824f01741f440db94be08344a240a189961e7c3128d3c809b3f0c3568e2c806f00640268037024e143c050850d0af6010c1438e5f1b9e13241bd81f703de1cdc72a8e490d96377c09585b50a0100de2bd80a101b6049c1438135003233e472f8e61006e16ac80f82d6826b0a1c09a80191cb50a1e8fa812780320a1c09a804d014215ec77f8e511e06132c0938427195e3bf2093ce510996010c0f686df0f36049c7824287803201346f64135809a0a2c09a80191bd904d609a803f014201342118431051602dc0f680190dc21b2436c8757007e3c141438efc851747d409a42878b4e1fec55d9017087e1bba09ac04d0862108c00c8e511b9e398409a8e588473009c10fc017004908767c08f851efe39cc08ec03f0239045608a86b317f904ce6fd8f27006604ca0fecd831ae23734662811d1b7d04ce6fd8f31023a397a093c6251b1a12741ad411d8f3e1b8436486d90eae2aec553845f202d02e65d489f901721efc06fcf2301be36ea05ccd7f01be396a026c04d0142163c2cb802701b6143c2868fff002a433c00b824d0172049c08382b9097614e408e40b988662f4a026d0cf084a10bc2198fff0022013401381c1017101360508027002e1f5406d850f0a1a15ac0998995009906ae1fd8120809b202402681af23920f9a0c9c7eb165605de475881312a104ce8078697004e1cb4099895100323cb46fb8d991e463cac48f8eb48267009c49b40db81b602140408027002e09f4016806d043e4204819411780ba060a083c2ef0271036e8f180190086270c00c91e3043a02842bd80db1b223c0c72881fd0a36147c77c809d0a65036e00c91e3043a02842bd91f51cbe01b40fb81ef03ce3954724912514160bbc72540b9817200640508f1f1cae143c2868027002e15ec8678d951be607f4869849d0a36147c29086d909763c4c7608757148e10fc20e87fb1e3102e600c846c80db01b40a680b908620284013825115520ac447640b9804e02e413e832b11d902e60a68433003208e4036843301420934103850d0032053401380170172036c2cb858f026e14e408e8107050e10c40bb82990579041e2138431040e10cc6468299022e47d433c40db88660064013846d0326070205cc06d0142093428684d50ba6377a036c06d004e0cac0d585d900da10cc10390e90fda009c0348a3f0172164c08191a081730cac27684eb029a006405c82f1051624c2036c71909aa17640a6842721d2081c2b78027003a10c414e82932362053414e84eb0ad228fc38c806d0b2e164c07a824a80db05342b78027003a0a7414984ed00da08cc32e406d829a15bc013801d053a0a4c0a48069002e01b402288db02c2036c083819280db009c09982f705f601b412542df915e395a08bcecf1dfa3aa408b8ef685af13341bd42b985720aec11042cb82124232106c0c104190ace72c8f271e2a00d48fc42b1a12e42543b38108855711d43d142a188ea1f0a021c04311563942021c043007e37b214fc01908de0a7a108c0612012084214fc33111ae155403f83fd05ce103478e829f0c8e0cc43a588c0853f11bc14f807f065241142aa828e853f0cbc15342919ff602ba145caf1060626aa141c89b02a106260bd8df4826f135409b84ba830b06140c441eb856602f207cc27d01f2005c02285b311da07ac0a8427d812602540b042758fee2bc2139c593004e0514111426da38a1502131c07f157e472211ec0a100d908ee338879e83870f640b0409d813a070a11bc14d210108d600c85f4845f2164152420d839226320ffc045030e04ca0f8cc2d0499042603f8017010a020408441eb80fe005c1ee80630211001e32482db000d079674a817b1bad078611286d7045100be01791e9171507661ef8160838b05443b481e0800f001c1174189800e06220e1c007080906fe003832480db001c036401f800e007a067c007019d020e003808281eb001c07a41bd800e24f20d4c007109d069600389a08337001c13a4197800e23a20c1c00711bd05de00387d281f7001c07d4161800e1b4a0aac00706c1054e003886480af001c02b4141800e104a09ec007071104e60038384826f001c1b14133800e0b7a098c0070ea504be00381be824f001c0de411f800e065a08ec00702ed03f6003813081db09cc1ff843681c7001c42e40d1800e1a4c30981be81873bac8fa8e4e81730e3444240b38172005c15040b1824e1b9a056c007028223b202dc01300b5019e26289d480ab1dc4366876f0e260b2c0c14019815a0b6400c402383860714010c07f126d006601086050032008c24990e1046a015484685b30176019c0254055803202b401182290042088424980d521c208ac28786c10ada44140688201237615ec03f8053213202c402a82410196207439183eb018501560038021003202b401182290a1e088410184930d82426405890e1046a08ac2b69105040246ec2bd807f0972174c00a804b17a6015421783850b7a114c2cb898f016607040618420816315b421d84690161034600c80ad004608a48dd80210442))) (q (q (ReplayFast.packedGroup 6 0x1094006808d0062043c08e8dad1f2605ec439408d832a02344b48058811b02a46b0817f00b100360ca84db1ff6004c08c800d1afe39d46ec817900b1003600680310f7e3e42006c00d00023f846e3810f07b5003666284cf001a043c5a985a50d8e370c36f8b3c801b133c2d38195198a35bc71c8bb908f216ec3ff86d90dbe1b7455d85f70be604d4375871d0dfa1884311800d018e0c3406f8de3011a08c483f80a70a4a045c17040df868a188403f89f9108a271c11981e0818f0c4c16e82490a621d8411f857b1bee27e41298278801b2aec31186211ade11e436e86fd0db21d5c3758bb9099e05d40b8830f062207e46ff80c7001a044406f8de3046241fc292825305560adc12b8d8681bf1d842bd836b13f209ea063cd6f099e169c20d843f0f9a05cc7138d87009e0d9201cc425007238cc2198fd91d2a002447384db1ff6046452a8fd50982037c00540a982fa016201cc039084a0a8203ec07f028900e652a842500323c9403e8425003200e40c48058807302a400c842502da37d401c8b3c815300642128e5880fb006400484db1ff6239c212843312e1002621280050866002403e8fdf1d3236fc11d8e3680fb00242128005086629540b98277198a07f40548ea31bb634247538e470b4e077402780c71d16097403e8e92818f043c1b3808f0d461aaa054c0050866002413b842504420064099407d875a0b8a01dc00502a202c412c4009884a00142198dc51fc63f5c71d810f06ce3a7c01d81db02e609dc75c8d59009e1e7c36c875703be1a6c5538ecb011e10fc5238fbe800b09dc2198005001200647304009857210bc00280c70592147c52a8e9d084a01f42d38e5b0afe002473a862705f90026217800505723a3c00490d10946337c05440c7884a0024002807d21a2128c66f84bd057203ec12e8a67018e060c03f8a7881f7001415c80fb0032395a07dc00921a2128c66f80a901f500fe01f80a081f71094004800500fa434425e82b90702031c0a883cb038e34046e986ff1ce1031e1568dd5093e39ca03ec0191cb1001621982b9084a10bc52a800921a2128c66f807d000a02a60508185007d028666f818501f62afc1cb403f834601fc0ab400588660ae4212842f14aa0024868807d04ba12f401f80a1015204740798a7d000a1eac67486e320c502a612e90d1097a000408780a904263df2054c01901523bd2050c0a1195e0002050c5a7014232bc07940a18f9e1eac37190630f3e33ba01fc53d0caa02847ea8e331fb235547dc8f87007e147c313835b0afe0aca050c0a100023ef47c580a9807e2e62050c6250142352c676803f23f102863128035014247e47dd40a1967a1b743ca80350c4a07b436f879b0b96125424e80a91c2202842818af6815300d43128a4b23f2140c03c8e2480fb02a47158fc91a9e3f0c7e28625167a01f437086df1ebe1b243cd822d1e720a5410e817d025102a605480011fa2043c8fe40a9a1a212f405480c70c4a2aea054ccaf1c59002621782b90866002405481151d1e3f3c3df8e2c822b04546bd8db9023a35aa08ac0191e42395c31280190d8a37ca054c009198a295421782b9086609740a883cb015207941368001021e05ec08a80191e2d09b600c8381098e18940e38e550d8a37c20f2c53d07021adc0f28d79038e36120f2c0191b3a14f435b8381038e047416941c78c4a169c28f8441076a1d1c39c879b0d4a1dac3c984650836105423184670a7e178c08881c7087902a6662853d01521adc15f40a986ce14f405488531d3a37646828ea11d12043c2d3851f011e05cc72281dd22e102a60548d5b1f823f848018741167902a686986d90e72400c3df8e26801310bc21282b9086600246dd8e331fb23f0c74a879f04ba054436c8fb907960f3a004c433084a10bc52a828f05720b5c00480a904ba3a1c6a58e250ce22cf2054ce2b1d1a08ec7e4400988660ae4212842f14aa0a3c16b80a900123a32054c433084a10bc52a828f05ae023c28f853d0df633140048e9b03ca18940a883cb07721d2439c86bb0f2602a406e826c85af35f46e08d6d19a2189403e8b3d1b4e1cfc36f8dab0f3608b414a8d9e85a735ac12e8d6885933a3c12e8e88857f35bc6578d7e857b253457683fb161503861d680e085730fac52a853d0b3a06da15aca5921a10a8600c8d96851f3a5c6de8e351faa08ec7ee428b8db61a7c2848499181509662198fd31f9a10947e3811d1c5d08866ab8cf31abe04746ac40f58a2a00dc2884025a19e094426b8221006e42ac199807f002e433c39d8593004a1644858842f1ff6109409784eb04920a9400982f904b2452407a8287a01606bc1e1422180fe433c26b85170a2213bc8f1822105aa0a3c128425b809202f43ae8aa884b3463c40d420d9cee04747c4420181e6189c18541f5840210cc0fa4201826a109410087bf00323932100c0191dc507d600c8ee883df13b4028c051006e43a209ac0191bd1026e0d7809a81db0cac4478aa901760f12073c0370b3901664b9813515c226744dc805901ce26ea02ccae1133a04d44de89b50bc626e40e680190e121a2c81f87250f62180c260870d0ec6097c2bd802711d6139c1fa805913260b4c0764059856a17a427281f500b21d0c1c54135826a2b844ce4135858e26f4164899312e626e4076c07f11d60d1409a89bb01da) (ReplayFast.packedGroup 6 0x14bc1e38027044625b402285710492024c0b487ca81270cac04940138026027414840d18446024e29e89b680af01fc04980b108b20fac1fe80570c2615ac8b980f7077a005c2e785d501a20d5a07bc6930aaa193202bc0b107fa15ac0498481090611641f580f707f62bdc2308059057a03ec080838100ae1eb41638019156e0d4c39287630bd20b4454a405787020b1c00b815f0032032455b83530e4a1d8c2f48a95039e43e423f8057020504061f580b1002e0ff40af856b020d03ee1f580b1002e0ff40af856b01ba04044c480f9231e0f9c0d380d701f6063c3f380af015206f2080c3eb0162005c1fe815f0ad60404083c3e7034e035c0c7810381f627c2080c4a3002e03740af8173071e02bc08081d901e104060af90470202011487c4101937e1fc207dc1a70ece460c2358247128103e68f48173015d03de0bb809306560aba049c09301ee06ac01387ea812703ec01380f907f2024c58740fb81f20fec049894e81f32bbc049c45d012503de09083f920f103d6032917881e723740b040e19436006433286970d2627ec466883904be234c44240dd811a006406e803e81bf286c510821908c22cac02c40dd801e0fac00c843300fe0374070822901bd038603f80dd003e00148c584330032011c21781f50292050c212840d0e9e257c81880e1101a19a402c8809105a3cb479187bf1bed0386030814f0c6d03763f6840c803f003421980dd0032009c1f5801f0fda051406fc2a70612233200fc00d11ce003c06e8027003e02a206ec07f081a0032067c37f032a0162065c9011436288410c8a1903961824246400d8032003401f40c7881a00fa05cc0f7109502d67288cf907563972054c0370451029e72f91f51e05028600c8d14812b0fac1fe8b8b0381024e14f8058811f01fc20680c502a21a5c8a781d3034e2afc16a8145059a05bc14b824b00a216c44438978811b0fac006406780323bc2031c019007d013e0318126807f00d4212846c806b00d4790843308d900d601a8e570f3e37ca01ac6e10e6a00fc68d8e57006a133c027837b1df5013e267803f1a3600d436f879b0dc21b2436c87571e32169c2178df318563c6a01fc14d08da478c23684331e42395c2678df31dc23c7453685f90dbe1e6c22184251e3100ee26980f4806301fc0624025895a129407a4015a0da04ba007d0cf09ae3fec0098015044e009400784330b1e165c01b8251049a00c401c866d215609a40da82c3020e0a8a01cc12f01e900c617a8536801f003c012c07b044e433c592802509ae03d42cb812f1476089c7fd8013219e093408182f4801f135c8e18984801b02c40db842f084a00042b583e7001a00240d785a3000a069c0c791e3006e124c16387ed0a51003600081b70ad60f9c5c589c1095a129407a81b700022e2c2b580750b3900262ce8571089e114c0d790750f51001603f8009000a012413e80bc8013001402488d1046d0016217807f0012433c000875d21a210942528005001a19bc4af840d001e4264228400f94f20cac1f8400d889e2cac53c40058002433c02488d1001201fc3ae80cb084a256486884a520920864002859d018a054424983e8800b0ff42068004801700643be400980fe0024024800b030202f2005c095012604f2004c4250eba10bc00b804911a2433c0008009065629e405e8abf1216002c341859d0cce0a0a005c40d07fa256410c8a091aa20f947e54009a1a2129c217804911a2096c3b39095039e08ba002ce2d1ec23f0c6a88fcb02c63f3a000c00514aa00243ae80010016167421781b704b1002e2ce81b71d250006219800500121d7421280f921a2128c66f842f097a002c01c803f001a3f8c0008f9502fa003a006c00d0062013c01d8ddb02fa3a7a027ccf302fa356201dc035157632bc100403982da0614007800d006300c46ed8cf30402210a018d0511d3e1bfc684400f9d4e4144000400d9f1e0834079400b800a1094004875d001e003406e8e371d32434425e82b50016355a007c425000a00243ae8e371d3229547ed842f0092009c13b8d57167a1b8401d86c90ad6003c52b81ea801f0024217875d000a109474c8a551fb6009c13b8d57086638dc59e86e10d923f5c86884ab0946012412e81eb0036025448580a10caa02d44044009885e0022006c3fd081a3f1a004c4330012136c4738ffb002200340078031084a046452a803902e6089405c81ac801f002426d8ffb0022003400780318c8a18ec067400f8012136c7fd8011001a239c52a8425000a003c01c81730d52089412e803123620ba44db4031832e0c74404400f8012136c7fd8011001e239c52a8425086600c401cc70f072d00c633184db1ff6009c2ca81931052006472e8d7501c225c2007c4330062000400680390012136c7fd88e7198a29540b98243021e0d9c033800f009e1db436c80191d8a0d54757404f9d763cbc766804f1129019e66b8dcb1b3a362c6c4804f04aa019a018c039023a00c400c8d62806300e400484db1ff6239c219800f0062023c12e808c811f002401c84cf006210cc26d8ffb001e239c662808d02a20f2c00c8df1011e11045e383b6811b006408080e11be500c652a80191bf1003601c800911ce331452a8425086600340468031014e18a455d40a780020c7c087812d0d8e1b7c8dc40318866295400488e70072)) (q (ReplayFast.packedGroup 6 0xa7c026902907de19b42188195003a037c0e8404f806e088a026c0270b6a02ac149404780161c641498afc807702c4083401d803a009c0e9801f0076030c02289650112016c02e82648077009c0e9801f008a02940048071008e25940a18089088e016c0a4805d00be0fac0a880c5037606e40af808f019e00ec50f821904e21e043fa88fb081603ac06083471391011e00480e702a20f640a18108803b02340318027018a05448e184a30002011c00b801d009e0fa432b836d035e06d40268802803b02340318151238612940138017001202741ec83c702860524098837d0039016e02289650469007e4ec82c714120354039808b003e00240698a4f039604ec2bd87dd003244bc21b877500b61af403880ef017e034403440d3806e45b4864408b80e628244ec82c114bd01ce504800900e60fac0734073956e03544ec8a0903920304045801900e60d44069872680e7016c03887510d7a1dd489780370af61f7400480730e9e03b449340d5941200dc2bd87dd0012009c4ec82c7003224d44a2801f086e0c24074874f01c901a6039806881a71afc077807100b501f6004859c803f024403f801f07f901a60d9819c803f0fac07380098026154c00f8069006e0024001406981a602c42b583eb00fa01a41f381b5035e463c013801f046a005c00980e90c860064021857b009a138408840d38aaa034a026c7d7050a013421382a281a7018c2ca8013020e15ac03480d507d2009c00b80d701a6124c00482730cae06bc0d381b50206055410b837d003e0d742c9818111da0e1c18b906d01e210c41d8801900c2270c53d87e081ab035400980a90026041c03180d507b214bc2c98027002e042a088c3ed0b7e14243c787910e6a1b8c1bc876d1ca103ce04280f2821703a404080f281ab018c2c9807d80d2007c504801900f901a60b98069001200dc009822280d3035401b806881ab004c06a8917003e02ba083c15100c5040e009854d0aa60b1410485cc81ff00645468437152d03ee00991e6806b01644fd8035019b0c44510409b80321fda04bc0050fed00ae1a687250f6200aa04ac17b117901a60098228803b470c2528047000a0934013801d00d206ec06287db021501b6009825080a3096c128403b8a7609aa00ac013111d002e03f800b053601b401f400b802a01442748025086213bc27581ef09aa00ec1f5840d0b2e05442c9803700da026c8bc82c7052e109c128824b155203ec04b80cd034e453c005403b80760ff4031403b886207bc03680130076109c12580fb012a018a00ac051004a10c40f780ff053e42540ca82af0e960e548248517002a02542cb806281ff10c43b3406d80a213bc03640cfa2a2047a064c0c904362dc2064c517000f009c003821e80db01b421980ae800f0324067800f006e13f4036819b000e02ba067c0c9001e009c01b858f0b261a4c06780af003a0cb41e88913071a04e415140cf865a00e2003c019000d03262c991e709de014401b829f004e2afc10a832d0eed030e19582b0812708148bc40918126009c454407d80121fda009c01905b201f4009408f835e452a01fc07f07fa006403d803e80e700dc1ea830480b700dc83d404d850a048a01dc039006e0a5c089804d0862164c2c88103007601cc213801500b60a1a026c03909aa28ec02d9179201606bc12891b70862109c3b38151078602c4404804c807300dc11c80250d2615540a891e70636092c01c8c4509aa0a9460e9178808307dc72a403984a2092c0128039147618548bc8c44800f010401380370af6001c310829f0d26024432980511282185430984ed0192023c06140c9828e01a400e816b037d030e061892f115a125c3a640918d26135431a803880832c94003c4d9086610c407f8041000e0a6c08880cf0b26041c0a6819901920914083814d033228ec3e3873b004a02441f8894a80830a6c14b843308623ca47808ef11daa37e41f68040822315e472d410f84820a9a083c4ed0075015e75a8057086d040e26990aa82030b442c340978cae025c1f440fb8b6e291a07bc31903fe464a071c29b0869034616c82ca8023004410540cb806e06c2056c07f0159020e01b81d480bf01fc02f407580861832030c01911910026570814d00120a9c184802f07d600d600c88cc805f0064009c07f012600fa004c009002601fc5a280628013109c013814d002e01b4009800901a2032c218826f089e00bc336833b082d004e00484d9006a01ec2c6814d02a2013c2aa8012806b01ec0a68009087214f42aa80d1019610c422a8b4d136d002626c80f702e6109c218807f040e0184004803510fa1f7a004c00914e6351a01ac075012a006401a4061829a018426c807f00d2111c0f1840d018a16540a881410a9a038c0c5808304860a6486f9107041d020e0a4814d04920e1c14e82610bde020c0b040f78c66018431e81530c920b6c473814b0a9d032e2e08027012614f42aa80ca809b3e840268e8e81a3009c03485552402154c0094093918e2822009c52f00260f1c04980af084a10bc00080d12132411c2f6845281a315ac2c9849307cd024e2978013078e239c049823d00da1112049c52f00260f1c04983d902c2057c0b480d08127004c29783c7004e005c40c81490286088c2b580930486282c43785a1102205a40d483df09f60682049c56b0026) (ReplayFast.packedGroup 6 0x3f0fda0014004825106120934115801700320004163802d002a03ec18b805900460d2c390871320d50006005800300020084016803b0062037400c80070256011a003c02d000e0004010891700160fac070802a800f0004010800b0076000c016806500c20fac56f80070069002e001802d00160f8c01d400b80020082001c0010026007c0068173005a282400f801d0196003c0098001000a000c00880330015004600c8758801700b44424003803a004c00f80cb001e0f640058001000a000c87080110146012c15182bb0201000e00f801d0196003c0098001000a00b400490fd0036000c25291a0803f004c012801f08660a9a012c05d0002009404d401f803e009600e83d700f9007e00e8001003e0064184802f002e015c13a401f81ba004e009805b003a004c01782c7005a006400b825f1435004e0028013003a00941ec83d700120934523803d003e00a409e401f80260014036800f01c5004e031808d00120074002801f049a028c33180250016046c0f48012803f017c00ec00500121862006c0af001e0032000c14d000200b400c801f003a2b7c00b802700ae286a013c3090e36014a00fc00100b205340168135006e006450d810500ad007601687ed110900160168005008a063403980050003000400e4005800a000400f87ed004e00b400b80cd00b1007e00287ed058e00b4048848e800b00242bd800501420064773801f0082026476f87870099007e00280b3005a007c00c87ed004e012405789170eb221aa00fc56d1666010c00280190ada1fb4013802d09264414133824105d63b62002c039000a02bc016801f0b2e163c01284ef0112273c846808321fa00ec08790de803f001405787ed003e05cc04d403980fa433c03e8039015d011e3fb805c808702ec0434041810e01ca01ec44b027900de3f68016805b0b6401680a880430374057401793f6006402782d900322adc00b8071006e037405781730fed005e0108acb156e2b3c1fd88d90eea1af43b9870d0d12072c00c8b2f01de2b1405f819f0182294401e847b20162a340f98017058e465a00bd00b0406024c01b90e10032037407c86570fee14ec00b403d80422b2c55b83fb11b21dd435e81cb003203bc0608a510d122cbc5628acd075e0e0401e4033808620d2017c00900d1004600d8010805700248644013802614aa014c1af00fd000619582d9005e00040158187039e0b6409e803b07ba0fac06c8019000a427422c87ed058e010c0f8802900160104152402980522242015c043111d0006033800105b20242000c7ed05b20cac5b0815b02be05640ca80270066010c0b6802b00320004565882f0496396c6fb809f000a011c2c28527021a3b4a015c03b131e03d2000c0630fda0b641958b6102be009c01982c70032097c01d805100021a842e088f1005603fa028c031032a2d840ac808b0176056c3b381cf011e12b4108814d00dd00ce0e7815d032200cc0c74043801200fa020c013111e02ec04080fd004a31141448085007500f603d918e807305cc065803a80572b2c0158b1480670cac16c8019015a01040198097141100ce0198041000a00e40568309008600f482c8fef05520a6c37b8074808711640568083014a004c0b280b900ee01ec0138aa30c36287c0288732807b004c37b8f031a2e00f47544041800a00cc009800b0ca200e4056804303da1b643ab8263008209fc28b802708e2108c21f805503f61e5c55382951bcd010601980130016194402181ed0dc21cd405680410026002c328804303da1b8439a850b1a2e01e47824041802633746fd87b31bd900ce0568dcf013a433c0058e611ca233e401980131cbe01ac04a82df00f601dc2bd8040812b002c04a406b9ca222b4035409d815a373c00280b51ca20a6c04ace6100d7217c14a8e4a80ab47d468b4039815a090404183090026001414a829b0642256401c405180260b1c0e68cab0916281c4b7805513d500e600980b7058e016400c802305e6079c4e18051012a13f48e4809d0c4a22ec45f8ad100d61bc440a85df0bc2210401c409d9dfe093c42f8ed2812b00641638715118201f41f5848e802f005c079406f802e01ba045c01713e101fe03f81c48113005c09b4087802e2712042c0171005020e03f8abe8103005c2d9407380fe02f2035c07f12ad01a62b58aa2802f01fc00b40518026029a01ccec31d7a3b142d488930d61009e013800b05d9009e176829f0012009c19680510072049406480ae80cf0b44030c13b003a423202ec05d1411017e004900e80bb00240418af700be0174342800901ce0fac1a2801f004e006403080a500ce0a3412f801901b5019e02e805f00d2019c1868aaa80cf002401b857b00323bcc0338e4f097e0a2c03540698012039c1f5808300ba0d1400f80190656021a030c00901ce0fac041805d068a007c00c888f010d017e02e800901ce0fac1a2801f12462bc202ed1bb156d016e1f5807c809f01fc1fe80c6809b001476d402d801200dc3a780e707d6013404291bb003a009c00b80c5059e00b400c80dd00b2018449581430292075c0d28094805b009c00b8009006e1d3c07380c5059e00ec4af804d010a020400e847102ce0a0401681c3027d01360b9804e803b002400e888f0302111a00ec32b004e013c0e780f721020a740058433084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25234 : (runProg 6 (evenMask 217) (s25234,get4 s25234 0) p25234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h76 h82 h86 h88 h90 h100 h102 h106 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25234 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z948,(R (R Z5264 u20 20) u112 112),Z948,Z948⟩,⟨(R Z2054 u38 38),Z6256,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z3095 u44 44),(R Z7106 u74 74),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z4520 u38 38) u102 102),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1260 u26 26),(R Z5506 u124 124),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2468,Z6572,Z2468,Z2468⟩,⟨(R u63 Z3265 63),(R Z7256 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4775 u20 20) u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1495,(R (R Z5791 u38 38) u102 102),Z1495,Z1495⟩,⟨Z2659,(R Z6756 u82 82),Z2659,Z2659⟩,⟨Z3553,(R Z7528 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z694,Z5090,Z694,Z694⟩,⟨Z1765,Z6068,Z1765,Z1765⟩,⟨Z2875,(R Z6914 u82 82),Z2875,Z2875⟩,⟨Z3769,Z7714,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4217 u20 20) u38 38) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z5284 u20 20) u38 38) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2135 u107 107),Z6346,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3177,(R Z7142 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z238 65),(R Z4578 u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 (R Z1337 u74 74) 90),Z5655,(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u49 Z2524 49),Z6638,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R Z7289 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z452 65),Z4833,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5870 u112 112),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2707 49),(R Z6803 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z7551 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),(R Z5142 u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1824,(R (R Z6116 u74 74) u88 88),Z1824,Z1824⟩,⟨(R Z2910 u88 88),Z6970,(R Z2910 u88 88),(R Z2910 u88 88)⟩,⟨Z3831,Z7750,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4348 u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1110 86),Z5443,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2300,Z6418,Z2300,Z2300⟩,⟨Z3216,(R Z7172 u74 74),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z308 15),Z4632,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1390,(R (R Z5715 u100 100) u124 124),Z1390,Z1390⟩,⟨(R u49 Z2543 49),Z6710,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3399,(R Z7404 u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u76 Z599 76),Z4858,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5978,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),Z6848,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3661,Z7631,Z3661,Z3661⟩⟩,⟨⟨Z758,(R Z5166 u107 107),Z758,Z758⟩,⟨(R Z1918 u102 102),(R Z6164 u74 74),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2965,Z7026,Z2965,Z2965⟩,⟨Z3875,Z7814,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4448 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5470 u100 100),Z1167,Z1167⟩,⟨Z2364,Z6534,Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z366,(R Z4751 u20 20),Z366,Z366⟩,⟨Z1464,(R (R Z5748 u112 112) u124 124),Z1464,Z1464⟩,⟨Z2594,(R Z6736 u74 74),Z2594,Z2594⟩,⟨Z3495,(R Z7505 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z656 79),(R Z4900 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6026,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2823 63),(R (R Z6884 u74 74) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3716,Z7669,Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5239 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2024,(R Z6200 u82 82),Z2024,Z2024⟩,⟨(R u63 Z3023 63),(R Z7067 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z4012 u100 100),Z7850,(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4154 u38 38) u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z952,(R (R (R (R Z5268 u20 20) u38 38) u100 100) u102 102),Z952,Z952⟩,⟨(R (R Z2079 u100 100) u102 102),Z6288,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u63 Z3127 63),(R Z7118 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4540 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u90 Z1267 90),(R (R Z5589 u38 38) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2476 u44 44),Z6586,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3270 63),(R Z7268 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z406,(R Z4783 u20 20),Z406,Z406⟩,⟨Z1500,(R (R (R Z5802 u38 38) u102 102) u107 107),Z1500,Z1500⟩,⟨(R Z2670 u20 20),(R Z6762 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3561,(R Z7533 u88 88),Z3561,Z3561⟩⟩,⟨⟨Z711,(R Z5098 u112 112),Z711,Z711⟩,⟨Z1785,Z6086,Z1785,Z1785⟩,⟨Z2884,Z6931,Z2884,Z2884⟩,⟨Z3793,Z7721,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4238 u20 20) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z5309 u20 20) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u106 Z2167 106),(R Z6364 u88 88),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3196,(R Z7151 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R Z4600 u38 38) u102 102) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1341,(R Z5661 u124 124),Z1341,Z1341⟩,⟨(R u113 Z2528 113),Z6662,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3342,(R Z7310 u88 88),Z3342,Z3342⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),(R (R Z4840 u38 38) u102 102),(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨Z1542,Z5956,Z1542,Z1542⟩,⟨(R u49 Z2719 49),Z6818,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R Z7561 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z745 79),(R Z5146 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1831,(R Z6130 u74 74),Z1831,Z1831⟩,⟨(R u49 Z2921 49),Z6985,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3848,Z7766,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5451,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2338,Z6438,Z2338,Z2338⟩,⟨Z3221,(R (R Z7188 u82 82) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z328 79),Z4648,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,(R (R Z5720 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R Z6717 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,Z7470,Z3418,Z3418⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4867 u100 100),(R u108 (R u76 Z609 76) 108),(R u108 (R u76 Z609 76) 108)⟩,⟨Z1624,Z5994,Z1624,Z1624⟩,⟨(R (R Z2779 u22 22) u38 38),Z6855,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3670,Z7643,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z766 15),(R Z5211 u20 20),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6172 u82 82),Z1923,Z1923⟩,⟨(R (R Z2989 u26 26) u42 42),Z7034,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3883,Z7822,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4476 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z5475 u38 38) u102 102) u107 107),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2380 106),Z6544,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3251 127),(R Z7231 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z375,(R Z4758 u100 100),Z375,Z375⟩,⟨Z1470,(R Z5752 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z6740 u74 74),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,(R Z7511 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z5058 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6032 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6893 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3724,Z7675,Z3724,Z3724⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5246 u20 20),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2029,(R Z6208 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3036 63),(R (R Z7083 u74 74) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4194 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z965,(R (R Z5274 u20 20) u100 100),Z965,Z965⟩,⟨Z2096,Z6310,Z2096,Z2096⟩,⟨(R u127 Z3152 127),(R Z7122 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4547 u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1274,(R Z5606 u124 124),Z1274,Z1274⟩,⟨(R u49 Z2509 49),Z6596,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R Z7275 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4804 u38 38) u102 102),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1516,(R (R Z5810 u38 38) u102 102),Z1516,Z1516⟩,⟨(R (R Z2694 u100 100) u124 124),Z6791,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3585,(R Z7538 u88 88),Z3585,Z3585⟩⟩,⟨⟨(R Z720 u74 74),Z5116,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6096,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2896,(R Z6949 u88 88),Z2896,Z2896⟩,⟨Z3800,Z7729,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4250 u20 20),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1048 u22 22),Z5432,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R Z6386 u88 88),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3201,(R Z7157 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4609 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1362,(R (R Z5677 u38 38) u102 102),Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z6690,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,Z7331,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z525 15),(R Z4847 u124 124),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u86 Z1546 86),(R Z5960 u74 74),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2733 113),Z6832,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,(R Z7566 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z749 79),(R Z5154 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R Z6138 u74 74),Z1871,Z1871⟩,⟨(R u113 Z2943 113),Z6998,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3860,Z7778,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4363 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R Z5455 u38 38) u102 102),(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2343,Z6454,Z2343,Z2343⟩,⟨Z3226,(R (R Z7205 u82 82) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z340 79),Z4708,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5724 u38 38) u102 102),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2551 49),Z6725,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z7494 u88 88),Z3460,Z3460⟩⟩,⟨⟨Z618,(R (R (R Z4872 u38 38) u102 102) u112 112),Z618,Z618⟩,⟨Z1630,Z6004,Z1630,Z1630⟩,⟨Z2790,Z6865,Z2790,Z2790⟩,⟨Z3686,Z7649,Z3686,Z3686⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5218 u20 20) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1999,(R (R Z6180 u82 82) u88 88),Z1999,Z1999⟩,⟨(R u90 Z2998 90),(R (R Z7042 u74 74) u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3914,Z7831,Z3914,Z3914⟩⟩⟩,⟨⟨⟨Z141,(R Z4492 u107 107),Z141,Z141⟩,⟨Z1192,(R (R Z5480 u38 38) u102 102),Z1192,Z1192⟩,⟨(R (R Z2398 u102 102) u112 112),Z6556,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3255 127),(R Z7240 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z379,Z4765,Z379,Z379⟩,⟨Z1479,(R (R (R (R Z5757 u38 38) u100 100) u102 102) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2632 113),(R Z6745 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R Z7519 u88 88),Z3524,Z3524⟩⟩,⟨⟨Z679,(R (R Z5063 u20 20) u100 100),Z679,Z679⟩,⟨Z1712,Z6042,Z1712,Z1712⟩,⟨(R u127 Z2847 127),(R Z6899 u74 74),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,Z7693,Z3759,Z3759⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5254 u20 20) u112 112),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2037,(R Z6220 u82 82),Z2037,Z2037⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7087 u74 74) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4210 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,(R (R (R Z5280 u20 20) u38 38) u102 102),Z1004,Z1004⟩,⟨(R Z2107 u42 42),Z6334,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),(R Z7127 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),(R (R Z5622 u38 38) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2514 49),Z6620,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7281 u82 82),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4826,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1532 90),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2699 u100 100) u124 124),(R Z6797 u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3595,(R Z7546 u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5129 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1817 u107 107),(R Z6106 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2906,(R Z6955 u88 88),Z2906,Z2906⟩,⟨Z3817,Z7734,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4332 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z5437 u107 107),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2211 u44 44),Z6410,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3211,(R Z7167 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z287 86),(R (R (R Z4615 u38 38) u102 102) u124 124),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1371,(R Z5709 u100 100),Z1371,Z1371⟩,⟨(R u113 Z2538 113),Z6702,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,Z7393,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4851,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2744 113),Z6841,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5161 u38 38) u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u38 38),(R Z6153 u74 74),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2953 113),Z7021,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,Z7804,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4428,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1150,(R Z5462 u124 124),Z1150,Z1150⟩,⟨Z2348,Z6494,Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R (R Z7209 u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4722 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5739 u107 107) u112 112),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨(R u113 Z2572 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R Z7501 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z645 79),Z4882,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1655,Z6016,Z1655,Z1655⟩,⟨(R Z2800 u102 102),Z6879,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3701,Z7657,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z792 79),(R Z5235 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2007,(R Z6190 u82 82),Z2007,Z2007⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z7049 u74 74) u82 82),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,⟨Z4000,Z7839,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4516 u100 100),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1206 u22 22),(R Z5499 u112 112),(R Z1206 u22 22),(R Z1206 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6564,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7248 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z392,(R Z4771 u20 20),Z392,Z392⟩,⟨Z1491,(R (R Z5774 u100 100) u107 107),Z1491,Z1491⟩,⟨(R u113 Z2636 113),(R (R Z6750 u82 82) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R Z7523 u88 88),Z3540,Z3540⟩⟩,⟨⟨Z688,(R Z5070 u20 20),Z688,Z688⟩,⟨(R Z1736 u42 42),Z6054,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2855,(R Z6909 u82 82),Z2855,Z2855⟩,⟨Z3763,Z7701,Z3763,Z3763⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5258 u20 20) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2047,(R Z6230 u82 82),Z2047,Z2047⟩,⟨Z3086,(R (R Z7092 u74 74) u88 88),Z3086,Z3086⟩,(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4144,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z949,(R Z5265 u20 20),Z949,Z949⟩,⟨Z2066,Z6270,Z2066,Z2066⟩,⟨(R Z3096 u44 44),(R Z7111 u74 74),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u76 Z178 76),Z4524,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u90 Z1262 90),Z5507,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2469,Z6576,Z2469,Z2469⟩,⟨(R u63 Z3267 63),(R Z7258 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4780 u20 20) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1496,(R (R (R Z5792 u38 38) u102 102) u112 112),Z1496,Z1496⟩,⟨Z2664,(R Z6757 u82 82),Z2664,Z2664⟩,⟨Z3555,(R Z7529 u88 88),Z3555,Z3555⟩⟩,⟨⟨Z695,Z5091,Z695,Z695⟩,⟨Z1770,Z6070,Z1770,Z1770⟩,⟨Z2878,(R Z6915 u82 82),Z2878,Z2878⟩,⟨Z3771,Z7715,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4218 u20 20) u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z5302 u20 20) u107 107),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z6350 u88 88),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3184,(R Z7144 u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4584 u100 100) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R (R Z1338 u74 74) u82 82) 90),(R Z5657 u107 107),(R u90 (R (R Z1338 u74 74) u82 82) 90),(R u90 (R (R Z1338 u74 74) u82 82) 90)⟩,⟨(R u113 Z2525 113),Z6640,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,(R Z7290 u82 82),Z3323,Z3323⟩⟩,⟨⟨(R Z455 u74 74),(R Z4834 u112 112),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u90 Z1538 90),(R Z5882 u74 74),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2712 49),(R Z6804 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,(R Z7553 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z5143,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1825,(R Z6120 u74 74),Z1825,Z1825⟩,⟨(R Z2911 u88 88),Z6972,(R Z2911 u88 88),(R Z2911 u88 88)⟩,⟨Z3832,Z7751,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1111 86),(R (R Z5445 u38 38) u102 102),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2303,Z6424,Z2303,Z2303⟩,⟨Z3217,(R (R Z7174 u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z309 15),(R Z4634 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1392,(R Z5716 u100 100),Z1392,Z1392⟩,⟨(R u49 Z2544 49),Z6712,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z7407 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5986,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6849,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3663,Z7632,Z3663,Z3663⟩⟩,⟨⟨(R u15 Z760 15),Z5169,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1919 u102 102),(R Z6166 u74 74),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2976,Z7031,Z2976,Z2976⟩,⟨Z3880,Z7819,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4454 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R (R Z5471 u100 100) u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6536,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3248 127),(R Z7226 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z367,Z4755,Z367,Z367⟩,⟨Z1465,(R Z5749 u112 112),Z1465,Z1465⟩,⟨(R u49 Z2597 49),(R Z6737 u74 74),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R Z7506 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z657 79),(R Z4901 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6027,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2824 63),(R (R Z6887 u74 74) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3719,Z7670,Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5241 u20 20) u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2025,(R Z6202 u82 82),Z2025,Z2025⟩,⟨(R u63 Z3024 63),(R Z7078 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z4014 u38 38) u102 102),Z7851,(R (R Z4014 u38 38) u102 102),(R (R Z4014 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4172,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z960,(R (R Z5269 u20 20) u100 100),Z960,Z960⟩,⟨(R (R Z2080 u102 102) u112 112),Z6292,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7119 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z194,Z4544,Z194,Z194⟩,⟨(R u90 Z1268 90),(R Z5598 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2477 u44 44),Z6588,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3271 63),(R Z7270 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4801,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1503,(R (R (R (R Z5803 u38 38) u102 102) u107 107) u112 112),Z1503,Z1503⟩,⟨(R Z2671 u20 20),(R Z6763 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3572,(R Z7535 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z717,Z5099,Z717,Z717⟩,⟨Z1788,Z6088,Z1788,Z1788⟩,⟨Z2886,Z6945,Z2886,Z2886⟩,⟨Z3794,Z7722,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4242 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R (R Z5310 u20 20) u124 124),Z1023,Z1023⟩,⟨(R u106 Z2168 106),(R Z6366 u88 88),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3197,(R Z7152 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4604 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1343,(R (R (R Z5663 u38 38) u100 100) u102 102),Z1343,Z1343⟩,⟨(R u113 Z2529 113),Z6664,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3345,(R Z7311 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4841,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5957 u74 74),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2727 113),Z6822,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R Z7562 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1834,(R Z6132 u74 74),Z1834,Z1834⟩,⟨(R u49 Z2929 49),Z6986,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3849,Z7767,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4360,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),(R Z5452 u124 124),(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3223,(R (R Z7202 u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4688 u107 107) u124 124),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z5721 u38 38) u102 102) u112 112),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u49 Z2548 49),Z6719,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,Z7484,Z3420,Z3420⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4868 u38 38) u102 102),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1627,Z5996,Z1627,Z1627⟩,⟨Z2781,Z6857,Z2781,Z2781⟩,⟨Z3680,Z7644,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5212 u20 20) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1977,(R Z6174 u82 82),Z1977,Z1977⟩,⟨(R (R Z2990 u26 26) u42 42),Z7035,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3884,Z7827,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4478 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1181,(R (R (R Z5477 u38 38) u102 102) u112 112),Z1181,Z1181⟩,⟨(R u106 Z2381 106),Z6546,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3252 127),(R Z7234 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z376,(R (R Z4759 u38 38) u102 102),Z376,Z376⟩,⟨Z1471,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1471,Z1471⟩,⟨(R u113 Z2622 113),(R Z6741 u74 74),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z7512 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z669,(R Z5060 u20 20),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6034 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R Z6894 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3746,Z7682,Z3746,Z3746⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5247 u20 20),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2030,(R Z6210 u82 82),Z2030,Z2030⟩,⟨(R u63 Z3037 63),(R (R Z7084 u74 74) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4028 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u20 20),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R (R Z5275 u20 20) u100 100) u124 124),Z966,Z966⟩,⟨Z2102,Z6314,Z2102,Z2102⟩,⟨(R u127 Z3153 127),(R Z7124 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4548 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1287,Z5607,Z1287,Z1287⟩,⟨(R u49 Z2510 49),Z6598,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3292 127),(R Z7276 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4809 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5811 u38 38) u102 102) u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2696 u100 100),Z6792,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3589,(R Z7539 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z721,(R (R Z5118 u38 38) u102 102),Z721,Z721⟩,⟨(R (R Z1813 u100 100) u107 107),Z6100,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2897,(R Z6950 u88 88),Z2897,Z2897⟩,⟨Z3810,Z7731,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1051 86),(R Z5433 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z6388 u88 88),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3208,(R Z7159 u74 74),Z3208,Z3208⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4610 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1364,(R (R (R Z5678 u38 38) u102 102) u124 124),Z1364,Z1364⟩,⟨(R u113 Z2533 113),Z6692,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7335,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z530 15),Z4848,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1553,(R Z5961 u82 82),Z1553,Z1553⟩,⟨(R u113 Z2738 113),Z6836,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7596,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),(R Z5156 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,(R Z6140 u74 74),Z1885,Z1885⟩,⟨(R u113 Z2946 113),Z7006,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3861,Z7779,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4364 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1129,Z5456,Z1129,Z1129⟩,⟨Z2344,Z6456,Z2344,Z2344⟩,⟨Z3227,(R (R Z7206 u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z341 79),(R Z4710 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1428 76),(R Z5728 u112 112),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2568 113),Z6727,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3464,(R Z7497 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4873 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1631,Z6006,Z1631,Z1631⟩,⟨(R u86 Z2792 86),Z6866,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3688,Z7650,Z3688,Z3688⟩⟩,⟨⟨(R u79 Z787 79),(R Z5219 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2001,(R Z6182 u82 82),Z2001,Z2001⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7045 u74 74) u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,⟨Z3980,Z7832,Z3980,Z3980⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4498 u112 112),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1202,(R Z5484 u112 112),Z1202,Z1202⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,⟨(R u127 Z3256 127),(R Z7241 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z380,(R Z4766 u124 124),Z380,Z380⟩,⟨Z1481,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R Z6746 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R Z7520 u88 88),Z3525,Z3525⟩⟩,⟨⟨Z682,(R (R (R Z5064 u20 20) u38 38) u102 102),Z682,Z682⟩,⟨(R (R Z1733 u38 38) u42 42),Z6044,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u127 Z2849 127),(R Z6900 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,Z7694,Z3760,Z3760⟩⟩,⟨⟨Z917,(R Z5255 u20 20),Z917,Z917⟩,⟨Z2038,(R Z6222 u82 82),Z2038,Z2038⟩,⟨Z3073,(R (R Z7088 u74 74) u88 88),Z3073,Z3073⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4212 u20 20),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R (R (R Z5281 u20 20) u38 38) u102 102) u112 112),Z1005,Z1005⟩,⟨(R Z2108 u42 42),Z6336,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7128 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4568 u100 100) u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1327 90),(R (R Z5624 u38 38) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u49 Z2515 49),Z6622,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7282 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z447 65),(R Z4828 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1533 90),(R (R Z5815 u38 38) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2700,(R Z6799 u88 88),Z2700,Z2700⟩,⟨Z3596,(R Z7548 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z728 15),(R Z5138 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1819,(R Z6108 u74 74),Z1819,Z1819⟩,⟨(R Z2907 u88 88),(R Z6956 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3823,Z7737,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4334 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R Z5439 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2212 u44 44),Z6412,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3212,(R Z7168 u74 74),Z3212,Z3212⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4617 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1382,(R Z5712 u100 100),Z1382,Z1382⟩,⟨(R u113 Z2540 113),Z6704,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,Z7396,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4853 u107 107),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5968,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2745 113),Z6844,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7617,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5162 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u38 38),(R Z6156 u74 74),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2955 113),Z7023,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,Z7805,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z113,(R Z4432 u100 100),Z113,Z113⟩,⟨Z1153,Z5463,Z1153,Z1153⟩,⟨Z2351,Z6496,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R Z7211 u82 82) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z349,(R Z4724 u124 124),Z349,Z349⟩,⟨(R u76 Z1437 76),(R (R Z5741 u107 107) u124 124),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2573 113),(R Z6733 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z646 79),(R Z4896 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1656 u88 88),Z6018,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2806,Z6880,Z2806,Z2806⟩,⟨Z3703,Z7660,Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5236 u20 20),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2009,(R Z6194 u82 82),Z2009,Z2009⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z7051 u74 74) u82 82),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,⟨Z4004,Z7840,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4517 u38 38) u102 102),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5503 u112 112),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6566,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7250 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z394,(R Z4772 u20 20),Z394,Z394⟩,⟨Z1492,(R (R (R Z5784 u100 100) u112 112) u124 124),Z1492,Z1492⟩,⟨Z2645,(R Z6751 u82 82),Z2645,Z2645⟩,⟨Z3542,(R Z7524 u88 88),Z3542,Z3542⟩⟩,⟨⟨Z689,(R (R Z5071 u20 20) u124 124),Z689,Z689⟩,⟨(R (R Z1737 u38 38) u42 42),Z6062,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2859,(R Z6910 u82 82),Z2859,Z2859⟩,⟨Z3764,Z7702,Z3764,Z3764⟩⟩,⟨⟨(R Z939 u20 20),(R (R (R Z5259 u20 20) u38 38) u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2048,(R Z6232 u82 82),Z2048,Z2048⟩,⟨(R Z3092 u44 44),(R (R Z7093 u74 74) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4148,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z950,(R (R Z5266 u20 20) u124 124),Z950,Z950⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),Z6272,(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R Z3097 u44 44),(R Z7114 u74 74),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u76 Z181 76),(R Z4532 u107 107),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u90 Z1264 90),(R Z5508 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2470,Z6578,Z2470,Z2470⟩,⟨(R u63 Z3268 63),(R Z7262 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4781 u20 20),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1497,(R (R Z5793 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2668,(R Z6760 u82 82),Z2668,Z2668⟩,⟨Z3557,(R Z7530 u88 88),Z3557,Z3557⟩⟩,⟨⟨Z705,(R Z5092 u100 100),Z705,Z705⟩,⟨Z1782,Z6072,Z1782,Z1782⟩,⟨Z2880,(R Z6916 u82 82),Z2880,Z2880⟩,⟨Z3773,Z7717,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4219 u20 20) u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5307 u20 20) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z6354 u88 88),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3194,(R Z7146 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z247,(R Z4588 u100 100),Z247,Z247⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R Z5659 u112 112),(R u90 (R (R Z1339 u74 74) u82 82) 90),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨(R u113 Z2526 113),Z6652,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R Z7291 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4837,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1539 90),Z5915,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2713 49),(R Z6805 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7554 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),(R Z5144 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,(R Z6124 u74 74),Z1828,Z1828⟩,⟨Z2912,Z6975,Z2912,Z2912⟩,⟨Z3842,Z7753,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4356 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u86 Z1112 86),Z5446,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2329,Z6426,Z2329,Z2329⟩,⟨Z3218,(R Z7184 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z317 15),Z4638,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1393,(R (R Z5717 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u49 Z2545 49),(R Z6713 u74 74),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3415,(R Z7410 u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4864 u100 100) u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1606,Z5990,Z1606,Z1606⟩,⟨(R (R Z2777 u22 22) u38 38),Z6853,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3665,Z7633,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z761 15),(R Z5209 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1920 u102 102),(R Z6168 u74 74),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2986 u42 42),Z7032,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3881,Z7820,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4464 u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z5472 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6538,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R Z7228 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z369,Z4756,Z369,Z369⟩,⟨Z1468,(R Z5750 u124 124),Z1468,Z1468⟩,⟨(R u49 Z2598 49),(R Z6738 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R Z7509 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z658 79),Z4902,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6028,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6890 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3721,Z7671,Z3721,Z3721⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5243 u20 20) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2027,(R Z6204 u82 82),Z2027,Z2027⟩,⟨(R u63 Z3025 63),(R Z7081 u74 74),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4016 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4176 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R (R (R Z5271 u20 20) u100 100) u107 107),Z961,Z961⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6294 u88 88),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3140 63),(R Z7120 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4545 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1271 90),(R (R Z5599 u38 38) u102 102),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2478,Z6592,Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R Z7272 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4802,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,(R (R (R Z5807 u38 38) u102 102) u112 112),Z1504,Z1504⟩,⟨Z2680,Z6778,Z2680,Z2680⟩,⟨Z3575,(R Z7536 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R Z718 u74 74),(R Z5100 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1789,Z6090,Z1789,Z1789⟩,⟨Z2888,(R Z6947 u88 88),Z2888,Z2888⟩,⟨Z3795,Z7727,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4244 u20 20),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u22 22),(R (R Z5312 u20 20) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u106 Z2170 106),(R Z6370 u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3198,(R Z7154 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4606 u38 38) u102 102) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1355,(R Z5671 u100 100),Z1355,Z1355⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7313 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4845 u112 112),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5958 u74 74),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2731 113),Z6829,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,(R Z7563 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z747 79),(R Z5149 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1837,(R Z6134 u74 74),Z1837,Z1837⟩,⟨(R u49 Z2932 49),Z6991,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3854,Z7768,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R Z4361 u124 124),Z88,Z88⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5453,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2341,Z6442,Z2341,Z2341⟩,⟨Z3224,(R (R Z7203 u82 82) u88 88),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z334 79),(R Z4692 u107 107),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1421 90),(R (R Z5722 u38 38) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2549 49),Z6721,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7487,Z3452,Z3452⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R (R Z4870 u38 38) u102 102) u107 107),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1628,Z5998,Z1628,Z1628⟩,⟨(R u86 Z2783 86),Z6862,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3683,Z7645,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5213 u20 20) u38 38) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1978,(R Z6176 u82 82),Z1978,Z1978⟩,⟨(R (R Z2991 u26 26) u42 42),Z7036,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3885,Z7828,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4482,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1190,(R (R Z5478 u38 38) u102 102),Z1190,Z1190⟩,⟨Z2384,Z6548,Z2384,Z2384⟩,⟨(R u127 Z3253 127),(R Z7236 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z377,Z4760,Z377,Z377⟩,⟨Z1473,(R (R (R (R Z5755 u38 38) u100 100) u102 102) u107 107),Z1473,Z1473⟩,⟨(R u113 Z2623 113),(R Z6742 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,(R Z7515 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z671,(R Z5061 u20 20),Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6036 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6895 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,Z7688,Z3756,Z3756⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5248 u20 20) u100 100),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2035,(R Z6212 u82 82),Z2035,Z2035⟩,⟨(R u127 Z3057 127),(R (R Z7085 u74 74) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4202 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,(R (R Z5276 u20 20) u100 100),Z967,Z967⟩,⟨(R Z2104 u42 42),Z6316,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3154 127),(R Z7125 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4552,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1315 90),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u49 Z2511 49),Z6600,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3294 127),(R Z7279 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4811 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u86 Z1528 86),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z6794 u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3591,(R Z7540 u88 88),Z3591,Z3591⟩⟩,⟨⟨(R Z722 u74 74),Z5127,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1814 u100 100),(R (R Z6102 u74 74) u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2899,(R Z6952 u88 88),Z2899,Z2899⟩,⟨Z3813,Z7732,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4324,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1052 86),(R (R Z5434 u38 38) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6390 u88 88),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3209,(R Z7160 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4611 u38 38) u102 102),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1366,(R (R Z5679 u38 38) u102 102),Z1366,Z1366⟩,⟨(R u113 Z2534 113),Z6696,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7349,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z531 15),(R Z4849 u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2739 113),Z6838,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7604,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5159 u38 38) u102 102) u107 107),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u38 38),(R Z6144 u74 74),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2947 113),Z7018,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3863,Z7781,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4368,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1130,(R Z5458 u107 107),Z1130,Z1130⟩,⟨Z2345,Z6458,Z2345,Z2345⟩,⟨Z3228,(R (R Z7207 u82 82) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4716 u112 112) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1431 90),(R Z5730 u124 124),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2569 113),Z6728,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7498 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4874 u38 38) u102 102) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1653 u88 88),Z6008,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u86 Z2794 86),Z6870,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3694,Z7653,Z3694,Z3694⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5220 u20 20) u124 124),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2002,(R Z6184 u82 82),Z2002,Z2002⟩,⟨(R u106 Z3008 106),(R (R Z7046 u74 74) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,⟨Z3992,Z7837,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4502,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5486 u124 124),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6560,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7244 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z383,Z4767,Z383,Z383⟩,⟨Z1482,(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R Z6747 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7521 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z685,(R (R Z5067 u20 20) u107 107),Z685,Z685⟩,⟨(R (R Z1734 u38 38) u42 42),Z6050,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u127 Z2850 127),(R (R Z6903 u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,Z7698,Z3761,Z3761⟩⟩,⟨⟨Z934,(R (R Z5256 u20 20) u124 124),Z934,Z934⟩,⟨Z2039,(R Z6226 u82 82),Z2039,Z2039⟩,⟨Z3075,(R (R Z7089 u74 74) u88 88),Z3075,Z3075⟩,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4213 u20 20) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1006,(R (R (R Z5282 u20 20) u38 38) u102 102),Z1006,Z1006⟩,⟨(R u106 Z2115 106),Z6342,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3166 127),(R Z7134 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4572 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 (R (R Z1335 u74 74) u82 82) 90),(R Z5653 u100 100),(R u90 (R (R Z1335 u74 74) u82 82) 90),(R u90 (R (R Z1335 u74 74) u82 82) 90)⟩,⟨(R u49 Z2518 49),Z6624,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R Z7287 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4829 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1534 86),(R (R (R Z5816 u38 38) u102 102) u124 124),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2705 49),(R Z6800 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3602,(R Z7549 u88 88),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5139 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,(R Z6112 u74 74),Z1821,Z1821⟩,⟨(R Z2908 u88 88),(R Z6958 u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩,⟨Z3829,Z7738,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4336 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,(R Z5441 u124 124),Z1063,Z1063⟩,⟨(R Z2214 u44 44),Z6414,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3214,(R Z7169 u74 74),Z3214,Z3214⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4618 u38 38) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1388,(R (R Z5713 u100 100) u112 112),Z1388,Z1388⟩,⟨Z2541,Z6706,Z2541,Z2541⟩,⟨Z3395,(R Z7398 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R Z4855 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5970,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2753,Z6845,Z2753,Z2753⟩,⟨Z3654,Z7622,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6158 u74 74),Z1911,Z1911⟩,⟨(R u113 Z2956 113),Z7024,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,Z7807,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4436 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1154,Z1154⟩,⟨Z2352,Z6522,Z2352,Z2352⟩,⟨(R u63 Z3238 63),(R (R Z7212 u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z353,Z4728,Z353,Z353⟩,⟨Z1447,(R Z5742 u107 107),Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R (R Z6734 u74 74) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z647 79),(R Z4898 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1657 u88 88),Z6022,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u63 Z2814 63),Z6882,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z7664,Z3704,Z3704⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5237 u20 20) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2010,(R Z6196 u82 82),Z2010,Z2010⟩,⟨Z3018,(R (R Z7052 u74 74) u82 82),Z3018,Z3018⟩,⟨Z4006,Z7841,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),(R (R Z4518 u38 38) u102 102),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1235,(R (R Z5504 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6568,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7254 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z397,(R Z4773 u20 20),Z397,Z397⟩,⟨Z1493,(R (R Z5785 u100 100) u112 112),Z1493,Z1493⟩,⟨Z2647,(R Z6754 u82 82),Z2647,Z2647⟩,⟨Z3547,(R Z7525 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z690,(R Z5072 u20 20),Z690,Z690⟩,⟨(R u106 Z1758 106),Z6064,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2871,(R Z6911 u82 82),Z2871,Z2871⟩,⟨Z3765,Z7711,Z3765,Z3765⟩⟩,⟨⟨(R Z940 u20 20),(R Z5260 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2049,Z6242,Z2049,Z2049⟩,⟨Z3093,(R (R Z7094 u74 74) u88 88),Z3093,Z3093⟩,(R Z4122 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4152 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z951,(R Z5267 u20 20),Z951,Z951⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6280,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨Z3124,(R Z7115 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z184 76),(R Z4538 u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u90 Z1265 90),Z5587,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2475 u44 44),Z6580,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3269 63),(R Z7266 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4782 u20 20) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1499,(R (R (R Z5794 u38 38) u102 102) u124 124),Z1499,Z1499⟩,⟨(R Z2669 u20 20),(R Z6761 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3560,(R Z7532 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z706,(R (R Z5093 u38 38) u102 102),Z706,Z706⟩,⟨Z1783,Z6080,Z1783,Z1783⟩,⟨Z2883,Z6928,Z2883,Z2883⟩,⟨Z3774,Z7719,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4220 u20 20) u38 38) u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1021 u88 88),(R (R (R Z5308 u20 20) u112 112) u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6362 u88 88),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3195,(R Z7148 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4592 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 (R (R Z1340 u74 74) u82 82) 90),Z5660,(R u90 (R (R Z1340 u74 74) u82 82) 90),(R u90 (R (R Z1340 u74 74) u82 82) 90)⟩,⟨(R u113 Z2527 113),Z6660,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R Z7292 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4838,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u86 Z1541 86),Z5954,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2717 49),Z6817,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,(R Z7555 u88 88),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z744 79),Z5145,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1830,(R Z6128 u74 74),Z1830,Z1830⟩,⟨(R u49 Z2920 49),Z6976,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3847,Z7763,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4357,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1122 86),(R Z5450 u112 112),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2330,Z6436,Z2330,Z2330⟩,⟨Z3220,(R Z7186 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z320 15),(R Z4644 u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1394,(R (R (R Z5719 u38 38) u102 102) u107 107),Z1394,Z1394⟩,⟨(R u49 Z2546 49),(R Z6714 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,Z7422,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z608 76),(R Z4865 u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1617,Z5992,Z1617,Z1617⟩,⟨(R (R Z2778 u22 22) u38 38),Z6854,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3666,Z7634,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z762 15),(R Z5210 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1922 u102 102),(R Z6170 u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2988 u26 26) u42 42),Z7033,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3882,Z7821,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4468,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R (R Z5473 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6540,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R Z7230 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z372,Z4757,Z372,Z372⟩,⟨Z1469,Z5751,Z1469,Z1469⟩,⟨(R u49 Z2610 49),(R Z6739 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R Z7510 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z659 79),(R Z4903 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6030 u74 74),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6891 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,Z7674,Z3722,Z3722⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5244 u20 20),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2028,(R Z6206 u82 82),Z2028,Z2028⟩,⟨(R u63 Z3035 63),(R (R Z7082 u74 74) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4188,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z964,(R (R (R Z5273 u20 20) u100 100) u112 112),Z964,Z964⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨(R u127 Z3151 127),(R Z7121 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4546 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,(R Z5604 u112 112),Z1273,Z1273⟩,⟨(R Z2479 u44 44),Z6594,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3273 63),(R Z7274 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4803 u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z5808 u38 38) u102 102),Z1510,Z1510⟩,⟨Z2686,Z6789,Z2686,Z2686⟩,⟨Z3578,(R Z7537 u88 88),Z3578,Z3578⟩⟩,⟨⟨(R Z719 u74 74),Z5101,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1810,Z6092,Z1810,Z1810⟩,⟨Z2891,(R Z6948 u88 88),Z2891,Z2891⟩,⟨Z3799,Z7728,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4248 u20 20) u124 124),Z35,Z35⟩,⟨(R Z1046 u22 22),Z5431,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6378 u88 88),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3200,(R Z7156 u74 74),Z3200,Z3200⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4608 u38 38) u102 102) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1356,(R (R (R Z5676 u38 38) u102 102) u112 112),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z6670,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R Z7319 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4846,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u90 Z1545 90),(R Z5959 u74 74),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2732 113),Z6830,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,(R Z7565 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5153 u100 100) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1843 u44 44),(R Z6136 u74 74),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2940 113),Z6992,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3858,Z7773,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4362 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5454 u100 100),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2342,Z6446,Z2342,Z2342⟩,⟨Z3225,(R (R Z7204 u82 82) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z335 79),(R Z4696 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1422 90),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2550 49),Z6722,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7491 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4871 u38 38) u102 102),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1629,Z6000,Z1629,Z1629⟩,⟨(R u86 Z2788 86),Z6863,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3684,Z7648,Z3684,Z3684⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5214 u20 20),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1990,(R (R Z6178 u82 82) u88 88),Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R (R (R Z7039 u74 74) u82 82) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3886,Z7829,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z139,Z4484,Z139,Z139⟩,⟨Z1191,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1191,Z1191⟩,⟨(R u106 Z2393 106),Z6554,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),(R Z7239 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z378,(R Z4764 u112 112),Z378,Z378⟩,⟨Z1478,(R (R (R Z5756 u38 38) u100 100) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2624 113),(R Z6744 u74 74),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R Z7518 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z676,(R Z5062 u20 20),Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6040,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),(R Z6897 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,Z7690,Z3758,Z3758⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5249 u20 20) u38 38) u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2036,(R Z6218 u82 82),Z2036,Z2036⟩,⟨(R u127 Z3062 127),(R (R Z7086 u74 74) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4034 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4206 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z969,(R (R (R Z5277 u20 20) u38 38) u102 102),Z969,Z969⟩,⟨(R Z2105 u42 42),Z6318,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7126 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4553 u38 38) u100 100) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1318 90),(R (R (R Z5621 u38 38) u102 102) u112 112),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2512 49),Z6616,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3299 127),(R Z7280 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4812,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5813 u38 38) u102 102) u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z6796 u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3594,(R Z7545 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R Z723 u74 74),(R Z5128 u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6104 u74 74) u82 82),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2902,(R Z6953 u88 88),Z2902,Z2902⟩,⟨Z3814,Z7733,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4328,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1053 86),Z5435,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2210 u44 44),(R Z6398 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3210,(R Z7161 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4613 u38 38) u102 102) u124 124),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1369,(R (R (R Z5708 u38 38) u100 100) u102 102),Z1369,Z1369⟩,⟨(R u113 Z2537 113),Z6700,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3376,Z7379,Z3376,Z3376⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4850 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2743 113),Z6839,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7611,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5160 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u38 38),(R Z6148 u74 74),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2952 113),Z7019,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3864,Z7795,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4424,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1141,(R Z5460 u112 112),Z1141,Z1141⟩,⟨Z2347,Z6486,Z2347,Z2347⟩,⟨Z3229,(R (R Z7208 u82 82) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z344 79),(R Z4720 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5731,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2570 113),Z6730,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3467,(R Z7500 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4875 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1654 u88 88),Z6014,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u86 Z2797 86),Z6872,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3697,Z7656,Z3697,Z3697⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5221 u20 20),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2004,(R Z6186 u82 82),Z2004,Z2004⟩,⟨(R u90 Z3009 90),(R (R Z7047 u74 74) u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3998,Z7838,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4514 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5497 u107 107) u124 124),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6562,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7246 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z386,(R Z4769 u20 20),Z386,Z386⟩,⟨Z1490,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2635 113),(R Z6749 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3538,(R Z7522 u88 88),Z3538,Z3538⟩⟩,⟨⟨Z686,(R (R Z5069 u20 20) u112 112),Z686,Z686⟩,⟨(R Z1735 u38 38),Z6052,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6906 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,Z7699,Z3762,Z3762⟩⟩,⟨⟨Z936,(R Z5257 u20 20),Z936,Z936⟩,⟨Z2040,(R Z6228 u82 82),Z2040,Z2040⟩,⟨Z3082,(R (R Z7091 u74 74) u88 88),Z3082,Z3082⟩,(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4214 u20 20) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1016,(R (R (R (R Z5283 u20 20) u38 38) u102 102) u124 124),Z1016,Z1016⟩,⟨(R u106 Z2116 106),Z6344,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3175,(R Z7136 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4576 u100 100) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5654 u38 38) u102 102),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨(R u49 Z2520 49),Z6632,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3320,(R Z7288 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),Z4830,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u86 Z1535 86),(R (R Z5824 u107 107) u112 112),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2706 49),(R Z6802 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z7550 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z735 15),Z5140,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1822,(R (R Z6114 u74 74) u88 88),Z1822,Z1822⟩,⟨(R Z2909 u88 88),Z6965,(R Z2909 u88 88),(R Z2909 u88 88)⟩,⟨Z3830,Z7740,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4340,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,Z5442,Z1075,Z1075⟩,⟨Z2295,Z6416,Z2295,Z2295⟩,⟨Z3215,(R Z7171 u74 74),Z3215,Z3215⟩⟩,⟨⟨Z300,(R (R Z4619 u38 38) u102 102),Z300,Z300⟩,⟨Z1389,(R Z5714 u100 100),Z1389,Z1389⟩,⟨(R u49 Z2542 49),Z6708,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7401 u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z555 79),(R Z4857 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2774 u38 38),Z6847,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3656,Z7629,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5164 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z6160 u74 74),Z1912,Z1912⟩,⟨(R u113 Z2958 113),Z7025,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,Z7813,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4440,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R (R Z5469 u100 100) u112 112),Z1155,Z1155⟩,⟨Z2358,Z6524,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z7213 u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z365,(R Z4732 u124 124),Z365,Z365⟩,⟨Z1452,(R Z5747 u112 112),Z1452,Z1452⟩,⟨(R Z2593 u82 82),(R Z6735 u74 74),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3493,(R Z7504 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4899 u112 112) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,Z6025,Z1659,Z1659⟩,⟨(R u63 Z2815 63),Z6883,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,Z7667,Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5238 u20 20) u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2016,(R Z6198 u82 82),Z2016,Z2016⟩,⟨(R u63 Z3019 63),(R Z7064 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z4008,Z7842,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4519 u38 38) u102 102),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1259 u26 26),(R Z5505 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6570,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7255 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4774 u20 20) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1494,(R (R Z5786 u100 100) u124 124),Z1494,Z1494⟩,⟨Z2655,(R Z6755 u82 82),Z2655,Z2655⟩,⟨Z3550,(R Z7527 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z691,Z5089,Z691,Z691⟩,⟨(R (R Z1761 u100 100) u102 102),Z6066,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2872,(R Z6913 u82 82),Z2872,Z2872⟩,⟨Z3767,Z7712,Z3767,Z3767⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5262 u20 20) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2050,Z6244,Z2050,Z2050⟩,⟨(R Z3094 u44 44),(R Z7103 u74 74),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4132⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25234 ok25234)
