import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s35650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 111055640920102) (lf 57349)) (node (lf 4362346521) (lf 1008919577168183374) (lf 4362346521) (lf 4362346521)) (node (lf 12322920488879339913230) (lf 9150593966940080570422) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 882810542942093372) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 3490145) (lf 120953259130936) (lf 11476770955)) (node (lf 12550856883) (lf 123151745450000) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8855446081551400173658) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 118761349439570) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 113262784528400) (lf 990907373722501202) (lf 10182728842672787832836)) (node (lf 68723839311901) (lf 6863008536317934354460) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766813) (lf 882810540257738772) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104127525053) (lf 801717703244398604) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 33537050976269) (lf 14362894422) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 109964048269376) (lf 127007486189767) (lf 127007486189767)) (node (lf 134156258156740) (lf 105015977410598) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178765) (lf 882786897804951572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3293509) (lf 118758664765482) (lf 1204359)) (node (lf 1400995) (lf 1008926176385433690) (lf 1400995) (lf 1400995)) (node (lf 1974497) (lf 1116998268757901376) (lf 1974497) (lf 1974497)) (node (lf 17248952557) (lf 1004413780731969604) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537246859) (lf 3285391) (lf 1098997068951617596) (lf 10537246859)) (node (lf 16376103060) (lf 113259898847256) (lf 16376103060) (lf 16376103060)) (node (lf 1117015867454570696) (lf 105012755988492) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315284696) (lf 14497079400) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 5838675991) (lf 83568521142296) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 9150512887853136592924) (lf 516155) (lf 516155)) (node (lf 70925010313249) (lf 1004423673115541524) (lf 70925010313249) (lf 70925010313249)) (node (lf 909407) (lf 8117450174931155845132) (lf 909407) (lf 909407))) (node (node (lf 103914654638229) (lf 16913031292) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512069) (lf 138551887888456) (lf 13490512069) (lf 13490512069)) (node (lf 13282196226605860044900) (lf 6980100134) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408153) (lf 8707854076080038838292) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1155205) (lf 3342667) (lf 9002920932959310135346) (lf 1155205)) (node (lf 32438747488267) (lf 1116976278524854288) (lf 32438747488267) (lf 32438747488267)) (node (lf 102158438020456222074355730) (lf 8265123239698251857992) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 3449251) (lf 990910678431400004) (lf 13892706439)) (node (lf 66524279136281) (lf 8265042148516679974936) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 891789698409218060) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315739) (lf 1098999263142838335) (lf 16846315739) (lf 16846315739))) (node (node (lf 31338296188949) (lf 878304192388087836) (lf 31338296188949) (lf 31338296188949)) (node (lf 1153027620231151776) (lf 100067235512366) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876579) (lf 103360468844580) (lf 876579) (lf 876579)) (node (lf 2105473) (lf 81370840072212) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 107214598209590) (lf 270359) (lf 270359)) (node (lf 14698537163) (lf 138552827412566) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 1004423674591936554) (lf 16846250187) (lf 16846250187)) (node (lf 3195173) (lf 111055640920100) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1253511) (lf 3490135) (lf 1062957271447273528) (lf 1253511)) (node (lf 11142328850567594852366) (lf 16643981328) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045589) (lf 981902372551442516) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980549861) (lf 945866978798223434) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 3473791) (lf 1098997069622706246) (lf 12013707411)) (node (lf 103916399648923) (lf 9150593950447406153752) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725718605909) (lf 122604942589964) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658288700) (lf 6936642381429482881036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 12215148598) (lf 6107144219) (lf 6107144219)) (node (lf 11953940565910645915652) (lf 12214501430) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 120952655151140) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 990873288056438804) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 105564055699520) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 8855274920576303972398) (lf 15906463885) (lf 15906463885)) (node (lf 16980484325) (lf 1062972119552196658) (lf 16980484325) (lf 16980484325)) (node (lf 3162419) (lf 1098986069003108388) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 90119) (lf 3350935) (lf 118759872757798) (lf 90119)) (node (lf 6510092321) (lf 117660831105108) (lf 6510092321) (lf 6510092321)) (node (lf 16040714439) (lf 7896134307331279798330) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 909830485197799484) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3228003) (lf 972885284268572732) (lf 11476885643)) (node (lf 16308986035) (lf 1008926169741606928) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571222) (lf 9298240000213807661152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440295481) (lf 1004423677276291154) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 123158389325840) (lf 1098999269853921372) (lf 86321931657363)) (node (lf 106115557187741) (lf 837755298235498524) (lf 106115557187741) (lf 106115557187741)) (node (lf 16980353181) (lf 891794096455729172) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 882782497342423052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85835946946058649289785356) (lf 15033720928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023044231) (lf 119859653066816) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927751) (lf 108864469516326) (lf 7449927751) (lf 7449927751)) (node (lf 3326221) (lf 9002902902068126203924) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3227975) (lf 8117477213021594533930) (lf 1335435)) (node (lf 1315106069256880132) (lf 1080987068958376032) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033618231379) (lf 9298167925027583557696) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 118760410701892) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973579) (lf 3457393) (lf 1062952873401057340) (lf 1140973579)) (node (lf 65424767508503) (lf 131951596797976) (lf 65424767508503) (lf 65424767508503)) (node (lf 9150593986187843141784) (lf 122604942049292) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2056315) (lf 129756868477023) (lf 2056315) (lf 2056315))) (node (node (lf 10268893331) (lf 981891931351760920) (lf 10268893331) (lf 10268893331)) (node (lf 1564859) (lf 1080949679992766492) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450695200) (lf 1062954525352886292) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105583) (lf 9002956940865608237068) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 927848737299611694) (lf 121508719763613) (lf 121508719763613)) (node (lf 14564270277) (lf 131955220676686) (lf 14564270277) (lf 14564270277)) (node (lf 7315742795) (lf 134155384815654) (lf 7315742795) (lf 7315742795)) (node (lf 3522841) (lf 3758407716) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 9003001997752602951730) (lf 13221601413)) (node (lf 102816082649227) (lf 1008892084880637968) (lf 102816082649227) (lf 102816082649227)) (node (lf 981902380672499858) (lf 963883575726997582) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727329415253) (lf 1004418178912763974) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1224996691971784716) (lf 3219847) (lf 990899677141106756) (lf 1224996691971784716)) (node (lf 1405189058262908952) (lf 8265069170114444247064) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138003407855819) (lf 1004413776973873164) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 129755190755432) (lf 16846119099) (lf 16846119099))) (node (node (lf 1261038684137005078) (lf 107212853379100) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 614467) (lf 113261375242286) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 108864469516324) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1098959680723795988) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 1080971125167358006) (lf 221199) (lf 221199)) (node (lf 14698504331) (lf 138553095848026) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 1098983323848310826) (lf 1941613) (lf 1941613)) (node (lf 3326245) (lf 6979780644) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13490135173) (lf 3440987) (lf 118760812396600) (lf 13490135173)) (node (lf 1071961176664260750) (lf 1008906378532012048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1008926169741606996) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 122610043666506) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 107214866432035) (lf 972892981789605962) (lf 12013756563)) (node (lf 102816351084699) (lf 100066027552796) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1098955282677751820) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245789) (lf 8117234002149041668108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361547) (lf 12482797626) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 7852597349) (lf 14966128676) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 7231970434992514236436) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1237135) (lf 1116999922857476160) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 9150422830154240180278) (lf 1941725) (lf 1941725)) (node (lf 7584211023) (lf 107758515421240) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 118761349333028) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 118760543928358) (lf 286739)) (node (lf 12953329817) (lf 131952334995540) (lf 12953329817) (lf 12953329817)) (node (lf 1695945) (lf 900825484228100160) (lf 1695945) (lf 1695945)) (node (lf 1657386792662171752) (lf 990895278490615868) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 3178857) (lf 972888582803505212) (lf 1155085)) (node (lf 12685041813) (lf 8043483061248158040088) (lf 12685041813) (lf 12685041813)) (node (lf 123709622509721) (lf 12818571302) (lf 123709622509721) (lf 123709622509721)) (node (lf 13872528070710259515448) (lf 1062964968028889170) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537345173) (lf 13087473688) (lf 1062970465587101788) (lf 10537345173)) (node (lf 139100906021021) (lf 9150449837458353291292) (lf 139100906021021) (lf 139100906021021)) (node (lf 778331) (lf 945860935041040404) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 76972793724940) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 16107462768) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 138551351017536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 122609103093798) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 8117513229723985657876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 846774590507515954) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 1135039060579942512) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033483997203) (lf 8265069196502723313736) (lf 50033483997203) (lf 50033483997203)) (node (lf 8255332403) (lf 1004423676336767044) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239499) (lf 3178869) (lf 891820485338775620) (lf 3154239499)) (node (lf 93696104730989123407855638) (lf 819738700702728216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 801717705861644300) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332443) (lf 134154915053663) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159251) (lf 1116999920173121560) (lf 12282159251) (lf 12282159251)) (node (lf 70922862534689) (lf 8265105201110486532124) (lf 70922862534689) (lf 70922862534689)) (node (lf 15101272225) (lf 1099000914557960212) (lf 15101272225) (lf 15101272225)) (node (lf 2056431) (lf 9003001976861882023948) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 1080959575597105187) (lf 121508719730829) (lf 121508719730829)) (node (lf 1663051) (lf 14630469716) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004410480452206634) (lf 7181262891) (lf 7181262891)) (node (lf 3490077) (lf 14495825956) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3277139) (lf 118759872757816) (lf 2617434119)) (node (lf 837765199679471754) (lf 12885426192) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 1135020364117213262) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 990900776048754758) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422724115) (lf 3441021) (lf 972888583474593862) (lf 3422724115)) (node (lf 33539064487963) (lf 1008889885857841176) (lf 33539064487963) (lf 33539064487963)) (node (lf 8191345281055680184474) (lf 118760074739724) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732019293) (lf 134153237332072) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14563877015) (lf 1008913529384468508) (lf 14563877015) (lf 14563877015)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 122609103093796) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 7748434233061047418900) (lf 8657969249) (lf 8657969249))) (node (node (lf 778263) (lf 900827140340645946) (lf 778263) (lf 778263)) (node (lf 1810635) (lf 136355548954736) (lf 1810635) (lf 1810635)) (node (lf 1639371844329750628) (lf 909824987639660594) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3162411) (lf 990895278289027108) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3244381) (lf 118761349333048) (lf 1138699)) (node (lf 1974465) (lf 1008911876090232848) (lf 1974465) (lf 1974465)) (node (lf 12617996332616565440534) (lf 1080987063388209236) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130803) (lf 111057654505546) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 107212852920336) (lf 1098997069891141706) (lf 1220629)) (node (lf 9224227824150620029098) (lf 113260167282716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 105013292875796) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719085) (lf 882782497342259212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 13423108168) (lf 14698111123) (lf 14698111123)) (node (lf 56630687899719) (lf 113262180548666) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693637) (lf 134153237332004) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 972880883537641492) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 981894683016511560) (lf 1826959) (lf 1826959)) (node (lf 14832672909) (lf 8855301946572114755638) (lf 14832672909) (lf 14832672909)) (node (lf 7449927727) (lf 115461539381304) (lf 7449927727) (lf 7449927727)) (node (lf 3522871) (lf 14496366628) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 7748434245155675324458) (lf 1204357)) (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 16174932169) (lf 963875879145603136) (lf 16174932169) (lf 16174932169)) (node (lf 16175194349) (lf 891820484734795844) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206973497100812292) (lf 3244397) (lf 972892980850081852) (lf 1206973497100812292)) (node (lf 12617924756) (lf 100065759117336) (lf 12617924756) (lf 12617924756)) (node (lf 136904298930377) (lf 14966128703) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775554777) (lf 1099000918718709842) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1237015) (lf 864780748853870616) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 927827290783072284) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 118757188689940) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 8117414146134136815628) (lf 1007727) (lf 1007727))) (node (node (lf 103914386186381) (lf 16644333688) (lf 103914386186381) (lf 103914386186381)) (node (lf 1477237857281687620) (lf 119860189937736) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129454243913) (lf 14967046182) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277077) (lf 118757188763668) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 972885283597484082) (lf 4630618117)) (node (lf 10847144912193109418018) (lf 864774695634010128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020456222141603906) (lf 1117002666804412488) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 3342709) (lf 8117513256112264724548) (lf 5301985295)) (node (lf 1107989974220161174) (lf 8043645190834743672856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104575551798932480008470554) (lf 882810539720867852) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 122610311299164) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429905047) (lf 10469531676) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 8855446047466539712540) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942181) (lf 105014769303588) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 891794094777729044) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 878304194132918326) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175256455500754599946) (lf 16912449620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906726091) (lf 1004418177033715754) (lf 15906726091) (lf 15906726091)) (node (lf 3473695) (lf 118759201587236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1237127) (lf 3359063) (lf 945863679390810168) (lf 1237127)) (node (lf 8633913991695749628042) (lf 14362001424) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 8265123242996786741326) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549875) (lf 1062958376529264710) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 3359103) (lf 9002956972751445442630) (lf 5570256915)) (node (lf 67623924949035) (lf 8265105198911463276568) (lf 67623924949035) (lf 67623924949035)) (node (lf 1810525) (lf 990868890211549196) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 1099008059235991647) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14563942553) (lf 11677319203) (lf 14563942553) (lf 14563942553)) (node (lf 11953940565910847266882) (lf 102266795671606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990891) (lf 14497079332) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 891794094777892884) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 981891933633462330) (lf 1319063) (lf 1319063)) (node (lf 15906463941) (lf 7084369475098456277038) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091627) (lf 122610043469874) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326251) (lf 118760409694244) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885804043) (lf 3375457) (lf 120960775323704) (lf 2885804043)) (node (lf 11289668611578869858322) (lf 981897974504865808) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 135804250415303) (lf 1135039055815114836) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880279) (lf 1062972121162809418) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 107214061027344) (lf 990910679370924114) (lf 15944596496389)) (node (lf 1548349) (lf 123155772080156) (lf 1548349) (lf 1548349)) (node (lf 139103322218715) (lf 860285395295158292) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224522429) (lf 1098955282677268492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8043618171440365453450) (lf 13826023502) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 123157785346106) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 105015306240038) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 9002857866071852417044) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 1135017070347386952) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 1116992771199762486) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 120959097602104) (lf 16175194319) (lf 16175194319)) (node (lf 3326265) (lf 1098999263142838308) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 115454224302118) (lf 90117)) (node (lf 6509830169) (lf 1008919579315667022) (lf 6509830169) (lf 6509830169)) (node (lf 13893198023) (lf 9150666024534118629430) (lf 13893198023) (lf 13893198023)) (node (lf 16040911023) (lf 882808887433527356) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 3514795) (lf 1062970465587003448) (lf 13624254603)) (node (lf 12282388627) (lf 136347495596048) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 9150593986731289870426) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 122610043732050) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980732527781374738436) (lf 13086916624) (lf 9003002015344788996178) (lf 83418980732527781374738436)) (node (lf 11658900736126696767516) (lf 7084369465202851627036) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16980386013) (lf 882786897200971796) (lf 16980386013) (lf 16980386013)) (node (lf 9445872513900345131228) (lf 6936777489418304241676) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51129237020685) (lf 14631067738) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 113262583201856) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 107764957872166) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 9002893894868871446548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3342661) (lf 846770195413827626) (lf 1335431)) (node (lf 1466531) (lf 1080983768276009050) (lf 1466531) (lf 1466531)) (node (lf 16175079625) (lf 1135012667535818816) (lf 16175079625) (lf 16175079625)) (node (lf 1974509) (lf 945863686705791044) (lf 1974509) (lf 1974509))) (node (node (lf 10537246853) (lf 3375473) (lf 990895279094595644) (lf 10537246853)) (node (lf 1499191) (lf 10201235480) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 76972189581324) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905708437720) (lf 14496366687) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5838659603) (lf 107212584943640) (lf 5838659603) (lf 5838659603)) (node (lf 516151) (lf 963856087936303132) (lf 516151) (lf 516151)) (node (lf 1585337444088922204) (lf 105013293416468) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 115457138689183988937637950) (lf 9002893890470824935436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 878301994572759086) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270279) (lf 13825114190) (lf 14564270279) (lf 14564270279)) (node (lf 13282160193960349040712) (lf 129755190755366) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424537) (lf 9003001981259928535060) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3359055) (lf 9002956961756329164850) (lf 1220741)) (node (lf 58827831894059) (lf 10469212176) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 8855446071655795523656) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 3506553) (lf 118760409989188) (lf 13892968591)) (node (lf 66524816023577) (lf 927825091759816728) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 1004411577950584844) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315707) (lf 1098999268176199772) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598996) (lf 864780749122306076) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1597507) (lf 102266258800686) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 107764957872164) (lf 942115) (lf 942115)) (node (lf 8658067577) (lf 1098959680723779604) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 963877534855512118) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 123159932829786) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 105014769811498) (lf 16846250155) (lf 16846250155)) (node (lf 3227941) (lf 115454224302116) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490135175) (lf 3539287) (lf 1098986069003108408) (lf 13490135175)) (node (lf 11142328850567594819598) (lf 16912449552) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327135043605) (lf 1008923970718318676) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863588) (lf 1004418179181199434) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 3506559) (lf 990900776652734534) (lf 14161191059)) (node (lf 138001394393267) (lf 9298167903037351002136) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 1062954524816015372) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672121417788) (lf 7231790286609372577804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 12214362166) (lf 3959644179) (lf 3959644179)) (node (lf 15369576645) (lf 117659958689846) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 122610311200804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 81370840236052) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 105558753960000) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 864786791604420654) (lf 1810629) (lf 1810629)) (node (lf 1135039063399416036) (lf 1098983324385181746) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227955) (lf 118760543928356) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155655) (lf 3375425) (lf 103361072824358) (lf 155655)) (node (lf 10805813401) (lf 119859854393428) (lf 10805813401) (lf 10805813401)) (node (lf 13893165199) (lf 8265069188806141919290) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 1004418178241675324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624369291) (lf 3260771) (lf 882808888037507132) (lf 13624369291)) (node (lf 16308920467) (lf 85772107743256) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 9298276029010826690656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926621122665) (lf 115461539561554) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268876947) (lf 131954482479120) (lf 129756868477032) (lf 10268876947)) (node (lf 139101174472891) (lf 8264979100320919928860) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135030266232520860) (lf 1004411578487455764) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9335178535360133824700) (lf 945832893065134092) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 85837127663781805736280084) (lf 15033172035) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 123158187999296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927719) (lf 122608834625574) (lf 7449927719) (lf 7449927719)) (node (lf 3375377) (lf 972888580119150612) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8117513241818613563434) (lf 1597579)) (node (lf 1315106069256880132) (lf 1117015865977405536) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63227757764691) (lf 9150666030031676768320) (lf 63227757764691) (lf 63227757764691)) (node (lf 7852679251) (lf 118760409915460) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 3482023) (lf 1098981670956892220) (lf 1140973575)) (node (lf 30239992635415) (lf 136349643374616) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454455960) (lf 860280996711710732) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8389615731) (lf 129757339123820) (lf 8389615731) (lf 8389615731))) (node (node (lf 10268893319) (lf 1008913529116033048) (lf 10268893319) (lf 10268893319)) (node (lf 1564855) (lf 1116978477548601372) (lf 1564855) (lf 1564855)) (node (lf 1585337444088922144) (lf 1062930883168428052) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105567) (lf 990910674673303564) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 107214061338670) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646789) (lf 136353267253326) (lf 1646789) (lf 1646789)) (node (lf 7315742763) (lf 860290894329774122) (lf 7315742763) (lf 7315742763)) (node (lf 3375389) (lf 103358119854116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 1098976173398753330) (lf 13221666949)) (node (lf 129205167055019) (lf 11677319184) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 981897974504915022) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867109) (lf 118760544919622) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 149535729000462) (lf 3375485) (lf 9003002007648207601732) (lf 149535729000462)) (node (lf 1405189058732695576) (lf 9150512885654113337368) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 120410684874907) (lf 945860934504169484) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 129749620686943) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1261038684137005076) (lf 963877533110681628) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 680003) (lf 11677630510) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 108858027065380) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 765693304271880212) (lf 8658034801) (lf 8658034801))) (node (node (lf 516123) (lf 1116999922186387510) (lf 516123) (lf 516123)) (node (lf 129207314800843) (lf 131956428636256) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930667) (lf 882810542271004722) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 129749620293668) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646725) (lf 3490139) (lf 990902974870536248) (lf 1646725)) (node (lf 1581231) (lf 1116992771199516688) (lf 1581231) (lf 1581231)) (node (lf 65426781003847) (lf 1080983764853276756) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 13086916643) (lf 8117513259410799607882) (lf 14161240211)) (node (lf 138001260109995) (lf 102265050841116) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 105013292859412) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 8707529812508821061644) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550643867) (lf 13087752250) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 138550679928886) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047258181) (lf 129755190755364) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7305757411287486660628) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 927851487487967304) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 9297996782744185028662) (lf 1810573) (lf 1810573)) (node (lf 7584210991) (lf 122608700391480) (lf 7584210991) (lf 7584210991)) (node (lf 3359031) (lf 990907372917112868) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 14496366630) (lf 77978150488493595035746308)) (node (lf 15100813465) (lf 131954482479188) (lf 15100813465) (lf 15100813465)) (node (lf 1843407) (lf 8265042170506912530496) (lf 1843407) (lf 1843407)) (node (lf 1657395039200723052) (lf 122608163815484) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 15944059559947) (lf 3211625) (lf 8117477222917199183932) (lf 15944059559947)) (node (lf 16443220147) (lf 8264843990133075312664) (lf 16443220147) (lf 16443220147)) (node (lf 136903762043081) (lf 107764958093380) (lf 136903762043081) (lf 136903762043081)) (node (lf 13872496543863466164280) (lf 1062972121699680338) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 1098999263142936668) (lf 10268876933)) (node (lf 12953559197) (lf 7600959364060951412764) (lf 12953559197) (lf 12953559197)) (node (lf 778327) (lf 945837291984273428) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 1062926485121597452) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 16107044931) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 113263120072776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 115461539381286) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 945837292588253204) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3457353) (lf 882803388063350834) (lf 1089541)) (node (lf 56628003266567) (lf 702645106632753168) (lf 56628003266567) (lf 56628003266567)) (node (lf 63227623530515) (lf 981894675970031688) (lf 63227623530515) (lf 63227623530515)) (node (lf 7718199347) (lf 107764958167108) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3228021) (lf 972888583340376132) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626206978123) (lf 105012756152332) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 134155385634932) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642899) (lf 1135014318682636312) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 8265123215508996046876) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9445746397716005191840) (lf 12818104356) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056415) (lf 81367618846740) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 1080959575597277230) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 15033172052) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 891817740988891178) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522845) (lf 120952453382180) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3293523) (lf 990895278289027128) (lf 4764917767)) (node (lf 1053944579064422562) (lf 13422362640) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 1004423676470984774) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570207763) (lf 3473789) (lf 972892981521170502) (lf 5570207763)) (node (lf 67624059232307) (lf 1116976278525345816) (lf 67624059232307) (lf 67624059232307)) (node (lf 9224371956933029675162) (lf 118756651819020) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 134148204068959) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805780629) (lf 1080953531236483100) (lf 10805780629) (lf 10805780629)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 115461539381284) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 9002812830075578630164) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 927848738104918074) (lf 778255) (lf 778255)) (node (lf 1941707) (lf 138554572243056) (lf 1941707) (lf 1941707)) (node (lf 1639378441600868458) (lf 1004413779524010034) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3244331) (lf 103361072824356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006739467) (lf 3277149) (lf 990907372917112888) (lf 1006739467)) (node (lf 16107700398) (lf 1116998268757737488) (lf 16107700398) (lf 16107700398)) (node (lf 12618104422856248672278) (lf 1117015860944044116) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130791) (lf 122609103339594) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496403) (lf 286736) (lf 9003002010946742485066) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 10469670940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492374438441861148) (lf 122605478920212) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719069) (lf 118756651335692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627467) (lf 13422362691) (lf 12550627467) (lf 12550627467)) (node (lf 47833655336967) (lf 12482936890) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315693605) (lf 134148203995172) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 8117414150532183326740) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 1008916278633300040) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 9150449851752004452406) (lf 15906414733) (lf 15906414733)) (node (lf 7449731119) (lf 14497079352) (lf 7449731119) (lf 7449731119)) (node (lf 3178809) (lf 129756868476964) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 9002812842170206535722) (lf 1335429)) (node (lf 319523) (lf 1080981569252753494) (lf 319523) (lf 319523)) (node (lf 16175079631) (lf 981890277923520576) (lf 16175079631) (lf 16175079631)) (node (lf 16175194349) (lf 1004411581708681284) (lf 16175194349) (lf 16175194349))) (node (node (lf 1206980094371930122) (lf 3260781) (lf 945859282820808764) (lf 1206980094371930122)) (node (lf 16376103090) (lf 102264782405656) (lf 16376103090) (lf 16376103090)) (node (lf 123709622395033) (lf 860268902083624972) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303956283609) (lf 120960776134748) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1677910035) (lf 878307490654584856) (lf 1677910035) (lf 1677910035)) (node (lf 1135012671898730652) (lf 7896134290838605381660) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827031) (lf 122610043224084) (lf 1827031) (lf 1827031)) (node (lf 1007711) (lf 846753702739410956) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 16643981379) (lf 121506572230797) (lf 121506572230797)) (node (lf 180324806475844) (lf 123158724870216) (lf 180324806475844) (lf 180324806475844)) (node (lf 66528037642341) (lf 120959097602086) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 1062968269248233492) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3244363) (lf 9002893911361545863218) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 83568521052176) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102157552558725185994768402) (lf 1135017065582329928) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 3252619) (lf 945863680867319876) (lf 11745222795)) (node (lf 135252682399894) (lf 8265006119719660945432) (lf 135252682399894) (lf 135252682399894)) (node (lf 104576584825608357357961242) (lf 882782499154460684) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1062970471157170268) (lf 16980599019) (lf 16980599019))) (node (node (lf 7896026202252887867526) (lf 13087506460) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559201) (lf 9150593952646429409308) (lf 12953559201) (lf 12953559201)) (node (lf 876647) (lf 105015306240036) (lf 876647) (lf 876647)) (node (lf 2023615) (lf 945837291111481364) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 878307492667850806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175328513094792527882) (lf 123159664394326) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 118760074985514) (lf 15906726059) (lf 15906726059)) (node (lf 3490079) (lf 1098976173398310948) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1630343) (lf 3408215) (lf 118760409694264) (lf 1630343)) (node (lf 1433647) (lf 14630469648) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 9298140911126400680014) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028069) (lf 1062958370959122502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 3383707) (lf 990910678565617734) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 8855401009271242670104) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555817045) (lf 1004423672578670604) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 1099008066416705644) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 972865490711134356) (lf 11678277678) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11953868501719538221060) (lf 105565330604086) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925315) (lf 14496292900) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 909808493555810324) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 1008913531397734458) (lf 1319055) (lf 1319055)) (node (lf 13624713357) (lf 819750795330633774) (lf 13624713357) (lf 13624713357)) (node (lf 16980484331) (lf 990896933328093234) (lf 16980484331) (lf 16980484331)) (node (lf 3359023) (lf 990899676335603748) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3408225) (lf 14496366648) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 1008919572671741968) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 119311441649815) (lf 8265123247394833252438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880247) (lf 1098989367538212938) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190542357) (lf 107214597963792) (lf 118761349513298) (lf 46731190542357)) (node (lf 35738222026781) (lf 131951865233436) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890977949) (lf 1004400583371014164) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527069) (lf 76969572352012) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 1335380) (lf 1286173) (lf 1286173)) (node (lf 98531217785703672605851654) (lf 131953878499386) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 122607492284454) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7748515297854340235284) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 113262784577614) (lf 4362346525) (lf 4362346525)) (node (lf 61028197556295) (lf 1135007169977679926) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 120952655151160) (lf 16175194287) (lf 16175194287)) (node (lf 3359035) (lf 129749620686884) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 14495973414) (lf 155653)) (node (lf 4362346513) (lf 1080977173353726030) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 864793388674187322) (lf 16040714443) (lf 16040714443)) (node (lf 16040714415) (lf 1004410481660166204) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 3539297) (lf 1098999263142838328) (lf 11476787339)) (node (lf 16308953267) (lf 138546787287056) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 9298167939321234718810) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 990907379560972370) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 117660831105040) (lf 1098993765584797778) (lf 10182981044251920580612)) (node (lf 1423205656265465884) (lf 819740899725983772) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15101304989) (lf 1004410478975811604) (lf 15101304989) (lf 15101304989)) (node (lf 9445872513900345131196) (lf 9002812825677532119052) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 51131384569877) (lf 14631329882) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023109831) (lf 12885590080) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 107758515421222) (lf 7047274567) (lf 7047274567)) (node (lf 3260685) (lf 972886381095862292) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597575) (lf 3162439) (lf 972885283060613162) (lf 1597575)) (node (lf 160531180961796) (lf 1080983770423492698) (lf 160531180961796) (lf 160531180961796)) (node (lf 131956429406408) (lf 8265123235300205346880) (lf 131956429406408) (lf 131956429406408)) (node (lf 2105585) (lf 945863680263340100) (lf 2105585) (lf 2105585))) (node (node (lf 85771370446980) (lf 3408241) (lf 8707854098070271393852) (lf 85771370446980)) (node (lf 31339772796967) (lf 117657945423896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117015867454570648) (lf 122604942032908) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 140754200477912) (lf 14967046248) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 5838659591) (lf 963859940656201752) (lf 5838659591) (lf 5838659591)) (node (lf 516143) (lf 981870486714220572) (lf 516143) (lf 516143)) (node (lf 1585320401457348640) (lf 81370840555540) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105595) (lf 972886380558991372) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 878304193596047406) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646791) (lf 119860592590926) (lf 1646791) (lf 1646791)) (node (lf 13282196222757368004680) (lf 129757338239014) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473689) (lf 1098959680724336660) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1613957) (lf 3408207) (lf 118759202029618) (lf 1613957)) (node (lf 10994736874783047434250) (lf 864776894657298448) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953375891) (lf 9150593976835685220424) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 909835982755938374) (lf 16309182643) (lf 16309182643))) (node (node (lf 927837190347636870) (lf 3539321) (lf 1062968272469459012) (lf 927837190347636870)) (node (lf 1405158271937331224) (lf 7896134288639582126104) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 121510733439131) (lf 909832137485139980) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250203) (lf 1098999263142862940) (lf 16846250203) (lf 16846250203))) (node (node (lf 1261025489527685140) (lf 900827138327379996) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 565315) (lf 105564793733166) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 107758515421220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 81367618863124) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 981891933365026870) (lf 778273) (lf 778273)) (node (lf 13893197963) (lf 131956025983066) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 122606955855914) (lf 15772246187) (lf 15772246187)) (node (lf 3260709) (lf 14495973412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3359067) (lf 118760543928376) (lf 1646727)) (node (lf 11745452175) (lf 864791188308672528) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262509879364) (lf 1117010363385823316) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2023543) (lf 118760813355082) (lf 2023543) (lf 2023543))) (node (node (lf 12013723795) (lf 3539327) (lf 9003002008747719229510) (lf 12013723795)) (node (lf 103916399583387) (lf 9150666008041444212760) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 1062926485121916940) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792886373586534460) (lf 7748299120674179547148) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 13087719478) (lf 6107389979) (lf 6107389979)) (node (lf 15369543813) (lf 123157516910646) (lf 15369543813) (lf 15369543813)) (node (lf 1876069) (lf 12818645028) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 1062930883168108564) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564827) (lf 963875884313002048) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 7084387493895012302902) (lf 1941701) (lf 1941701)) (node (lf 1957999) (lf 107756703440952) (lf 1957999) (lf 1957999)) (node (lf 3277107) (lf 990900775847247908) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548871) (lf 3408193) (lf 1062952873400696870) (lf 548871)) (node (lf 12953329821) (lf 123151745450019) (lf 12953329821) (lf 12953329821)) (node (lf 16040714383) (lf 9150566947541339553850) (lf 16040714383) (lf 16040714383)) (node (lf 70926084186217) (lf 118760075132988) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624500363) (lf 3309923) (lf 972886383780216892) (lf 13624500363)) (node (lf 102816619585683) (lf 7084252369413516525592) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 122605479125012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 122609640210514) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 138551552344080) (lf 134154915053672) (lf 10537312403)) (node (lf 12685107357) (lf 864776895999770652) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 909808494965243924) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 118756651499532) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 85837127663781805736280076) (lf 15033983072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 131954281152576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7986798631) (lf 111063492804646) (lf 7986798631) (lf 7986798631)) (node (lf 3408145) (lf 9002920916466635718676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3342663) (lf 990910676686569514) (lf 1335443)) (node (lf 1315106069256880132) (lf 1135030264486920288) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 47834460741651) (lf 7896134315027861192776) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679219) (lf 122610043617348) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 3506545) (lf 972886384317087812) (lf 3154255887)) (node (lf 65424633258023) (lf 138548666662936) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 765688908842614796) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 134154915053631) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282175639) (lf 1080953530968047640) (lf 12282175639) (lf 12282175639)) (node (lf 1564847) (lf 1134992876326518812) (lf 1564847) (lf 1564847)) (node (lf 15101305049) (lf 1062972117538930708) (lf 15101305049) (lf 15101305049)) (node (lf 2105535) (lf 118756651892748) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 963877534318641198) (lf 121506572181645) (lf 121506572181645)) (node (lf 14564270277) (lf 138552290541646) (lf 14564270277) (lf 14564270277)) (node (lf 7449960523) (lf 882810541734133802) (lf 7449960523) (lf 7449960523)) (node (lf 3391773) (lf 107756703236132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3162451) (lf 9003074055346641010738) (lf 1105927)) (node (lf 129204361715851) (lf 12214255632) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970752647314) (lf 1008919572671791182) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867093) (lf 122610043633734) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 149535729000460) (lf 3391869) (lf 1062957271447568452) (lf 149535729000460)) (node (lf 1531963) (lf 963853888913047576) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 945832893937762316) (lf 138003407855771) (lf 138003407855771)) (node (lf 2072701) (lf 129757338239080) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 981891931620196380) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 111063492804644) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 6936741465019331723284) (lf 8658034785) (lf 8658034785))) (node (node (lf 778267) (lf 1135014320695902262) (lf 778267) (lf 778267)) (node (lf 8634058124478159274122) (lf 136354475212896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727060930661) (lf 882803389875388466) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211559) (lf 134148203675684) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1646745) (lf 3539291) (lf 1062960569982206008) (lf 1646745)) (node (lf 1974447) (lf 1008908577555300368) (lf 1974447) (lf 1974447)) (node (lf 47834326425623) (lf 1117012562409111636) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 1004423676739420234) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161436819) (lf 117660831105059) (lf 9002956974950468698186) (lf 14161436819)) (node (lf 138001260044443) (lf 105563585773596) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556701) (lf 81370236092436) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 9002677717688710758412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 12886237248) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 105565599039546) (lf 56630151028807) (lf 56630151028807)) (node (lf 7047258149) (lf 129749620613156) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 1826967) (lf 109964249694280) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 864791189650931766) (lf 1941645) (lf 1941645)) (node (lf 7449960527) (lf 108864469516344) (lf 7449960527) (lf 7449960527)) (node (lf 3424567) (lf 1098993765584617508) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 134154915053606) (lf 1106053)) (node (lf 15101075617) (lf 138551552344148) (lf 15101075617) (lf 15101075617)) (node (lf 1974479) (lf 927847081992372288) (lf 1974479) (lf 1974479)) (node (lf 1657395039200723048) (lf 1062954528037240892) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 15944059559941) (lf 3506539) (lf 909830485801779260) (lf 15944059559941)) (node (lf 16443138197) (lf 9297861658262689251352) (lf 16443138197) (lf 16443138197)) (node (lf 119311441666201) (lf 14967046207) (lf 119311441666201) (lf 119311441666201)) (node (lf 13872528070710259417144) (lf 1098993770618060882) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10537312389) (lf 878301993096364056) (lf 9003074078436385194076) (lf 10537312389)) (node (lf 16980123837) (lf 900805693018800156) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 1004418175557320724) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 1098955282677432332) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186389) (lf 16107724912) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 13422461000) (lf 1646665) (lf 1646665)) (node (lf 135255904018630) (lf 122609640030246) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522833) (lf 9002956945263654748180) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409392645) (lf 3490121) (lf 118759201636402) (lf 1409392645)) (node (lf 56628540137479) (lf 10200743952) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 1008916274136907848) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577896691) (lf 107759119622212) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239495) (lf 3277173) (lf 8117477227315245695044) (lf 3154239495)) (node (lf 104465887019158) (lf 8855256894083166552088) (lf 104465887019158) (lf 104465887019158)) (node (lf 51133398212635) (lf 860290892316508172) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 120959097700444) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159239) (lf 10469269532) (lf 12282159239) (lf 12282159239)) (node (lf 96718788228421268288241696) (lf 9150566931048665137180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843877) (lf 6375653412) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 846758097832935444) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 1080971124630487086) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 58829979607051) (lf 16107044948) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040960235) (lf 909832139498405930) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 118758664650788) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 891820483057057848) (lf 4765048839)) (node (lf 1053937981793255562) (lf 13825064976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028083) (lf 108858631249990) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422740499) (lf 3506557) (lf 8117513257211776352326) (lf 3422740499)) (node (lf 67624059232299) (lf 1134990677303263256) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029609626) (lf 122610043158540) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 134155384815720) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119307817394325) (lf 1080971123422527516) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 136351119769646) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 115455096930340) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 846758097833099284) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 107214866645050) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663117) (lf 138555109113976) (lf 1663117) (lf 1663117)) (node (lf 1639378441399517284) (lf 118760075051058) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3260715) (lf 1062952873400696868) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2885787659) (lf 3342685) (lf 1062964968028782648) (lf 2885787659)) (node (lf 1466419) (lf 109956800512016) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248573974) (lf 1135030259721961556) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 1062960575552520266) (lf 16712130775) (lf 16712130775))) (node (node (lf 46730922074131) (lf 1335312) (lf 1098989367538286666) (lf 46730922074131)) (node (lf 9224227824150619963546) (lf 117658213859356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492372788973043740) (lf 860280997248581652) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719037) (lf 990868890009763852) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14698111115) (lf 13423370312) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 117660227125306) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 134155384815652) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 846758100785922068) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 1008916280780783688) (lf 1318945) (lf 1318945)) (node (lf 15906611341) (lf 9298023804341949300790) (lf 15906611341) (lf 15906611341)) (node (lf 16175194347) (lf 14967046200) (lf 16175194347) (lf 16175194347)) (node (lf 3211577) (lf 134154915053604) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 882798990016839722) (lf 1597573)) (node (lf 352291) (lf 1080981571400237142) (lf 352291) (lf 352291)) (node (lf 1843401) (lf 1008911876090396736) (lf 1843401) (lf 1843401)) (node (lf 1974511) (lf 909834889686761540) (lf 1974511) (lf 1974511))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 990910677894529084) (lf 1206980094170578948)) (node (lf 16376021140) (lf 105563317338136) (lf 16376021140) (lf 16376021140)) (node (lf 136904298930329) (lf 666609717040283660) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284696) (lf 120960775348316) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1677910023) (lf 900827138058944536) (lf 1677910023) (lf 1677910023)) (node (lf 1564735) (lf 8043708243428550230044) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 990896931314827284) (lf 1827023) (lf 1827023)) (node (lf 974959) (lf 8707709956493916209164) (lf 974959) (lf 974959))) (node (node (lf 121508719730843) (lf 16644595832) (lf 121508719730843) (lf 121508719730843)) (node (lf 180326886875206) (lf 131954818023496) (lf 180326886875206) (lf 180326886875206)) (node (lf 66527500738633) (lf 122610311200806) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326229) (lf 1098997066267262996) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3260747) (lf 972886383109128242) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 963853888912556048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438002440724053245970) (lf 8043744296414825070664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 3375481) (lf 8707809066472044118084) (lf 13892706443)) (node (lf 35737953558553) (lf 8855301930079440338968) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1004410478438940684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 1062970465587028060) (lf 16980599003) (lf 16980599003))) (node (node (lf 1253401) (lf 878297595318222876) (lf 1253401) (lf 1253401)) (node (lf 17248559293) (lf 9298167905236374257692) (lf 17248559293) (lf 17248559293)) (node (lf 942183) (lf 12818251812) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 118757188206612) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615890572) (lf 900827140072210486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175328519691862294538) (lf 131955757547606) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 990896932791222314) (lf 16040943819) (lf 16040943819)) (node (lf 3522847) (lf 107756703383588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 990899676335603768) (lf 13355835527)) (node (lf 25841409253391) (lf 15033171984) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045637) (lf 8855446074954330406990) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980582645) (lf 1098987173548294214) (lf 16980582645) (lf 16980582645))) (node (node (lf 10134659219) (lf 3408255) (lf 118760544206918) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 8265123213309972791320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 105012756545548) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 666609713080860684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 11677491246) (lf 1269787) (lf 1269787)) (node (lf 11953940559313576148996) (lf 109963377180726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925283) (lf 14967046180) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 945837291111645204) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 1080971125435793466) (lf 1564833) (lf 1564833)) (node (lf 15906611403) (lf 8264961095818015064110) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 1004423675128807474) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408175) (lf 107759119400996) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3440993) (lf 129756868476984) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 117653516222480) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415255) (lf 9298140915524447191126) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577781975) (lf 1099000918181838922) (lf 16577781975) (lf 16577781975))) (node (node (lf 46730922074117) (lf 107214866432016) (lf 1062968273408983122) (lf 46730922074117)) (node (lf 68723839311931) (lf 136349911810076) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353243) (lf 105013293023252) (lf 16980353243) (lf 16980353243)) (node (lf 139104664527037) (lf 846753699786440716) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 18143888187405) (lf 1597524) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 136351925076026) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 12818251814) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 972885281584218132) (lf 3326211) (lf 3326211))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 43435743043599) (lf 8265105215404137693238) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 129755190755384) (lf 16040943823) (lf 16040943823)) (node (lf 3391803) (lf 134148204068900) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3309885) (lf 120952453529638) (lf 286725)) (node (lf 6509830161) (lf 1135020368882270286) (lf 6509830161) (lf 6509830161)) (node (lf 13893197967) (lf 8265006138411358617658) (lf 13893197967) (lf 13893197967)) (node (lf 8855513644349823500462) (lf 909832140706365500) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 3162467) (lf 1099008059235991608) (lf 13624270987)) (node (lf 12550824083) (lf 1008923970718318608) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 9298276025712291807322) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 990907373118521426) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182981046450943836164) (lf 119859854393360) (lf 120960775422044) (lf 10182981046450943836164)) (node (lf 12953559227) (lf 9150404801462079504412) (lf 12953559227) (lf 12953559227)) (node (lf 139103322218653) (lf 891817739512496148) (lf 139103322218653) (lf 139103322218653)) (node (lf 9445872513900345000124) (lf 846753699786588172) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 51131384569869) (lf 15033172003) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393151111) (lf 117660629778496) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274535) (lf 122608700391462) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 8117459186528457113620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1204363) (lf 3211591) (lf 972888581595545642) (lf 1204363)) (node (lf 160535408844834) (lf 1135026965952036954) (lf 160535408844834) (lf 160535408844834)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 1004418178778546244) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 3441009) (lf 9003002003250161090620) (lf 1171471)) (node (lf 31339772698647) (lf 123155503644696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 105012756004876) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140754200461528) (lf 129756869156972) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 5838921751) (lf 963877532842246168) (lf 5838921751) (lf 5838921751)) (node (lf 1581247) (lf 1008892084881096732) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695200) (lf 122605479460884) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105591) (lf 8117513225325939146764) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 900827139535339566) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270279) (lf 123159127523406) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 134153237332006) (lf 1925227) (lf 1925227)) (node (lf 3490073) (lf 9003074038853966594068) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3440975) (lf 1098997068280528946) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 85767544340496) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 9298167929425630068808) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 1004413780866187334) (lf 2007157) (lf 2007157))) (node (node (lf 149534722342924) (lf 3187075) (lf 1098997069488488516) (lf 149534722342924)) (node (lf 1405189058732695606) (lf 8043708241229526974488) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 138003542139035) (lf 909804096918732812) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 1099000919389798492) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345598996) (lf 927848736091652124) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581699) (lf 109962840309806) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 122608700391460) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 118757188222996) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 1008913531129298998) (lf 221207) (lf 221207)) (node (lf 15772377291) (lf 136354072559706) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 1062972119015325738) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3309861) (lf 120952453529636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1253509) (lf 3391835) (lf 990900775847247928) (lf 1253509)) (node (lf 16040452267) (lf 100061195714576) (lf 16040452267) (lf 16040452267)) (node (lf 12544308438262509879316) (lf 1135024762163740756) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 118760812568650) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 107214597963811) (lf 9003074066341757288518) (lf 14161207443)) (node (lf 138001394393259) (lf 95667980976156) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057749) (lf 1098983321835044876) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067245805) (lf 972858892767887372) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361555) (lf 12483584058) (lf 10537361555) (lf 10537361555)) (node (lf 1026930679425286276) (lf 131953610063926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315726437) (lf 6980100132) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 1098959680723943444) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826971) (lf 981890282822516800) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 837769591886659638) (lf 1613965) (lf 1613965)) (node (lf 7584211047) (lf 107764957872184) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 118760812396580) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3440961) (lf 118760409694246) (lf 155659)) (node (lf 15100813469) (lf 123158389325908) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092016033906830) (lf 9298167921729048674362) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 118759873044540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 891816087292264508) (lf 7453250302387237781643)) (node (lf 8929061901273685835922) (lf 702645110390882328) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136904298930391) (lf 12818571300) (lf 136904298930391) (lf 136904298930391)) (node (lf 13872528070710259515496) (lf 1062964973599031378) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321931657349) (lf 10939990040) (lf 1099008065946943596) (lf 86321931657349)) (node (lf 16980091067) (lf 8265006121918684200988) (lf 16980091067) (lf 16980091067)) (node (lf 794719) (lf 1004413777510744084) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 990868890009927692) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 16107044899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 136352327729216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6912794663) (lf 111057050353702) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 972892978165727252) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597587) (lf 3375433) (lf 9003001993354556440618) (lf 1597587)) (node (lf 30239724199943) (lf 1117024662070427760) (lf 30239724199943) (lf 30239724199943)) (node (lf 63228026200147) (lf 8043708267617806041160) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896947) (lf 990899676537126980) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301739535) (lf 3539313) (lf 8117459212916736180292) (lf 5301739535)) (node (lf 65424633258007) (lf 6863008534118911098904) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 860285394758287372) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 134154915668084) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429659287) (lf 1080971123154092056) (lf 14429659287) (lf 14429659287)) (node (lf 1581121) (lf 8043744272225569259548) (lf 1581121) (lf 1581121)) (node (lf 17248821465) (lf 1098983322371915796) (lf 17248821465) (lf 17248821465)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 1008913530592428078) (lf 121508719730837) (lf 121508719730837)) (node (lf 1777865) (lf 14362001492) (lf 1777865) (lf 1777865)) (node (lf 8255266891) (lf 882798991828877354) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 115454224154660) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3227987) (lf 882808885621522488) (lf 2617368583)) (node (lf 129205167022219) (lf 12482723856) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 1117005965339295822) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 990900782491205702) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 3416479) (lf 1098986069003403332) (lf 1204243)) (node (lf 33539064487979) (lf 981868287690965016) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 1004418175020449804) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732084845) (lf 134148204068927) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 119307280507029) (lf 1008892084880695324) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630403) (lf 119858445107246) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 111057050353700) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 9002776801278559600660) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 864793393975787578) (lf 188431) (lf 188431)) (node (lf 1663173) (lf 138553498501216) (lf 1663173) (lf 1663173)) (node (lf 13429788193594314408036) (lf 1004410480989077554) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326247) (lf 118759872757796) (lf 3326247) (lf 3326247)))) (node (node (node (lf 109961364422788) (lf 3178845) (lf 1098989367538040888) (lf 109961364422788)) (node (lf 16174817455) (lf 105558753935376) (lf 16174817455) (lf 16174817455)) (node (lf 12618104422856248672326) (lf 1135026961187029076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986667575) (lf 111063493050442) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 107212584452112) (lf 118760812642378) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 109961632350236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861204) (lf 122605478903828) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139105067049149) (lf 76969572335628) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550627475) (lf 13087801408) (lf 12550627475) (lf 12550627475)) (node (lf 43435608825863) (lf 109963645616186) (lf 43435608825863) (lf 43435608825863)) (node (lf 7852630117) (lf 129757338239012) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 7748479269057321205780) (lf 3195139) (lf 3195139))) (node (node (lf 1564815) (lf 963880284506996808) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 8265006136212335362102) (lf 15906611397) (lf 15906611397)) (node (lf 7449927759) (lf 111063492804664) (lf 7449927759) (lf 7449927759)) (node (lf 3506487) (lf 120960775323684) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7231925411090868355114) (lf 1138821)) (node (lf 1008911880453062808) (lf 981902379597906006) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 15101190345) (lf 8265069192104676802624) (lf 15101190345) (lf 15101190345)) (node (lf 1657395039200706664) (lf 891820491177246788) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 8707773033276978577468) (lf 9887580933094851559428)) (node (lf 16443220117) (lf 95667712540696) (lf 16443220117) (lf 16443220117)) (node (lf 136903762043033) (lf 14497079391) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872528070710125199416) (lf 1098993765584724050) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 702645114753925252) (lf 878304192119652376) (lf 1099008059235991656) (lf 702645114753925252)) (node (lf 139101174472861) (lf 8265042150715703230492) (lf 139101174472861) (lf 139101174472861)) (node (lf 1843423) (lf 118760074805268) (lf 1843423) (lf 1843423)) (node (lf 1007735) (lf 972880883000770572) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 16643981347) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 117661166649416) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 14497079334) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 990910675210174484) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 8707709977384637136946) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 819738698689216528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50033618214931) (lf 1080973869248577608) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 122608700686404) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 3309941) (lf 972892981386952772) (lf 5301723143)) (node (lf 135252682399922) (lf 8043618169236979400728) (lf 135252682399922) (lf 135252682399922)) (node (lf 104576584825608357357961290) (lf 846753702135431180) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 120953259155548) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 10940022812) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601568) (lf 9298140883638609985564) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 876645) (lf 14965588004) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 882786895388770324) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 1135014320159031342) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519692063694914) (lf 16643981396) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846266603) (lf 1004413778987139114) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 846774590507466788) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1171591) (lf 3424597) (lf 909834881834975288) (lf 1171591)) (node (lf 1053944578863022218) (lf 688144) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 9298122896727891165262) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114419) (lf 122608834904134) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 3539325) (lf 945864780378947654) (lf 3422773267)) (node (lf 32439015923739) (lf 8043744270026546003992) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 990896930777956364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 1099008064269221996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14563877013) (lf 1135014318951071772) (lf 14563877013) (lf 14563877013)) (node (lf 55531042054213) (lf 138550143057966) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892515) (lf 122609640030244) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 882786895388934164) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 963877535123947578) (lf 1319067) (lf 1319067)) (node (lf 14832722117) (lf 6863008546213539004462) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441600868452) (lf 118759201955890) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3309867) (lf 945863679390810148) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033271307) (lf 3318163) (lf 1098993765584617528) (lf 5033271307)) (node (lf 63225878470707) (lf 113255335444496) (lf 63225878470707) (lf 63225878470707)) (node (lf 119311441748167) (lf 1117024657037197396) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 1062960569982378058) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 1597456) (lf 9003074068540780544074) (lf 46731190509587)) (node (lf 9224227823600260169882) (lf 119857237147676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305051) (lf 1004396185324437524) (lf 15101305051) (lf 15101305051)) (node (lf 141304224653501) (lf 76972793561100) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 13825761358) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 119859250413626) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 105014769303590) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8707709960891962720276) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 1080973874818842696) (lf 2214830105) (lf 2214830105)) (node (lf 1062970471896088716) (lf 8265069186607118663734) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16175194343) (lf 120952453587000) (lf 16175194343) (lf 16175194343)) (node (lf 3277113) (lf 120953259130916) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 909820588183715882) (lf 1138823)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 1974473) (lf 1080969471202066496) (lf 1974473) (lf 1974473)) (node (lf 17248952557) (lf 909834883244310596) (lf 17248952557) (lf 17248952557))) (node (node (lf 1206980094371930116) (lf 3342701) (lf 118759873118268) (lf 1206980094371930116)) (node (lf 134153036513428) (lf 109961363914776) (lf 134153036513428) (lf 134153036513428)) (node (lf 136903761928345) (lf 1004384090159480844) (lf 136903761928345) (lf 136903761928345)) (node (lf 140754200477940) (lf 122610312216668) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3691192343) (lf 927848735823216664) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 8265069172313467502620) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 990873288258060308) (lf 1843297) (lf 1843297)) (node (lf 974943) (lf 972885281047347212) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 16912769148) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 136352864600136) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642313) (lf 12818645030) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 990873288862040084) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630814725) (lf 3293515) (lf 9002902918560800620594) (lf 4630814725)) (node (lf 1400875) (lf 1008889885857349648) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 8265105225299742343240) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 3424633) (lf 9002956971651933814852) (lf 11745222791)) (node (lf 66524816023607) (lf 900803493995544600) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825607806998102042) (lf 891817738975625228) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980598971) (lf 1062972122370768988) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759301653) (lf 878301993364799516) (lf 31337759301653) (lf 31337759301653)) (node (lf 141300197728417) (lf 9298275991627431346204) (lf 141300197728417) (lf 141300197728417)) (node (lf 942187) (lf 105015977410596) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 990873288056274964) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 927848737836482614) (lf 270363) (lf 270363)) (node (lf 99740291233317385788735498) (lf 136353804124246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 990885382885965866) (lf 16040943787) (lf 16040943787)) (node (lf 3178789) (lf 108856349229092) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 107759119401016) (lf 13355901063)) (node (lf 61026049810471) (lf 16107044880) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114405) (lf 1098987168514957382) (lf 16712114405) (lf 16712114405))) (node (node (lf 10403094675) (lf 3441023) (lf 1062968272603676742) (lf 10403094675)) (node (lf 103916399648939) (lf 9298140881439586730008) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 76972794044428) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 666609714423037964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 13087653934) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115941660810297348) (lf 113261912113206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 120959097602084) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 118757188370452) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 1135014320964337722) (lf 1826977) (lf 1826977)) (node (lf 14832722061) (lf 9297978763947629002798) (lf 14832722061) (lf 14832722061)) (node (lf 16980517101) (lf 122607492726834) (lf 16980517101) (lf 16980517101)) (node (lf 3506479) (lf 1062957271447273508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10403029131) (lf 3473761) (lf 134154915053624) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 119852807913488) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 9150666042126304673878) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 118761350226002) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190509573) (lf 109964249595920) (lf 1098997070428012626) (lf 46731190509573)) (node (lf 68723570860061) (lf 138548935098396) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853149) (lf 846758100181942292) (lf 14832853149) (lf 14832853149)) (node (lf 139104664395965) (lf 118756651352076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51129505521677) (lf 14362632278) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 138550948364346) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547845) (lf 14965735462) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8117450179329202356244) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 981897981551394894) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 8265123229802647207990) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 129757338239032) (lf 16040943791) (lf 16040943791)) (node (lf 3473723) (lf 107756703383590) (lf 3473723) (lf 3473723)))))))
set_option maxRecDepth 524288 in
private def p35650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5e2a283d70ba91a9e23180d1020d08ae2b6822a845308a483d46a38d4e1c9c351454387b61f0a1bec85911b61e7a114c83720fe153c2a6854b0a8e37cc114801f004e01c41be853d0a7e150c315862d20e240d43bd905b1f8a45b4834808d01064084786803722ea1efc3b687cb0fa2091c1669005051e0a8c11e805520ca0e841c8848108fe0aea8b6c2290ef645b482d477b86aa1dec8b7517f800e20628b7c8370b010df61be877b20f94596380831a8ef7159441b907f045215f482d916f22ca20843bd87c71f8a08648bf822a86fb0df47e25165868a0d7401c8f0d00fe45923bbc54d0a8e0e941c7437d8b9208a441b858122da0df21ebc897118e221a1bed069200a08a40418f0d006e023481085ab0b9220dc2c08219003e15942a685470b0e446c3df876d110e15141a3906507420f141c74229906e41fc2b2854f0a9a0df47e28219230e416c2be804520fa00c48c58f5f0076463c802858704521efc3e2876d0eee221c45a918d20f20f5c1a485a90a89463e315862d20e203b481a518d8daa1184329518ba00a20dc83f837d1f8a153c2a6918720b6011401880e1206a086431685650afa41f411387bf0eda038c838918b08a641e4443834b0b0e15142d483d787ae41a2113c219044d08b610c80370459462e3e28777116a194c36a83e320f146262d485d0a30f3f1401f8345043220dc83f8565230e010c7af918922c1461e7e2803f04320df441b907f0aca153c2a68031230e4626410877b0f8e08aa8c3c34522c20d847af845701c641c28c2c5ab0ba14506108815a904b082c0ad437d86fa3f1401b8f0d22fe41f48a0882520a145fe2be8fc5007e416a8a0d17f20420df402d90650b0a401402680211f8a16ac001821b106e41fc2b2854f0a96089c3df876d0f961f443f0823d048e450415182cd051e40d28bfd005043615947e2917f044d460e0528193033e07ca8c0c35d1133175440e83db917622621bec37d07b63f12412c05900ae00546f98df5104945f60d280a4904b02940d2819903e50f6e802821b22f908a610d856504510df6010804d00b641941be905b0afa41f43df876d110e1f443e59005043616141a3883720fe15942a7854b047a0a8c8bf90210b5615143169035051e0b34123807500f63c341ed906886fb1f1c3bd88210f7e1db44128585068e20dc83f85650a9a152c1cb837d06be11a422b844b20e145fe2a4854f00b641942c290050f7e1db43e5804d043608ec12d8254906f15942bf8fc520b60d1401f883722fe1f1c3bd882106b945fe7e2857f20b600fc8ba517d8aca08aa41bd17d1f8a15fc82d803f043215ec83e85650a9a151c1ca839720ca016c1c7840320d216a441b822aa2fb3f142bf905b007e0d142b2917d06ba45be1ca916ea2fb3f142bf905b007e15948bdc8210ef645e63e3911a906f1f1c3bd88211f8a15fc82d803f068a159441b8f5f06ba15fc82d907b0a9e15342a38df31bea0e541cb906500b60e3c021840b00621f3c0a9806e906f1f1c3bd88210f7e1db441b8fc50afe416c01f834520f615942a6854722f241a41b0835d08be0e541cb907920ca016c1c783f9077601dc1f58f0ca2f315fc82d917908be0f4483c51799f8a15fc82d803f068a41ec2b2854d0a8e0d7c1ca839720ca100c02d838ea2eb159488d51738d0204e415c516fa2e645bc8345173a2f215948b988210ef61f1c8ba51799be637d401c803d1e1a3d7c8b3c07f22cd45ce1a285650a8e01c4015801f22e641fc2bd907d20f63f142d4839720ca0e3c1fc83bb106e1db48bbc7bf223545ce1a2856506c2115c83891730056152c013844d095a0d142b2854700e2007c1c783f9077220dc3b687bf22eb446c7e2516fa2de45ce832839720f545be2a3802b003e45ba8b8c837118e2062114c2291f8945be201838ea2db15f483e85a9069215fc83f85650a9601c4015802707c641e436a914f112e1db441b83bd095a12bc2269070a2d7060c04e5169906e231c3df5167803e005c03e916300dd45961a291611ebe009c00b8df31bea0d641ae845d007241e478681ad00fa045c8b1c153029a07ca8b0c575007a118c1b0515f88b6034c083515d8aee08b28adc1fd03aa149c3da88db10f1456606588cd119e1e328abc10722ab1f143ccc8a10f31454e04e9151906e231c3c048c38d2a175e3d388831185174e04080a48a6f175c29b85d2a29f16a42ea51478d8e0bc23e7c0df01ba07ca000c587000216948a387ca8e1b1474302840e8e171c2c392870c8eff1dfc3e7482b90ee20aa8a6c7230c2a23648a5c8db114545264638836800f1db44124001800e00042c3823aa283001c0029140a28f231c4485145918e1f428a1c6d50ba9224e09781f28ff31dfc3fc48518eee21423b8c77111254506167862d04fd1f963bb87e4904f1dc4413513f907622ec427513d869a0d9a89dc5d5106e231c44b51398e8a18523e6c8c90f9920fe3bd883ea26f231c3e547f38f96231c3f951358fc61f4e45d87d2a2670334898c87f225f22ac3c84137826604dc018512d826a04c4018412b825604a4018512b8d7a05b42695129815a032a893c7fb11b6232a19bc31f066d449682d845120e10e4e1c884110725448e0ec81e1037144863958729069e0d44207511f83b6078c0dc511d88ba114483b511b843208a288cc2090669) (ReplayFast.packedGroup 6 0xde2159c323056508f610d823c8473086c11c423b843608ea11bc21b046d098e192826287770d241dd427f843e09fa13dc21f04f5205e18f9118866b0c7c19a4333863e0cca1c9c34f07250d761a2835c86b30d141ac4361868a0d8221ec34b08790dee1a3837a86ff0d1c1bf4439869610e2220c34b088110ee1a5843a8973144425c44bd8a2212f21ffc51507fd12de28884b68f6f205c3db4815902e2052401c81710051fc640b87f08f53205c3d44795902e1e520eac88303a91ec644187b09097220c4254835910621aa3c9c8830f25202644188348f4f220c3d340139012004a3e4c8090f911e2640487888fd320243f4477990ee1de23c3c8770f0d214e43b8852915322ac454484991562122419c8ab1065215e460885690bb230442e4831918220c245ac8cf1199219e46788668ffb233c3fe488b91b6222a3bec8db0ef9219646d886490b3236c42c484391b6210a3fdc8db0ff51fae46d87ea9143228445a4873914221ca402c8a110091fde45087f690e322ec438483b917620ea3c1c8bb0f051fd646487f4910f231c443476b918e1daa426c8c710991c8e470872291b32394391489591ba1c8a447c8e30e45223646f87229117236439145b3912a16ca2a2c88b0a8922264448544910f221c2a247bd911e15123ddc88d0a8907563dd81d48f731ee40ea47b78f7a07523dac7b703a91df63da81d480271df400947798ef2004a3bac77500251dce3b980128edf1dbc009476b8ed6004a16dc32105b50b7619082dc897f144425f44bb8a2212ea237c51308dd11ce289847288e3144c23844758a2611d2200c51508010ee61a483b8877b0d241de43b786920eda21fc34b087d48d628785268a47143c29145258a1e1492911c22124454876104921ca3ff0ca48ff4367869a0d9a8e7c327239d477639891dca367146c8d951d5865247528f1c35323c514a610385288ef71d543bd51af8b6246ba8c5c645231545861a29160a46715cc116477780b61dda3b6c3210ed9451e1949146a25714048954269865a09a2207c51d081d0946110825084ab088412a42538442094a267c519099d0f361a883cc856f0cac15b42bb86560aea223c353088d0bde19482f685e30ca417842ef86520bba12bc22104ad113e1a9844e88930d4c2244391869e0e42246c51b0919122e28d848a8913146c24442b586560ad215cc32b05710a3e111828e84b3088412c438f869e0e3a1c5c34f07150e361a7838c889b0d4c22644858a361212243c51b090d0d0619383408a67145c29944d78a32135a269c51909a5134628c84d089ab146426a51db86a6476a8e1c221238545ce1959172a46303448c7c27d231e041a917c147245b21f43d1c8c10f45484e9099014a45700f41af4861910621823f6c8c10fd948a6328922786be208445b522581a2469a911c265010a09522eec79b116d17662ec85dd0ac5488605f80bb00610d7e1a2835ea43f0cac33b812d0571487628787550a4d486e3aa84e901f647cc8b7920ea4330bec9085217a42e116c22b8f7ca42f3e3c23190b6a42b1af4280870688970d4c2255213a01e118c7a3521189d2480a907c1fb05f648360af818aa417116c85c52098e9a144c900842910ca219c46d88cf10f2216c29381c108e5481e3a684e923e648160fe888503161ece40b87b2a40708248f6520182ca1adc21484baa3ff1afc17851d3a3a63f5c79b84551fb514ae287852a86cf01141b351fd8a36145c25050099e8e40240c08efea3f717dc2fa8562a3f30cac09682b4a3ef143c3a685270d1e47d643e88bf918222fa8f9c50f03fa13a429351f19f46432c22c9102a3df1c9c3978702a34f0d1401e8105234e0d7a225c64501da112a8f6c50f0eaa149c3e88336a3d7058421484b8a3d32e3c17d8b7ca3cf011c2e951e58a2e126c109875b0a650bce19482f28fb316ac03a8545048a223c40487d8a3c7038c22651e18a36145c25251df851e00c4124817305e9477639485b50e11476e28c851b088d09f610f827ca3b32efc2148bc6a3af0d4c071844aa3ab1afc17951d3a3a23cec2288f3ea3a3117c22c8feaa39f1d741a051cd86a6112a8a5c32704220c541a047dba2961f6a8e5c0ad04c547262c6862f055a151411e877f111d0bd619482f4a38f0ca435f82f4a38b05ac0dc51c38b8a023412b51c18ad616928dfc6030bfe158a1adc34506b546f610e8075048d46ee20283cca37345143c051b78e5e1c9435251b58e8a1b828d9c12f091146c601c91aca35f087403d8246a35b15c41b0482190ee20828d5c0d30076116c8ae915502091e6e43b879aa3530d140c191610d4e469e411879d90121e728d2c5490a961b2a8d1c3270ece08541a051a18a26210c42488db11561e2c42f80c9038211d28cfc75d0e114676103919b815a466643f879191561e4406551978bd60c940568260a32b1d2419a45298a1e1d4429451938ade1b5c2ea51918ae616ac10e8075045a09148a287bea31f1f843cb518d80f609123f0c8c70fc1462e076844e85630c8c158477b863e1dea8c3c51b026e00c40b381f2a2eb236c3ed516f90f61eb646787aca2db1d4428785e90802185481ad14b10851ae635d86b90ac5220635e85010e1120de2f586148fa3204c3e5c88311011dee10483388edb1adc0b282da837b0ca436385f50e7d06ee0dd81d70379)) (q (ReplayFast.packedGroup 6 0xc9c5c253ab8b564eac6bb53b7844a4e969d28098a76b000c0028247226a09fa615d2330f860f6c2b985d097e330ac1608bf0a7030ca41938b6d27024ece194832d27454ec65c782bd16d14ebe194832d2565177608285dd0ca14eb603a809ca7570ca419685a70b5209640468d8ca7530b3c9d3c5ab23794e963c187c2a747020412853a18afe0d9a9cfc03b273b04149cdd15522354e66396873b272f1a7c9c686a4a72b0e5c2c291c0a7270cb41938272a72311dc8eb538f87c6366a9c6c57f27170eb41b35389872a0e9c8e085851b114e1e021857f270b0eb489e5383a236194445087c4a7030b3c6bb537f8c5a19429bec63923c54dee19086af11154de63a99281840a4a0231fc6430c7d4dde35786e285170a2c077863905394dd601d8224a6e7084c09785330e4e122a963c0b9258d4dc6057885f10b2212443c84010e264b429b7c203028e1e8c43e852aa6db05dc36484d2a6371d1c98d536b8ec21a829b4c76126c5497692e8338a6cf057c35782daa6cb1d1c26e9234a6c7083c29953618eaa4b42970c20725c14d7e090866908e54d763e487bca6b709d4323829ea6b344b4018828305714d5e2f486128f5f22a43d7534785824d1a159c2c1023e19ac1595355830a061c7735353a6a22f2426f8afea6a313742758af6a69f04e42464a9589ba2a529a6c20302914d2e3348690a693047c0908b62a68f047c950534581d6039c0f95343837247140b48256a683010c08b533f954613a454552a18e9a080c950533d89ca0ef299dc16b061a06ca99cc32902d607ca99bc49b22794cd60b683c709a94cce10691cea62f049c98b533181024cba97dd2fb06b94cbe2dd8254a38f0c448e352578412495a996c16b23a94b4e44592d2a65744c406452d7a5ae032294cc2072532032a994c04101494c9e2e18256a30707f48c1530ba616062a992c04300dd4c8e09882b4a643212443f531f8272122a98ec12f09154c6e91a9201a4021b82904c74724114c661a9835109a14c5e33782b0a62b0f240ba84d4a54f4a9c4235313824e19bc8d65311a47a032a987c6af0d5a3032986c7b303194c2e3d88800a6131e8c3da53078f661b82982c04701494c0e13a82b8a603058425d52ff8f12208a97ec7790fad4bee2d292f98ee2206a97bc7350e114a469488338a5eb010c8dd8030a5e7480491a52f18f46203c19c52ef8b260e42938c6bd24e1052e0fe80fb029647ca976c12d02b54bae0b684fb037149fe12a82510b8a49fa974c85d10f94b9e433887a896f10a425b52e5866e0634971c7b110254b8605780c88eeb4a741af411b823a046c13e87e50ee94ad60af92b4a5bf059c0b48030a56b0bfc95a52dd823e052296dc16d0371485690a81b725b318e48eb52d7a25e1ee2422c86710894b5642192d39146184a8e3c16b238d4b46103852a829748b40a552cf8e4e1cbc38452cd8eb61afc38452cb8e920bf494052c98cf21cfa963c5f307fd18fe31f873e84c317cc13052c5841a4712961c5a525831dc43e052bf8d8e0bd295ec6bd09f21c2295dc76b22ed49de18092768be307e48c182ff0be14ae63a39234a5170c0494552b782be4ad635782dca56716ec12952b18afe44f2449c51b11254abe3a483370dc64ab645a880c906720cc43f52ab821e042401852a99096223a953c85d08e94a960b69270a49b493430952a3840e4a86295922d02914a7e3d1878ea53b1f24411529b819a4a66898852aa52f465c8ba878aa52b084c2995293866a4a469258148a51f44b415d528d81721002945c1fb09d647b2944c6c909ad4a1e07d8146a50b0dac336c66f024e11d22f8c6af02be0c84275874703fa143c43c887b0ff61eb445a82dd05b6062c0c686e30dc245f403a85ab0c5a03442e88897228a1f84443824504fa19b42f8888aa50704b415c52558bd24952940c33724ba032293fc17709a91ece3d988d6a4c345d43fd926104c148e60c6923901910a3614682b4a4fb04b415d527b8782134293cc121029149de3a48336a4eb05b426a52738d5a12f2938c3c109a949be2b9926da46649ae2a185d4a4d30f04933c1770d92135230bc0fb0315184630b87130c2149960fd92638ea60cda930c71905b9497e065925d8f26204a92dc2090eaa0cdc92cc8130f9614aa92bc755066d495605783fea4a717a4928c36b0801493e40a88aea49b48fc295524b8f4e204a924c36b0c2a40d4200524786d60e72922c1610d5a490e21484baa48348d491fc7cb115946a68d480caa47b210c3c5523b819646a430a5239a25e1eba91bc851103d48a635684baa41348d43719201916a21ea8f5d1990a51477e1ae91cb90421eea8e4c88b10f146ee02b805903e544ce8998528a35b075444751ab8192184c8d4c795115d46562ba9228a31b02bc06551838e8e13ac91a5181900622128bec6e10ade1b8a8aec22323bd456e02391828fb308743ec514386a246ea88cc50f22b523961a2918091c719a490448e18436472246fc51123d5149e3a6852691bb15bc8a148db8a224802467c3252395233618f9194919308648d548c7868a46b2460c03d235122ee2d8918c915700ec8ae48838aee446a115c219045521de020917c8d4f00f43534279843e09e2112c21904490ce618f833884c30c941304247843a091a122c21d04890efe1a483be90d708148944379868e) (q (ReplayFast.packedGroup 6 0xa3c1ca813d28230064010806ea81f00fc11587c710424f04a07836108be0fac742540f8f8e2084a06c45906c150261138cb9065a0c9c3e387c10f361dc4a04860904e550269e08e230162161c194832b0b4616841ca94091c7e0a5431d8d01051e00ec013802101a60104037813d020205ec994540b86520cb42dd93aaa8131a346f354078b562372a02c077095e0ef2a01c5d128034b8c44f4e6f89ca453a6e1c5ab0b52370c9618e6ea7ff32ac9618cc4a7fb16142d153fb8f0e4eb29fcc6392399329e36d8ca6a7ef0af452653f5a2364a7694e835ca7e718e42b153f18ab209629f7c0d306520cac9e0828f0c763a529f6c0d101a634ec9e08d52a7d701d403b8dad258638729f4c2c127cf0b0c5ad53e5a7ca15b42b58d42a7cb38cc2bc8d64a7c706bc18d53e185424f7414d53df8ee216829eec32906564f6e070828ea7b3010c0ab93d7875e01ba9eac5d7028d4f4e0ab81ad022d4f4622c846308be354c6b88d5f0c724f3e2bd86fb0cc548962319224a79b00fc88d87c10ee24e529e1c2931c014eae0408258a67b01d404c52c386520cb46d1c5c5011a09626cfc7c90455366e44387bf044d365e96085a29b1b16ac4434d838b620eea699c56d258608aa51bca37057e28e2678cdf31d5e1a347504ca78ae6446c2a1914e816333c46c180b11b3634cc6cb8ca7006e367c3df87c70f8645243c383db07ca0f3c6d18d8d0ae64eac8a78077267a02726cfcd331b2e329c6788d8324660f946d14d9799e20f9c6c14d93865a0c9c311827299e334cc01f85790162366c9e184511b2e364c88d87c710420d746788d9ea78734cc9c7c03f0af245ee8bd8360a5c71f2488d4da78ba2227c4f1c7c9044d02c626c89e3016234cc1f183e907d60f446c18da3194e36342bc803f275648cc03b87bf0f8e1f0c8a4878707b60ef404e85d502c207ec180927725c6062a6c4c0771b031f1c3c3809c9af31dd488d4d778b0a0de2678c9e319e20e5c6c493910aa64f324f1c9e31aee369c2318d8308c24e3a6bbc9e3278634cc01d8d791aee366c22f8d831b021f1c3cd810103060f9c6534d779aee365c4f185470aca15fc6cf8d8308b2364c9e68d810f8e2084699803b06b94f361ca83971b124f1623b938980b60e426bbcd971b021f043b887bf2292278c0788329065a0f8c6c184591b2618e49e082990dfe198c6cf8685272a362423b8447239a12b42608027004236349c483910aa209646bb93bd80f616c41de4d7d80ee02726bcc9e301e235f46cb938d1b06117c22c8d9b1b2635e49e082989af30a4c6bc8d9701620b0c15e813d278634cc1958d810f7e1f043f087711b3e4f142b6853d0c6616946c9839516d2197c9c58d83272a362423b93bb8a5a128a4f1d3c31a6600ec058832b1b021f1c3e2879b114204144f193bb1b4e35f415e82c31b2e2fe432f93bca78b02c41498d7d1af20af413e53bb81624eec32882c31af94ef64f18d33007636043e3882127160d846c149e39a66278c6cd85790ae6360c1f78da2a7731c04648c1b10635278e699803b1922369c2bb911b1922369c9dd8d330aee4f0c01d87c70f8a1e6c45089e29b034dd46994c919a6600ec5818d830af245e4699857900762c464108360960715fc1d58366816334cc6cf856d192200ec88d87c710422c0c6d380b106c22c42058cc911606369c0588d9b08be2c465888d82960702c46cd8d331b3e15b4648803b22361f1445087c70f364f0c9dd846113c7041c32986cd13c502c658193cf0162369c6488463277102c60588d8116064e660d88329064e4e0637f831a96072c0c6c18d331b3e15b4648803b22361f1c3cd93c32702041c9cc8d9b08c22c446d3539996064f129c0cb031b06329c6488183271d2c462bf8367075a365a581cca71a66367c2b68c910076446c3e387870f860f6c0588d81162235dc194832716da0cb45a282431606368c4109161275a369c0bd86fd06352c0e19483270baa2c0c9d64b11816236046998d9f0ada324401d911b0f860f6c3e3878706520cb419393af04a609446d185a700e202742ea8b0382f64ef2058cc9101e207740f2832705f202c465381b303022bb2058c0b1270235e2058c329064e4f046c98b0301622db2581cd331b3e35f49e08d9305f215b4648803b22361f1c3cd93c301e207740f2832b064e329c0d981811606040408382c108b22c449cc8d82816334cc6cf856d192200ec88d87c70f364f0c058810708b211546c183f11b3502c69e68da71a66367c2b68c910076446c3e3818505fe366c0588459279f0fc46c153cd85f234cc6cf856d192200ec88d87c511421f1c3cd80f106520c9c32393bb053e4f046c9915f08b6194c9e5c2ff16d932466488cf0a78f1f14450864e992335f46488d9706560c9c0ab93c705822d6a9e3c32715393246648872d0e761a946be8d331b3e15b411387c50fee0b2c09e87c10ee24e640218d8327124e546c4805b00dd32461938b8e93c705ec1948327030a4f1a058c79b278634cc01d821919220ca418e832b065a0c9c082810703ee308c6028be317da278c32e815f023e308415987ef03aa02d40588778a79318e433153c7863636029e2c3e31b054eee31693bb1af14f0e06980d11b2635e49e0c32906564efe0768645051d4ef6366831aa7770ca419586270c560a3c0768d92a773) (ReplayFast.packedGroup 6 0x1efa2e7c8b30483372c05882a51bcd06c65f381ad116602c401f8579036232bc64d80d1048232ac65982a522361efc89b87e104fa14f43138633047a332c0268055197e3344194832d074e11dc1c891cd0aa2009c12c4241a71e03442bc803f08b2117c2318ccb19ae33446738639196602c4152911b0f7e44dc3f0914904fa09e429f853d047208f4120804d00aa32fc1d38477071a111c1fc84ad09820efc66241b186520c9c9c781b119f2117c2318ddb1922378a0d8d38f19ba06c42e7845f1a45341e935911a8b9f4e3c66e81b11a463ad423193991da106c66a68d071a3a06c467e80b10b0e15e401f82a522361efc89b87e1047a002c13e862d0b9d341e05885870af200fc196832708a2344468b8cfd054a446c3df9137047a013402a8d071c9f0e9c23b838d1abf10541394d4d8af200fc068845f08c6446c3df87c7226e1e6c2e7817b0362040474d813d0162161c6fc82a5047a010402680551c9e0e9c03745cf816215e401f911b0f860f6c17c832906560c9c18d86cd1a9a1bfc37e8df91d760a942d585cf16b22d6c574860d05ae07ec9724d4d864e0ca418d86cd1d861c045ed8ed699bb4ecc194832719ea117c2318dbd1b9232460d89380991f15e4a0c4bfba736041a5f4c0db17d12fce2bc941697d318cc21f4be791660a625bfc2a505912c1e36685d4956320544624aaf9142226a3f4c27f0fd21ef245bc74f0d22231440a833891631d3c19c47f986022dfa0d6c8b31a8606b469e47e399ba041a03cc21b00f2013c00941ad994222c43f181ad06520c9c3fc8ceb08be503a3fcc329064e06ac18d47e39a7602c41528329065634fc9d98d39059e2d620d6c7e31a7602c4152832906560c9c3fc8d3f05320a6c45b865d1aa62fa45f9845105f6357c0d68b06916f34fc69d832906560a6414d865d17d22ac4167940b1a711fe636688b71aa60c643fc8297155d1fe63f18d3b01620a946b8829d0aea18b4327804701c622e408b87f9027a0b2245bc45708a235c437f8d5e8fc71a1455788b71a7602c415287e31ae211741f58d5e96030ca4193831a8fc735ac5588d530c66036c228827d1abe1f8c0d683db17ce0a5c69f8b01059e34e474a8beb8a922f962ac866296030ca4195832717ca2fac1808b0097cf15c436693b31a722f6e2d585d4956335ac39a872d03ca038c31c844d07d6357c26a92c31a722ac414b870895630ca419582971a7e1b6c1678bea955f33ac231845f1ae2357c55786ff05312abe194832719220a6245bc6851a762ac445b93d119d522de69d8329064e22dc6b8845d1abe06b48b2829a916f02c415288b71aa61144a0448b78af6502c69c8329065618e433186fd1a7e0b3c6ac8157155d22c669d80b1054a328445885390ae215d46b588b71ae12ac605882a506560c9c9f348b7a81634e41948327116e0b3c69f86fd06360a5c0bd8ceb01a200f48c748b786520cac5f348b19a7602c41528ca106520cac19388b719d62ac409e8bed17ce0b0c5fc88b1052e197469f82fd17f522c669d80b1054a011c6b8829b0c5a19440d588b1022e1f84067827c956302c41528c8f1562035c06a831d06560cb41938bdb17da299c056820525ad2ac667580b1054a0ca4195832d064e2ac46b8862d04fa1f84458865317b6299c5f68be7015a08149654ab186520cac1938bed15622f9c14b81111a7e0bec58248b79a76034401e88b7020a33763cc881f06c122de01e80b1054a328402088b70162013402d8d490b1e35941cb835f047a1dfe3bf8822916f30141d78d5891674f0466e8e5d1a8632846a988b31ae20a541498ceb27de11646c98ceb1a7e4ecc69c8d6b0b5622da602c13d00dd22de01e8329064e0d84411881d0f3a0f6c08385d506020bfc60248b399ba350c72e8ca111664f74675803d06520cac14780cf2782354c22b862b25c619448b088230f3a04149e98d3c91674f046a984570c56156474a8d39116635ac45b83f507c2357c6a6807b0b6212bc21f913f077922de4598d6b2782354c22b862b000a4fb467582911a7e22dc40f88a10ca61b64a04c3f51abd22de6a9845706c122ce2ac8e951a7216ac9e08d5308ae18ac45b8ceb052234fc36b865311660f6c8c948b7a782354c22b862b281222dc32986cd06520c9c36b86d51a7e503e6488d5ea5c7502445b4e8ba26e08ea72eccdd1a8615ac6b24cdda7ca4b8c66e8e5d1a463a2c01f940e9d174f04745845901a600fc194832b1da218ec14780190042446c3e3879b104204141af813d072a01baa0cc8230f92505e01f911aa81f446c3e39409904245829f7c0cf27dd4f4e195832727570b041618beca5c739747194cdd9cba337471942318462090c4434e85a5c622e266eccdd01c20a549e08e851da200fc58888829d2b0ca419693aa9d0b011c7428e9508a23abc9e98ec29d0b011c22b845d1cfe4f4c742517b807e45ea72ed3c10162086c2c39409068a00fca07829527ba189c11587bf0f8e1f143e08887104222843b8835d072e364c72e94170d1a33c4a0a8deca82f02c42c385a106c2193c22b85cb1d1d397672e8eaf282b016c9ec54138d1a1942a07d4092782503c6888c9b282611441f58d1ca82700fc1158b1196221f1aa07d409007e08ac3e3882122c200fc11587c710421e6c9e083290656503c6658ce701a6116431d835f020a)))) (q (q (ReplayFast.packedGroup 6 0x1c149da85d51d1a225c44e914910420ef421488c687df0f8c4608e8d07de3b5405b85c9124239cc399872b0a323ae43818453095e2b6636a8c6e9183146c28c844923b600642a5846b875644f21f7c57f27163a9206cc51b0a3a0fba05bc0b719c20fb476640b79d9a248473980b701b20fa475c93b51d1a040c69381571d490fbe02d83a10719040e04881df03ce14640788183036a12bc22a8b2481b33b3476a80d91d72040c9c08e8d0c5602dc28b851907de38dc01c857508ae0d8440f88a10ca61b3456c41039daa349c01a8ae31d1a040c3cc881f22c211aa081c0d3118200d428b851902063b440bd8e130e02142a571c8c10a36146422480cf07de041471b8799103e4582460c46308d70fbc71b40d99d9a036401c83e51c6d036676a88c107ca2ae476a8e3708ba15d41b08819109a45244908e7300ee18ac2579405077210fc2d780d9124239cc2578ed51c6e11744728c990e56145c28d873908d63a9434f84a088d7145c28c8c690a1a107c6358a7f0ea2081c057846b22d9230669388c11c6e15f457148c188c2060c46091611bbe208c55b879d1d1a034c0814ae3816e07b40ef938b02b52b6e2ac844e9243146c28c89211d1a147456d83cd004e112256fcd2310452b6e4908e8d0ab2476a490c92107aa338256bc5170a322cb463784df18e924861e98d6912420f4456b4ad98222142a56bce131d9a0244399872b03be079c75c870903721b6c0c38afe924300dc1e98ecd0ae62b546e28075124205ec89d809c95ab146428e8acf811a17141e6492187a63b3456d834b0a2e1464567845108ae248475c4acfa362208c548c7c92465248676a86ff0a1511b6366850a88d711b423583fd07f646b21bac01f014902de75285170a36128c1ba8e73016e0e8c72b437587a22a4205bc8e5016e3a3456a8e37159e338428b851b1d4a128c1ca8a9106ea0fa4766437580ee00e41a585710b520d7440c882122920eec1de8375085210d449087ba95ab0f8c54840b7816e2b3c67040b78a32476c28d84492702349c31c8ed5019e152c28b8a91016e1b34285817b1d4a00d40808799103e45849c58e36959f0fac5484ab9a7023a3205bca91159e349c55c8ecd07a20fac1f18e7319c238dc01a857127ce0d8440e83db229d02ce05980b70ed52b3e472851927023a345678adf08522b52567cad90cba1cac28b851b0e721a7c56b4ab987d22a4236fd2ad0dbd2a3e28b8519151d2ade28d851919852a46395873915221a7c56c4a919d72145c28c8ab715722a445678add09d62b7a567c4df09ca2b8a55cc5170a362ae2547cacf15a2137c5474ab79d721ccc39585170a36077c0f38c611c260d040db829505e62adc55cc65d15ad2ade28c8b2f15722adc17e8ade98c3145c28c8319165e2b7456f84e7159d2cbe28b8b2f15c613845684b2f89ba136c56a4ad98a2e146c56bc4a51d49098605c8260947b177c21248e58a2e146c28c940911ca3ae451e8ad718f62b649c08e8d095e11447398adb879e38da56cc1ed03be349c0ad846108be3b549c68e3695af3ae4399872b0a36146463084db09d2319c5978ad707ce0fb471b870927ce06ac6934ad78a363ae426d851909d22cbc0ef81e7158b04440da4a3d8a2e146c28c8ad709b62b62472c5170a36136475288e50946107c28d851715b214745628adb0bd24f4c51e48e587c638dca0493e71a4e4e0474684571daa3a9428b851907a20fac1f48e7319c23b342d480390ae20444a07850b23fa1b341ca88e4a81f145c28c81110cba142aa05c3a7269d502628d8bae98fb07f49e8923498c3146c28c84dd09ce3182633c51b0a32319c26d8c7ca7cf118c22c8ed5276a3a329e9c7510a524f4691f86148ee71e0c3b953b9872a10929c0c51b0a324e6a652d381194a33829dac63923b54e6e0718448a7331a142524cc386a6462a652ccc30ad60d7441187c9223632929c0c03f1949330e28d851d072a0e5c661934f80b60e32372c7470dc94be63ad850726c54b96090874f05864a42971c4dd16494b2e364817705e918c631886af04fd2a5628784e70c9a149c8fa869095270c3c8ea4a9195222a5454952c18ebe1a92935c5310849463e97c85a2a2f34d148e6516580aa08ea8abc53f087d44ee3c39178a22b0b7c8e14ed7a2ae48ca3f3c8530fcd3b460c0915e9d871af42674ebb8b760c3c12b4eb583022fea74ad2c1223539761fc83ba9c9f01dc04c4de38956376c3af873e9bb712ac33a84a299af0b3414743bb80ee16a41dd47cd99ae446a3b7c7cd0edd353629691149a471e740824d1d8e5e1c9c33087049a231a049a74cbf80ee16a489d83ba97cf036c13f8be722351f963f28539044e1efc8a287e1197d1f9613d93b50fca1f141124cf98a72446a665cccb195d337691b83609997332c14b8cb499af1f343e04ccb807e15e488d87bf228a1f8466b93ff229244dc0588cb3054a33e413e853f0a7a189c319823d1996002466e4cf98162003c00580db047a332c29d863919bb478c25683bc99af02c41678cbf054a32ca662c6390982478a65fc27b04f214fc007824699571d3c19a8ab10d21326e1948327277106c60d688b30362372c680803b01a238a42e78c9b0f7e4f9488d4c9b81620cb419391370fc209f429e8633047a388c02680551c9e385a648c5770c5a446c13e8be78fc2) (ReplayFast.packedGroup 6 0x15043e3882106c211449c08db88a8300dc343443787a600421d9c07106f601dc03a8db684f71f8413d40b3a2920eea008c01101660ecc2a080b70ace10dc2d680770b52168c34588c1924235722d1c5170a321f1c3e187870b451a2e05b8541086e1a1e2b3911a8b5b248473445a387b602742ea846d82f611b22a0d3811d2602dc6ff8541052a35bc6f088e501b618cc3df87e104fa0a946d245419bfe4e0474980b70e56145c39c85191db61a7c2b4862b0d1a35bc47287c51142193c366850b02224784755443787c600dc21b45218b0e168a21bc0391a8d0ece1f4801086f716ec12b437784121d5419c87d1243902ce0088d0f01660f8c6828039016e15ac1cb835d07d234b403b881d07b6145c28c837702f6142c366914e86ef341401c80b70ad60e5c460835c82ff146c28e8395269d02ce6858c991a35014e9548400802302dc05984371a42343c0088d1b00a6326468540539a623484682845d0ad200e41b08819229201dc04881df03ce06d402983bd0b5e16b42a083b90692146c28c839707fa0dec0bf83af187905fe1cb845d0ad200e41b0881906ee05fc3b5437b9a4202440ef81e7036a2ae20bfc12318c211742b4803906c2206c3b8881f10e6323428d850d0a3234541a9918b19f6035c0bf8669238105fe239886310ba1edc446817f0a4213c2029cc6108ba15a401c8361103e228440c80070692323428d850d0a3212bc2598d1506a6462c67d821f0c5a4dfc343868b110e16b41d9888f10c2319c2378473072e014c1bd4c678a2e146c28e8c5509be2c6a630c58719e5004669880b70022346a571cc6118e6137c59540118ad22b8c68a862b08a60ea46338d0b0b0a0042633c51b0a3a0e2c2c1801180220f942d48d2c95c7146c28c91db0892152c56cc019270910de21b80b315c6319c9c08a0d1d661ccc39585191d06114c25783e50e062b647554c67941a39a2571c437016602dc571938118ce0d142b5803918da349c7318e7d08a218ac1b088191ad2221c10c8d509ad3161c6c84d27807202dc2b58d2700721144a02917106c1349e05b856b2702145c28d8e9908ba055c64c83611c92206c3b883af095231be342939498db10dc0598ae318ce00e405b856b270231bc74c845d06c2207c45093811d3214fc6364d23a6120512637c4370166319c01c80b70ad611441b08c6f1aea208c3e4803904553386057929898df14fc059843715c6319c2288039016e15ac1b0881f114231b632881570a2e146c9cc4c67816e38847218c670d1a37aa008c4af0692501441e883f10a21eec008843e98cf390c9c08e2708a612bc39587390d3e3182571cae31c59318628c8c6c95c702cc21b80b70ad600e4571836110461f241158d5c95c711747594a0d8e561ce41d485b38d3e47f2059c0b715c611ac059843792423a7a059c0b300ee10dc50685b308a238b4490c5170a36055c1d784a28b674ed428b851b1c4e15ac01c89210b65283603b93b50a2e146c25784e31c4e15ac01c85b3813a3a0c3c4882306ba0e540ab84a2886f02441fb80b300ee4ed421b84af1c4e15ac01c836110461e2404e817b030e139470586fd15ad12c62dd85e2886f02441fb857b016601dc9da84b11c4e15ac01c83611032207c8a48873077a169c21b84f50d9a21a2258c09103be079c28c84b1052e06e47028187164912c628c80910166077c0f3856b00720d8440c9149280a10dc6378b24886f02cc2d685170a3231a404883f70b9205ec0bf84eb15ae177c63584358ea249321ffd23f0c2502ce9da8e631cda38842b5803908a20d8440c884d18c202cc5f482951ba502ce73693b51cc6114473c80390ad60d8440c834b0a2e146c28e84b118ce318c6268a0d086a10dc0598e691932391c2c28377110e1dac2f6807507fe212c2d94c998a361474a054c679cda02440ef81e709ba137c6338b2d18df0a5c0dc4c678122077c0f386fd03722bca630c0910b920fda235c57f009611aa490c5170a322482571d3b50122077c0f38d211a1e06d468a8ab9895e145c28c8bb115ee24862748bc291cb15b41164899895e2fa2436c2cf235d21a631185e290074eb497f88c68c631a3c45f888c816f3a9405b86311c6d02de6b48579007e4fd405b813d0a2e146c1ca84a31d4918c605b813d0a2e146c1d484a2856747d434a40798c5a1e742ba83450d4e0344329865103ee0584318827f04fa139425d82ff023e21a443687ed10061edc1598079256d0fbe42e87b4816f248473980b70b520fbc71b88991d722ae474684af08a22b8c4728ed50c5610fc0078005077a2cbe8b888c691cb2ae474688991d72248473984af07de38dc22880b715c62fa46ef88e5052a349a571c5a9109e214441d881f077a000c46348e587de38dc44c8eb915723a3422880b7007a034c4724ab991323ae405b83ef1c6e146c28c83532316377c9c08d27007a117c06888e595be231a44cc0b7124239cc1f78e370b52239428b851907d6338403b80391132142c0bd8ab927ce349c9c08e8d0852454c1de4ab98a2e146444c850b02f60fbc71b83eb19c200e44908e7300ee02dc46388c190461e2404e489987de38dc1f58ce10072248473980b70ae216a436688c10dfe3b5455c8899118d2ae623184571572349a460c6cd07de38dc01c89211ce601dc05b85710b52172447287330e56)) (q (ReplayFast.packedGroup 6 0x50867be8f85072e3e62a0fc121281950761408a92a8370a04549941983c20ae2a09c11f1b8d503e26a84cf02e24732a06c36b0cd211d2a05c7510a55502608f8146a8031d4429153f5839e10029f3c5851a654f3601f8360a6134c240a345d78bae05229dcc6cf11154e765a282c3152d4e662c7837ea72b05dc0b7844ca70b1134244537f8292175c348537382720aea9b3c48f0d493a2e74587be901320244565365a18a0e5c86f51658b1e45929a8c11126094cf63248886a66b00dc89d933c813700dc89d809aa2d345a41de419185be0a720c7c18f037e064298bc275262d4c7e0e3818aa5ff118c9c752eb85be0c6a949c201252549ae03f926aa56f011403752ad80b21232159c74d05654aa627e8702a54b05dc17b48c38cd6230c7684ab1866a2ac434a529d9f02365c7d2529b8cd6047c8d652778e9a49c6101852a86eb00541ba526b833202928bdc01722f5491e248931c905f0dac923847510b220ba926cb9f05862e02922cbb705862e12915c2bf153147d639487370cbe1a7a419c8330a55476e10091daa3db0dac23a51e1a43a1f4440b51db8eaa496440b51c18d1a443a8d8c6b72391469e01380a485670acc295409f8cd61a5204dc09f0006026a8c7c16b05e5462e45f88a6a2f7007c037517980b60e3a8b6c62d01a209fa8abd18f06b91dfe3bf835ca2a7041c007809ca29703445fd51439486293c17f8a629b4f15cc6d34be78c662f9a76bc0371dad44ce9da9178a25707fc94d45bd8b7a450a76dc5692825332e4598cca98df136c637454180ea150276ac03d2819040e26c81029d6b00dc75a4a958e862a52768c1ff25b9249e0fe892699df15ec6774ad98ad62b62766c3af24d53ae601c83609d5715c48a74ea5840e47b274fc4e32489237e27188de8a4f143c2934cfb8af233ea09ac13505753a4e24893729d1b0bfc9b34e7989fe4cd2739c3132665398e0fd92769caf083c9754e4789fa49c271bc4ff2549384e1a291b09177087445d48ab843222aa40bc755102d37fe3ae914a9bd714648954de18af2117c8bd4ddf80ea16ac1224dd38d024c7a6e3c66b0561371691a9321080137068779107095e43ea6dcc16d09a5110e36084429b6f017c1c64da983c207640da444382da110c27f84d29b4b13fc2264d9d8b220e3a6ccc05d03e5365e22e84631f3d36562c3823a9997332c65c4d918402051a493c4df2469249649289270ac536360fd8205040228ca6c5c871109d361e2748f969aff10a42718f909af702bc92f4d798f26032a6bac5fd0ac535be05785e90801354610a87670a6534de31d86629a1f020412b4ca98e521cc43814c9f8d7e0a0418782f303c20ad2646c20d068131be46d92e70a493016103936495c30afc15e8ae097f718b413e4ad9872e48aa506c0d3273d206e01d8bfa8b6730149ce45a38356479a1f8cc9f068e30f440d8011009232a469b9381043215b46ca85b307e20a546bd8633141a361c68785a3223636943df8c8d110d283640d8d990092004465493811b2a16cc9c683f19b52115c2298d8707e236722d9c5b31a6e15b464f8a0d1b0e0e5c6878d78941b4e346cc45b39b3234dc2b68c9f1b5235fc34693cd0b66361a40dcad9193e28346c383971a1e15ac1af881b0ee235446cc91a7027a31bc8f04d69895e455ca024a0d9b324e345068d989aaf006489e4d518a36146406980d11b2a330c6bd4d0f807e34da56ccd57276a343c2b68c9f0a2e146c56c84591aa23a0a56ccd0f007615b456c8e2d223635bc3428d689adf1f043b8856d187a145c28e85a50b420e5430484249ad3145c28d8d2c9aaf2b646c38d0f0ada327c28b851b08c63acc6a8d3cd0d0a34b62528d2780da1282687cad91a1e351c2318d749a1f343c9da8d569a1f2b6422c8d4695b32b642a591db0afe0f8c6934ad987c6343c56c938d1a4f349c763845b1d11349e23084551d312b66687851b0a322b64224482b90561f1a687cd0f276a3a7c2308eb29a1f3a7c22a8e829a174ed422a938d1d0532362d385a9191a364264fcc9f1b1533de6cb911a99df1bf42f14c9f874a05fa636c03b2235319e01d8104987b161c61e8d9898c3145c28d84a28b670eb43958739271a16ca61ecc990b0e16146c54ab9810209520bfc51b0a3a4d3a024c011193e01241f68d2c8093004464f8c3d016e004464f804902fe319a024ccef043231b40248d31157202dc630856d06921eec4108cf71a0a33ee01f835c99ef00441f38c9e809333bc0088c9f016e319c0248cf38ada00fc94e822a994b00fc9fa404982fe01242bf8d04991b146428e8083079931b62d485ab1a1e2b5467b4049872a05fc68280492279319e1f38d04987b0f546874ab98a361464315862d1a2a330c67d48c1872e38b2345c20722651a1e10e85671b1916b673c84af1d25168e00883ed194a0f9465e4541830e0272008c541002233ba2a0c011118110de27284eb18d1004621b80111a5a2484755417f82fe0e5c68540118a8200dc05b856d002205ec2d140118a8200dc05b856d0022168e89d93ac802300442a085ab00ea00dc05b856d0b5a168c88d45ad8b5600dc2b685170a3a1a1c2e885d50c1216b41e78e3122361f1c41093b906b91a1e01b856d280116b628b851909ca4d445e1454180222b5421b80b719ee2b541e883cf1b82371c01b856d1b62) (q (ReplayFast.packedGroup 6 0x541639480a101460444a82815b036e07a4094812d061a542c095822104d209caa85c54d0abe0a3ca84c663053946868d09252aa0f17a4927550583c2064c0ad550392e225d401855018c760a3aa7fc5470aa2178a8c5d18b0c2953f62db85e2a9f30c4c6465259862a468a570c74b15c11ff63a787dd841249620dfc7dd22ea1ff440582dd037e498a1f8c3f1016d28362bc8459141931f63a88c7c98070d3ca7c4b0b9616300a8c5d18b0d1d238e26d88e2a9bf15e4a6f54cd8d7e5332522c1ff14890a1633d8284a8270b04a09528d8be64a32a27c67b289d26ee36189baa86f1af4a1b53738d024dca73cc6c51cf14cb6188932c8fd3087c3f4411b823e046a956c05b255936762048d9ca9f70a6437e829ca9f316442b154678406519a50eca1d144a10a450954f781120ba40748178a9eb42246528fcea9e7016c6ce54f1983a2c3426f8c1aa9bb15f41b3481d90e22072a00d40129ba3d0aa00c45708c63cea1ffc75107fe50025fec11f02422ff2920c7512482184a80fc5a90b56407aa77c5910812181aa5fd4bf1715493e9279262a9db11741b052e584024b92927d24f2871360e03d8d82a9d70b3c575524da49a2e32a74cb8515e60bec5b954e79fd63cfc22d8ff88eeb2fcc2bc803f0ee953967ab8f6708ae3d72a71c2a129920a6aa70c56d222d537e2b8856b1ff543362b685730af2433283bd4df08c6116483b54dfa0c6116c82c54dd88b23fb2a6dc62d0ca53f8631586529faf3f5c79b845b1fc1536625584a1025e1232a6bc5670ae2430aa6ac5730ace3fc28cac03d08c64652a0cc64528314ede03a93b6a9a715cc88d54d1857e0ddaa67d3b1153948ae9d8922b1555533618782f4a7ab0b049ea54c184020b0c773524da9822bea570d40b0b3e4f42559c59f0c29272e57089cb05862aca498d24d153d1fbe3f78930a9973e4422b8f7e9dcf1d4c19c4ca58af232923f7cee705861fbaa64c0e1022d361e07d8d86a4b349643bd54bfa97e2be2a63c7290e6e531632e869ea987161c69954c185f62deaa5fc2fb16f152068ff948123a950e63a98612a30319a42374c0f953e03ec5ca4b0b981e0bf41808b0a981f303c17d8b3c8dc71abc0af94390dc530068c191812569272e5708c009263272c49854af8e6e52baa5ec1e103d2023c09554bb8c9a139c98d54b980aa08f230bc4ed0c2d20be2cf8669024220baa5bc1d90a65443e248815a9a9b35348874a45840207dc52254b587d63542a59c2090a5552c645a86dca83303b4226539989f21c0a558c0f1053929ce140941905e529ae33582bf1561299602a9398948301040374a37948228dc16182c114c929065398a41057a29aa6e2c7471b8952be2049246a7fb16a41eb5065872e4ff2773c7ef057e2452614cf3d006e3b9a4f4d06520f60e5c82d49cb93d20af44e5483390660e72603c03f00763df219ac74f0669300e5878c0705fe30a255ec0e3022d2ac63a78ab0956b2ad415f8abc97e3300c5f854ab8b220e2a622c54729552b0656082c3188952b62c39010a95715243034c0d82c2057c60654a9a196444c1cb90e4a94f01fc03e81f2a94b005400b80c4a94701741c753f58cd20dac9fa84748b7f16fc12a54a1811207ca91fd23f2801527e24a931ca93b108c2fb85f90e6e5182a4dc66928e552661058111036e019c030816702d200c41118298a92f049ca475495804e045a903c2c1240d524e3469108a923046415c51b18a1e46c4493548f89be058488c4693a3161a4aa46c5bf04a54a1e02c813aa40f1d0c0fb80fb231f19349ea4dc783ee4a1a4ddc30d0512463a48dc0fb240d1fbe48d82c113751e9e6e387ef0fd61f2c3d388bd0a4e051c2308690873707fc1cd548b92ea25c42b148479096204a1cdc36b02424a3442387a3106221740a2839b08b211c2a44c36b0a564c84946548780460e3a5a4c0ad169152162a985590c0d4c7e07d8201060213b4466880f10261e8c3d8931ea7ab047c33593d486fb0df49af548386a60d3c6888980a90305cc12a547da8fa0ae2a1dc4ed287551fe1d1848ca8fb078417b547b84062a52a3cc5b50bc551de0b5830d05020bcaa3ac223056d4c7e98f8146a8e74dec35782ff28e3232c370546f8a263a7c356889590ce2252985c4ed1d1a0bfc0af930a9aeb18046ba546d85120bcaa35cafb06022f4aa34c7430c9a1a42292c4e901f61494a33d22d0289519615e8b6aa6d7195c9b5546382ee0c6aa30d179248d517e2cf809ea8bb1ca439b945b893e1a92142c285056d516639487370cae1a7aa2bcb81057a2d72a2ac353069e12129d8d3e92761514e48789110ac551464cc899d0ac526364c4898d0ac5027e15f809ea89f0a14941522f840603ec91791f28d2f02bc95346938d2e1c44349544d82da1132a25c16d0369512617e86af288f19343705445818a07caa21c1fd1489510627e84d4a847122ca118484a87f021412a543d81724a9e09392a6a8771b84a1cc7b30315476e16191daa54f0dac33792a6a86f140493a47738ee602729ead3d50d2150d63a6852aa867009c01080c4a5e70a048b946e5a5e61b92a18c12708e550be5e682c116c948169029234a85b0c1c147829ca8571ca439b869ea8531d1c2739234a54f4a9c2005427885211ca601c2c3057a300aa12c2bf17a1175e08f82c10bae027aa11c1330899) (ReplayFast.packedGroup 6 0x4f946f3822f276231fc4648181278638fa117c32b045e0c9c5ad842d0e5a1cec34f82930cba380417e8b6a845f0cac19493bf1c460d2c6a180b1116600dc9f580d304360cb419382250f7e1f1c3b5879b045e2d149f28de7057a0afc6338c7f152e2d547148181242212745a8442d9a8602c410d832906560cb4718842d1a0206c401d93eb168625a411782250f7e1dac06880d31b964efc711442d9a86173c01b93eb016238c41968329168608bc1938b6d12d2086c396832b0e7608943df876b1bce0a9415e82bf1b962a6c5be93bf052a1a847118b73092e10b45ba45cf8b9e38c6194832b16b1377631791ac9ac700d40c0809c9a430cbc9154cdb9f36431422c90fc912308041028a3e8ef317cca1e45a58cba561a10ec587054a169444891370fc208f4005827c82ff087403a876a81b3358c06c817f07ce38c20bfc579007e02dc88d87c710420d741ca839702fe394a06ccd211c6203641e78e6c81b3348471880d90ae63afa06cccdb00ee348471880370432446c3e380d91ca60d1c0088ddd0ef201541f84d2199b600dc2bc911b0f8e20841b08d211d8e4ed474484590021348623184571fc2348275fc3e51d7d3f869c08e889d0b15dc7428fe09bbb034c0688ddd156e3a22372c7470dc94386870845721a5410e069845b087f18ac21f4f51a0863d4c22b8f50a087118c22c9042ab5b05c40774e8b9d16446aad5c4eb03fa4c6a3e8d5250fa23b9aad4c4e111b54c062719300ab4f0c2c8ea55a58cea1212388c7110e1e10a423984bb2b47219c42d55a1865a180c39f559f852e056aacec29322e5566e27e9314ab1305d4ac44cff9c22380c22f8cfeab331b042dc84d4a61b4c3437043cb8d82158c1e584d4ab2f167c34755958c6e18e46dc559182ee4a242259590ab2705dcac8c6c905e5563e108834091af235c40a8336ab1b3a4422c8e3aab17153c2b08662a60f13b498386168b730d442bd85b8ab1305c401855878eae1a82461c2c111854a260bb9288ab0b14442878c68ab070c541a046c18d821b142b155818aee114c36c8fe0aaff012c89e52378aea48daabec5150a22312aabdc01b005a045aa4ac017292955e628a850f1899556e28a85112ab555de9c88553278955d622e8e9caae7060c41e957190e613c22dcc5b90ac555be4138d76aadb00e4aa9917106b955ae23b8e448c37186c39f53c5874e4f12ab4c5150a2201ec2d883beaacf18242d05565aaaa552caac55638cea1a72ab0c021022d557e288850f09fe1414620555d8086055c037555b9052001c41d88190772000c1ae55538a2a1444aa955598a22143caac523788ae0d7c91b84398a22144c31584389b171444289862b08a6556c6c58438aab7144428786d508a613baaabc5110a26115c3159557118d556636a84eeaaaf48dc21c55558a2a14442d483b69aef14542898d76aaa701dc1dc5551830613c2aa7c5110a26034c21d554d8772552e8a4886eaa93038c018554785821692aa2c63304f919e6262844d089219e498e554388a24e3a974c5a907791f9624b951a88eb502c974847484f70a9411287e50f7e14fc13d5541865619dc39f553f86321c2aa9ec6750d3d3c9678f8f25072e3cb2993c2e7264d4e0e2bb93828c7b190431e873eaa7711742318f3ea24f1d0c35792b5224e1b82a9cc6370c6a1cfaa9bc6ad09c21b72900c10d022a48826fad2010a4537ce6fa8df303e51f763aa87dcaa6b1f2c96855338e3a1a52a98c6730ce2158aa97c339039e203c3d19528a5e3081415e92f11da154b63b194f88bb31d7c2ec86710caa1a7a92ec20524b948ee10280af0ea617a491d552b9c9e45441dd525da4ba032a6c8c1210cd21d3c19c880f0f46217445f8d9126be116c348552983fe0522925d24b1dcd549e3ae94c4aa4b1d4496855238eae1c0aa90c74b25a221f443f88bf11521a3ca8fc71d0c295476161877aaa3719d424555178aa21564a8b5519822a028c0dd5517889a00841c75187869e016c0339186aa2b0e2ca5595138b261cfaa87c57d227954263b0849d0a65462e8e18268933b543c24e899d0a0a108410795132316055c0da816902ce018403380310a9e088c2b09508aa2726742828111063206eaa88c205249d1a4e2cf86931565543e1078505133a0444a86405d80ba0e32a86cda902b554161028336a7eb167c41b5379840a1d4c882cd7b066d1f6e2f582630fb62aca87ad0f5222612bc88252518bd6184c3ed826295671d2c5595249973e2efc9538b68a34313842149102a3170d441a6855b0a9a178c1fb499d841e145c0509505133a0c9c3b3826b08260d040cc815103e6018406251558bd21d2c2cf8615114e22b442e9250a177167c8c54f9382d60c340db4c7f8076446c8aa8100933b145c2109505093a126c1398111065a12440488505041e31fc8d081b702da059c2249499069a26544ba897d133a26144c0859f08523e4c880845f217546860cc815103e531fe05381e3018606dc17c91a114be2e345d48c7f173946868d08a5114a6298452c8a550ea6167c2f49248a3434de45c78b8717022e0c33491a08517157c145528190c2494642593f485171584145803097cb15ec5f285e298ff02bc102928101921c4c3a7878b18fe210c928550b8c72111a8d0c36b234154162828421041e354429992f90ec25412a43c557290d))))) (q (q (q (ReplayFast.packedGroup 6 0x3414b81b0801b08d46ac8189001a3a6c6f082971a2d00366ac800d1d4e08d49d78dbb0af200fc88d87c710421e1c3df9149228a01d40c480531baa0d14058821b052e345c068876b00aa013c13c85b11d7246bc45d8d831daa0ef49d682d904be10044229300846b06246ac80531baa00fc2bc800d1d4e383413d8235063a446c3df87e1228a01d4167824717ce46bc29f8e7f1cca09fc31c84c1019e113213dcd5900a63754706800d1d4e00fc05881eb03de07740f2832d19a24cc46dd82cf04f637ca11ace9b1ab2062401f85790e6a079488d95431bc21f1c73f8d170f0e4df42a084d5258636ea0c4cd591d5e062411a8e0d001a3a9c16b831da75e36ea16bc579007e220c3e3882104663a6c3df914500a637540068ea7059e46bc13cc3dd1cc908d6757803f0af200347538329064e446c3e3882104663a6c380938f08c64f8c68b423388ba3ae20c4cd59007e15e40068ea719a206247068c9b1d362fcc22e8b1083130034753832d266236ec0298dd5007e220c16787bf228a46bc1f08e6480a74f0473f80531d5e18ac22b803f19e24e0a080c2c30a71014e9e08e7f06aa22cc2bc8647052a345c9f7845905263ad4706400d80a63abc0068dd527820a546ac8e7f1a2e11649c7400d9ab200348a287bf00a315c4a0b400d9ab201446dd8571007e446c3e183db001a02441aa81b100a63abc5ed82971c1a0b3c36d8be7235e3a6c73f8cc51cc900360288dbb19a2356403a80390b5615c464b80b103d607bc18e81dd03ca45dc8a293a71bbe0b5c16c825f246649b43e38787013a37cc152800c8133058c9d4405180a200e49d98cd080a30144706832d0652368c73280531d5e15c404c93b319a2356403b85a9246649b43df87c722921e1c1de809d095a0bfc9be8be71cfd02660288e0d065a0ca46d18e651a2e4ecc2b88cd100ee060404e87870f8e446c6ac4051865a0ca46d180531d5e17241aa93b300a22c0437f83f680a3014c757832d0652368c73280b12766334404c8d1704660be464b81eb03de0c740ee81e502f606d437f8df3054a162c15280d100ee00e42d48571068a086c04e87810f0a1e243f09149110e1dac3cc87f7113e09e41de83bb0d6218bc028804f02023aac0b285f3028206248d64233865a0ca46d180991a2e03449d98cd105f2014c75785c906aa02c42c78e4b07ee1bfc580858d046a08cc2c5458d865a0ca46d18e6500ee00e42d48571068a02c410d80131046210476a835d077a0eec73f8395095a0fe4a8b82528b171364194832b065a0c9c5eb8bdf17b214143578bdd04124c6a04cc053052e3aba029c571068a02c410d8c9706520c741968e1d08ae39fc9e08dd50c5a356401f8e231b76368c9d98e6519a216a403b923324da1efc3e386cf0da6452444387870776163c2c6858b013202bc0294e239ab200fc70e84571cfe4f046ea862d0ae20d14058821b0b56446c3df88870b0e3a8270ed38f1ab1385e28d92c88c7f18fc14745dd8c56034c2ee4e0185c20a3a6f3c45103852b965f88ae4838715e475c40cd80865522063c0c7038603326eec74b101e204445f88a92a3e1a526e5c323023e1eda325c64b0b9a1b726d6c1e105e5350e1f687089a430814680c0af262235ba25ed23525ce12f2665c74d292d32e6361946c994305b4a1b850111020f840dc4c938c8e1c1a633c251010a52825fdc65d0d452fd633b86a497db17ac3a893d12a492dd6261844692d33d9422c906092c741dca7248c9a83234423dec42926bd1dbe06d95448c9f15b411345cf9996328229cc2c117da19345fa442da8324df414d43319a42533a141c5790ada417a13ed05b20e211647af4241a1c242b211dc22104d108c633b82b8845f0a0c15a41bfa5be06ca06ac76f0475003601b82250f7e45146ef825d0b5615cc3e183db0fc244dc3e4821b266a46140fc874501aa08f400680511bba1ef206ac53d0b1a09f444780d503a906263a48743058d058e8a287bf246502d62168d43192602c418e832b065a0c9c1178dcb04622d045ad80b5197206c49d980f11b5a0b3c16b825d1c020a5c0d58e3f15d215dc31681fb044e06243df87ab0fc21df406a827c816b350c01b822527d60c9c195823116b60cb45a0822f1b9610b46a183290f7e1f0c89b914907b602d4005816301aa034406d8d01048236b48e193af04a6387471c85a70ae60eec93692e90ba2098417e86ad037d09067118327065608c45ad8963065a2d041178dcb085a350c64980b1063a0b3c16c825f04ba090c70082971bce38fc2bb823d11c2163c70b8e2908ee2d8c239886310ba1edc198888c816b1efc3f08d43006e4fac193832b04622d6c4b1832d168208bc6e5842d0162086c649831d04fa1dac5fd85390a7a1acc3178055016a014471f8e171bce38cc2e78dad059e090470082971a01173e3df914906520cb48e193af04a6387471c855107760fe41d2917884831f043b887c50fee0b5c12f824116fe16840a08753235909063a793e911b231fc0be87b684630904117c42d1a8602c410d832906560cb419393bf1166388c01b834b045e340414893dd052a379c70086270ab238fc1298577044a36b43df87c51142173c32782311689193e17e82bf0c9d173e195832716b60bec17e8ae90c9e04449f48a98845f0cac19493bf1c46350c459832701a6) (ReplayFast.packedGroup 6 0xfa4862401384320dcc1b7836b00261dac42a87bf160d0dce10c83bf0b66210441e83730f922144583ccf9088116ce0098841077d10ae1b893e5069a3f6460383512166157c2a685730b52446c3e183db08562c1c331442b869a0d448598353216e3f641b88c070686455c1da935d085626021dac34d069e42b42c290c286e30d347ec944506a60d3485b85b301b618cc7ec821906a242cc1a790ad287a0d0ca4b8c0722361efc4268be9087a0dc41b983b5110d525e1a694cf218e0d3c856905b292e3f62a67c34d0b663f642bb905b044e0d4c1a690b70c661f144508edb21854aee10c92ba8b670d347ec90390b66533c86352bb806e01dc95d54cf86a60d3485b862b0aee416ca6781890ca1533e1a694b98d1a430a1dac3b50ed516ce1a68fd9287a0e5414a8c071efa51c41a68353216e034c012801d0b6552861a087eea8e30d34a22535d843215cc2d4935d223551b61a6835106a651b4a3890b3216e3f642579211069a51141a9834d216e114c86384551efa44941a6834f215a525e11387bf226e525c80742798fc208641a9834d216e0d4485983430c66036c443827f0ed616a42d882cd00ee09e2a4bc0550b1e08f41528295207151c6a1e946d069e0d4ca38845121a60e5c87d547186a651c49c78fe8a8e350f41a7835128e24346868839721dd51c6a3684af242109e68128f1f04f24312908c35106a6282c90893191cfe133c50a81d70e4a14cc8e0546da87a0d341a790dba182436c1cb9106a8ab0d4c83854538c12512e1fc8424a1d343a422c8f8aa87b50f41a7944b194a3f8aa25c02b005e009400e9503287a157c2a6855b0aaa0d446528fe7083e107420888f7132a26344bc82072a4a0ff48cc543d869a3f641a6943d288b15b4861543d869a403c1a6834f215a163c015802f004a0074a81855f0a9a156c2aa822700da1efc3e090c320b6514c89b87712a8e4fa2a01c573280550d618787069b070fe46c14dad85020adc15a872f1b594f7640a93dca82f19dc96053f38ec24a529f7c9ef25ba10a44f653eb8e5e1c9435053e98b1e52e29f2c34d06a64f8e90b90c71f3a116487f53ddaa0a0be49e189a10cba4f4634f872f0e094f0e2ad855f0a9a1554a2853c1939a344450f53b184e225ba9d4c4fd24214e0e10380c8a6ef223c9b8c7cb0a454cae103932b24694d3608881b2a62304bc98852e789d607f43a38e9f25ce48d2998c4f924214c862518ddb09194c461a783530922121a980c9292512245a96ec35106a6274494489f0a593271c6888a1891f723ec6888904a587075c1a052738e9a148a858c4991aa128be1a6834f06a6438c858845121ad28ae9398a2b0ea228ba939c74b0e9a28a2936c1ff253548ae135896ea44f24fc688894aa4230d441a98ec2992f1abc64b52098bd210d28e0d1c109da13ac50751c19292139c4a85177825e121a8abc67528a943f627d8e7ea1c30d3c1a9812f092a121a866c2132a113f8610380cb1fbf44bc43f95249f370bfc9bb4ef78c0a3bda7c3c36b26e24a1277bc34f06a2030c2074ec783c207640db4ebf869e0d4c75f839721aa11647c34ebfa20211647cf4eb5a1f2430422b91089d4f1c2c967834f06a63a9a757c34d06a643e486084591f2d3a9e32e94d89d43157c2a6855b0aaa263274dc0251d1300740374e7f82da4c62736c34f06a217942f4840f13f538ce1a78351015a02bc7194e6595261afc14a87069ca70bf4901470d81861c32725c20b022206da71fc281046138e64e08d11141138ce4fd870d135538c613682549c531ab474f87430c9a2194a384e2382ce04340db4e1d8c82111a0c8c1910541383610593389bab082ca254dbb82ca49ca6acc2fd297534de34d87689a2f04bc24b815a83df1cfc26481ee99e3197c3514cd1825a0aec662c5930d024e22419c7510b3e20ca64dc1fd09be481264bc4eb03fa48225f3c08b07992f7e2c9867527112f762fc94f297b30d3c1c193f30d9d16d62da85b70e7d2f5e08f82c126992d66a5394449603197c2c049e39fb23fa422c8f3c917318e42264883810a021c2e348458e6e1ca4352465ba19a537c7ef85671fb9195632a865b0ac5206e7f8868d1fe91e668e0910a8f0b1d8c5fa46d384aa09442e182f28ca7489c32946cf8cea12222c6cd370531162e01e835c8a7315ac2c3915687bb3fd47e782971e790c7677b81831e810b5e0978675092e122213dc0af24a64c84a9242798b76343a123c207286908d604685c504a907be31e844c83d719dc93e418d89d20dda080c15f05fe0632029c7632b1d013e15e92dc801b013c6ea93c11cfe003474d80531c1a040468b82951ab23abcac085770313278c45c41019ab2013c6ea93c11cfe003474d845500a638340c280d30076041c3cc87c526e9014e0f2804f1baa4f0439a800d09a63a6c0ee872d0a6639fc0f581ef06561cec1938293052235647578d171be61a842bb803b08a6034c742939f10361b3427284eb0202320a006c00d07c602d2027cd59009e383400680b506520cb40298dbb275e368c9d98ea71cca334401b8ca707c63a6a029c04f1c1a02c40f5832903de07740f2832b059e2d641528df2809f02c40ee81e503d607bc0278df3054a0a5c39d872d0d420cac6788b68809f07ac0f7872d03ba0794195873b064e37cc0ad86a5066100361aa8189046a)) (q (ReplayFast.packedGroup 6 0x1ad425e89ed11b2284a35ac1c1085e199c9e183210d6e244c20e84210a0605943ad84e311da3a6c44a82130d6a14ca44ac6b70a220c844fb89ef0e9617a4334889511b51ad619081c1085e1adc3338913083a0594281842111da138c01286b527860d341a990b92192167c50e48ed89c605ec28893c3005e0d3400e834f06a6344498888ed022e03ec47d8ebf1efd244e33381c12786140c210841d12263a6c4ce894912aa25144a5859f06d628ba489c1c1083a241e9888e9a91ff1d2c2cf88c291f727dc47f89bd0e9617a4057926c91db14449e1892f244e247446cc74b0bd2167c8a646678382199c2098861a786251c480899d083a4be421084a7123e27ac50284690e96167c46189be8ccf10bc0e093c3004a0d341a883530cce27ec27185030842107450289eb0b3e370486486b5a7b23afa333c413038112fe21489fc897b4f0c1a783530ccd10be9e1842f144a1d2c50581c1069e0d4c281841d0826241c4f889ff0b3e28bc1b58a171a224c444e288c3125110be21081c1930a0704750897d0bbe10bc284841f00060c64753442f89b64f0c471874d082a1adc2888321069e0d4c2179045128e252c688893f29a248ac49e85f326ed10be2179219245510be9e188e3082a000ca3681fd27861d340b286b70a220c8421793c3260222140fe81650a2212f44d489a3015e372c48944bda7861d34190834f06a602b4a478119097a26fc2f991b10cca12346ff84a4897b4c0444281fd0e9a059428883210cd6372c8d885f31bfe247a217c90111f223ec6ff80b90be64a6c47741c1838226521fec32126ed07060e0898487af222c35986b507ad0706515832127860d3c1a985110d6e059421791af141e2dfc445888f0f16228c4308835097a280c46c89c71a2228642149181097e11cc1fe81c10196242246cc51114562dfc9e191af111e218446c8a0f10aa28644848425160e438449581ff1b9521562149430897b2dfc2088ab313e910be515842f0979199e334866b1c7112f635b851106424f0c48188e309b623ec33584bd111621e493944bd8bd217ac4808ef711f110be0b286b70a220c849e182072a4a21e4217866918de12f2217d52510f214449e1834f06a610bc5048d11138219ac25ec88b0bd217ac42a89fa885f549443c8865040e144436684db097a12ec21789a711da199c335888b0bd217ac4fe8ef71359199ea92887f115221e41a194711116184c9e986670b52166c1eb49a7aa4a221443c8207069e0d4c4d394711116199424681190f6e02b4057945ea8e317a42f5945f937e3bdc4d149a7aa4a21e4103866b111617942f485eb134e48ac15f87d0934f549443e88bf110a081c1a783511352103c4d380a728be372c4b789139bfe244aa36d21912dd26d62f485f3136940461a783530cd219ac80854458ace0f5aa1ec96f0fde0dda9e0ce7312dd4c063a68926a45b48b429352c990fa1fb443c88f125924c043be80af015a251c77b893ca60305740b289411526507413a9413127d4b2618f8325245624f2846c34f06a619a484649c9937a167c4e452bb86a20d4c445937b0d5a2fa2913c55f0a9a156c2aa834f06a619a433589251a222452908c5f32911270e33589c2a41b1d94a7c51af869e0d4c334866b2591455e2898511142d2c1e05780ad160d44d61a883532601437e17f920c937f0d3c1a989bf1a2227f247dc34f06a623ea868c34f06a6048408f93c0a11b19ac9e049a3869e0d4c4d18d11135941161a783530cd219ac913503daa3a25ba808ca171a2227127c2d4b110f509e631982789d5f07840ad4d9b8e92497267cc31f064a48ac4d74cdd814e38ca64dc36b25192fa6510928913b52dfe2f485eb160f280c77b89ae934f26a420889a691331f2c49348559dee26aa41fc161193516ce2f58a048883275c9448a1688671ab43a486e08863079c39f4373807e15e41b943b5869a0d4c1da8eaf08aa117c85b442b8f922fca1dfc29720a10ed61a6835106a63df47c58f8f1f2e12bc228921086e7337444c43718cee0ada1b7d13727d10db691589aa84f3036c167827f226a46ba009d08d072e427a001d43d00060d341a789e88007000c00e943d072a0094037400380060d3ca1e836d007e15e41b7801328da446c3e387c510421fdc13c834d069e0fac79242798af204f42af854d069e0d4c75c82790cc61a141b8839721a6404476a8b7f1f0a0a5481e43718af243ec8098ed516fe3e6414a904486df0d3c1a890d080271b34001943d069e004c1b78eab113e1f245f9836c86df0d3c86f83972215004e001946d287a0d3c37d827900260db67f183971fe109e61a6834f06a609041cb90fb08ae4432009d38f0005001628985110881000e1a1834d069e0d441a990ad216642dc7ec8371000610c40028f1f28e24aec02a900e800b0dc41a9834d216e000c217946d1fb208641a890b306860fd486285730b520ed46cd400386de0d347ec837104320d4c85b835121660d3c856943d06860dcc86285730b5200140098003076a09e43dd8853107e11041b583be84f318ac319836c80270d34a1e8fd906e643142b9836f06e20d0c1a790ad06a242cc1a990b7000a16a4009911b00121efc1da935d04f218ac1b6d039052a431a002c5a90ae6003c002843322364d743df836d22920efa1b9c3e928d90dbea36834d0856) (q (ReplayFast.packedGroup 6 0x107496e444186a20d4c220498592ca157c2a6866312fa4f0c32689a30382247c12083fb0e86145437088cb130a222a4d1cead0a5a3b024c2d311031e4f0c332866925060a044eb4241869a0d3c1a982410a5a43924b2c97d278619343a18929123e14540c7835106a6276c67c91af2512288435686e111a2232c45f92bb28d217cc4d7922b057e0b0c4e3892b050247e248dc91b12523a8248dc00312fa4f0c326855f0a9a198c1a6834f0a5a432ca548ca51ff10b4e4be93c30c9a0d3c1a98d1112ca0b4c24d852d12fa157c2a68663031e0d341a78353220652a448d4965869e0d4c68882f912fa4f0c32689290abe1534331818f06a2276c50c84a5251228848d0850b02d6082c1f5934c92530d3c1a989291a22147c6968002928f43941f490e69253063c4b593c312fa2684273927310fa22fc3e5874d123e14541a8835325122594191866b28d20afc915896f1252223c3568984925309c44da491f92fa4f0c48f89290c9a281c4d18a2c9253247c0c793c306a20d4c494894713b633e48d78a2d082a10449448743145227d45108b7f0b3e1444356914c928f24a44a389a39dee4f0c4db84150822243451889f91297167c5f64947a7861d344948ef712fa063c1a8835309ce49cc43e887f117e22a44a3841508224b744a592892022565c512494b831e4f0c4ee93f51349251e9e1897d09ce49cc43d88b510fa22fc3a68929123e1ab437082f9000610444be841527860d3c1a8835329b2128433287270e6e34443479469081e272415f81db068225ba494c91f12fa063c9e1835106a6281c4e98a030e864a2428784e724e627fc43e887910f61f2c356885d117e219445a9537125226fc3348945885224f623981c7245124a63a183230cd61a3c44794690c160afc9d88a04923f24744be855f0a9a198c0c793c306a20d4c2108413140a281c4e9859f0c9a4a2488689ff0a5a43d248ec41d082627aa1b6c31f064a0db21fec66b07f9246e4f7842925b9244e1a6835106a642d4875845721e507061a881c121e523ee12a94cc91b319ac15f8690912b05ac1888e4a902f28841bb82bf283627122d9c55f0a9a156c2aa898d290653444b24523869e0d4c4eb8d11137112f63978706838314b4878418f83821adc0c742d58ece53e2169c41d094d07060e0818f831e24ea0e0cea105a625f473f93c305aa1d0c357855f0a9a070433182cd005e00ac2ad864d09ce236444a922b051e0964824902f059e37d21fec2c128f50b4e26c93c305aa1d0c357832109fe22541fe84bd141e270428782d287fb136427f8817112a4f0c16a8ea107fa19ac4b243fd89b2148c28787430d5e0ff2291c8d912de48ac32684d90e861abc1a7835106a6179447d85b3081e07a4291848d10f61c9c45a86e105f232322d9c9b50b6626a247dd3b111b31abc1048d58902f225416a93c311b2205c50c91af1442271c476c8552b4656a240bc895102e23668ab93c305aa1d0c3578321097a283c4e082d391b227ec9b88813111e17cc4d5922b05fa0b4a44ad3c305aa1d0c3578321069e0d4c6889157112a12f450788d913f64dc444785f31356394c91548d99dee10544d58903142654942f591c8912b0d3c1a98d1122ae4f0c16a87430d5e157c2a681c10cc60c841a8864d112a28648d78a212b5210a441a90ed21b2223c1fd8b7f140610545144895869e0d4c688881793024f0c47189848d6f267435ac41d1d350b560e089a085a70afc40b418f8abe15340e08663059a0c849e1802f0056156c0af818f142a1ad444a8a2d0e9a07f491a887910f622143d6881511b223b491582590d6e0a3c1698ab103150b4e1a6835305aa0b4c80b901b08ae406235bc18f038223b491589b712de4f0c44a8a2d03fa1d341908a150d6a48d443c8885102a2364354835106a61adc51384d703c6075c8ba88fb05f20b541a0912104c2281a47dc18f03824f0c1908a150d6a225451681fd0e9a48d443d87ad069e0d4c688815f0abe1534331818b123603c44998d2727c923b69e181c1031e225451681fd0e9a0c8450a86b5246a21e4442881511b21aa41a883530d6e289c26b81e103ae21ec3d6834f05f6486c40b920f057e24cc07889cd02b6344469348d983fa1d34287908d0642222c46c89b724560bec19b48d98be617ac5038415146122569e181c1031e23b444a874b11b123b61a883530d521adc51384f7099d22560e0818f112a104c50348958382063c44a88d9884228c244ac1c1031e243428a93c30382063c84683210bd2223c425815f03f202bc8d690d112664c4450f9253083a27e235ad08d069e0d441a984d909c613a45138a2d2632133c209842103c21cbc3548a071462123428a85e90e96287c20e888f250227e20c7c17b06424f0c1a7835106a61abc3a1818f09b2470427284ed0842282c25e890314264c64267841303c2078c39789fb1c6639b42468515111e282420e884b24a627b2333c52d07ed063e4be82ff27861d0c357815f02f6157c2a681c10cc600bc00e864d224e56ac0c78667022e1ad49f246678abe15340e0866302be1abc9e1874305fe1934893818f0cce0bfc32693e50d5e56ac35ac52d1d41199e0ab8002831f1b8446a87b1069a0d4c88190cb08b250ec0c781f900724edc7fc442f8a26526a0e0d3a906424f0c0e0842f0a221adc3338421083a) (ReplayFast.packedGroup 6 0xc46398870684831d54968887f225e21aa0e0c025027a3a220c7c76109321a920a5c677057500be1848c8c80574f0c188818f005e0b0c015402f86a60d440c7928902960c441a1820327861d34287813d04820704017834d003a0d3c1b68117129241144a684650a4e21f445f8691242e1294688893f023e4b221b6c97d031e070499682750d7e0d4c1a8928906220d0c10193c306da51dc1da89c51026136c3e58526876b07041a18311278639cc81e436d84061d34335811f0f4d063e0a583110686080c9e1874d027a09040e0818f069e0d4c4ea894106da4ea428489d909b6149c43e87a3117e0fec0a380f1076a129418c84691d8e148c246866b0e4e1cbc649869087f70c440e093c305864f020a5d3c306861d3418881c1031e052c4ea91f3275221f44ec885d06da48bc16087bd0a450db6188818f023e0484291414b86a60d4494493c3062200ac161814b27860c4416183431416137c1bb414ba7860d0c3a6814b062100ae0e0896f06161d7491586bf0056156c1a081d704aa0bd21a1c2411d410c460e093a907f60e54120818f278600ac2ad834d069e0d441a9836d0a1225f418888e913b6276447e891708ce095c3a684db040e438487590d5217240ac29389d70b6221f443c866910ba219423981c709761ac41a1846302223e42188c36d03821424120831102d612e4725892a897307041b685090056156c8e3825524560cbc35f84b90b5e51dca1e45af912a070225cc1c106da14240b5831112fa063c26d8e4b22690db60e093a904820db42328a0b1292137c507446588ca136c274894c88cb25442718a2086db07049d483fb04824f0c1b684650b5e33e48d7890912a2288458384b902c207e428885b3138e215409383ee8b6709040e0818f193e276a2d7c74d0a4e47cc10388f088cb09049e18a0b12924c04507436d83824ea412093c308ca119c2d785b306da282c4818949141e33746658c9f138116ce2d7846908ca119c0e093a90482063c9e1855f0aaa10a489a8dff12de327c34188168b5f1194233887d117e16bc9e1824107f612e43a681c10abe00bc2a6802b0ab6155400e834f06a616ca233c1c127520fec0c789d513b2245c21490e113ad11960c7846712d50d0e45f885727860d0c232446790fa22fc1fd824103824f0c2af802f0a9a00ac2ad8555003a0d3c1a9846709721d342d785b3924a489c08b8d11122a16cc34882bf0fde48ac3ae830b2942075c47d45b3922a248c32381c1061e1afc9e1802b069a0d4c4b182bf0fde48ac3ae83410e0a075c99794cc897324ac8708a1888cf21f442e8241278619a42398127097216cc4e344658d1e119c23285850ad600f48ef45b3993e070225cc4b9031e44d42d7c06d07f512e69e183fb097216bc34683af06a643ea2d7d455075e0fea25cc87910ca21f442e93c30cd211cc0e384bb0d6212e42d7874d08de22fc1fd839506861a3c2c285b311d61ad42b591cb06b11ad60e086cd0abe0d0c1a68353217e42e49e79445217916ce9e1866910fa22fc3a6885d08de1a3c2c2887910ca11cc0e384bb0d6212e42d7812710ae07041a1846708ca00f42b5835d1032221c64f88e687f73a6c1fd81c1031e142444a896a87f709041fd84a1000512fe77b842488830c2c13943fb9d3609040e0802b0ab60d3c1a88353025e123439b83fb084a3bdc207844103c623ea1fdc3fb08d24ec426c82410b664f0a1fdc1c100560d3400e835107f6177c05283f687f70d3c1a98e9b025e123439b824106a2109477b840f03c60fec220c241031e4f0c4ed89d113ba23f44a589a487f709042128ef7038200ac2ad88fa84831074483824085a71afc3ad83110a0e4cb4107816b0e0e0a540db424184820b4c0e0933127860d4c209891d0a0610844fd886113fe2814271859f22010b4e12081c12662104c4fd84bf13fd09060e09331278609042818421083a3a6c50e82d307f6455450443fba786167c0e08a2f06d637fc482923b12dd0b4e0c793ee8483090401780250056007420e9502848309041b5898084830e541a7835321a6129c1a9834f21a614b486a81c126624f0c210899d21ae167c5098a2509c625520e0c18f27860d3c1a8835312fa247c49481c113be28b49448a270482287c2148421083a28c44fc859f06d6435a120c1c106a60d440c789df2512289c120895702c224a4516891f0a2a25f49e1834f1a224c444e689330646047c16081f701f64c24057890c848324a40e086b7145907064be818f1226246c27686b50382244c48d897d09da1adc4a641c1a786247c28a87430d5a157c2a6866312fa193448984e113461b44a9b88cb048207041fd888b0cd611044a3910905a610744c24947a786157c2a6866312fa193448984e10da20fa46a649138da225f49e1864d0e8624a448f85150abe1534331818f069e0d441a989db19f246bc9448a2109c254dc4a388cb25760fec48983e921ed1b46494897d031e0d441a9891b09c22fa448d897d09c21b4427693c30c9a1d0c48f85150abe1534331818f0842107496e86b5202228942f4859f1d9e18c235ac35106a64a2487e89408883110435a8964930b4f0c1a88353084214b44e490f48883157c2a6866312fa4f0c32689651346070448f824107f61d0c28a931108821ab437089851196222c33489c28883247c0c7844106d6)))) (q (q (ReplayFast.packedGroup 6 0x8ba16ec00304b6008c91040798a2201e2155c2ff0dc509760fe9204843f07dc292411b843e046a121c1f70c2d07563a4944882cb18e4899414385823b4204fc67126d500b63a7809e80370b7447a8243003614440b28205004602b41928223005a097448789990e9e0b0c19c881303aa047c090896122e625fa00dc2ab02861d6400d85df1102260a155c143003639cc36842a785861f7212ec1430446197414d402d8036088c35b401b926e23d400d91a3044608840a191ff12ce1b44155896d04ba006c0b08511004607e40568325005a1df40ea82a710161f7c40089612a0a0ccc3b68713054a233a016c4ad0446046401682d9856a2582016c1190ac200b408f8127121e25fc2118491089a106ca43848685571b4400d81431306188c12f42a7804602b419282230efa202ca82874f06e2266212fc75b2579097612e825f05f625b212fc2230442050c8ff825d0fea273a12ed1a30037006c1118221028647fc3fa824392da050c11186b50531006e4c4850f126e07f41118221028647fc4b3815f11c2008c192801b1f563edc12f825d054e26443a882ad12c223e412142a7844608840a191ff12ce3edc16c80231f56097412f82a712c223f42878023064a088c3aa92571026202c0ea890111150a9e011825d04be143c19289048487088c2878023064a25b492b881303aa046415a401b931224dc0fe82230442050c8ff896702be238401182430052006c05282a70c120aac4758f030bbe30ac81b48eb8046097c47a80ad0a1e0c9416c88eb12c22416156875511fb09c44b648eb8a1e008c192822322e625fc138896d0eaa495c481880b11fa2662155c609003600a405281431dfa177c615900c854f008c47a80ad1312143c0fe82230442050c8ff896702be090c366825b132209cc3a888f912c20aac153926f24a10a9e47c896102861d743a880230bd602b42878223044247fc4b38325055a23ac153903091d71d44287877d03aa21e445188010a52184c16d84d90b921aa438442ab804602b419282231dfa3c0c15592d691c323840a1802304e223d449b89891322465c2f587510fbe45d43e588a30a52249c30984d91306172435e919e91c3262416e82230442050c8ff802312da24dc47a87f502be02b492b926110151b46011835384b609ca16ec2230442050c8ff896684770b6c47082dc828723ac111896d133e1d2411d8143126e07ec731880d116a0a6414d80f10c8e1b444c1835312ce1abc0af943b12f5050e475899f047625b43a4822305320a6c0788111121e562c1008371066e258440782bd023e1e8c0a1423b92da088c110823b06020bbc0b589369207088c1b8423b847625b2480c665292123f6334888a91f700e49d648eb84460a6c475958a91f3088c15b82b50e4e23de0ec834091df083496d48e18486238242bc211239d008e0118857131123aea96822300a655ec14c47e5825e1f9242bc8eb11de23d4104940b10fe256c42b88f1a25e4632477c95b04d625b2475c95b04da264242bc85712ed0ab616c82ab055a46b2473c0af24b908ee17e89668047107411d899d0046006c037423b92b609ac4ad885704da239c11d88f512ee26444b68999040a1d2c882423b883a09b442b85610a9e15742ab823b091e25b447a89771322522c4bf836b1a41239e17c88e712da1fd649b82fb12cd08ee3b0801b0052029420e854f227a215ca43826d0ac2088c016855d11d64734477853327e607d40eb81db2af608ec2f2873109a60f341fb85c911e21fd492782f905311fd6abd8561005a47344a98a11125a286c3fa8a2291e355ec2b0802d239a250c4f0891913ca1fd44f348ef90ae140c47a88ed92ee25b449b899f040a35ec73148eb8cea546ca1181d909ee14ca474c2051dcd239e111822105de0bc40f187310475232e0f48268912b0814a83486185fa541242bc0c30c0a08ea42ad5a311b5205e33788ec8feb03ec6bf47ef8bd250e23dec42104e51e9e104924e8eff1af438346d189ca10ca35bc11105311ad67398dff2af50d4e0bb83528d6317fc134461f8e9e497230cc72f0e4e0c1c96182f28b670dac421885908021c748f645af81e24d6a2afc77f27d1156e17982ef0aab170c55c454d8d321a6c39f44bfa7b2459c02c805722b512e630c861f2a71119e22f845920e50fee3398594876b138c27684e919090d7e0fe81fb03f229c21a9c22304421b2417b434f8aea0d7a0e0c0ad1fc100ae1a18226803b19bc42a4003803a000c25c401d800600741fd855f0a9a156c2aa83b511ee25f44c689a1040a139ca14920310fe0be417e8301225e25ac49d816b041604440d9841501224b844bc402587d606ca00ec01d08ce007425f802b07f60d3c0e0835311de242c48482d7082a08243aa89051202484413688f8803b12fc4ca801d0bbe0fec01587570d9a1a14750875526c24f74442401d897e0704015801d093a1084497401d869e0e540158025003a16cc03744bf897e000e0e0802b0b5e000a2d9c50327e516be24e89108a47103c21244bf8c1212e61fd832f069e0e5425f827288cf070401588ef08cb084c281950887f723dc01583b5276248ac2af854d0ab61554001895f132a12740568fe113190d3e1a78974876b0704488436d8ebe1a7a1a8d53d09461a8a0e0c1c1069f0ebc001434d8eae53121a1c7f50f81) (q (ReplayFast.packedGroup 6 0x2284346807922961a9c9a3811f03ee31ec1be81488f4f0ebc399c7330a2e146c2508d5d194a079a2d6c1e7276a2adc75985ad1bb11cce399868503ce1cac39c80b70d4a30f42b58157009200f497d47338e561ce463086a48a871dd40f344b38222056a0f3c4b31a8e38b43998cbd075e079c721809701b2145c28e8577084a0f441f486091c4238f4919854323111e26919803727490fc62c7888683cf12cc0f387331979079e2598e2d0966079c008803507e1079e03b807503cd0fc69da84b31c4e034c64c8e1b07e2015405b821b06961dac3df84231a8d0abe31582ae8e67025c1f580d884ff18cc13f45ad8aea4892286c62b0d0d12d61a493fc8967025c1f180d8887f15ac76a43d9804e095a1dad149109a35a21b7c36f0f7d0ece56d83cc83e34ba4007843e83db15dca6d41e79c422b546d841df8ad600f41b04103a2c200f456f4097812e077c08183b30a2e146c036865d0941077e04b81030766145c28d865d0949040e08181ed016e0ed40f8851b03be079c28e8e2d1be60f6425a806100da0e346ae8e4d086f0e5c3ba43d9886e0f641da83b30b5a1cac28b81df0a3212ca21bc72b0e721a921ecc3b50b5a145c571410387b210dc02483cf07ce025c9da8e831cd2040c66a44b5876a16b454744b38586560ca784437812e0ecc26c87330e560a5c1f2870887b34e3404b43b5812e0ed41ec845500224e341f38cd4876b0f6422884550e660ecc39584d9076a1c2404b82971a090f6639983b30e5613641da8709012e4ed41ec8e2708be0a5c68a43d9812e4ed41ec83e70022333a1eccd0b012d0ed604b93b5076a10dc1d980970dfa4ed41da8e0b0b5a136439581df03ce117c68a83411cca145c28c94bf09b613a457b43b587ca115422883b50766025c37e85ad0a32381471084af07b20fb465e43d9830e2bda1dac3b3012e1bf42d6873303ce2b541f083d905ea36c47028d05197a0a540c394eb1b9d025e395873309b20ecc38183d3012d0ece2d683b507662b5a1dac5170a320ed425984db09c22cf2259c5190a2e0ed459b84e71665025e04b850d09664e0425a8461009112d6698845f096914362298451096b0f9472144b39d32117421bc3e51c4d025e2e485ad09b21ccc39585170a3214741d98ad70e0e177c17c8097086e2c9c58c8b25165212cc25a85e90f4e53c41858b090642147458c85e90a2e2c9c3a8851b164607b428687390c264b4c451866f0ff62c1498182da886f16b41d98ad70bbe172428c851d086e137c0fe8c4b241231aa21bc5171765025e399872b09b216b41d98ad70e0e145c73e809717650ece2d685170a320ecc9718b268767145c28c8436812f025c1f68cc90306004204bc2f90bbe17242d685170a3214745948b1907da0f946648e21046600e4411878911ee025c1d9830b24b653c247bc5e90ea24b5492a45ad8b5a145c47b8933125e138418c8bce925f24bc499c8f70b5a146427384db12662f2418b8b88926724cc2d648f78a322ec447b8bb9063216b247bc51709ba2eca2d6c51911ee16b449d893f977213745d8493b89ce136c5e445ad8b5a145c28d851917762f0c2148bb28b5b23dc26c81df03ce06dc9c081b90a2e382c49783d507da16b436d8bce925f145c28c8bc291ef13640ef81e703721ccc3958d4291eb0ca428b875b0d7e1642478c50526d123b63a392a28fbf235441a88d110ba2512310c66f2861186630c8a7305721c9447b461b8c42186a329c5db0bc2243a2aec65f0cae158a21ec0d308b210f2157c579007e115c32942ad851e0a4c96541198232006c18a82ae8233267c08c84110232105420988f5055a081c4c442ad93221d1401185eb015a006c17c83250ac2153c2ae855712e22634570850f28a2240c4b095350fbe2004409919704c6498c4b68313060e24dc4b3815f055a3a323ffc6bd25511ee62cf95208e4719d435244418ea218521a9c0ad12390b6610380ad232e35e43ef4119855e046400d8313126d0abe011892d0c120d4a08cc8f511da24b42208977133e1d1428a89670d5e057c0fc8023015a17ac192822311e21ffc3dc87231d1a046415782d891db24b4476896d062a006a476c01b05f24de44bb4441804624b447686090036096c220899e91db23d4366817b00360c1c476492d925a09c44c8492d925a24ba499c2f924b524be4c4801b05f2496c4b6492d88422642495c05f1b3124a647581b4924b24440da4923841a1d7418b816d1bd6140490a491f818200c248ec20723d5246e7398272831315dc0c48eda92331ab426e888b10f24ae248bc1ff10ab46a455945918b22544a32ac8550039000e0018654819b000c0664915800656621e5c00307951b0600186c09227000cac441bf800606fa488c00325bd176600185d8921f000ca98490d80064802485c00329792426001928e920f000ca4c4905800635d2480c00326b123f600192aa91f3000c8df48eb80064bd2470c00323f52246001915c8d73000c35c4881800644b2095c003025504de00181368063000c01845638006158a430c59f0c1e1c7434747f58cea345c24b82970d411f4611191f88edb00e477a443183ca10c2371c74910c10dce22883728da308243e846b78eaa52ca35ac64116e9185e0748e008a4b1af4a2042338aea08ca211c56d18d9106e3b1958286730824448422f8262) (ReplayFast.packedGroup 6 0xa3a34ec90f0d3a1b9c0f94c859f9e4e3c8444bed97da2eda3fcc2fb0ff1319e3ee8bcc98c31f745534c3d8e621c22613c10d022a00c25f8c12125212fbe5d0830115dd2fb655580fb15f9044e089810b00612b5e4888ad697d32e0492d8b9a97c717d42fb8bc98aba50aa5bfd1d9176d2dd65a88b6517761de45d34b5986924d7259bc4e117852cce00d81b90376010c488497583ca25d21dac45507692c960f0808f11012c8e2bd86628b9f173c0d84b09874e0fea582c57b1609268e28c89a2960f0a049414adf86360b8c56f4b058e66198a572c03d1db92b8e33e8594870719f41c14a1b8356286a56fc28105ed2b6e01f853894370a4450d4ad785a20c6a56ac5470aa6198a263c4c70a152ade9b984a6956b04ac018837d02b52a962e181f28277094409d8758932b00444ca81e6953304bc3414a8f85da10c2321c643053509865f1826118291b2e0ff8a488b6f16dc365410388c6040a539c47f03e5299e2e385629463022412b49f985ee1b0c4fc4a2fa7c62a8a516c281063528ae39b87290d4128a634089088d3b243c34e4a27932245ea512d3652215288e2da85e285cf170c1734a218d924a9247bc76311ed287e2f085db0cf504ee00f813a85cf0b9c1294a1d8c7a473250dc2f7063528663b1892893df00441c846ef8dde27ba50bd40f088d285633d81f285c71cbc17182b8942719dc1a64a118eae1a9a507c3e91aa1282e22f84631ff1282622f8932940f24cc23191f0940b29bc51d82bd14cd280e70b867d0ac50a2e095828a93ff12aca9e84a287070e0c2ca49bb97de26ec61349fd840628e223ec4a70a6211f40f349fb800650aa4fcc6c70ac527de25187572a7927d631e89f18a3a47324f7c6f903e527b64f6845f08c2418a4f6d05d08c642124f5c45d1ec1279e2318461218127962c8838e8cf719fc33d856285cb096c011832d04920b9409581e693c31b044efc91309a9277612b8559051d276ea33927093b3228476d49d784b6008c16f824b13ab157414e49d39f7a3f241cb8fbe93a33fc47ec83971fc504ee013813a939f3f6479e845f1fdd27367de8fc708be3cca4e4c2e501120dea4e3c25b00460cb437b85db0bc218f42b149c58dda1bdc0f949bb85822aea158c5ff11f226ec12b405f80be0ac24e1d051213e1a3485049c1841606ca4dfd33702b526f6487869e9373053c0aa81e6936f1c1c39785950d7126b64d6872f0699156e040855b04a126d603f80a4935f117485549ad8cba1d5c38249aba10e420c2308f649353078c0ed81b6834f1cbc392869e8337069c0cd81e6934f3eb47d984511f5d26960768890934704ec0f349a18416224a4cfc04114824ca409587a693331bc4399499588f60e324c8c15102b2079a25dc91103cd11c6070803088df21f443c885d10ca11bc2388717038e12ea4c6c1e303d203ba412c12b1049262654c8a97153e2a843bc8aa4930b294452682bf14c1260e975829c930325ec3e3497f826e12324bec6c1099d15162a293be92f700d43cd878722a525e66c0822492ef2fc455a8ae492eb1cd426a4971a0e6060c78547f18fe2470a4b7c5730aee3e9a4b5c037227625aa4b6c137090d25ae01b8e4e92cf16a461548898b5245a2431c08b010e17623f8d36d159d17062e083cc899b133421847e98db614da3cbc2ed04ad1a565e08ba10bdf2eb45ab877916d517b636084d4876b034c0c18035076a1e5c083459d80ee1e222a2d267198507c62b785a9069212bc31588890a8a20ec42881f08907244c1e4808e87df3bbc7e381831e650cd61e484d085a305cc0b780308563120c97740d78cd21d3c95383ef250a0afc09385ef0bda218c42c87f1102a22f4158833526961a5431680d705a216743f44965817a10924b1d2cb28312586196820b1126019c488495f8216044c16e495b8646047c691461985020c1c30c44f98eb613e4299495788fe130c26281f3002236724aac75b0a0614ca1f7c5150646049c1f7928481b313b406c4953842604bc8874951860e468a4a6c5792799252616e8268928f47e44a2d3730895250e0c981e6928319d424b86a0926724cc4a08f9508ba3dea4a0c45108a63e0a499d4cb1f4524be35f830b0e0d24ae04481e6925319dc34f49218d5e0bfcad548f78cea124c35248eb874a0ebc2454011802224aa2c8c0110b21230600889288c37004430d44bf802212fa25cc01109711536008854c8f9f00445ac45b5802216d20f7c01103dd1e9e0088e0c8eb30044633463f802218fa39fc0112b411ce600894a68c7b004431e4733802254e2395c0112a291a9e00895408bb300448b145ad8022378a2a1c0112671147600893448a3700444754519802246ea28bc01122b506f600881bc887f00448b3437d80221f3a0f9c0110e7d079e00881f281b31d0ca2340b78416543204bc7590cba0d3439786730bb21c1203cd3bf079e499a024c761091e558a008c09700f2147428d8011072a4d3c0f3872b0a2e1ce402480b7007a0e5c25191fd027a1a7c9da8e4908b2034c56f843e812f248403cc011072a079c1aa851d0a364d3c72688c1016d00460f387a700f23a0c00884590a863572008c09701b200441f58cd480f31ccc3d380b7074a393464a81e70a2e146c28c8427276a4e0455b8eb31a36376401e846315b216b431688191046207c8ca87e10f3a))) (q (ReplayFast.packedGroup 6 0x20648a483b8855f3f1483f905b055e41c2750c2b7056a1c9ca5b4b25964a0ad24becea1257d023e0b4808e92eb154c4ba897ca1fb084c07450899f2e442422d90f898d74e6c0b68c6a8027004c84450fb8342065428c4c1b88c2306a87bd0ad22ca403a87ac66b023e4dfa879c3a7095243c6209934ea16b244c85a50ed80b60e946ce4ccba92a2af466550cb8e4e432c2c983928c3f02b430f50eb9fea431e65290c6a1d335d45434fab8e324902645cfab1915439e0fe852aa1cb1d343484a738c7a29ca61dcfcf0eea4222536ca6d18753be68698ebe98d7475c9cd85530bd9306e22e8f6894ff312c53f8c1b112a31aa36cc1870db23be2447c5eb111d247e05e891ea1c316d4a7781f2a1b3081c90443118e520c42716c0e90c7d12f639384bc84f353d413c8ca51c59435e1c28ae29fd33fa422b8ff4a1a7068c0cb81e694e7478c2618a731ae943460478136a16f15dc9e3911a98f31ae43834a4796522c3452388951631308e35e8e1c950b308c63c8c51112a2a1275ac499091e0e326bac63d23ad2a1e5438eb4935f26bc8454a87950e117485b4a879aea431a536c4dd18651906097848905e31c9c86542efa596506417882ef0c824e52534ca6d14d22a2432a8a86a19f05b4268452387a6148a865c72f0e6e280a85fc3e9219909e67f48fb51fce09e47dc50bd8e5e1cdc39d8a02a16f114c85b496392c64efa85cc30700a51e5e044879687b3170c17583d90c7d42d636084d6a167496c61050ab968a4a345c1508da262091a221ce790886158a822d3bf0d92506281ecb8b179a0afc5b250398d721c1233dc67b24f940de1948a1d251140d65b08bb7057e2e12495c0851255006600c91a6a063028c050812a829f053c817c739260940ae11a9288a03719d49b350199196052a791cb8116de0bf45d04ef99df232947914bf997f20af46104ed58ce63b524fdc1190bea17dc4fd4025804a06da1c0c381070a128a80bcaad28ca2e42808ca8b057a2ba27ebcfd7146940365c887dd179d3f8e7f18aa6969346345a480ca9fc72e2c15e8b649faf4fdc5284fbfa8ae2a7a470c67311c13d9e11a83f68c87190c7bf4c13a6e6128a4f5c9ed1eae27ac7b34aa5a7662a946874ac19582304a7dbcc39157e0b0c6084fb394a21f7452e4b2583d22c927d7ca5114c20b0c51a4fada48a2a8a51fc1f9147d28ce10381fd146522f645e868e9f571394641496992d241d27ccd05d194a3f1a649cc9305413e4648887ce9f0b18f42234f7f85364f6c1504f7ba0b632947e24f03818a0df277ec3e31aa13bde165834322351d9610887650681017e02f840e91c31cbc33888e09dc716ac61542e7867a0b9c0f9483f8ea220fa126c24d04d13b76302870d0186462a76dc67b057536de9b9838b1b6e164c15d4ed18c0a3b4276ac67507213b4606182689d9f10541c54e4d84963932760c1f30b221a0a75fc0152ac13ace33d82b69d5b25149df4ea7a92a4c12750c1e304d13a6e074828e9d334d5c81a8d6e9d2b099c2df4e89a25e44a2741c675258139fe2f584349cfb1d8c6464e659cca30d2736d0e9216535a62ac8d689cd3430c9c78ff09ccb0ddc6084e53a8023f5a67bc56d0b0e33da726c2dd0d6139267f48f3d08b63fd2721cfe90c663ee271ec577222d38e622589329c6703a44484e2da07242dc8598279204938a65dc8b8506022bca713c7510e8a31d2710cd7f22351f7e37886e7142906a60f087de833b06a40ce81e699ab244c26b41a5803606acabd4199834a06640f340e981ca03a2664c5f70b2924ce664893308c233525fac76117e9386e39d872d0d3d38362bd85b50dce178a705c6e90d7a17041fb4d978eae1a7a6acd29d1b2e3562702d4850e651b3e45c86ce9c0311143674df58ada3a526bfc03f1afd37ce394840e9b2f4a746cb845f222537ae38c92ae9bc71d5c4de4bef97de2e026ecc7570e0d28561958a14844b2fcc6bf82249b9f3cac0c08f969b9747349f14dc1a7e20a3a6d8c5c30a99366633b89009b2334cc8614a2d854228b414e4d81a1863e64231910c95cb00e45724d7f806e00ec7714c6198c22a726bcc18112f535d622890fe94173374652953b14163d0a34ec7570d3935a62a585e29abb43046528fee9ab3433c23090c89a3707dc07d82ab89da0aaa46ccc29006a3bca3efc1d9036517ce27087de897f0ebc25f439b8be60e6a401c7431a3506fe00d81be8d8708046c843358e9e2362156c63b05590a3601c880285131b0c144417582ea0cd2098c131051924be3ae892e9a9b1d348f94d47875653726a1c06b00ca34c608c80309a5b082c8c34d278a264c4a5eccbd92a35035610d80d49a4707dc9834d1b8582463a2eec45b0bb934562718e288c971d2c325467981d619e2685c2ff224d2406a3a89009a0b24449944cf98c5a1f6266ed0c1218e11847be48e18232238230bc29d0c2e0a8215cc2b928ea220266ac455141242fa4e5d4751211062687c910722123fbc3158188886f3f1c82e9067086e42024ddc9cb137503a607481e685130a241784ccf85d60a62466c10b02b51b7e3a486df119925f631e897c999704dc24448e191c2299a664d1f1140e482c4994cc38e8e3e1491a4cbd973e2e0415f8b5c993f2a9c5e682c3171532661cb90809407280c0f94c9785fe325a64acb9b0fba2e02649c29d061e) (q (ReplayFast.packedGroup 6 0x1ca439b89370bf62bec13dc8450d3e125c57a827b15e218042fe855c8bf717ec4fd8afe8bf7147c5f18a8b148617e457880af0bf62b9c103841715de17943a38dc524220da4446c7e515e9105e20b8867883a2be220bd14d082e2bc48468a42839719a4356842926be216c42e8867111a072c914514d95fa1ca439b945b151610745f1caf9229a2f8c57e514d95f2290c8469240882f0fe42fc841715f245349208a42a29b290c57e8afb24725174545402d95e22a2c016924115f100b63028ae7064a17e457d874b0bca1cdc20b94af15de2bd4559859f0a2619a4453914d117e49f4574802d15da25446ff8aeb0d5e2bfa920caf10c0a2b9c05682072332091a846c207211a46325f1c93724822f8c57d5241948648e63a8952510fe44bc91c8ae70c0a33845785239840644a2916cae70c0a2bc225bc3b107822bdc35684b6a45717ac57352278e9a1d1c5ea5225840648b40a341f18b0e07c2645d32719152b966bf8ae492ff19d44bf5221a85e2a9a90bd05b271e3f12265cb8317022d142658b5a987b1ca461e4ebba262031a4b1c4511299039e8e691d701ce056a095c2210256095c12a82dd0f4d1b664b186230dfa1c0436c93af12c616ec11089c5242e1c34865801f1d75485e2dd8221265e50fc00f90cb081d1b6630286d904e5258e20a84b0928b25144b1521596822d6c1208a4ca41f015c0624ae388ee2b8a86ecf3d271e3df22c7c58f295a4372905c62317c948161c2848aa2cf078c8b352018eb6140c2f08c7896d723fc5b551ffa3860fda59ac4ab28fe1292369cb350da51c763a6871c8d2717ac34951fd8b8609528fdcbb50b3e2eda6e7d1fb26aa373a8fdcf711e2e060c84e471d8ea22f42159c71d056547c637b86ed0bb6280a8f5c027050e0dea404caf924b62bb21ccc59f156620241cc4c6798ce2e3a5c3cb8322aa2e1a8efd46b171917b629294ff0bd94766499852d27c5404e9e58b908b1f16142c79012a3971ffc2e08702a39323f40ad4fe99fd23f62466c1291199471e12d802307f609342ae46799d2619e48bb4c378b220e42619c07725d120fe61a8c37162a20fc61951c188960a72464c8c922e546c68d884e909ce2bfa552c6e70de23b02218caa5086146fe37986e908612a961768aa4a3770ca418d93e0a37350b415051b1979e13b457c51afa8b247d44824c899cc6499464451a98afe55fa8d3d05d08ce3d8226bc4d70e62406a5b8c2e905350bee5c18af105f62dc28d0d37303d612824fcc29313f146063649180a32f1af4a075195857e2e0a8c7cbb324b62e128c5ccbd1929461e5e5859f179946069b683d109ad277604480e905d227725cccb6f172a2d745cb86551731451e85e848c8513451c14451698e5a4bda840c0d3020538361348ed129550ece07583b28ef31cbc3928e0c89971de45c343b38116132c1d94f11a1023d8c0c18f109c7b4db48e182570d8a133a6eec59f1bb90a2614485629677446ca698e3c95774d4c59d49fd8c164ee219cc33913f929c619c8abb03fe29c28b3c1e901de247a51fc1f7147d458e13282e495770ce44fe8abaa2a71d1c295514b95f22f3c17f8b7886b315ac1ac4b6d970e2d6c5c4865516d927f610389fc9bb313f46ec510f82be30ea05cc0ad017229526c6ca57148629345318a61240e28d2546cd8d1519435e22a9058a1233e5c8848fef2182279c3ba4c558a1e144c28a8c54a053000c487873e8dbb1d0c36e501b83e616543604f0383b607a44af815a8b1b1634150498d84d226344a44e95a13a426478b9091076a3dc2700c9791e3d349ea4a8f03022d10d64dd843512ed282603a807720510ac611082b0940f281c26c8a088d870b0c3614c8786124b1263bc60121ad31ae3b0901a849b02ec126413382663802238c22308e108ee38b823a88fb11f46ed428b8ac20a2a4cfc119133d24660fc92388b7f144448c42b1856216fa0f8c45303e130ee1918d2697b3124c5ec49158af6245204bc01b012d281e1aa8a0694130d545044c1f80da07d259dcbcf1786139457c4b359d2a448236cd2b3125e12c20fac3ed083a0f941f483af072a172408c81f504d60a8414d80e122a635a459a86d92296443c2768d5c966b53e410692c50e4e458c7bf42af958631341538c4e83eb07d403594e283eb0a8414d80e104e60fb420e83e507a610441f483af072a0464a8c911f224601946a19053011e07d42dd8249166a1b342f094371db610b419882ae966b0a842e481191ad212c47bf937316762a1c59a8c7704520b0c55146d9a296443c6ae86d918752cfe93386bd262a0dea59dcc6b0a96475a59acc15183e482460e44dd990e2cec59f84dd1669458ea8c8909026a0284829515d8c9a2bfa8adc4eb1765455e5e68c9716f9443e57c8afb221e2b9a8a9d1cf03b21d74193892f062212f415d863ea2972f3c5ab910f17a543460f081e921a13cc67838187030a3b7a793cee91e62116c7934c7798e62a0c63b90d9189d44ee03a93ad237209124bcc03712f144d65a287dd16a1414e48881b89197232c15d4c8b9d2a07ca643cc8b09d6137c6434f079eaa414c0c18f06a267447483146d195da2be457d86d1148544b63868272a24f16eca4092b2a22f445c52b512187b207ca88bcba3170a2ed4a748894a21f17ac21a8a33840628ca85ec7272179440e1039442a0e3) (ReplayFast.packedGroup 6 0x4e4c2f0841107d20e5404785c900ca01ac693802d212246c45518ba3176a2ecc0fb9208882f473454343d7830e00b21ced1fb1cd10d2e08a89091efd0c7e18c81b885c71cdc662840e855f39945368c34811f0fa4171857b0d4615f42a7854b011e1074107936307da1c9c3968413133a1ddca08917b1182078424591cd04522a1c7d6408f8a9e023c105806700c224441f68ac4811f1784171857b0d46188c2a383d3011e10941148331225a4dcc9c4408f8c460f4c1f682e30af61a8c208808f1a8608a41178330811f15ec2be839504e61a8c0fa82f90ed2172405d808f04523ebc18f8a0b170a0abc5da431f8d4608a4198832d04ce463c9b990e885c715ec35186230a9e152450783ed07d20f4c643826b04a60b8c18f820d064e1094a08917b06950b8e03682e312ca023a1a5c8c106960c4c0dd434b83c6010c0ca806f191a016c6f942e385c602da18fc31303e90bbe76e8272855f225415742a780ca0a9a171c06111f90a9e02d870d08490a268ab8bd484df0cc411441d58376373c01641c9869614320a4c161248500b60168af90292108457d4149805a2be40a48aed083a2bbc13781c915fa1d2c2cf81d484df00b457c85e904dd07560a18a8b15e600b457c814915da107457782131486185445388ad1096072457e828915e202bc9298af5092207544aa915c851300b42fb41c9805a2be420981c883ab20c445f839d0d1e0da4332924683932bc40168af9083a2bbc0a18a8b005a2be424e8a430f0a31ac574869715e905260168af902862a2c521814915de104c578923b1a42167c1b4836b111a2bf20a4c867005b290c103802d15f609c457686b710fe44bc2fc402d829200b457e81431516290c103940b10fe22a443c86090a3e24dc0e48aed0da2202415f82f915d236b409681d52a42184432385c905763474393867f20710756366859f0b2e166c3448aef15d62bb418f87510a1e24e449a81d50fde104457841d58c160f5a0e4ca43040e12620a4c1c915d217ec0168afd0cd207245748aff005a2bf45218207281621ec45a88790ea2147c2878af323620a24576880903aa0522144c61904d62bac915937a839300b457e8a43040e502c57f887d117e290c8ce8ae715e6193419a826b15d900b60a18a8b1486081ca058885102a21fc897887910ca210c3fd887d10ba1d4428f8937005a2ba40e48aed2a0a0be41448aff0dc62bac8ce8ae7054e2bd40978675092e1f9416b836905de35bc1258af1240a157435142a795e646c457f8a430c4200742138af725120ec492a84b715e10a260a18a8b1486081ca058885102a1d440e48aed2a0a0be443c87fb10ca21fc897802d15d22bcc43e885d0eae19744a08af5003a2bdc35e8dd88393050c5458dff1486081ca0588790ff6219443f912f110a20540168ae910fa217457f828915d61abc0e44289828642e454541c982862a2c57f876300a6084419188650ea2143c57587f515ea19bc336888b06d217ac2f48ae715e21c341d883c115ee4d4c6dd402d82862a2c5218207005a04b490f867704ea0a9c14480530ec60be435386a905c62bac16d81c901950a9e0a18a8b243e00b450886bf0d7a2bcc5758af72832136c46d82d715e90a2657681431516290c57f86e3160e2baa0a1c14315f20a9c57f874724e2221440a887f225e080c09e8a43082e09ac1cd8aed10120a24808439b8e8e0e6c47645f9948609b420b45f590fe073c3c842a782862be409e85f515da1adc4428815054e2bec36894c12022284c57e42a7828617d41538afd10120be404b42a782862be42fa82a715d917d61388a4302862be41018afb0933549443f912f04d6105a1cdc1cf2531050e521841d02850a26371814985f236b4575414395e60524573814315ea2bbc1cd826f88262bc20c7c0ad0bd6245a0a4c14315ea09ac57681490d862bca0a4c26f15fa12642fa826b15da08040a18af5024224dc0c786a317ea19cc5748cf10cba157457f8749029217e4949879f04960be43f59317051117e657f8aed15d60c6c17e90508beb09bc1358aed027a0b0c8088afd0cee063a137c26b15da0cb409e802d04de0b0c8088afd0cee1d841b881f311960a042e1917b04ad09be0a18af5148609ac57681212a521e8c40788e904da2bea0a1c14318d62bf20a1c143083a2bba0a1ca4303fe09ec576937315d223fc0a18afb0f4a09bc8978417a2522b9a13dc1ff0e9e0b0ca97925c805b105c577827b15fa00b457d85f914862bc42fa8a8b03fe46343c787a310ba050ca0f8ae90bf74dcc57a45f5805a2bec2fc8af11486105c57785e50e6e17d457c85fb15ea1a5c93e8ae88bf700b4a4e8afa8beb00b457d85f915e2290c13d908d15f900b613d8afd082e2bbc2f28737156622b43e5884b148617d4545802d22aa35bc57a8369248e549457c45f5948609ec57e85e5082e2bbc55988ad0f2607fc48b918d015a48b213dc27b15f217d424e88448bef104c57c45b3815e46342d9878a8beb2a2c2fa85ff15ce17f4578827b15f2105c2fb8aee8beb2a2c13d8af9082e2bbc2fa86030c022b9c57885f798d62bd4579839b148517d649b8bc884f724dc28f85fb09b209ec57d89fb0bee17d439e87310e6e000c30d952284f7147c5f18a8b1486105c57787290e6e24dc13d49fba3622bca2fdc51f17c62a2c521841715de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x351c7d38f430c1209b41f38eed185616ac2d48f4f046a3e323d3c8311dda20743d348319e86182440e8f83079e351c7c689671f4d207669788311dda010440e839514823e740ac81510e72046413680a5082a3e4240ecf431f4a182440e48319f3a0e9c5ee860910620e9c7a18c2b0b524e3c7c6840322f20e341e88ae3140d15b67a18f83007e3e942b686091bea4192418c6231f4d207656d8f48901320247c183ad1f3920261ca8ca51e851fbe1ea8f8c8fd70e547d2842512a64d3c7c483971f3a4cdc7c147e387a21c323d3c3e71f050c7618e8ff68e7b078c0ed81b48b3706ec016405d9da2017470643f387e644cc84243f387e641cc22b905c87e7447422990588393072440c41a5a726024439e81a507e622ca0d2c73d2766069439a81e5064e166c14d473d8e7a02443d383e711651e9e0d2829a8e7b4ecc0d287350e5a07941938a1b07d61c0a0d2c00d075e1cf439d8047001a055c3d381a5272601bc02d85950842128c25592ad0cbe110c9be47d39b863b223d3c0470f1f504408b478392762cdc5e7434b875a4e840ab8043282201bc08b834b21f6386c255854388424e4a1a5c15700860eb4037805700b2504408b917b07424e2c2a7854b27420d2c6ed84ab09461e3c0d3897f06da150c3c1844c8f231b54283434b875a4e849c5854b02ae5044021811700de016402b917b0a9e083c2a1834b1efe19dc55b478f9bb60d2a3c1ce371d991b8e0c2845f007a1f8a084c20b022204240ad86d126750abe4f4827d055d1b4608c903083572a049018a6e821305ac1948119035604240d58415041605ac012830904e606ac0b58329018626420d5c111041606ac1f5933a8357127c24e842502d6082c08c81b5014240c43d3826d241d0426084810f03551a76594827116191a5e489844c8d1f211434e467f806e530a336c64d221918062be824905021cdc398947c8bfb158c47c824c8bf71cc458491b688df10a426d846f2439053e0a78ea688db48cc3e387870f7e452401b85a900ee0ef4937809d095a11b22fcc573006e10c43e1911a8bef2e5452b8b6117662ebc7c38ba285e30bc424245df83b607a40ad459b8bbe286a2bec027002e09244a44517830200b2283c037216e14fc93743a180b60e8403744dd8afa4e2a245c59b2082145c3e388211f76141c81d8cfb072a253426e904d0f7e45248258397208e40fc02d93d909163d4422f847720924d3c1f583f907763c122cdc5072076145c3e3882107aa0f447829049208e166c82545078a0e0f9c782450789ba41347dd85730a2e1f0c1ed87bf22920f3c1f19041209201dc8a7816909ca4ba226ec3e50a0e40ec82585170f8e208482384dd0b373eec2bc8eb919f6117c1cb848b00b640fa28bcfbb0b363c14919904d07ca145a2cdcfbb07ce145e5f9903a8a1b010c0ab8abc829f05540a7450787da3c1226ec3e9209112660c1816889174f647a94437a46630ac3e0853b27bd10c603a87d30f060f6c9d3809d05fe2f6a045c08b144d105e5018c36871712ac7e28f5f20b6378483c43898d72299a064c0c9270629c2062c42101890b4e706870c818b0b4c06292f90a621d6c2838319037606dc9678c3d02ce028c218894912350b4e18c8507018a0fb40dd40c5818a0f4c169431f88262b3a169c0c506324be4298875b0a0e328438483d50d7606e42098be6854f20741b041ab923e26e206fc1a70e050316209841d286e141c06f81ab07da02848b4870b259e4df41538047023204dc246851729460e2448680c4854f141c0d583ed25f21c2c4ce841d04df19742534169806e362411640df84de037c0ca850725f20c7c0b482d303c61084153891a863f1c2c9c383f6854f0dec134426fa86e4be42988507063e1cc439b8119133a108420e875b25f2141c0f081950622477461e937d0af609bc24684a72052246a137c6591805037e28392f90a620c7a02fc1e900bd023e06f8a0f091615ec351808f0c4615f42a585470b920fa42f083d30826126429987270e4a09bc466927d28c20e2c20b940f1c52291c53f8a8509ca40d421b426f81be0fa424c85330e521c9c3118a0f04e6122c2bd86a3011e0a9c465826e8933037c10981db03b2188c5078273091615ec351808f054e09a439b82bb04dd0a9ea08917b0af60dec9a0819081bf188c245842507a6037c139870d01864e4c2f0808f0af6152c2a382a727123b449b9849922f601bc1bd8043032112660338499139217644c144999efe0a6c14382eb11210626a08934103a9037e06f862309160f4c21283e9011e0fb40c48498896f4e3c86041898af61a8c2be854f0a9645eca089373082e08a41718043239a2edc40d90dd271e00b40c481831e3d0b8e48f82e31395126606f848b0af6023c2a59411268246e206fc6232726122c1f4857b011e15f4033806101be0844311848b07a610941f4808f0afa15ec2a7854b119a247c20787370e521cc493e834113be0c1c1478ab10931037e10884250a9e151c9c4840b19a204bc4498ab502b6037c489817301e21266351854b1efe113417c8a87073a20fa245c41d0bc201b424c862307a60fa424583950af61a8c047857d03ea09ac25b8a2d045e4d0225bc31b24ce13741988f9882f30c1c0bc4499872a15ec2be8229103643ac65294b88917188c139857b0d4615f403681f50676) (ReplayFast.packedGroup 6 0x206c7e241b980c2019c16840b181624eac55140b197f22b4a006c0b107c6003405887350e5a07740f280452742543c38181c9065a0c9c0dc81110f790c9e00680b106ce152c9d0832723750cb60e4800d01620d9c9d0872d0e6a0114a8787030a9607740f28327036a46ea195c42109550ca6049876a83930f9c058400d81620ea400641b39236291454641b18cd643920d2c06100ce00c205ac5790072446c3e388211c261f0c1ed87870f7e451499a883711f502c60588d651b263b243e98ac51b4d02c60588517016234f405a8d931bfa3294919938f072a0e5c3df800d1bda452402d93d919fa116422f8df11bf211dc1e8934f1cba37ba058cd93034a06c403681b3016a4e4c09e832b0072182409e80b10a7200341cb8157065234a472c8a0d1d1e11dc0e44329816200e429c83970ad60ca41969233185610dc77187c30b4e16a434283db04a636d429b8db3154a20243668ad4865700e430480b10a7200341cb8a931a9233ac9f681031ae20a4c69d82a5087a072620a934e8363364c05a81a5007202c42c3832906560cb400681b11ad611a46b88e1b0d1a17441ca83971a922a4c879941122f60a7467584771b8245846a981c91a7111a605a81a5007202c4006856b03660a5c1498ceb1a760a9423484831a920e5c2af4483816a0e9c21e84a688d306cc1498d3b052e33ac00680b10b0e02d434285d1072a0e5c6a4843d21e2128a21ec46908ee354c3b786330fce10f20d8c0b5034a00e40588587001a15ac652822b072a1f043b8854309561a1456285a0835b2b5440441a58162161c05a88b30b9e06b40d8803f045606943df8ce7195e44dc15284828ba315ac97d45178362069465941b39b2606ca1ebc3af282106ce0588adb0b0e02d41a281b31166173c0d681b1007e08ac0d287bf0f86339c65a8caf19c60f6c36b862d1d561a1c9ff41b3816a2b6c2b58329065a00e40d98e151a7e08ac3e183db272618248c291891b56368c70341b3816a00e40488adb0ad606cc6b5822b0f821dc428b8395072e003472c83d700b6557455e4517994a02d21ebc0b515b602c41938dfd001a161c2b581e506560ebc9c986090b42291c3428e590662016c1e88157138229fc01641b381222b6c05a832903ba0cb40d985a70b5616a41298db51a7232941cb8db300b60f4459983d71b7906ce05a803901222b6c2b581dd03ca174444e889f10421f241ae822b152606cc28b8cea8ba302d456d856b0ba12b6e05a8ec90fa615c46b2803f22361f0c1ed85d18ba22b163049392957b35ac73a8d29030205a2549c397001a50546a445cf9526173a41bc1f9230a377c9d388fb17b613b43a290df0f5e20da552ccf525fe3722549c1a503612706aae89c1012206c2545c2691da253ca542c47727f11ef6021806f21f60034021806f21f61cb4196832723521ef44ff4a819ee6550c7b74a7f94fe3ddc77581871f4129fe53f818503023cba53fcf1d03064292538d0a322261b5c8884a6da112118422a90fe916307ec45849e799ba279c22f910887e30d1c1f842e7a91a0b9a49cd1cb07ed120e648800b047900a601484829207240c49c488d8dfa22322fec0290bf920762b9881c94cf15c48c44a478ad641923e8c7d10cf50526271814885a7030c1694679892219e21ecc72507b112fe0d284be948747f493f443f834a10fa49dc75b127524de273893690130e9440443a1808a0e8202fc73700bd28fe33e920494730d54572433994e2147c19c4a1b83fa28fa2ffc5bb244509362ff824c9423011c0528943833e06944a14a0b8412440a39dc32d1c6511f639d847c940f55ec66542e7864e0b9a4fdc6e71c15120e00f84828b7f1d1c2df49b989fa2cfa4b7c1a5205d0f6639883d88fbf15ec3ef40038006548a4b3cdb71ba524ee35e9398927319dc484493784064ae212ac92b04a924d62fa92a0924b006c1059052923707dc0fc81fb147123b679388ed01d2115479448ed88a6118477248dba9ce236c7a184551fd9236e22984611e75190e37686429183009c8f58a9306f5229e7988f071e1e06047b04895a17a243c254488da75e266431d8267224d05e61898178911312242438593071d219e678913c909701141d6806e907f00b48d8915b177120c610589248f4f1e9c1dd47ef8fbe2a923f5c2a10adb044c99244af8af6178a245d1b7108a171a1b9c29d03224efa074cf9d10963bb43f783af10963bb402081190ada0fac7d184af106216047a18f831a5e20fc7c4805b148205640a887390062219c3f5840b0a3a03a47ca83730915219e7a18831194a3e0a425cf4310623e0c2578fa70ae2212c7d1881d1f1a212c7a18fa5075e20c47c18ca5271e0e5c4998f8908ee100c9a7484b875e14b442583d11f19212e2578fa71e8620c47c1803f1f4a15b43d3944b077520262019178895f04644188f831e8615b4697880907da3bb441f8f8900b643b4425842507d20f4c1fc8fa31f1a01dc433888929fe3e749e28f951bce12bc83848898bc2176c86589c490cf3e8c7768f7903760f5a425d0ed101204642b68d2f07d2104c7d1877722f24d3ca7f91f1018a0f5c7bc483f90623e0c7d2839719e63d0a418cf43079e3e341f18fa307ca3e9c1f38eed12de207603b9233111216a40b484e524dd1e9e6cf88408adb1e9c02d856c8f4f1e9c2b6cf890ada)) (q (ReplayFast.packedGroup 6 0xedc2788cad00e2169c0c28257196e0b3416f916d19612cce66f8b3b0a22143c5998e1f16130fa48b08e6b1612207a59dc463166f11841f48e2e96672ca42ba8b049653144428783e92aa655cc7174b09830655c2583c463160b554c8b88eb895ff15d401c836110324524aa98e66869f0e5c1a78afda2fe35da57dc7c910e929ee22e84631a3d258e1cb8d768f4f1c8428a81c503a61c542878a7b235631720e1c7a71db2351c7208afb1ae62bf473d83e907da3b146749553229220640e1896309063a5cabb8eb095fb1e9c1e98ed895f735cc72f87a71db2351c72083ed07a633a473d8afb072e3b4a57dc5792ad91e9e3d38d72953315c41ae47a79da62a6467487a71c820f8c1e78ec5103a39ea3d3ca9919d200dc28a8afb1d8a0f443d38e7a95f72a646748afb0f8e20847098cfb09060e5c75894151cbd2bee54c923319d1022e043808a9057161428a851300aa446c415837e952314541dd8a9110812a6654c83e71c812a6654c83d51cf52a6628a85110b520edc215c42b1081255e24891b3263a084c3b0895721991d663e9929f02890b9e12982e70eb215442ac812d15312be632e84bd06992bde24f86a2861326a457941b782d60c240db484791d2211c6b74af58916157225dc119021e053425d40bd841604640f48057017a4722579c11900ce018425d4af18232102c02d84ba95df084c4aa4aed90c60332575c5c30a992ba65b082bd15452b9e2538d5094d74dcc05849958a622652465c5731a0d037620e80dd06cd180e1158b3a86cb400c77d8f4520020ed4803436384e60b6e301826881bb1784281857f23de0d941b1811901ba242493e917a81cb232c13940dda4b21784281857f0eb603748f787ff06c6108420983e7079e0d3407242b9971e2a745c688ff16b50396385875b0e061afc06286a905f232a48f7854b0a8e1b3414e8c9328320f6401080e5071e1234536802d15d20b6c1f782b916c21fc45db8a6b17090b6e0b082750662261481a821309c6288c5b680a701961e2c89787fb10220b6c9318b7a94db00b40fd81f914a126ae536908901d2114c7c742b9935623b206ec0c506ca1784281857f0e160a443ad87ff0a96478c8f783630a8e496406f8aeb292a045c75f82b901ba0cc411484a715ce1232575c75b0a06084c0ab853295d32e945c48bc526f2296a4d5c9ab203e49ba573c413071d2b967a0803d1fb900360068e9a944f0034513468f801a1a3a431c00d10c52b6e00690fa829f00340a7408b801a022a495c00d1255105e006841685e300341784ac5801a322a55ec00d23e11b4e00686d2956b003461b44d7801a135a4eec00d13b92a960068b048277003409d4a93801a406a546c00d22412a0600690ca94ff00346ba4a73801a3be2523c00d14e5291600690d28c8300343204a23801a38b250ec00d21c128360068f84833700340cd43d9801a0f62501c00d1d8127e60068a1c833b00340ce49f5801a288a3bcc00d0ef127c600689f0833300340cc49ef801a38124e2c00d138927960068a02934700344d14995801a26524e0c00d15691bbe00686ee937f00344f74991801a26424d0c00d13c9266600689a092af00344ab4011801a00422c8c00d0b21186e006861a8973003425c454d801a15323e7c00d0f9d16d600685b483df00340f74759801a1d6231fc00d0c7d246e0068e168e73003439c4733801a1cca395c00d0e55224e00688928bb300342ec4165801a05922d6c00d0b591476006851c8a37003428d4519801a14621bec00d06f907ce00681f283cf00340f348b3801a27d21efc4c307ed0ac628583df19a904ae040935101024ca41588beb1a1e0204051812b061a0a1c14c42b1801a0204110865f113a082c818810902220ac40ad8db104ad22760409328911f13ac0fe918322de0402241c45f090518f600694850c7920de555859f15511fe69d18f668fe347ec5ca47ef9a1e47fa3f3c21508351f4e0ff80ca8f7b00348668761072a01848db8c6b07c630dc4f4404f8402013a3b7c02d0e6b1fe4809472d83ee5022159cae10b3e0aca19ad41326b60cd213ec27d242d1a1e32c86610ac5173e006892b156912ee006820b0975168600680671569157e15e86de8a87003423b81648a73084c4df40ef81de1354a854517841606fa21ec9f9063502ce79a80b31ed211a47bb83e7079e0f8c7708f6d103a3dca059c43d1eea0e5479a84691eee15c47b885171e9a2fcc3e183db230a18240598a81128a0a6228bc3971ed643b41ca8f551ee2145c30480b31ee614e48bc8db7269e109457191a318d6254c7b78451016114e6006805b072a11a47bb801b0806102c7b6881d0a71145e00683971ed63dc402d839508d23ddc00d85170806102c7b685a9185614e677080410102290468289908a2f0034876805b08d23ddc00d9179269e154457185171eda16a46158ee1244602045208d2d2651145e1e887f0816711a47bb852d07d6109477083f907a248cc7b680b30f7d120e22e80e888d33cd424183951a8e11a2241d4dd0c463da479a8ca51ed23cd47ba83971ee23dac1f490ed1ee6120c9c7800d0ef215342bd801b08a22f947b785db133211dc3f744839ed23cd40748c1b271d11a66528f68887b329479a432d882612a212ac00d04a90c9e0ff924b2a510796192888e83bb003487e94108393) (q (ReplayFast.packedGroup 6 0x70c1f18cd88387050c1a78379193a0edc672810303861184ab283cf198d0de61a7814306f233341db8ce50206070c1f18d8b19b10de60818143076e0d3c67281c30a22143c1f183cf19b2331c36a955519a620f4286887302f613ca1a7c3e7020506beaaa8e1e820706bc0a183b70386040c65d8e3b1c5e0d3cab283d51c3d0d3e08181af1c5e050c65d81c308c2114c7158d03069e3892081c1af03860de4081845d08ae29ecaba8e87069f4f6428682a780b2015c4a1410386f206bc1db81031d7a358401f83610871040e1bc84c1076e070c01e82a71d9601040e1803d054e04641db834f1d52396c1d7805b00de04f40a881590e7200c4067810289830de426083b7038635b46ad8ced2ab24f64437805b1a6a001c0d18d4a89830edc0e1803f054e34ac25f8ea886f3070c0d7814319b211741bc803f194510e61ea8e6a854f15d415343b3874600421bcc1c30aea050c1db8ce519b20a9e153955886c32cbcaaa41af82860edc0e183eb07a2339465d8cc70b5255548a48819112e458464e8b370286070c22b8ccd19a6050c1db8ce50386464c65b81af0a19065e4c088aa82ab55bc41c4143838605542b78143032e00e4aab8361160a207c439955906f239841e88e8686f3050c0cb81c302aa15bc58285110a1e0ecc1bc83d11a1a399c2968c6909fe14321bcc0390ade0d8440f88732ab2208c3e48b051cd648cc1bc43b3838605540a18197007215bc1b0881f10e6556441187c9160a22ac1d983791cd50ece0a183b286f30f446b04197828605540e1819709820f3c1f1837901e214fa1bcc19709820f8c1e78e6b08720de4733453f9a9e39ac686955915f622aa21cc4c1032e050c0aa81c30a7e398421c884f10e255641f18e6a8a7f0f3c260c1970386055470f84c11c4a0f446c58e2e8983065c70f814302aa0edc0e18515098238bc36a955910e6226ca038daf0a7e0c7c49d83c118a114feac283c12af113060cb8e1f0286144428784c118d214de2968e2a8a0f48cc6a241978286070c0aa8515077620f44399559032e38bc1d9c5150a220ecc27b84ef8826312a1d9c50f1765065e1f18515077620f44399559152235820a1c155038614541d98143032e55d429f8e2e832f050c0aa819707c638aa0cbc51507a2399c1dd88410f922fcc6ad4143838605542b785150f12050c283819707a232fc70f41978286141c0e181550ade145401c955708c613bc1e8819710a113be28a83d10a6d068e28a851314c9065e27785070a1a055c02181a3032e1464037450782860ecc0e181551d6e35846fd868d0a0d050e3c483b30386055427786d7028638bc53d8e110072555c74387a5823214340ab917b15b603320a1c52d038605541d98aff0a22143c0a184ff1785050e29686d7160e050c07d81cd038a07440e9850f028a1e843d287ad225e062c3e98a48960f143c5534aff95fe14b4326850f092e2f3257fc52d0a26143c5dd4789876605541f185150a7f358491987bf22920eec1e78e6a8767070c0aa856f0a2a1b5422e845308c20ecc1bc8e25079e14de65f8e608767117436a856f0a2a38ac1e78cbf1ccd0de60aa81c30daa13642b784ef012214541bc83b30a6e0f3c42845378a2a0f3cabf854b272232fc72243b3876e386400883f686f31b542b783b31a8a1b5401b87210a2a07140e98513246649bc3df87c30a7614fc00383db216e0de41bf8537001221543c443b3879e0eca428ccbf1a190ece28a83b3197e353a1d9c515006e32fc738882b1b1d055627783b703861454288851302aa38ec75483b307c63af422984611d2234acabf83cf0a9639dc765939100ee0ee472d88390b0a209c1bf804d27b10ece1db8ea902aa38ec1f18ebd07660f3c73b43b3876e070c28a85110a1e01dc11983b91a5620f44288873087213c4748817b0a1908ce03b85150a22553459f4155876e3aa40e1857509de0edc57f8e5b04663a4423b80111cee2c14583845d1a56475c75e939b0aa64eec2628155137d004623b8403071a31541d98531002108ce1db81c30aea115c58284391cee21441e8881f04663af257fc3b71d9600e40e1857509de0edc288850f072e0d3cab6923708ba39dc7488ebd0a5a130462044ef875e13ba3d3c22d1a8913be27783ab1c5515a657e8a9889df0ebc1ca81c30aea55b427785150a1e10742088c4c89df55d41e88e66876f070c1db83e509de15d41ca85c90a2a143c1e9841f07d2107420887a72ada39ac22e8c4c876f0f941db84ef95fe0fb465d955310821f2471a88e51a890ede57f81c30a2a14442ba83b700ee2c141dc845d10821f241f48bf31ac10ede5998aff0ad20fb40e18c9d076e117427743b7876e13be1f48cd8876f145428885130a1e2cdc40c881f000e4524426887307720edc21c84ef001214ec66686cd06fe2c246604b37929a328a599caff07ca0fb40e183e91c5615d4aba8b0519a52ca602d955c95ff0f4c0e183ed198e0f9470f85691a1a2bfc1f48e6a95ff1444287823308ba206440f884d10e610e42788e6102f6143457f4b09a72211dc2a98ecf1ad115a61f283d307da070c288850f167615a470f8463161115a60e183ed07a60f94599856916762c1c59b8b330ad22cec5838b28967f1444287955096771454288850f1976331c23183e922c2336440c881f0fc2452443995690772) (ReplayFast.packedGroup 6 0xfdc08182fb03a2001431c91d70556104408c80e3052a564c242802c821f040c0aa8355035a0bec0e880050c72475c15584110232038c33e850f0af60fa414b8b23120a499c33a810f099a1d8c12f410f8206001433e81d1035a0fa493382ab023218e42bd8905052e05541aa82fb23ae1044071850f122a13541c28725081e076c29f40e381c618e427f816d021e0fdc2bd8297122a448c88f838509810aae33e8103000a18e48eb81d105f606b4078815506aa191c38d8515038a143c6268a0118be159c27c926707ee135414a8c0b0b9215ec14b8b230d8a45cc5fb82ab163e448c477811117b2305c56484d305fa1b7a155c1c50e2a0aaa27cc50f05f6145462681d101e2040c323871b039a071438a84ff163e1214a1d82f909f1159e2878515189a040c31c86470e3607340e2871502da4e5458f8567181519f608180050c72475c0e882fb035a05541aa85150a1e1af427e83f70af60a5c37885db003627944828ba68c671984482410f9332043c48f4005835a0bec0e892890206143c0028ec3099e1344867872503ae0a5c29fc34104bf2c2c12f400583a206b494482fb0286055401c85150a1e0fa427e84ff090a2c9c1db894f163e2cf420a8b3908ae05541ab8103035a0a541a28e611cee374400286330b96214c3dd85991ce112160e884fd09b20bec07881030c8e1c6c0e681c50e2a143c242818b0f6223543708bce890b0bec0e884ff0a1e13f48a541d18a22143c17d848515ba03c40e281d103a61d64544448585f61444287851518b2144c63d810326fa191c390871f0e2a0b5c6418485092a310420a90bb19011216081937d035a050c14a8e671d02375caa9913f00090bee08185150a22144c17d8413090a4df4629849122ee46cc33e841d22f1121620e848489f30a54ac9448582060bec2098213090a18e48eb8491079213e456a917909ee3a4a242c1ad05f6104c07884f72512267476184cf0e721cbc24891b2879319d44ab42fb883a046417d8505292a3afc2b642fb82060a5c20980f10a2a14440e281d103a60bec563875914f10bee0d684130a2a499c72b91a305f6097e0aa81431c1235042159552835b1214209848507a60f4429f80f102060a5c35a825f1cae564c39c83c90f1243340d647899d7e31ac56a841d071d0f2607883d3090a040c14b86b504be395c29f95930e720f441e48e931d7d1ce608186470e3614540e681c50e2a144c6248b1b18ae159c60446b58a2a14445d243c9890a0f441e4841d26490f2608182970036145428885131d26044c1e48c52890b143c2428515174d134e28a850f057a305c1388424890b15a408185110a1e100c24283c126fa34445ff4485820612141e0937c890b100c1e8856901e212141e084030ad203c428881c503a2074c28784111512134c246812f0eb22b72269c1571bb5121608186470a22071438a850f090a569424391770e5e07842698c8327aa2b722b4c5110a26143c62a83c118f5159e17f943a8a7f0a5408145378286055401c83970ad105561bc81548a0f34346958a9119d913ce7338a911d51055671a84f31c76050c0aa87c50a0d055643984f31c76050c0aa8e191a8a159c01b882b1b0905560aa84f39c5614dc7178143020615ec1e98e1f2aa620f4311887309e61de427dd4790a9a2f92279c1030a22143c36686fd09e6061c701434f88aa553a0aac5371c5e05541ca8143020638ec1a78e0309f6202429f86eb0dea164227dc14309f638ea29fcde902061454287840310124d3c6db8d8515aa31ac5fb8293054a373220bc57b0de2176c37384168a6f14dc1f48e3a8a6f050c1e884fb9c3e2a446a2415582aa1074235c4110a2a143c5d341558a2a144c2878155187e104c61641c389f605b410781b482ab05541bc8d030286070c2358e2f03060eda235c3790a6e070c287810306f205546818143162e060470186ff188e145461883d11c3e0fa420a95531c76310c42085cd1a8a1f2471041c3aabe0de408185150a22143c0e1846b188230c44f9959502da100c1c2891507ed11ae0aa85150a2211aa0e1c1550a2a14440e1846b841e06d40b6846a83870de470c81551b52050c08185150a22143c6208c3113e656540b68dd5036a076c260857b038513061e589050aa228fc2079147095613242a6446b882630ba178c2f12b4a2faa22bd55308a745446be43b78a2a143c1db841d08222c7a21cc1831d390ede28a850f1626104c58b415582aa14542878b9b073f104c5c941558206050c0aa839f074638aa1cfc39f23510556081815508d638621a7c5110a1e061c36d84f282ab05541a781c3838638ea1a7c1551c6a35dc1a783d31c3d0d3e414883b2aa5070e71a8d77105a1f242b387a682ab11ac08141438206050c64e81c319760f948d48ce5079e0e541cf8cc71982337c0aa9554800b18cc06d80048387334c66f81c3194a328a0e1c143193a0e541cb8b291981050e66f814319b20d3c66083791976117c0e143799606040a1a7ccd30746050c66c81030a26143c5818cbb08be077c40c884d2a9e333423b934f0826318a0a1c14307c632ea0a1c14308b200f46668cd319be14b4081856b07d20f446728cc72aaa452440c835d072a0e5c66090ed08ee1ad42a684a083870e5c57e8ad882870f8c65d803d07a2331c1f4836119c9040e0a18103069e)))) (q (q (ReplayFast.packedGroup 6 0x298c007803d0f4600440a3802d030a476a01eca51101e5472008c2c1023e1e8c3f688bf028e03c418c8334801f0b0408f91e1243a489417c887d01e21fb445f8334801719ac1608203000f2a5452b40058016001c6ad842b000a0f54733955501c5001e0aa800b000e00140078011097e3422008c155000e002c0078d4b000a108c3e388210022117c1f58e508023002c0ef8154801f00141d7814302320104081801100b60f5408793d9006204f40ac83ed019e06b4007803d02ce47446a783611ad9003e00281190082347c6768d1308a2003a0d6c3af0389059e2b584230f7e4e7c8a4845f1cd6555475e41558016001c0028ea31caa359c1d1801100b601042bc8eb727b201bc08c81431a4a04f4018845f019e4e7a005c0070206002c9c68e191a8a016c0b393d91082340c3e484231c69043e1d2805b1481003e00380050a2a144428983d5129a20648a4884d0876003c06783b90062016c72240e387da3aa2005c3791c55001e003800500160fb41bc810e801705541bc80e3000e05541cb8e712aaa20e4413800a821f043c71d41a3932211f20b3c00507da0f540d78e3a800f001c1bc800507da0f5471d80e39c3e555441c882701c5050e03e807f144d001e0a1856b000e258a0aac3d50009050e6528d66800f0014003955b103233ec1ea8d4e820f0ebc4c884aa81c7068c6c2401187d60012005c96303463682002c16707a200140058d1901c6002c0e68005028614542098011038610e458c401181c60044005816702860c7c21c81cd02aa050c709881f10e6144428784f1051a36fa008c01107a6059a008cea9001707340b3814302aa00e4288850f03a6002c083818309e221bc439884d103e0d3c709835b072a0f4c0b38e5b00223a42083c00503de3422005c005035a34940a181550072145428885130a1e060c278886f10ea21cc003879d103e3ae429a837f0016041a0f7c3af01c614bc0b381030806016c6ce87771d6a2684399957d0d7a198a0e9cd61000a347c0aa857918da07340a1815500722c420e6c15503a6117c74e84591d0e073472881ad1d6d074e00281551a3e34642288d13039a34240d68d24839b0ecc0b341ad82aa15ac0a18039072e2bf41ae416782ce00140a181550a22143c0d68e6b1a1a060c22f84f110e6207c0ef8e70835b059c0a19553107a21cc0d681cd02aa050c582856b000a3adc59f8d24839b038c298814302ce554c8a48819000a055408181cd1a3e11446898d250ad655b41ca8397038a34220e6c16702aa117c22c8e871d6e038c298816702aa040c2b5858b072a0e5c72881c588ee4d3c2058542835b00140aa81431d3a346422f8b3e82cf059c27b80e282cf059c07185150a2213ba0b3c16701c6145428884130a0a2c720b3c0e3000a040c323871b0a2a14440e687150a26059c17c86ff0826316c6298d2312a62b1a0b3c0e30a5a001468c82330285038e28785111786143c5d9816707d20f4400281430a0e038c0b383e907a205541aa81432b1a11647308a911aa9038e0b383e907a2038c289850f084e071459883b7164e06b412f81ee838b040c0b384fd07d20f4426c814302aa00e432387210e361c5428781c52af231d420a8c71271e074c0c086e111a622a46a78361160a15ac30741d3800a050c0aa80391a1a0d8469541c582ce0fa41e880050286141c28a850f174e05540a1818105f60d5c155816707d20f4426c81c509861314002815506aa050c0818e2109e61efc8a495531cee39c429b8e450816102423b89910a9a129a0e2c14302aa00e408186470e3614540e281d30e2a353c6b6952b197e456437042fb8556143c5cd42ab81c600140aa839508220edc6528d5b0a1e14546268c55092a2b2407d8cec84670604707416782ce14542878415174d07462bd86f10bb616442b1416781c605541aa81030a26143c0b3846b084a0f041fb857b005a2eec3bc81d1099e08cc31c86fd1646178c33a87630b6908ce002815506aa050c704846919fe08cc70841d1800a050c0c081871a3d059e071815506aa1c8428a850f174e2f2c5c58a5d24d20f04a5f83f70b925442071c0050206038c20a816707d206ec0e88e7919dd0746288850f1785059e071841102f605541aa85110a26143c0b383d109fe557c63d8c6903a211640f7825f1d9656341cb84771cb5097e0a181550072115c7388e610a6e55aa0f7c14302aa00e422b8e6683a300140a181550072115c686416781c61054208800502aa0d5428887150a1e36a41fb840708060f042b48c4119022a240b3951b1ba6320c5ff859f11862bcc56e41678a22038c28783c1082a32042088c410ad2100c2038405000a36a408186470e421c7c38a81d102ce07bc85d8c8283df19d434d81ef09190746288850f1512001438a81b51332083456e8c2525e223245ff41ad800a05541aa81031a5656342228ea9150a396c087c3971d95038e28785150a22316400280e307a20f4c62a81550206313408781ad1a3e11446898d19088a2a1468485371a4906b62878515189a144462c8c5502aa040c22f84591d0e3a742228a851ca214dc75b410f800a0554695845f1d79038e288850f0a2a31640b68c55000a05541aa81030c8e1c6c0e2943718be13fc1fb81bb1baa06d42e482f915920834ace8c170abe2fda002c103052e06b40aa8355021e) (q (ReplayFast.packedGroup 6 0x3d721d4cf65079e0f8c7ad8f61103a3cca0dbc20d036d093e1d48f5e82e71dbc0b98cb90ac6093c95f447797562a841618b8286b308140ff8a9c85e701049eb40978632025a14fc121284d0886110829f05db176c32e85e105d304646f1429f8a12088432e953e8443088428483192a32094c09a89010142448c15d4253a59e0a7c25e42219ce60cc2098c12103fe16ca083c1d71d5d003e083932f0112188c2dd85ff001e178c04783af144d003e99780890c4609cc2dd82530eba003cad34107820e023c1e986230b76178c1f4826704d617fc110868f05da15f4098806100ce06e44608030826304c431185bb020e023c2f185ff04d6099c1f483d304421a3c17682f30eb60ba2179c221147a1c3402d8417264a0642098c2670c4617fc13583e9020e023c1e985bb0bc6088434782ed0afa10746a1806d00d601940b7813105e607d437b82e885e71afc2ff86fd055622348ea82170e750bb62dd808f0bc608841bd8a31004e0bb420e806d05e61de437882ab0fbe279410b89a285e707d437b86ed157a28544d18319042d0bb61bd801f0b7628c4047822122f617641378a3d0e1a1b6420b82a084df1d6c94a41078bfe16ec1d7810706f628c451341078c46041c1e985bb0bc615eca7f83af04ce17fc13793890e1a1094766852f05da27245b842ed9322079ca0884a7250e069c353426f8c46041c1e982670afa16ec2f1857b075e17fc110826f1322504417685310a360642176c4250e1a016caae819084df4dcc31181070b76178c2bd85ff03ae27244ee829a820f0ebc2f0862307d2099c2dd85ff04420f4c08384130a5e14c4179826f144e26440f3825728221afc4f28a15250d09be2dd8221139228c417689b70372279413742f3a2f2265447a8a30820f16ec1108a3d0e1a016c20b8a811bc627142dd82210022041c0dc8a3085d3099c2be82e91a8605bc46042e98d7e0fa40079435265a1afc11086fd05e653ec0dc81a39d7e4c92007c6bf0c4617fc2dd822105be0ba4007827304ce15f40f983e90e0e15ec81483ed052a23046a181a303a9003e16f86bf001e0c0e1f48706801f0b7c1a081d905d21afc16686230b76088437d857b0c760f4c2f681d12832451c14a83d30df60fb442b91a3065e0f94366826b265e005c00f800f00de0e546e78e950606201c40288210f8a0d646bf8ca50456430a1acc9cf1fb20d647f8446b84224bb2234c5a90692446c465933d0f7d115e01c85710f8e1f0c3c3882107b623ec46384ed17b5113e0ab805700b229ca222c7e3084911061e7840e887746fc26342afa47e1102130cbcb24b62e320dec6ef01bd032675d8246804309c421d83e707d61054210841f08d2187401083fb0c460f5408c80c915ea107c22b40c987ce188c21d83eb082a108420f84690c3a00841fd83d522f64ca4222811915e900863af87330cba188c3048091047e020444e826d1c62483c3fc85551486169c4cf81bd0212153435380210cea108c22782af0192474c6d38cda81932d2c50280ad01921e2c8ba8ae904c111a631183e707d60f542c0826d0ebe1a7c35188e1097e06443fc4463a262454a22bc14302a24ca420a826d241e2bca222c61d0142028c08c84ab0946376c2d6843b12fe272c1bf8423208a0a6221dc41f082a043c9a7849717be4b0221cd3a10d4510ae02b840e800f001c5264423a2f600f499280571421101679e84631fe90ee60a985ce876f0d141a390ac87672984526800714b90e2601d83888717261493e8fae871322ac3e3879b0f7e2134742904309ca457a1bfd17b008229041bcd26b10ee14621b0c407241d0d7648887ce86b7466c1234357a6e61f44253434f8aea53b219aced11abd0c2639b927c85f711e4501425f9f8a41e483e8f0d103a41a20aac31902a906ee132825082ab19840aa85090375088e97683af2341055631d81550cba03142849333052a088c12f83e7083e0cc41c542238a120a5476392cf05750556284933302aa06ee14a81ba82ab0f9c14a827307aa0c249678c3d0146028431d822302aa092c2b1828705f505561ea80a3014202447639437259e1974062863b0446241c4849419051e2cd40678155146e25dc4dd8fdf018d0c261398c3d0c76088c14a89a905b60e2217dc03100b61652155c6e70de20a7c37e861b0556323413942ab8dce1bc414f81f30af61964146429f87a60f9437d86fd07da447c00d86350dce074439b840f143e031432e829f0af6176c85e84a5147a0e5473983311ef50a7e37e86fb120d0a3612d802311f1097e088820b06324b3c76389a91f260aec00641cb9d8e0c22002c005039508ce00289fc83df00144ad41e5800a46b20efc0050c61074e0029472839b00149bd41c5800a1ed20e1c0050ef906be00287b6830b001444541678dea1bac0f94155a0a23d7c82d907d20f2535c37141478cb218ca081c3190541037e3ab80de81c736a410581b503c62bca01ec059264900460fa84aa801f2be4252400b99ba279c2418f96800f1d3451a8203023e0b04005800f10fa149c0038a63002200b49178a5680231d7418b820d1942296c26d8a56800f19ac003400f800a002c33582c1023e1d3410187a30fda22fc0a394130d2203c413a8647053e0c54189830704e209ac531802d149e297c52591830d5e1f2c0f2400b8582047c1018a510016) (ReplayFast.packedGroup 6 0xc21b8abb02b206d41d691a10c2d10de21b803b006e3ba221bcef5006a3cfa02cca39080e10ac1e7938d28560eb421b884b00b2052c2208a39080e10ac1d6938b0a964e3442584a30a62185c28c4441aa7a01243128424886f0ef442544339472101c26e842b985200ec46c436582320d9421244079afe3bc401a8f36876b1a6434d89f486f318f4226401fa866147200ac01f002a0de2074c5c301d105a63a7874b1719041e3a488d7086503ae07884d90306166a069cbbf155629845cf8131175502f640e8fd28063006c8f380810326067c23880310ab609941be408987564e841508045227a1594a8793a101120f9c3c7815713861a8c1e783e30e1600b45308997176e2e7c5ea84ed14e23c648529093214e3f4421b80950b3211a2044c01b0112067c0c980a10a3223f42114089808a022403083e312490226022950f00de02f40448f1c817b00f4022806f00ae29149d080bd03ce083c06989c3213a428478b87911f9d034e0229411007a0e8489e854b2742376c25184ab06da12340d3844d1c6e109205ed3a1008a44f42a5811122f60e84891801b02d602f47bf8a290296129a05ec16d008a44f42a580eb090e01149d0886713862dfc84c4089808a44f42b2950f27423f541508089017a0f3c84b40bd82f605a2044c0611d7d009610880bd020e009404440bd8eca468c212821106821ca41da8043080e0ef404480bd01a5101e10880430eca468c212801b080e0f141dfc06113810ed68d18765084a08441a0872900360f54020843f077a0ed400c8030877b016c21543b5814223f2044c2110682019c03087290eca468c029885700360ef44e083b5011226d421f8893077d02268d188570eca0ef403080670422006c4e083410e520ed40448029157610941e2890b02b6014c1148727085a142c24490f9213a3fbc795902d27122dfc2fc94ff15aa1e62044c0530422215c4958089025e05341dfc9bf0a8e16321dec7652346018400d85df12ca15b21dac9c1075310941e2840e87133df46bc8f1e86cb247c22041c5815e21740e240698bc2046437886fd07a601a432c8905081e076c1a0406987a644b2031c06300d20b4213ec5b5244624ac1bd8267151e079a12fca0b06be2c3a114d0051f8a0ea483e857320f60e2412f905b04522fcc30486250f861f041ed877114ce148483489e907a2100c02d83d520f22684786938f224a115c2648acf2041097e1d4836484530e247e283a920fa416c01f8bf30f7e1f1c8a48821077a3c3454c8e1313d2016c1da842522f24d3c2a8855304525044992805104fa117c22684f720f108a611483a90232254c3208aed23c613dc12f43b587f2100c1da43bd9f8a08a482d8bf30f860f6c3e388210f7e452401f83450712401483d8587075241f42b9821b07aa41a42d488c71d5611a47bd88870d9a41fc4f486270cc6043c09587bd2042360c212438987560e221dac3bb20d10ea61f683e91e1a351c1e9906920f6416c2b590791f8a485c0b4845f08ba061c02883bf20fd0e261ca8f7a86cb0f8c1e783e704bd06868d3846721ad06560ca81a103cd0d3e24788f086534e745aa42eb933a00b2127c03501ee0ca2119cc27036903ae075944c83e300ec65341d18ef21bc439981d083db1e0c49f8bb2835b1c946dc417d815a032c91e92c681a712ec28b407981a601e41f38eee80f30f8c1f3807900a2034c7878f0b08aa0e2458181ac80f3014406983ab1a8e4e840d6817d03e21f1445083e71e1e118436a81ed1e025064225937300f107c601d860282fb351c1f38f1281a70eac6a38051274206b41f180d30aee0f3c0be9083093241b20bec051006a22ac3e3878702fa25ec6be846120d505f602888ab0f860f6c3df91490aee00d4048818302fa3c446fb900720d6161c2d4859d16b20eec8c4926f0c52463430682330f15034e1f18d471f960f3c06983ab274206b404880511f923f1c1f78fc108c21b5403b83670a9607c4a08844d095a4ba4aa584f483e30eac9d080911a8e038c5968b1501ba47bc6cb8b2716561ff42cf869c81a72c0c06941978ae605a2069c24f035a0f8c1e7805101a641cc230819681a7014401a809101a618ac22d81f11dae0d940c18f110b0e2d6483541f19f8e3f247d48fc1043607c20cbc09112e2065c7e1424f80a2351c83a83e3079e420c1da906c835b3f341f1908507ce3c541e7906f07ca2074843405180a20ef47b24051835a3b7c1f58050835b17241d440e985d6095a028c24f1eb206b47ab80e900a20d3c7af4051877a3d947b080511dbe3ccc40e8f5a869f3ccc23e938e849f06b41a78f56835b014476f8f331ec20f947b2881d079e3d6a074c4bd049e3d5a028c3ed07ce3d5c7b0805108a23d740748f5f069e3d64087815903590d3e7b18397090901461f38f571eca3ccc4a688230f920142074c3e71eae3ccc01f8f6101d2323c1a743bd9a8e0ef2241c1190a8e154433d43bd87d20fb41e98f5b1e663b7c03b8f611eae15e45f9938f02d21efc3e0845113d6229c27191490ee23d742bd86fd277a0ef49e48f4b0a763d8c342956709610ea61d48f57090612f61ca8485994a3cca241cf6307523d5c01c8f651e6608ac3e183db0f7e452465283971eb23d7c9c7809108fa3d6c1fb8a67077614b4a29447da1da016c1e8840310123d841c68ae308a2))) (q (ReplayFast.packedGroup 6 0x2ef449680d7005a2674088820b1796081c0918b8d04c21adc17c887d10fe217489780c917a6072c2808bc518de00745bd8b67025a12b2064c0d7005a26745e58123171a0984105811114be0bf45bd810926762f4404880c88247035c016831302722ef45da80d7005a26745e58a5f00a62f44334824710fa21e442e8865024613fc5e281250a122f4a092c42909ce24f2091c05317a226745e58111176a04e45de81b71c962dec0b688e31789035e52f81f9176a04e45de892d1326048c5e9812524b210743ad850308ca2e342098b9d17a22ea4057836b01ae2d9c241944f1b6e05dc5e284470852138c86a4177a32e0f1c1e986870ffd04965da8dff02722ef45e5817b171a0984031818c8247297c0fc81231796460c43e887f10ba44bc0bb8bd1024a073c0654177a306221440a8e63171a297c0bb8052824b04e45de8bb517964b9c5e286690c9a11cc490842708fa2dea091cbb502722ef40918125171a398c407881310ba20d474f8bc509ee104c866841d17522f44a068b9c824b048c20e8b9d038a2f4422b8124838b297c0fc8bb502722ef486681eb09ee104c5b38bc517520c8c00e8161038904965da8139177a048c52f866908262ea48f680af06d6216c42f88b51092036438c840082472ed42768a5f02722ef44c9898f039e071c0938123024a2d9c0f58bd103f62e3420e91a3173a0be468a8919178a025404984f708261dac5d48db70f7e0dac7f2822b21c507ee0fc925f1cc504e65da8253179604e4554849103f6354426c876714be267401681f9042637fc4a891a317a6254c5bd82f90fea03c435790df17a21ecc06c41fb82722aa410981fb17a2433416b87610fca345c8768a4683f72e3416a8139155226740168bd31cc6204c3d8880b0ff6203445a81fb062e0afc263431782722aa45c6816905aa26740168bd31cc6203445a8a5f03f213b48ef864d0dc21c5c45b42d582722aa42488aee84a70b545da8253005a13a418b834d171a12f45e894d124322d9ca0d8b7a897b04e455484970b490d3616a81391bfe2aa218bc4e905aa04e455486810cea2d9c5e894d11bfe2e32129c2d502722aa412984d91bfe2e3418b83770d0219d4a128b6684a70b541298e73062f04e455482d5171a49f41a68b6717a20afc3ee42538a3e0b5412982f9062e098216acbd305aa00b43a381391552297c103812f125a264c4c7852b10fe221489788151cc62e3410885f1095a2dea16ac1391552297c103812f176a50a413dc87f225e032c0538af2827309ec5e5813917a24d1c260413994be09ec5e5813905aa1f741cd8b8d1ce62f4a16ac27b14be2f2c09c813d04422f4c3a3952d171a4bc4260427b82720b5413d446f858243d213dcb8d02720d3c5e8827b14bd04e6016813917a611bc5c684bd16ce0af498f8bb4897b04e45e9802d08de2e34731880d116a202c3fd88130f622ed497981fa88df12f409c8bd3005a468c17c830716f6057c25f8b6708de20043d88243176912fe01684bd23460c1c5bd815f02722f4c35782f903ee12fc5e88049176a191c14b80fb04864c2c52f943b00a21eac152871304d645d44678b52897f04e45e9802d240e2ed225ecbcb097a2ed2237c46f22e512f6016813917a613ac0fb893701f621f443d87a30f5a437c5bd802d01f607dc30c8b67023e051209cc02d097a04e425f9527171912fe25f8bcb176a063490d82bd16f6131e9798b66897f19740244139976a131c5e58bd1005a03ec09c8b67058212fc3d1880f1162133209cc139097a0aea266d2591719131e5e8802d176a03ec6a6887d0f4612fc260d37316cd12fe160872c897b00b4340867516ce2f4408f82c1097a2e34458880f0f46371c5da44bd8d022d9c33a802d062a12ec8d18bca89772f44160811f0e3a48bc5da41fb805a2f4c2768b8d0e92477c0fd8b7b06361abc86f8e8d0b5e1b82237c27505023a345bd41779326263c2f8830716f5018e5c6924d23be0be40bb8063283a2d9c15e82bf15522f4432e8af680c724b40f0846f00c62aa2237c2c3097505de5c6802d08de07840bb8aa925ca12ee15e8bd11c7e2d9a237c6bf171a50745b382bf17a226b43ab865d060505de5c68755173a078c0bb8bc509be249c1bb887d10f2217443284bb177a2ed423788df003a0da41d88b6728361cdc1b5840f175112ee9798b67057e2f443ab865d128112b60dc80cb014e079a24cc33b04e512361358b4a890f243c352401f803e0de210fc21f039e24720a4c1490e2e0a7a233c6e90a150d7608c835c81c70444071443788060fda1f8c0cf282204f49cf40eb812203aa10dc21b07e1101e2b084668053005c01442ab9472101a0ddc557086d021604281ba82ab0aac0aa446183c61182242c9ef0ac50016270800488fb05dc8c04471823215b2234c01b2401119e2a5897488c3075c4ee445d95b63afa22dcdeb249d0c9e6cd81cf064d115e17c91a288ab2b1436942a7823209cc4a480e1164900c6020889d0b460a9c0184451841e14148e241df8d5e19a40ef44418ec224a221bc5470aa23aca219ca63155a2e845e98b6b17a910ae3398cc8875b218c08941b58786103a01fc03f1e4200dc7ed403f807e1db202cc7570ca607ca01ec14d0079000e51c840707c610ac02c849d1472101c1e7938b0a964e340d38497281e153c2a484330a8e) (q (ReplayFast.packedGroup 6 0x25941e780030e7a134406180c1008a4e2c9c68079034a1fac6cc85650a92037c14382f91576096425c8ef724062ecc4768a69141208140658979225e204464444b99ff23fac2ee8f3e81af15dc06b4481834e285a23fc4a1045111ee1dd9453231110162028fd8882f4dcc225932323990f7e7d58cc2874748245c1439d874611ec9dd438f89920f7a1a7c54d0b864c9c6678256867f19a465541698ea605a45c7427f8222088206dc0db04fd079609e8ef682ef01d497e8dde81630e9402d9411264a0da4114838f067e0fa41a7829d054205dc17c839d067202c40f28fb71b6e105400e883321650e761d290ed062a0c1c0478271067a18fc2f18cc50b690d3e19f83a500b643b408c8417069e09c45f2434f867e15ec87683a500b6046420b838f0cc62a9425c8768867f043c1d2805b28220e3c260840307ee1054205932521da131c1c8839d069e0a7415093e30c8a11fc240844d098a130c6d281e703e60cfc10b434f89b20e9426084150c8e1334135937304524884003801d06a62d1c5aa859f069d1336114937306610e761d2839c898f016ca0893250a8e154c1c284c71b960e761ce8b94898f198c37986e91569130611483a5084a36dc1388330871f08a41d2917b00b65044992810f08261ddc1c78db70aa613048dc83308983154c331875b13f6164225fc50b07a23352159cc67192a0acc5c58ee71bba319a25ecc9920cd07463bc857b09f5051e08c814703a201a225dc2a1053a0c1c9df44ad80c205340a9804302ae09cc24689550849123608c80c30b9e3b4216bc75705ad121e312876889074b64225829a88fb17143584473866208a2232c6bd2b350d3e5258b512a422d52104c205041229720d0c1a100a10aa656580fb164104c600f8bb314ae00740e0848c803f0aa400f8aa314ae10741a78413172a2ebc0988ba28553295c154841d17290aa600f8aa3005a07dc8d183070fce00741ca841317721d145b98ba30642057c2f480af026246345d7878b091e259c0e681c304520aa45b0401f803e0bac00e811908ca04240888e731c4e295c5dc8b7317661abc103826b169617ac056806108e645040339031123a1364418447383d62d84191849722a62ebc43c866f03091196016801f803e37fc5dc42d794561a849f5805923dd007e1088763003a1d140f58465219a09ac5a585eb16c2295c0fc80ad09ee104c5d8801f02c21ab416b8c3b175d119600e87630422014c1358b4b08ca42e45b944658bd607ac3a2815f0d5e1fd45d981fd16c2295c5d780ad1875113e053932a8853081c93885f513b5109e8fa828c88371c3c38c861488033ab449943fd981e00b21e3c1110a2d0b4616882f486ef161c2e8434d968e0c5e5cd8a9f14a62e8405682032332454a17ec05b1569001e0038a6085ab286c51986ca85870444105806100ce06fa15dc75727a10986482852284a71d8c243422b82b224ac0d241fb87aa103a05bc111016d079660e8ad1058631ca0e3c41d038d075e1618c14838f104c0e38a6b0396075c6108c11154630544178c1883af075c5698c65189e04c461c41d785862afc56691551585072e5418a3b058629ba0e3d035038e29d454184131b6e29dc0e5915514f9072e2488dd2838f071c10281cb019644bc408926305f204644ce9035025a0aec7148503143e4b3a0e5c0af08262e8a0e3ca6f039629bc4ce8b0d03f2071c6108c110bd221520e5c0af038f104c60a41c5889e55720dbcb5f232a2eaa0d6c64f17e64dd47c0418d93060a820bbc4ab001505b62e1879682934fe48e0413982be1abc0f241258ec654f2037c06f077a1092091c1e70a3a1a5a06bc57329c1006e00d8c788193128c1144063861a36b200ec01d155204e45de80c91796018c33480d717a62ed449b86c30c9a0ff443e8b8d16ce217430c935f053e2dec2138bc5124200b4a7c84ff0359035e5da80d701922f2c0318685003a2aa409c8bbd125a1b0c2528b8d0eba0c5409189230d7a00b425d87070e12361c5b38a1f052a0ada091c01d1552018c09c8bbd0d862e3434280c9094a035c5e58bc511c610a426d8b7b21f2542c49740d782722ef40318669003a2aa40648bcb0406136427e8527176a2f1443e885d053d018e09c8bbd003a2aa40648bcb02422f440318763024600b40928bd301ae2dec185816d09b213f45da8bc502c21c448f9887d10f22174432814882db1afc32e870681af04945e98bd1024600b4031876302722ef400e8aa901922f2c090815f01ae0c5432e816d176a1c445e284fd0efd035e5e88123005a057c190812517a6018c3b18139177a007455480c91796080c090841b062a197452f81d702da48d488c887d10f202bc42e88651752391c06b8bc482db136426f87070d7a2f12092cbd1024600b4031801d155203245e58747230613ac43c887b0ff61eb445a812502be0bfc3578e8d1242325c95a824322fa18b43288aaf2309049609c8bbd230621f442e874716f60c1c30c8b6714be0c8c310842704d604e45de801d155204845a980ad291e2f1481592ca824754b4031c01d155203245e58b8d00c609843ee82f904420af45e98b6705fa36b45bd406381922f2c016806309d22ed2031cb8d02722ef4901806306ed0326064841d1739035e0a48bb4819300745548139177a104c52f8131175100765da8a5f0272) (ReplayFast.packedGroup 6 0xb045af426194ae2ecc86c8ba283a3188c0e841b18c4609840f183ca8317188c21286050186062a08fd27710fa22fc3f6874d0582047ca0981b10b5e4dba27fc6370d8e0e3220ccbcd06a629820dac38d083206d227ecf9f2192420488041af864a02b40d744fb8c461824830901d1f7a3b8c78441e7833a079ca31850a89f32c0c1fb43bf840a292208cc119077d12fe08c84be8457046411542538232094a0d2c1190349098608c826085af046416b41238232048a242c119090913d608c868680b3046402c43ad82320eb2279c119235d08ce08c823282e704640b942f182320bc221ec119087913c608c85a08563046415844ef8232309a0dcc1190371139608c88948227046408942e382320b8a26bc11909ad138e08c85ec89c304648b344df8232434226dc11913bd135608c8eda89a7046466a44d182322a4a267c1192169133608c891e8997046485e44438232110a264c11912d9131e08c89e4898b046456b44c382322782251c1191379120608c896088db0464412446382321572066c11901990f2e08c83ca88c3046436044558232244a21fc1190b7110e608c890c885704644854419823224121dcc1190a350e4608c86b8871f04644404137823204da1c6c1190ac5075e62781d715850e2e2a8839103690db608c890f17be06d2044c08900250d6e1c6895308490b46168801c867f24d493b432b8c9a0cfa168c2d1065e10e2168c27117010afe2738b4a833f1d8c24b87228317188c2098522828727dc25540bd867a27fa059c143265100e684f818b1e36067c05e908b007202cc7e98de1214614b41e8846d2129062e1f590a3007202cc05e818b2115067e8548039016602f484583e92146062e22f818a817b02f41f290a8817b0f9c1f190a31e360f3c05e9094816b199c2124039807202d478d808921163f4c2bc822d0f8e208484f82d10a1a428c6f3909a816b022484582bf072a108a01cc0892116044401c819f0326043c28c93d900260afa01cc08921163f4c2bc8f1b007205ec05a800f045a408c9fd87c685a30ebc0e242bf994a3f4a0c5d38f1fa502d678d80f11fa642a40c580b5057e408a05ac0f1016a0f3c84542bf80623c6c7e990a9201648cc3df913701e2062c11a91c304b6459484783cf0806422c1e88acf271e428cac98295135d062e91987c307b61f1c3c387bf229215cc01b9095103a01dc2d48e4f1afa0eec8c485d525d207e40b085e903161ebc89c42ad823201042e982d084f7046401e83b88483297481e8b8b16a2187c5e6422399a20ab41b482710042108420a822314da09b4120843f17161d3c5e6424184822d2452887fd14c109063c5912f108620443bd90aa844710548bc8593055a09c4210838b048240f2110c1cd10f10426670847680430084906842102120884088820b00da088c81e91a125d9088e2108021241a04245e68b8b0e9e105421f422188422f345c5874f0066327c20c843e821300849068109044200cc7d7809684430084084920d14a21084088820b0fba088c4c2410980424834084822104f61084120c26d040e090490a8247057e21fc7448b4484f700842108033041604449b984a125d908862108021006648341148151040e319c13d824682130ebc20c806d00424834114822108ee489c6704097875e08a2010d20d0842025c0108419075e4b0433b806d045209b41c74021a41a108408c80330222082c0f581091a2e0184033826d00421054418851709b213fc17c85f717d22db492d8b7486530afc5b142df82a2056423082df010a079a173c21105cd0ab60198bdf082a4b0424b934e806700cc136827108420ca41568228865300cc19542ad8672327c1948faf06b60902019c0210ebe09b4138917b08420ab40198bdd07422f7c1c9836d1abe27ec6db838f201a31847d99135015a366c1cdc39b17150e3e19c8fd7202e3f8c2318b48855b09b413884211d06505c6af822913120ab42654033884200cc25142ad9fc60af490a40338ebe09b4a08917b0842046433a953d26e612041c792ad12fe4c84992803303c21154261864708561084138833904da50448bd81190c4618243548d5f13f60ab42e083f709b2142c0d482f917d2463c2ae85a7098a274ca018968898b405c98d8fe2855b046415686c513a90e3e31188b9071e130e30e854c897350840c190da8773010c1dc43bf80ce084c1df443f971629744738ba6884710fc211449f8232277c93a8374887f044421f932884832e3c5308bcd04822d52240c75f272d036635780d88047008c21c8272804732f4117825b093e008c24081a509722b02240c25b004645ec2618480897332f412d80230971130e0118cbd097324c4117812d24fa084c39b84b9002e13064958948897308bc0d2449f80462d1c498851f090332f4117843924fa1cdc0338cd1034a0b741d44439887209b45a344399702294c210886b225e21fc35b8b9a874f1d24102910482df50440b7899087270e9c0f9847905f90306036849f08720f8c86683cf084a0304240938d0725120624b83e3023201149c5938d22ce152c24040c18972030414a8af68973030424fd57f02ae33c2060c0c116061a8a060cb0307c6433424f842501820e4e1e78497271650ac2a3840f077a0e4a060c3e3219a046409e8685014e078c2ef8497093e0f9c22583e5084a))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec0d842d389224a520d7c4e91239046e2cf874b023622bc46295331565046e3ca87a90fa6073ca9440df814e3f82049c4eb0a5221ec45a87ad10f21fec442874706423e6c746815f02021abc60080930dc218b408d81af01be070a02cc1710a06016206fc0ab02ed016632e80df034e50ac02c42bb8cba037a15cc425079e1c320b8c00d033a0be432e8757062a0c3c15c94c71426037c0b884d90cea1ffc5b6925b17762de45b2865517850ae60ce831505170be48c7419d8cba1d5c15d81a70605004e0ce805b002506761ca8ab5002504c61388130833306640ce83f6832b1cc40ca417182ce05c20a1c5df0285088e036822281b30bfc06c41698c1205a2115c15104550a26368889c84f311a40064261822211b20fec08706c107d6507800c837b0ae452841b183fe1d620cdc11305150656397843a82e70bec0f94171938a06f20a3c2f902e5050e03084f0826f188c27140058e86001208ac8b3286627e205ec6d10335028e5758462807f42fc006401b92ca0ea2008c41d001b028c008801b007e188c2e4800d072a124c24a801d005a20fc0e88c1f016e0be41f283e90822098408a89eb1ab20f2c979828905aa1a3490480bc822b004401680b70c46007401f85c905223e648b983ca816f07f40fc8a5c814700341f283e900360e54008883f1ab9004631180b704e60c4c64687250e4e54b4106801b1ad200fc591811507c20fd405180a1093e388c4838137089a004424441158036188c6b480b704e654b45918313191a1c9c106803f058600441f48e23224623bc9c240b787d200341da803f001a0fb408a8495016d0456006800f022a188c2088392822b0e5412d814307da0f941e9801b007e188c0a38933150e10e408a849309be0654008414783a20e9417841438036188c2f185a729fe00fc22183ed07ca35a40bd91e328320aac14e81d1139e329478f913b2049006e3118143007e006c35f85db0bc24dcc2658273017e190a0a1c147028600320a3c5db0bc200fc2638623003609cc30294c7028d002e31185c90016445a0a3ca3d075e0e9451e803f0bb6178400d93730996527c23940bf8de21b9c39f84f480370c548e781db0c460bb46ff875d0bc20fa401f80bf00360c440fa8523070a109205fc315239e0764311803f0bb61784265814711d628f205ec5c914661b945d6403f84f2188c6b4800d075e00fc0068171088e1a8c05e827902e20fa41f28a87017e188c1898c1e817f1a8c55d81b0807f09e40068171088e02f42bd86632a5a142c55d83a50c4604c4342839507ca0fb401f80bf194a269c1bb8ff6817b188c05e827284672a1c17e40bd817a188c1e98425001e0b4a05fcfdb21924f9c85740bd867602f41d786a2817b09e43118d690676109ca7f857b0ef212bc2a684b10bfa1ac40f181db017e09e41ca817107d20f941f6823301790cee00682790c461da46b494ff001e0cec39b868304d208bc05d8d428677188c1da89f484f309e4208800c84f309e4311806d084909e619d86230bb617841af827903ea28f213cc3e90bb6178419d835f02e2188c32c8447094a0f4c1f283ed084a0e5400781d5052a09e21afc65d05d10cee311833b0039097e1af825e86770be418a831905da05c431185c9005a29b40b4833b249e498c2f48813174a22645d3433b8b920e8c5c5417187d2003419d8171077e0f4c3118d69281e069c60f43bf87d200340b8862329fe35a43bc843f281d05c623283d30a4a05c46a1433b801a0fa431185c907a60cec37e85db0bc214944dc8ec3062a0ba40f081e304e6135416d89c70bca0ebc0368339086a08a219dc3e9001a0cec1dac3af011d0e4e2e4826100390cee3118d6907a653f4a0742fd896e3fba12fca0b077e097a16acbcf16f22a9c3a28d1a84fb04c45c2418b8896394a0a1c6230de21bdc3ab8c1e82473c7c7ec90c30cfe403a05ecabb1ab901a63118d68801b188c05e94ff1ad201a4006842507d2351c1e9808f028651e419d833d06260ef44fa805f03162334acf815b0d46010c26684c302462aec54381b18a0e2eda0c5c18b0286003413583d30c46109405e808f28f20ef499280690626351c1f683e90b9200745ca8aa3169604c416a80b11cfe3c9425c8b2683170f4c3118425017a00340479479077a4c940348143067a27d41898d4707d253fc6b4800b17ca3b540d88abb0313436c6ae412588ba4c9205ec0690c461404135814280d301a41f4800d07da050c7398025031101a6006806907d20fb40ea406f8d6209ca034c043001a188c1e9808f28f20034311806f004a050a006c00d00d2049405e8142824b062c03481a72856188c0a181250ec60bf41a081db0a4501a60c580690c4615ec1da418b801a12aa0a1c623084a003c19a400d80d207440ac815100d2188ca7f800d04d6062c9c4917908f2125c768876904f900360ab862304e60a8414e8307001a3ab40a1400d8c4609cc0ab82a1060e0a740348d6902b24684006414387d2078c311827302ae0a84189833d060e01a46b484dd126646840988b4b003a46e42f59433081a49ec5ca862309ba055c499801d027a172455d85b7072652a427e83ff0b3e31ca034c623084a003c19a8dff001e188c21283350eba3b442ed85e109ca050c3738a1d00d1141e83c9493220d140618a8272879748849048aa11756) (ReplayFast.packedGroup 6 0x9cc04c8067014e078c01b80ef05b900de04581a5006729b400e8037006606dc4c285e910aa4922019c65b00a200cc00489cd1bc212f201bcb81197a00dc52940178826496406e875b0e0632a449d81d707ee170418f8017004e252404c41d7818a1d6c0de91e501664a520e5d1f924fa0a4c8f741bd8eb6031406e84130552072c06e875b037a197416b848f05c906f692c81bd0662072c20e80dd0eb64dcc25382e505263a820e5c41324b206f417c801d0576072c0eb9379170906f63ad80c501ba104c15482bb0367007420e805105de06f40d98a56837b504400a800883670144177925901ba06cc17889ed0342196420b81bc85e32a8c08d8c2085530a5c7539495127106ce17c80c524b206cc199841305de35ec6ee82a9189d0bbe062841d07f90b963818c2312650b461d782cd03921a8c1d58405176d0b3604b83af072a0b341d582d10d1a431a166c097075e00441ca83ab059a0b466c0877521850b366038d332986180c29e87c52426276480a425384a60f4424542758cbe195c1fd838c84df055414c42058b32221a0a3c46b025a2b7a0a1c00d0e0209ba04fd17b06f5012674690df04ea2ac201bc20524be0cca009c213093a018400981130285004e24e876105aa0304342813d1742009c024938900260cbc0fa94b50cb627a44e88f25006e3bda024c49d079204bc0244013893a1d8416a899d1742027c678838d028e030424e8761133a46dc635803f108a004c441831b0042092c04c42b984b60262153c7271395012636780488513082c259406f8afe355a010c02100dd09f6010827c8507008415c40b5804202d2139c02106c5030601080c084e3008469b426d804212b200fc021003d097e0108378848f008424242458042126200ec0210039090601082a6847b00841b2401b8042006a116c0210865088e010871c8437008422241bd804206f2072c02101c907c60108836832f00843f8418780420bba0bfc021230d05f6010911682c700844f7410f8042259206dc0211889033e0109484819b0084766409b8042181a04cc02104e50236010842480f700845f04077804226ca03ac021136100e636b803880e70e3c15a40598c7e50cc511405585ca0c6a026d1a906a100ee05580ca806701441f889d280431824010841f05a1008620a826d04e20e5421080210066019c030822304be00b40268b83168a29445c5817d169200ec1d8912f171221fc22a91830a4a2e42026c395009a2d243c5912f108621fc4088e6300aa01643f281eb0d29015602a8ba716a2090464d9373177501563aa90e6809b292c52a8a5d0eaa484452c93730fca29844c287fc80772944103918d14a244bc43f8c051722091c02c8b8e802b01441aa822913d6068422f8a850979002603c8fbd20be0a0c17e90610012005482b804d1e120c0c7ff807700a201d401d8c6d04b61efc0398e8b228a015445d9055203a043c132828915e501de14883eb013501d6141805118da01cc010827307d641740f88313209d01ce3e183db0f7e45241f5802d26524174038833a809b005403c82fd20c2415c2d480091f7a0a0c82f822d032e30ac4b58fff0f7e07e42c3913722920eec680918d00e64a5c8b24015801201e417e90611f7a0a0c82f83d51e1200dc00a901d0b5601340fe822d1ffe13ec3df87c30b0e09cc8a2843100e646f48279055059a0cf424c90ed074a100c6db8a2280e70d1c01b822d1ffe1efc02a821b228a44dc0bf823d0c4e46f406782a319ad013617e90610b560f5478480751f7a096c0b18244802b01e41ea8f090012445482783d120ba061c039400980f20bf48308fbd0506417c00a83d51e1200dc026804300a248cc3e3878700ee407411a8fff04b6161c745800907a245ac82e40779f7a0f5478482fd20c20134021805124661f1c3c3808c809b0f54784903305fa41847de828320be01dc3df87c70f860f6c1818787226e0f54784807b00a2013480e808d85e20c12026c3d51e1200dc11a808d1ffe096c7459165009a415469883a508065044136835a80f71f841ea8f0900f6096c11a901d0b560264827829720c62374182407b806e464480e91c3011a3ffc1668e8b01b60134066905880ef0bf41889060802b01e48198fbd0506415c03b8f09002a4074113807b00f23c2417e90611f7a0a0c3df87c322920bcc1ed83eb005a417419dce6f25d10bce03c8021228a22ec436825b209e0c4c1394015a0660bf48308fbd050600c444e83eb00a205ec82e80d103e231fc827813d002a0bcc114407780f20bf483090570b520d248198fbd0506417c10c8de5006e01dc18887bf0f8e1f0c8a4878707b60eec619809d1c9e46242ea80af0d5a07e4065860d0c1634043c581850b0a18bc4434311a4663ef2182c3d120b90c0e2c38ffe8137413c830905d0db63ef482b914f113e1f24327407380f20bf483086db1f7a00dc141905f045a026c3e387c50f861e1c40283db013a1fa4039860d24ba0c1217ecfbd20be0fb4007901d1e1201d417e802d11ca1f1c3c387bf2292451401b800d0c460fa41e9841d20ba415c0c18541117616c4a028051209e096c82c82730f4a354217ec17b12f10bee269850a80f301e41a5822885e3060c01a93ac85db07e442a429fa712164c35240058e8619a414f80050be654dc42c860b11790b5633986a48363)) (q (ReplayFast.packedGroup 6 0x140498b512a5a01d2049c02d1686001400e8b5105fe25744ac80931495001600e801f16aa001408f8a4b11fe4dcc5a040059696007c09e8b4d000a2d3c20e84f715cd044e0898b46823f10745a3411391a622a446888bf10c103f607e80cb039e051207ec0f501fa032c063803b02c9034604c807b80f602f603a8b5680f737fc54b8a4b1ce600b400e8b4b00ef13a410f407594962d5404c807500ee1d1c18989070586136406880bc80ef01d454b8207067e007493b887906261d1c03b807b0dae047ca9086190c161a240e68b4280f749dc43f88a910f622d43a386110c261a3438c82bf0db901de1898207023e18645a186af29762d2a03ac02d013201d45aa84eb040e00744ae8529022621e443d87fb116a01dc5a18619168219ac5a5801d0c9a47dc2cf806d168d01de27587470d5e0bfc4478c01192e3a34370864b19f101d60ed8075152e25744ac8b4305fe024a03ac07500ee17c403d41db860e18640ed411f823e2a5a0f7ca4b040e07fc0fc8b5105d62a5a0f2c01d153a28d49bc8aa083c3007416c81db952e2d5408fc11f1681075e93e8c12839700747d98c61201a0c9c1cd41bd95d209f20c0c18108a60eea0d9c59f16f9069e00e8bd5179e298c4a58b56834300340468403025e0e1c17d419d801625445be8bd5177e2da45db8817178d059e0b382a083271cbc39284d082fb44348858f2d220e43bc2b786d5197d05ce006812e82d73004490888f0c921f620b3d50105310016326800482cb02a43b9409382be1d14275809282c30c2c0ce415d83f207dc51a4155a59608d4ac8414fa8b2109a0a1c1bb00e60a142fe413ba71e430c2cf801c826f0a9416487f3047104be21b808c823704340d385c7094504362a6846707021182074c299054203a42a640e1808a4e34150942b0536030401e94152afe0384a64814b047a0416228854b1efd040600583f70df2086c250891b02e503e64ce808d0c0a030c0fd86d115e102ce23e83cc814b0fac48340a180c2019c4c8815708aa53dc14c409f87820232041cb9b16de24845d0407d8ec650ac04f40478142053c02380a501660a5c753807d136a08444498315296a020c392873114fe0f9c41f83eb0465020e050814f008e029404180b3052e3a9c03e89b50422224c18a94b506ea00641f380f907d6136a07cc50b1576112411940b3808e0284052808300fa053ca5a89b506ea3a9c1088857004a224c1a0839509061c9415884d315760f9c6ae40a1841a04340c980a1077101fe30280c303f500c61d780b2805f0c1c03f826b02d600bc39282f5157239f4080803117d60a8203fc0f9260a479c03f82f50e4a0d041088ea681f303e402982a106ea197c1568a410bf613fa07cd1a30122040407c87250d920d0410893290c3245ec04b801d15760ecc34592208203002c3ae830b0d7e0034382810102aa4cb2080c6bf061603e61ba82ac81e70c540ce40d18122113a049c09301e6097204ac52910f622d43d688790ff6081c3a886af02023e6c86f8c011d1a0bfc8be91b5012a03446ef82770fae1f543cd88a1020a046c32840938a5221ec3d68207012603e486f411b8a5221f43d18bd68227165c2f38c7c81df0ebc9b984a881bb04bc14440c583f204e204fca190c7d022e191866f28dd007e3b3808b0a5a0b5410a8bf523460fa41f5826b18d61a1419791b7108a1a8c183829708c6007c1f182290006196c27b83d1141a171c4f181e50275022e3b391a31aa24334183808b05262864a1583d70c7d022e045809f16060a7205fc5ef178101be225814900de0a7204fc00b18d6354400f808b013e07441e98a191266151414e409f80161d9c10a91a318d6354486690b1003e09ac045809f053a02fc0b293f9082650ca05fc307053a1a64580952d0cb60cbc8e981a1018a0f5c8bd851906e234c405f89a3294a00b40b0815f081607f426b8b76818b474ca96865b065e05740f08231017f0be4342837f0006089477b802d0f8a4d2407d81f70fee051416387a103de1eb41218a63015a2d5a04fc2931c71022e86690b1010f04948d1403780c2044a005c5030015005e32d89e319b6446c3e183db0baa16a4736400b80161d6c8d180170e161c2496686610d760e4406e87ef006e14cc0ed8272806f002c00b92cd0eb61c2435d80dd0fde104c38586610722468c01b841d018a02ca01bc70b13f60fdc0438272802f0f943ad800b033a468c2e4841d0826176c2f08017013e002c07785532346026420e85db0bc2005c1e980c507da0674016808b114e003c16d81e312be04dc253803723c6132c05f83f281df176c27a8278813f00740b48023036e0cc44c285e905a602bc74c924906d60ca45c3408b8016468c0ce875b252a11ca00bc00b033a1d6c26a8357296d002e18a808b002e002c37e80c508260c3c030809f07ca17249ec89eb02f9027e04590cd002e176c005841d0bc20d5c81a8157061e005c1f286fd080253ea045c017083a002c06285db0bc2022c1ab809f066206ca04fcebf2ab9022e00b85e10bb61bf4174400b802e004406e8143061e027c062875b0a66354437e82451da2068c0054037803a2a8c5ca8bb70236295a00bc75b018a06f486682d3252a479406e92590826005c01b86610cb20a3404c40378dd61cac14981cb05f21ccc0b38683061e0a5c2a887ef02a2) (q (ReplayFast.packedGroup 6 0x7c8ec84410225046e1bf801718d6104c9a7801f282202640a783fb023623c4282830d0e7a020c05182688237053c635801f00160c6c4eb826903c607a456f8113021a197c21e4113a71e2a8c5c28b61057a0022086c29d0896476207cc2130a5a0f44215815a802b08a4296801481634e3c06c800881070a74a158761088218fa03ec31904de040a00bc017274202c400b807d018209ac0028dff027a0cbc03c800d01ae0a84189801d044e17ac3e2883f0fee03dc04182cb0c9a069c5d0407d84d64e84002941105420a7418a8313060e01f4255801d0bd620fc75680f707c626aa058c0172742005c05880c1013201e415082f906ce152c8c78109011a0f8c1418ed101f226aa084c01d2342261481e861701be264207cccd106e502c604c801707420a0a017c01d02d23ebc0848c9e802f02c407c802f002e37fc1088041027a06b43e287f7021a191c089806104d64e8c041802505320d044a2803102a21c9ca6c8af106b9044e19786852a5a0b2c0188228821b00bc6ff804105420a7419e831324d600c444e8019028e1a8c31f84bb107e17949f180f681f302c400b80f381320104046833501f2174a058c0b1002e03cc1088dff00ce09ac0868647001a196c155911b0f8a1fdc09e8beb0106009414c82c30682054425087270e4a09544a281a129b1020e002801d0bd60cbc1898307005a20fc04181a702261a4c20c4113803a1d1405b82cb058a2b8433581d316f1043607982a1060e005c14e808d04d600140308067062600342c08dff016200742f5883f1d5a03dc20093e307a2142c2508c77099d03de00e8197055e2eca079c0b1001a196c155911b0f7e44dc00b8099003a019c030825b01e6191c04683350186043414c82c30c7600b453680a12012373c15991650436008c66883d9207a03dc4488833050e47a2086c647003a026417c829323f22fa407b847f0566120453640f7803a261481e925b0f722e3a079c0b1002e0a8414e808d066a06440c38cd106e60b7c9f1810c8163003432d82ab22361f143fb8017027a1a1458081eb01620cbca968053059600249c7822901e60a4c046865709e6019c07f40f380a212ec83b40b1802e07ac0b8800d1602196c155911b0132019c030814f0162191c32b808d066a030c08f836d09b2086c079829905860f644d284be81e71a1400e87c50fee1efc09e821905f2131407986a50e8208a41658209066e480c40688111736262c5e788b51152116c370841b0b961aac10240f3892e2644205934e8163005c0f582a1053a1a8c16f807f866a023200bd41122f6005c020932914820dfc02d807f005e53e4153816680ff026403f808c802f45ec089811b0c8e003432d82ab22361efc3e183db0f8e1e1c0a2826b095602c40b08299011a0fe40ea822901e60f4400b823f01ee0ecc0f09220802f0a64155800d0cb6251466d80170d9a0d34a108f2501120604218902682c34524006865b04320be418a8313003a00b41a683b70b1e05740d38a2528423c942e5847b0972060c44383d10d5643bc98d817e828b44dc155821901320ce400e825b05660cc47d78c9f054603bc7f080a9015608dc77f900f1e8e02741a2824f271d046e08982a1053a046c18a826b06260c1c00284ab1d5a0d340589421145e4f8c00e8bed031e295a093c3b3244204760e0801c82370a740898339003a0acc198808d01de0a040588186822745eca08811300824ca4520837f120639f402d82a102ce026432b8e4d084e09d2089c1ad0f860f6c3e387870f7e45240b8800d160245eca08865b0556044c04684f3023e13641e883bd023a54b413587630236142c8fe825103e619d481b411d811a191c00e80990672072c19a80c3024e03a40a2811d1fc6405c7eb83df1fc21a2c23d80a91ac63e2a0a2cdad26e60e2c12b412785f20a4c1b8811c823f00340b983f707f60f0c231411b8ec654b40b8800d07a2094c285811b0d32134208ec01d0396463c7f190171fae496c2738fe10d162a7405480770139044e0b89411001a0a8414e942b0d46023403e8099066a044c06191150332103c1ce83f680fb0c1c03e411393060cd2086d38f206a002207fc08d092e1a6c2a680ff07f6064c0da8a0d09c103fe046840b02e606544c840f78c760a0420b82591b462fac366801681e74e3c1c48c8481b3071c00e40d1815a17ac192874505fe032c3c5878d22ea1fec0e681c3116a098c08e917d047502f60468409021902561358004812701d404c407b94ae2e144238ba280eb01d46ff8075083a001451a801d154e0d4c739933e80eb0014036841d003a28d45538aad06a6139c551403b89d60d4a002c03b01322544002403b8132024c5a8803b00f602645a580751cfa00b400e8a4b00ee2a5a03dcb51007601d40298098807700ec04c807b02c22d5a03dc07b16a1024e183800480931abc0248647236900ee04c8005968600140498a970076007c0cf81eb169a2d045a8801d03de2d5c4ae8a4b012a54b401640958d5e1d1c33781270642325c27591830b9a025443c816b030a162423a403b9686001454b8093017a2d4400e81ef16ae25744ac8a4b16aa115c4ce87450d5e00b40af841d1696193406c84ed287623540898d0b261a03fc07b8793007605da049cdff152d00160028b570126002c5a8409381a200140798b56800b) (ReplayFast.packedGroup 6 0x44e4a48004821f0054729410d802a390a085c73b0009041e00a89e2820b00544e840f1802a274a072c01507dd038616e800481b700541ee40d7802a206a067c01523a503364488004819709a400240c984920012062c267000902ee05d80048187096c12840bf802a3cda05cc0151f9102d613280048167005479e40b1802a3f0a057c0151f71027e00a8fb4813700547f34099802a3ce2049c0151e81023e0618004810718140024073802a3ff2038c0151e7d000604c83af00e21a8c14b83ab0cb600541d7868504b60e540398ae500023ec2039c015075e1a141ca83a51fe23f642c785d080e301ac0368099012e0eac0388291052e16040a1833080e3005403583af012e0b44149833105464dcc11781bb00e60ad415b82dd0c0209340ec87270e6e09a427a8d0f11660c6c15589e302f63ee479e8e43246101a600a8ff280b300540c5829c80af00547d8404b802a3bca023c0151fe1011600a84b51fcd00e600a8ffb00723ff201bc0151f9d00ce110852a805300742cf8b8f14c24de492d8bab082605fa010c13d00420262012c04b047900860498024802f0ce400b4015804201b400a8021005201e46a38157022204f48d480d700660cbc6ff8efd044e20fc3e287f707c6141c1654029804201b400a802102ae00cc01282970d460a448fc833d060e07d46ff814d02a604444b7810b00c200dc13583ad12560fdc26c8029082613dc12f8889173237fc00e819d027602fc2cf866c8067010c0a9815702160534088809900c200dc4af848d125625245458737029e49f498e8085045100a608780290a150086010841d00420eac00a8033008e00841ca8ca5075e0194022817b09de01c47004045804200cc1358005002a0e546528097075e010c0228117045e049a022c047072a1a140914033802a008404c809700ca00cc2778411005e0ebc3518845074a471a019c0150042025c0218117042e08bc1be80a7003a3f8c0168fd7035e044a010c015264a015c022800b0066003c02c81f5011e0084434405980660f4c022800b00d2003c00a8423264a010c22e81a303a2468c2288f7f04821cdc09a4033808a00540218059010601e477e803310ce0cc2041c045082600549928057084600f48bd845d034629cc8d18e5707ee02cc04c4059808a0054211932500b246a4019957f08ba04140d14059808a104c00a842322f650449928043016a11740d191a308a2395c04c91c30b7a2522022c015264a016c211917b2822010c078800d008a01e48d4808d079e0f8c141823d07f20b8c2798ca9095605f41a69221076607c41118428808b003400a932500b6015c211803d22f6010c015845d034629cc1fb809f085a1324064827f03da0622015c00d264a016c211803d038a0fdc04f845d085a4c8200bc2b30039005600b83ab0029005e00a8395194a0b3432383af0022025c1d2802b04d601d4861865b180e3df485690c5201e005c88d8cf702821834237836e805700541d28395194a0ebc008865b0132096c60387cd21ed005e603858f1b21005600b8015008a01e4041802b12a6084c4ce80c1082602144a8876704d64ac41b380db00b20a72042c023036e00744c28a6d0bd202bc680885506d62efa015c99d027a002c151812d0a724ac42b28a2d065e00ac162408380f20114a08917b256e00cc20983cf07c60f9c0418331042a468c3b3826b0a324ac40bc8617019e101a041c04510ce4ac406680e1053a020c1708518806745ec03c804526e6240c2098033007f008c23b801d1f5e034c2f480af06b22152019c4a71df9009e05682ec80331d8400f8677028e2b140724015835a1f143fb8017018a2674016801d12a600fc01984130ece468c4a8832f0426002c13580050bd602e4042810d15aa2fac905829302c6091c04d8015022a009c0948019119a56b41e680b4802b254c09e800b002a05240d282c505461a0c0f991a509ee05d2042ca5703f20482019c017018a254c01f8413269e084c4ce800b00ce0184058810d2416032c14c863b020e07741178019050e029c04280f90ede00ca083c29900c2019c04c81a5020e059c44887310af9041e04c812d06121302065c0990636458c262829305ee28843988e1d131900fe00b80c50426267409e800b0d0a007c24e84130026433401f8a6d0d46233426c84f707d6196c00e802d0c8e00541558ef70602041c9328a5b1af62e92062c017018a468c08d9411003a104c00a847700460cc47d785e9015e4dcc1ac885501a5031608d82f9002e104ca08801502c209ac002831312a20cbc005801d005a02e42f5815d024203141168d8d0e8a13b4065878b0f1a1e4c3fd87ad116a22b4024861503662dba062c1ad0f8a1fdc3df913701720a8c9b98db7058e0b1425380c501f650846524121803a2e5452b8855176d031600e874b0bd60c9416281651742294c5cb8b6f0cd2048406241658bd60e649f487da82c306b41a18160802b00249c780151949058600e802306623ebc23b81e505464de42f480af122e0b1a0a2c01d005a08b46c685eb02ba1d14056814502b6215454f83fd10062d720adc15d003a266c5be8aab181a4c3c06841459546065c5db85d716c1046e8bd9411002e007c635814908264d3c0a2865f0cae026408d828d07f6118c0a38167049625f20a3c01f17ea19dc07480e4828b)))) (q (q (ReplayFast.packedGroup 6 0x14c0738155020d0016000952d005a05c441f81310f0a02b400e891d154e2ff40d840038002001404a8003000204f46ff806700c200440168313014a0f1a008c001003a01d405b80111736294c01d8ba0802300742f5801114ba2b845304011803a17ac0568fe110aa2f32002c00100060254a96813100a6125c060813d00ea055c0188059052603fa001c0010006001404a4009800200742f5832514ba2f3c5e69221015a1a2430c813916f1001600e80ef075e049c1d980b9015a3f840bf8b9a800700043b18171012a0ebc18b8003009a00aa001c001075e5044a96802d02e2000c9c6865f026220fc00280fb012602fc0388397017a0262002c01d146a0d4c553400380021d8c50c869f0ce246e2000c00100da00240008003000a084c4668061133a002c15c811b00ce046400880130bb213140dc86790ede022400b40138426233408d92ed00260a8414c81670c76042c398812880272674109800b063601540948729252a0fac07c401199a2050413d80550192059a004c001000a2674005800318d61d84060841d053e004c0828a5317022fbc1d3839e800b0004036801d0006000400d80110012001453680150032008c1594019800a29b41148019130900560048011000600049d0826d05420c3c00a40198d9a0074006865b020a0da404680f31a02100c0258069197e026a004c0110002000c15c801b00ce007408d813d090e00640168af304c208a4023918b0b32167c046833500120f14041805f1519006600e8025045240f400c80298b3e011a00ccb8f25162f52008c00100c2019c00182b902361a8c5fd8845236e030432b80cb04f604ac00c80dd0416038c0df89f109b20be4083801080330004060800317f600b40128019020900965c08b9b25162e8200cc00300022fec00680c100c2046c42280cb0d4604ac097850b0cae33c434280670452023425f801918ee04cc09681a48033000c000813d2712112c2c18008802306ac5d98ea51709002602b8137015d000e000806d00050016088807c80070004001800900220f9c248800b271a055c002806f01b1004600580010922267400b82b9003a019c0ab80050062045402e8010802f29b40118b81173e2e845ca8b9717de0caa008c99d01e203e40e38085128e033a004c00907ce000c0088001271a055c15082f9002e040c01683e3005204d200bc00102ae00249c682a100f201840338003057213144c880bb03360422004c003000203cc004807e8023008c64a40098002054400682b9016a08ac062800513222bcc117816f02da02848e18100800b00040a8806100ce0ae405a899115e61314050400380020304000849d01e6000400182b9000205440ac849d02e2053c046811f011e045457981e70141000e0ab8497093a0a8402c828a8003000c20e80030002025c208802e80030ae4001806b075e025c00880010d46001432b8cf1029e1a14032839500120eac32d800f0cea281c1c1812d09dd003e14a92d9021a011c02b821d015d002632b91b70022000404b82b90532033407681bd0756041a002cbfb029e240c1b8814b000a36b4040829503521dbc01b4003803a000c5c08a53153e0804004802311d2203c3d19279172e4dcc0278b5c8013000c54f8b81040200743a9917b0572053c0048c6b172e2fc47df890300860062004c17100123efc0e5400997362e045d0928b005a018c7918be88007000c05c800906624dcc01f832d008d002600180b922f6504415c814f002e108c021803d08e2002407089030226002c3b08c6b202e104c4fc812514e6003c71e8039159e13e200bc2b9029e000c05c917b2822005c63580190292010200bc2b9029e000c05c917b01be023419a834f008d000e00e859f000629840f88b8f002e002c5ea83270662000c00b801d0b3e4dcc20980d2802f00742cf8a61171e07c40b4899b0b320ae4006801702fe0cc47f084292256496c07780a9015600d417c806900ae0354075860b01ea03da001d17b28220ae40a780030846010c01e847101c2240c089805b07f60024092811714e64da410784512686028c2ac8f7e801345ec238805b28220094015810480070ae40a7801d22f65044001801918d605240208051001202c41cb8459082601ea020c1bd00824e84083852d019d010608783e30275000e0b881cb02e20ce415c814f003a45ec06f807702f601047eb8fe328163f8443f80a7015202ac89780cb018e0244001809d0f0244dc6ca805704e21a6456280e88083240c1b8814b00820a4c0d4407782e2007401681631fae3f8c80b928b153a01dc5c2416382e219dc1b8828103ae0a4c39a803681bf05c415c814f003a45eca0886a305420a7417c80df061a058c1478fd71fc615643a88ce124b6095c08a8b8281bf007415c818d145a032c7eb80df1fc5058e33b81d682c314b409d40ff80ce195c32f808d09e603fa00ac29d00f2005400dc22f24fa33440d28737003500569df801520690366033807901b203e409d40e58a5a03920aac2970d45008612d8020800b4064002414f829e001203ac25b00e9054e12d815482030404002405580aa001200ac0151c91053612d825e828f096c1734143802a07220a0ca8b000904ee00a88da826b005418e412d8bfa001202ec05d000904a62be8004824700547f4411b9e06001208aced10009) (q (ReplayFast.packedGroup 4 0x145308a3505822adc5264005800200b40ae801d0bd6007c00580ad000a4dcc09084ed028a13dc09a807107fa167c5f640058002007c25340038002000c04a8325001a00742f5800500ea04f40048a5d001e298400386190452293c0008203003a1d444798069008e53542cb868924ee00cc43c8a63030a0c5435486b3233e0f44022400f8002007452e875100ea17ac35181712a5a1e1447b81310c8e298c0168a4d14b203ec04580db14b60be40a9914280130004004811d01290026000800f012a001403a80030452000409e92210c322de400e8bcd0e96261c4c581ff012a17ac02380d70d1200240bd8e73179e07343cf878b01fa2eca004c001027a488430c8b79005a002418a8037176603ec0599495052a030c05782cf013d0026000802d179a1a3409e92210c3200743a5914b001204fc06d400f800202540028075072a000c00686850d4654b447b8131005a03ec11480b300d253540074005803a000c0028a53002200a453040118002001452e8095003a17ac00183250d4646dc0b888450ec654b432381f314c600b43328675124202dc52785bf060e054c52d40058002000c04a8005002604f46ff8021062600440164013823a00745cd8aa7031e2f32002c0010006025435191b7108a1d8c098865703e619d400282110182) (ReplayFast.packedGroup 3 0x1c323800b14c2294c5278a590b3e077a005c0010006468c04a8313005a001424d8009000e0a4c323801d0e8a12442f58951003e02b40fc812109da47e4005885516de10bc5cb400b803a1d145be8bbf16d21abc8874009800200742f5801f0016298c5ea80271741001e0008003000a126c00e801f000e29845298a570c9a167c0394007800a055c000800323460c4c01680050936025400e85eb03f2007c056812109220a742258160800b000c20e80010006468c1bf8095000e0c4c0168009000a0392004c0870001001e000801d003e002c5318bd5155a063c5d040058002000c8d1837f062602544a88001003e))) (q (ReplayFast.packedGroup 2 0x48c14b8106800f000400e85eb23460c4c01684d905f225440ae800b001a2acc45688a3114a1ec43fd88b50092293c0038a9a801b057400e8a9f14a625cc5b786af02be0342005c00109b2007c53084f702b5001e0568916800b000400e8003012a468c189802d000a126c0048745092217ac1928951003e) (q (ReplayFast.packedGroup 1 0x22002c003083a000404a8003234600146a894b5042a254400f8007119a051c005806702860a5c07c400b800235443b3801f176e3bf427b8413029a) (ReplayFast.packedGroup 0 0x400191a3012a0c4c0168005083a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35650 : (runProg 6 (evenMask 217) (s35650,get4 s35650 0) p35650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h68 h82 h84 h86 h88 h90 h102 h104 h106
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u104 (R u88 (R u68 Z398 68) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R (R Z7335 u83 83) u92 92),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),Z4634,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2002 u40 40),Z5648,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),Z6494,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R (R Z7682 u92 92) u116 116),(R u65 Z226 65)⟩,⟨(R u90 Z1262 90),(R (R Z4885 u72 72) u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z5863,Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R Z6655 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4020 u72 72),(R Z7837 u116 116),(R Z480 u26 26)⟩,⟨Z1516,Z5115,Z1516,Z1516⟩,⟨Z2384,Z6130,Z2384,Z2384⟩,⟨Z3223,(R Z6959 u92 92),Z3223,Z3223⟩⟩,⟨⟨Z688,(R (R Z4292 u22 22) u86 86),Z688,Z688⟩,⟨Z1797,(R (R Z5363 u22 22) u86 86),Z1797,Z1797⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6250 u83 83),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3372,(R Z7134 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7429 u44 44) u92 92),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4696,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5736 u106 106),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u88 Z2900 88),Z6540,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3823,(R Z7726 u44 44),(R u102 Z282 102)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R Z4944 u22 22) u86 86),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R Z2289 u106 106),(R Z6034 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3120 u92 92),(R (R Z6678 u44 44) u116 116),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4093 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5170,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2470,Z6156,Z2470,Z2470⟩,⟨(R u63 Z3244 63),Z6997,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z709,(R (R Z4312 u22 22) u86 86),Z709,Z709⟩,⟨(R u68 Z1848 68),(R (R Z5381 u22 22) u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2669 u20 20),(R (R Z6283 u83 83) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3433,Z7168,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3670,Z7611,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1037,(R Z4749 u72 72),Z1037,Z1037⟩,⟨Z2109,Z5779,Z2109,Z2109⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R Z7759 u44 44),(R u79 Z344 79)⟩,⟨Z1404,Z5017,Z1404,Z1404⟩,⟨Z2326,Z6067,Z2326,Z2326⟩,⟨(R u127 Z3162 127),Z6697,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z577,Z4144,Z577,Z577⟩,⟨(R Z1655 u92 92),(R (R Z5314 u22 22) u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2520 49),(R Z6191 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3264,(R (R Z7050 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4444 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),(R (R Z5407 u22 22) u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),Z6336,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3489,(R (R Z7230 u82 82) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3722,(R Z7650 u92 92),(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1153 u24 24),(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2155,(R Z5838 u106 106),Z2155,Z2155⟩,⟨(R u90 Z3009 90),Z6607,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R Z7790 u44 44),(R u65 Z440 65)⟩,⟨Z1479,Z5052,Z1479,Z1479⟩,⟨Z2354,(R Z6092 u116 116),Z2354,Z2354⟩,⟨Z3200,Z6890,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4262 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2538 113),(R Z6219 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),(R Z7114 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4526 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z5451,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2796 102),Z6444,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3553,(R Z7256 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R (R Z7348 u44 44) u83 83),(R u1 Z8 1)⟩,⟨(R u15 Z768 15),(R Z4652 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2009 104),Z5681,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2859,Z6503,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R Z7692 u44 44),(R u65 Z237 65)⟩,⟨(R u90 Z1268 90),(R Z4894 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨Z3080,Z6660,Z3080,Z3080⟩⟩,⟨⟨Z486,(R Z4036 u72 72),(R Z7845 u44 44),Z486⟩,⟨Z1529,(R Z5131 u106 106),Z1529,Z1529⟩,⟨(R u102 Z2394 102),Z6135,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3227,(R Z6972 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z692,(R (R Z4298 u22 22) u86 86),Z692,Z692⟩,⟨Z1811,(R (R Z5368 u22 22) u86 86),Z1811,Z1811⟩,⟨(R u49 Z2606 49),(R Z6258 u83 83),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3645,Z7464,(R u65 Z29 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4712,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2084,Z5749,Z2084,Z2084⟩,⟨(R u49 Z2914 49),(R Z6550 u44 44),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3829,(R Z7730 u116 116),(R u15 Z302 15)⟩,⟨Z1351,(R (R Z4949 u22 22) u86 86),Z1351,Z1351⟩,⟨Z2293,(R Z6040 u83 83),Z2293,Z2293⟩,⟨Z3124,(R Z6683 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z539 79),Z4104,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5175 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2478 u40 40),Z6162,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3250 127),Z7026,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,Z4340,Z713,Z713⟩,⟨(R u104 Z1855 104),(R (R Z5394 u22 22) u86 86),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2706 49),(R Z6292 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3439,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,Z7629,(R u65 Z68 65)⟩,⟨Z1063,(R Z4764 u72 72),Z1063,Z1063⟩,⟨(R Z2131 u106 106),(R Z5817 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2971,Z6580,Z2971,Z2971⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3868,(R Z7763 u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5032,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2338,Z6072,Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R Z6702 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R Z4164 u106 106),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5319 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6198 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7067 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4460,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1906 102),(R (R Z5411 u22 22) u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,Z6346,Z2753,Z2753⟩,⟨Z3496,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3737,(R (R Z7662 u44 44) u92 92),(R u68 Z182 68)⟩,⟨(R Z1181 u83 83),(R Z4834 u72 72),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2189,(R Z5843 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3024 63),(R Z6612 u44 44),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3926,(R Z7803 u44 44),(R u65 Z449 65)⟩,⟨Z1490,(R (R Z5075 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2361,Z6099,Z2361,Z2361⟩,⟨Z3209,Z6897,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4267 u22 22) u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R Z5350 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2543 49),(R (R Z6224 u82 82) u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,Z7118,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z751 79),Z4548,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5596,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2814 63),(R Z6455 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,(R (R Z7278 u44 44) u82 82),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R (R Z7365 u44 44) u83 83),(R u1 Z15 1)⟩,⟨(R u79 Z790 79),(R Z4662 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5710 u106 106),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6519,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3793,(R Z7707 u44 44),Z247⟩,⟨(R u90 Z1320 90),Z4916,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2275,(R Z5891 u83 83),Z2275,Z2275⟩,⟨(R Z3094 u44 44),Z6667,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4060 u22 22) u86 86),(R Z7849 u116 116),(R u90 Z497 90)⟩,⟨Z1536,Z5146,Z1536,Z1536⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6146,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,(R (R Z4302 u22 22) u86 86),Z697,Z697⟩,⟨Z1815,(R (R Z5372 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u113 Z2632 113),(R Z6264 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,Z7159,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R Z7567 u92 92),(R u65 Z34 65)⟩,⟨Z935,Z4728,Z935,Z935⟩,⟨Z2090,Z5764,Z2090,Z2090⟩,⟨(R u49 Z2930 49),Z6556,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R Z7738 u116 116),(R u15 Z314 15)⟩,⟨Z1364,(R Z4984 u106 106),Z1364,Z1364⟩,⟨Z2301,Z6051,Z2301,Z2301⟩,⟨(R u63 Z3136 63),(R Z6687 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4116,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1625,Z5179,Z1625,Z1625⟩,⟨(R u104 Z2498 104),Z6168,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3254 127),Z7033,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,Z4357,Z717,Z717⟩,⟨Z1871,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6312,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3456,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R (R Z7638 u44 44) u92 92),(R u1 Z102 1)⟩,⟨(R Z1070 u86 86),(R (R (R Z4788 u22 22) u72 72) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,(R Z5822 u106 106),Z2141,Z2141⟩,⟨(R Z2989 u26 26),Z6587,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7771 u44 44),(R u1 Z414 1)⟩,⟨Z1453,(R Z5038 u106 106),Z1453,Z1453⟩,⟨Z2343,(R Z6082 u44 44),Z2343,Z2343⟩,⟨Z3185,(R Z6706 u116 116),Z3185,Z3185⟩⟩,⟨⟨(R u68 Z600 68),Z4176,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5323 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6204 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z7101,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4476,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5415 u22 22) u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6419,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3517,(R Z7244 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3745,(R (R Z7673 u44 44) u92 92),Z194⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4855 u72 72),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2211 u44 44),(R Z5847 u106 106),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3045 127),(R Z6619 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,(R Z3980 u72 72),(R Z7811 u44 44),Z459⟩,⟨Z1495,(R (R Z5080 u22 22) u86 86),Z1495,Z1495⟩,⟨(R Z2370 u38 38),(R Z6106 u83 83),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3214,(R Z6907 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4274 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1773,(R (R Z5355 u22 22) u86 86),Z1773,Z1773⟩,⟨(R u49 Z2547 49),(R Z6230 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,(R Z7123 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4572,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),Z5605,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2824 63),(R Z6470 u92 92),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3579,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,Z7417,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4680,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2062 104),(R Z5732 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2888 104),Z6535,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3813,(R Z7718 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R Z4939 u22 22) u86 86),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2285,(R Z5942 u116 116),Z2285,Z2285⟩,⟨Z3100,Z6672,Z3100,Z3100⟩⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,⟨(R u90 Z1545 90),(R Z5165 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6151 u44 44),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z6988,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z705,(R (R Z4306 u22 22) u86 86),Z705,Z705⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5377 u22 22) u86 86),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2653,(R (R Z6276 u44 44) u83 83),Z2653,Z2653⟩,⟨Z3417,(R (R Z7164 u44 44) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R Z7592 u44 44),(R u1 Z42 1)⟩,⟨(R Z939 u20 20),(R Z4740 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2104,(R Z5772 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,Z7755,(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),Z5007,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2317,Z6062,Z2317,Z2317⟩,⟨(R u127 Z3151 127),(R Z6692 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4127 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z5187,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2511 49),(R Z6174 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R Z7044 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,Z4424,Z721,Z721⟩,⟨(R Z1893 u38 38),(R (R (R Z5402 u22 22) u86 86) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2732 113),Z6328,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3464,(R (R Z7222 u44 44) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3716,(R Z7646 u92 92),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1075,(R (R (R Z4793 u22 22) u72 72) u86 86),Z1075,Z1075⟩,⟨Z2145,Z5828,Z2145,Z2145⟩,⟨(R u90 Z2998 90),Z6594,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z424 1),Z3880,Z7786,(R u1 Z424 1)⟩,⟨Z1465,Z5043,Z1465,Z1465⟩,⟨Z2348,Z6087,Z2348,Z2348⟩,⟨Z3196,Z6711,Z3196,Z3196⟩⟩,⟨⟨(R u68 Z609 68),(R (R Z4253 u22 22) u86 86),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨(R Z1733 u38 38),(R (R Z5340 u22 22) u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2534 113),(R (R Z6214 u44 44) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7109 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4496,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1956 102),Z5432,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2781,(R Z6432 u44 44),Z2781,Z2781⟩,⟨Z3525,(R (R Z7252 u44 44) u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3758,(R (R Z7678 u44 44) u92 92),(R u1 Z206 1)⟩,⟨(R Z1256 u26 26),(R Z4878 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2223,(R Z5851 u106 106),Z2223,Z2223⟩,⟨(R u127 Z3056 127),Z6624,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z470,(R Z3992 u72 72),(R Z7833 u44 44),Z470⟩,⟨Z1500,(R (R Z5084 u22 22) u86 86),Z1500,Z1500⟩,⟨Z2377,Z6118,Z2377,Z2377⟩,⟨Z3219,(R Z6916 u82 82),Z3219,Z3219⟩⟩,⟨⟨Z669,(R (R Z4284 u22 22) u86 86),Z669,Z669⟩,⟨Z1786,(R (R Z5359 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u49 Z2551 49),(R Z6242 u83 83),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z7127,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),Z4588,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z5636 u106 106),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6478 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3587,(R Z7289 u82 82),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R (R Z7337 u83 83) u92 92),(R u1 Z4 1)⟩,⟨(R u15 Z765 15),Z4636,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2004 104),Z5650,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2850 127),Z6495,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R Z7683 u92 92),(R u65 Z227 65)⟩,⟨(R u90 Z1264 90),(R (R Z4887 u72 72) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2235,Z5864,Z2235,Z2235⟩,⟨Z3068,(R Z6656 u44 44),Z3068,Z3068⟩⟩,⟨⟨Z481,(R (R Z4024 u72 72) u106 106),Z7839,Z481⟩,⟨(R Z1523 u26 26),Z5116,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u102 Z2388 102),Z6131,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3224,Z6960,Z3224,Z3224⟩⟩,⟨⟨Z689,(R (R Z4294 u22 22) u86 86),Z689,Z689⟩,⟨Z1799,(R (R Z5365 u22 22) u86 86),Z1799,Z1799⟩,⟨Z2594,(R Z6254 u83 83),Z2594,Z2594⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7441 u116 116),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4698,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2073 104),(R Z5737 u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6546,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z291 102),Z3826,(R Z7727 u116 116),(R u102 Z291 102)⟩,⟨Z1341,(R (R (R Z4945 u22 22) u86 86) u106 106),Z1341,Z1341⟩,⟨(R Z2290 u106 106),(R Z6035 u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6679 u44 44) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4096 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5172 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6158 u116 116),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3247 63),Z7000,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,Z4320,Z710,Z710⟩,⟨(R u104 Z1849 104),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2670 u20 20),(R Z6286 u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3434,Z7169,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3680,Z7622,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1038,(R (R (R Z4752 u22 22) u72 72) u86 86),Z1038,Z1038⟩,⟨Z2121,Z5783,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,(R (R Z7760 u44 44) u116 116),(R u79 Z346 79)⟩,⟨Z1413,(R Z5029 u106 106),Z1413,Z1413⟩,⟨Z2327,Z6068,Z2327,Z2327⟩,⟨(R u127 Z3163 127),Z6698,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4146,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1659,(R (R Z5315 u22 22) u86 86),Z1659,Z1659⟩,⟨(R u49 Z2522 49),(R Z6194 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3265 63),(R Z7052 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4448,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R (R Z5408 u22 22) u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R Z6338 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3491,(R (R Z7232 u82 82) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3724,(R Z7651 u92 92),(R u68 Z176 68)⟩,⟨(R Z1154 u24 24),(R (R (R Z4798 u22 22) u72 72) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2156,(R Z5839 u106 106),Z2156,Z2156⟩,⟨(R Z3012 u106 106),Z6608,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R Z7791 u116 116),(R u65 Z441 65)⟩,⟨Z1480,Z5053,Z1480,Z1480⟩,⟨Z2355,Z6094,Z2355,Z2355⟩,⟨Z3201,Z6891,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4263 u22 22) u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u102 Z1750 102),(R (R Z5346 u22 22) u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2540 113),(R Z6220 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),(R (R Z7115 u92 92) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4527 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5457 u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2801 u86 86),Z6446,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3557,(R (R Z7260 u44 44) u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R Z7350 u83 83) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z785 79),(R Z4656 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2010 104),Z5683,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2860,Z6512,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z238 65),Z3771,(R Z7694 u116 116),(R u65 Z238 65)⟩,⟨(R u90 Z1271 90),(R (R Z4905 u22 22) u86 86),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2240,Z5871,Z2240,Z2240⟩,⟨Z3082,(R Z6662 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u90 Z488 90),(R Z4040 u72 72),(R (R Z7846 u44 44) u116 116),(R u90 Z488 90)⟩,⟨Z1530,Z5134,Z1530,Z1530⟩,⟨(R Z2397 u106 106),Z6136,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3228,(R Z6976 u92 92),Z3228,Z3228⟩⟩,⟨⟨Z694,(R (R Z4299 u22 22) u86 86),Z694,Z694⟩,⟨Z1812,(R (R Z5369 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u49 Z2607 49),(R Z6260 u83 83),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3392,(R Z7147 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7475,(R u65 Z30 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z4716,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2086,Z5750,Z2086,Z2086⟩,⟨(R u49 Z2920 49),(R Z6551 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3830,(R Z7731 u116 116),(R u15 Z305 15)⟩,⟨Z1355,(R (R Z4950 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2294 u106 106),Z6042,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3125 63),(R Z6684 u44 44),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4108,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5176 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6163,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3251 127),(R Z7027 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4344 u106 106),Z714,Z714⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5395 u22 22) u86 86),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u49 Z2707 49),Z6306,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3451,(R (R Z7177 u82 82) u83 83),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R Z7631 u116 116),(R u65 Z70 65)⟩,⟨Z1064,(R (R (R Z4784 u22 22) u72 72) u86 86),Z1064,Z1064⟩,⟨(R Z2133 u106 106),(R Z5818 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2976,(R Z6582 u44 44),Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3873,Z7765,(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5034,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2339,Z6078,Z2339,Z2339⟩,⟨Z3175,(R Z6703 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4168,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6199 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z7070 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4464,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1911,(R (R Z5412 u22 22) u86 86),Z1911,Z1911⟩,⟨Z2755,Z6410,Z2755,Z2755⟩,⟨Z3498,(R (R Z7236 u82 82) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3739,(R Z7663 u92 92),(R u84 (R u68 Z183 68) 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4836 u72 72),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2203,(R Z5844 u106 106),Z2203,Z2203⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3946 u106 106),Z7804,(R u65 Z450 65)⟩,⟨Z1491,(R (R Z5076 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2364,(R Z6102 u82 82),Z2364,Z2364⟩,⟨Z3210,Z6899,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4268 u22 22) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R Z5351 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 Z2544 49),(R Z6226 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4560,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5597,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2815 63),(R Z6456 u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3572,(R Z7279 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R (R Z7389 u44 44) u83 83) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z791 79),(R Z4664 u106 106),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5713,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6524 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z249,Z3794,Z7708,Z249⟩,⟨(R u90 Z1321 90),Z4917,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2276,Z5915,Z2276,Z2276⟩,⟨(R Z3095 u44 44),Z6668,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u90 Z499 90),Z4064,(R Z7850 u116 116),(R u90 Z499 90)⟩,⟨(R u90 Z1538 90),Z5149,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6147,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6980 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R (R Z4303 u22 22) u86 86),Z702,Z702⟩,⟨Z1817,(R (R Z5374 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u113 Z2634 113),(R Z6270 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7160 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R Z7568 u92 92),Z35⟩,⟨Z936,(R Z4733 u72 72),Z936,Z936⟩,⟨Z2093,(R Z5769 u106 106),Z2093,Z2093⟩,⟨(R u49 Z2932 49),(R Z6558 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3845,(R Z7743 u44 44),(R u15 Z315 15)⟩,⟨Z1366,Z4987,Z1366,Z1366⟩,⟨Z2303,(R Z6054 u92 92),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R Z6688 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4120,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),Z5183,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2503,(R (R Z6170 u82 82) u83 83),Z2503,Z2503⟩,⟨(R u127 Z3255 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,Z4359,Z718,Z718⟩,⟨Z1885,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1885,Z1885⟩,⟨Z2724,Z6314,Z2724,Z2724⟩,⟨Z3458,(R (R Z7184 u82 82) u83 83),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3704,(R Z7639 u92 92),(R u1 Z103 1)⟩,⟨(R Z1071 u86 86),(R (R (R Z4789 u22 22) u72 72) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z6588,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z3877,(R Z7782 u44 44),(R u1 Z415 1)⟩,⟨Z1454,(R Z5040 u106 106),Z1454,Z1454⟩,⟨Z2344,(R Z6083 u44 44),Z2344,Z2344⟩,⟨Z3188,(R Z6707 u116 116),Z3188,Z3188⟩⟩,⟨⟨(R u68 Z602 68),Z4178,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5324 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6210 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),Z7106,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4484,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z5416 u22 22) u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6420,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3521,(R (R Z7245 u82 82) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3746,(R Z7674 u92 92),(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4857 u72 72),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R Z2212 u44 44),(R Z5848 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3049 127),(R Z6620 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z460,(R (R (R Z3985 u22 22) u72 72) u86 86),Z7814,Z460⟩,⟨Z1496,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1496,Z1496⟩,⟨(R Z2372 u38 38),(R Z6108 u83 83),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3215,(R (R Z6912 u44 44) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4275 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1774,(R (R (R Z5356 u22 22) u86 86) u106 106),Z1774,Z1774⟩,⟨(R u49 Z2548 49),(R Z6231 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3321,Z7124,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),Z4574,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),Z5606,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2826 63),(R (R Z6474 u44 44) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3581,(R (R Z7285 u44 44) u82 82),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,Z7422,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4682,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z2064 104),(R Z5733 u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2889 88),Z6536,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3814,(R Z7720 u116 116),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4940 u22 22) u86 86),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2286,Z6030,Z2286,Z2286⟩,⟨Z3109,(R Z6674 u44 44),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z513 15),Z4080,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1550 u86 86),Z5166,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3239 63),(R Z6989 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,(R (R Z4307 u22 22) u86 86),Z706,Z706⟩,⟨(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R Z5378 u22 22) u86 86),(R (R (R Z1840 u4 4) u40 40) u44 44),(R (R (R Z1840 u4 4) u40 40) u44 44)⟩,⟨Z2658,(R Z6278 u83 83),Z2658,Z2658⟩,⟨Z3418,(R Z7165 u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,Z7596,(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R (R Z4744 u72 72) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2105,(R Z5773 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z7756 u116 116),(R u79 Z340 79)⟩,⟨(R (R Z1392 u83 83) u92 92),Z5008,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2318,Z6063,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z6694,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z562,(R (R Z4128 u22 22) u86 86),Z562,Z562⟩,⟨(R u88 Z1646 88),Z5188,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2514 49),(R Z6182 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3259 127),(R Z7047 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4428,Z722,Z722⟩,⟨(R Z1894 u38 38),(R (R Z5404 u22 22) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6330 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3465,(R Z7226 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3718,(R (R Z7647 u44 44) u92 92),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1129,(R (R (R Z4794 u22 22) u72 72) u86 86),Z1129,Z1129⟩,⟨Z2146,Z5831,Z2146,Z2146⟩,⟨Z3002,Z6595,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R Z7787 u44 44),(R u1 Z426 1)⟩,⟨Z1470,Z5044,Z1470,Z1470⟩,⟨Z2349,Z6088,Z2349,Z2349⟩,⟨Z3197,Z6712,Z3197,Z3197⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4254 u22 22) u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1734 u38 38),(R (R Z5341 u22 22) u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2535 113),(R (R Z6215 u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z7110 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4500,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1957 102),(R Z5436 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 Z2787 102),Z6434,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3536,(R Z7253 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3759,(R (R (R Z7679 u44 44) u92 92) u116 116),(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),(R Z4879 u72 72),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,⟨(R u127 Z3057 127),Z6627,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z472,(R Z4000 u72 72),(R (R Z7834 u44 44) u116 116),Z472⟩,⟨Z1503,(R (R Z5085 u22 22) u86 86),Z1503,Z1503⟩,⟨Z2378,Z6120,Z2378,Z2378⟩,⟨Z3220,(R (R Z6920 u83 83) u92 92),Z3220,Z3220⟩⟩,⟨⟨Z671,(R (R (R Z4286 u22 22) u86 86) u106 106),Z671,Z671⟩,⟨Z1788,(R (R Z5360 u22 22) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2572 113),(R Z6244 u83 83),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,Z7131,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4624 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1989,(R Z5637 u106 106),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R Z6479 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3589,(R (R Z7290 u82 82) u116 116),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R (R (R Z7338 u44 44) u83 83) u92 92),(R u1 Z5 1)⟩,⟨(R u15 Z766 15),Z4640,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R Z5656 u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2852 127),Z6496,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R Z7684 u92 92),(R u65 Z232 65)⟩,⟨(R u90 Z1265 90),(R (R Z4888 u72 72) u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨Z3071,Z6658,Z3071,Z3071⟩⟩,⟨⟨(R Z483 u26 26),(R Z4028 u72 72),(R Z7841 u116 116),(R Z483 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5120 u106 106),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u102 Z2389 102),Z6132,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3225,Z6970,Z3225,Z3225⟩⟩,⟨⟨Z690,(R (R Z4296 u22 22) u86 86),Z690,Z690⟩,⟨Z1808,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R Z6255 u83 83),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3376,(R Z7140 u44 44),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7448 u44 44),(R u65 Z27 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4700,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u104 (R Z2081 u72 72) 104),Z5743,(R u104 (R Z2081 u72 72) 104),(R u104 (R Z2081 u72 72) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6547,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3827,Z7728,(R (R Z294 u72 72) u86 86)⟩,⟨Z1343,(R (R Z4946 u22 22) u86 86),Z1343,Z1343⟩,⟨(R Z2291 u106 106),(R Z6036 u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6680 u44 44) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z530 15),Z4098,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5173 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6159 u116 116),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3248 127),(R Z7004 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,Z4324,Z711,Z711⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R Z5392 u22 22) u86 86),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R Z2671 u20 20),(R Z6288 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3436,(R Z7171 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3682,(R (R Z7624 u44 44) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1046 u22 22),(R Z4757 u72 72),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2122,Z5784,Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6571,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3864,(R Z7761 u44 44),(R Z349 u72 72)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5030,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨(R u127 Z3164 127),Z6699,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4152,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5316 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6195 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R (R Z7056 u83 83) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4452,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1901 102),(R (R Z5409 u22 22) u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6340 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3493,(R (R (R Z7233 u44 44) u82 82) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3733,(R (R Z7655 u44 44) u92 92),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u88 Z1158 88),(R Z4827 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2157 u44 44),(R Z5841 u106 106),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,(R Z6610 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),Z3886,Z7793,(R u65 Z446 65)⟩,⟨Z1481,Z5054,Z1481,Z1481⟩,⟨Z2358,Z6095,Z2358,Z2358⟩,⟨Z3203,Z6895,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4264 u22 22) u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u102 Z1757 102),(R (R Z5348 u22 22) u86 86),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2541,(R (R Z6222 u82 82) u116 116),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z7116 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4530,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5587,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2806,(R Z6453 u92 92),Z2806,Z2806⟩,⟨Z3559,(R Z7261 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3615,(R Z7351 u83 83),(R u1 Z11 1)⟩,⟨(R u79 Z787 79),(R Z4657 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2013 104),Z5700,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2870,(R Z6514 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R Z7700 u44 44),(R u65 Z239 65)⟩,⟨Z1273,Z4910,Z1273,Z1273⟩,⟨Z2241,Z5882,Z2241,Z2241⟩,⟨Z3086,(R Z6664 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u90 Z491 90),(R Z4048 u72 72),(R (R Z7847 u44 44) u116 116),(R u90 Z491 90)⟩,⟨(R u90 Z1532 90),(R Z5141 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2401,Z6139,Z2401,Z2401⟩,⟨Z3229,(R (R Z6977 u44 44) u92 92),Z3229,Z3229⟩⟩,⟨⟨Z695,(R (R Z4300 u22 22) u86 86),Z695,Z695⟩,⟨Z1813,(R (R Z5370 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u49 Z2609 49),(R Z6262 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3393,Z7151,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R Z7479 u44 44),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4720,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2087,Z5762,Z2087,Z2087⟩,⟨(R u49 Z2921 49),(R Z6552 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R Z7736 u44 44),(R u15 Z308 15)⟩,⟨Z1356,(R (R Z4951 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2295,Z6043,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z6685 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4110,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5177 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u104 Z2491 104),Z6164,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3252 127),(R (R Z7028 u44 44) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4348,Z715,Z715⟩,⟨(R u68 Z1859 68),(R (R Z5396 u22 22) u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2712 49),Z6310,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3452,(R (R Z7178 u82 82) u83 83),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7632,Z88⟩,⟨Z1065,(R (R (R Z4786 u22 22) u72 72) u86 86),Z1065,Z1065⟩,⟨(R Z2134 u106 106),(R Z5819 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2977,(R Z6584 u44 44),Z2977,Z2977⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3874,(R Z7766 u116 116),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1447,(R Z5036 u106 106),Z1447,Z1447⟩,⟨Z2340,Z6079,Z2340,Z2340⟩,⟨Z3177,(R Z6704 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u68 Z593 68),Z4172,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5321 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6202 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z7071,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4468,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1923,(R (R Z5413 u22 22) u86 86),Z1923,Z1923⟩,⟨Z2764,Z6411,Z2764,Z2764⟩,⟨Z3500,(R (R Z7237 u82 82) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3741,(R Z7665 u92 92),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4845 u72 72),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2204,(R Z5845 u106 106),Z2204,Z2204⟩,⟨(R u63 Z3036 63),Z6616,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3950,Z7807,(R u65 Z452 65)⟩,⟨Z1493,(R (R Z5077 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2367,(R Z6103 u82 82),Z2367,Z2367⟩,⟨Z3212,Z6900,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4270 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1771,(R (R Z5352 u22 22) u86 86),Z1771,Z1771⟩,⟨(R u49 Z2545 49),(R Z6227 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z753 79),(R Z4564 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5601 u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2820 63),(R Z6458 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3575,(R Z7282 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R (R Z7391 u44 44) u83 83),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R Z4672 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5725 u106 106),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6526,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z258,Z3808,(R Z7709 u116 116),Z258⟩,⟨(R u90 Z1324 90),Z4920,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2277,(R Z5934 u44 44),Z2277,Z2277⟩,⟨(R Z3096 u44 44),Z6670,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4072,Z7851,(R u90 Z502 90)⟩,⟨(R u90 Z1539 90),(R Z5150 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6148,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6981 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z703,(R (R Z4304 u22 22) u86 86),Z703,Z703⟩,⟨Z1818,(R (R (R Z5375 u22 22) u86 86) u106 106),Z1818,Z1818⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6272 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3399,Z7162,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3658,(R (R Z7573 u44 44) u92 92),(R u1 Z40 1)⟩,⟨Z937,(R (R (R Z4735 u22 22) u72 72) u86 86),Z937,Z937⟩,⟨Z2095,(R Z5770 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2940 113),(R Z6559 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3847,Z7744,(R u15 Z317 15)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4988,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2304,Z6058,Z2304,Z2304⟩,⟨(R u63 Z3139 63),(R Z6690 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4125 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1629,Z5185,Z1629,Z1629⟩,⟨(R u49 Z2509 49),(R (R Z6171 u82 82) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7042 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,Z4360,Z719,Z719⟩,⟨Z1891,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1891,Z1891⟩,⟨(R u113 Z2727 113),Z6318,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,(R (R Z7197 u44 44) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R Z7643 u92 92),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z4791 u22 22) u72 72) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨Z2992,(R Z6591 u116 116),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z420 1),Z3878,Z7783,(R u1 Z420 1)⟩,⟨Z1456,(R Z5041 u106 106),Z1456,Z1456⟩,⟨Z2345,(R Z6084 u44 44),Z2345,Z2345⟩,⟨Z3194,(R Z6708 u116 116),Z3194,Z3194⟩⟩,⟨⟨Z604,Z4180,Z604,Z604⟩,⟨Z1712,(R (R Z5325 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6211 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z7107 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4488 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5417 u22 22) u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6430 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3522,(R Z7246 u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3749,(R Z7676 u92 92),(R u1 Z200 1)⟩,⟨Z1235,(R (R Z4861 u72 72) u106 106),Z1235,Z1235⟩,⟨(R Z2214 u44 44),(R Z5849 u106 106),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3050 127),Z6622,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z463,(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z7816 u116 116),Z463⟩,⟨Z1497,(R (R Z5082 u22 22) u86 86),Z1497,Z1497⟩,⟨(R Z2373 u38 38),Z6110,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3216,(R Z6913 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4276 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,(R (R Z5357 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u49 Z2549 49),(R Z6232 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z7125 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z758,Z4576,Z758,Z758⟩,⟨(R u102 Z1970 102),Z5607,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2834 127),(R (R Z6476 u44 44) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3582,(R (R Z7286 u44 44) u82 82),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7424 u92 92),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4684,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z5734 u106 106),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6538,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3816,(R Z7723 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R Z4941 u22 22) u86 86),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2287,Z6031,Z2287,Z2287⟩,⟨(R Z3118 u116 116),(R Z6675 u44 44),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4084,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1553,Z5167,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6154,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3241 63),Z6990,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z707,(R (R Z4308 u22 22) u86 86),Z707,Z707⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R Z5379 u22 22) u86 86),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨Z2661,(R Z6280 u83 83),Z2661,Z2661⟩,⟨Z3420,(R Z7166 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R Z7600 u44 44),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4745 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2107,Z5774,Z2107,Z2107⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,Z7757,(R u79 Z341 79)⟩,⟨Z1400,Z5009,Z1400,Z1400⟩,⟨Z2319,Z6064,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z6695,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,⟨(R u88 Z1647 88),Z5189,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2515 49),(R (R Z6186 u82 82) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z723,Z4432,Z723,Z723⟩,⟨(R Z1896 u38 38),(R (R Z5405 u22 22) u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),Z6334,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3467,(R (R Z7228 u82 82) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7648 u92 92),(R u65 Z127 65)⟩,⟨Z1141,(R (R (R Z4795 u22 22) u72 72) u86 86),Z1141,Z1141⟩,⟨Z2153,Z5832,Z2153,Z2153⟩,⟨(R u90 Z3004 90),Z6598,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R (R Z7788 u44 44) u116 116),(R u65 Z434 65)⟩,⟨Z1471,Z5047,Z1471,Z1471⟩,⟨Z2351,(R Z6090 u116 116),Z2351,Z2351⟩,⟨Z3198,(R Z6884 u82 82),Z3198,Z3198⟩⟩,⟨⟨Z618,(R (R Z4255 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1735 u38 38),(R (R Z5342 u22 22) u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2536 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z7112 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4504,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1958 102),Z5439,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,Z6436,Z2790,Z2790⟩,⟨Z3538,(R (R Z7254 u82 82) u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3760,(R (R Z7680 u44 44) u92 92),(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),(R (R Z4883 u72 72) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2225,Z5856,Z2225,Z2225⟩,⟨(R u127 Z3061 127),Z6628,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z474,(R Z4004 u72 72),(R Z7835 u44 44),Z474⟩,⟨Z1504,(R (R Z5086 u22 22) u86 86),Z1504,Z1504⟩,⟨(R u102 Z2382 102),(R Z6122 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3221,(R Z6921 u83 83),Z3221,Z3221⟩⟩,⟨⟨Z682,(R (R (R Z4288 u22 22) u86 86) u106 106),Z682,Z682⟩,⟨Z1789,(R (R Z5361 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2573 113),(R (R Z6246 u83 83) u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R Z7132 u44 44),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1990,Z5639,Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z6486 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3591,(R (R Z7291 u82 82) u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3603,(R (R Z7339 u83 83) u92 92),(R u1 Z6 1)⟩,⟨(R u15 Z767 15),Z4648,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2007 104),Z5659,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2855,Z6502,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R Z7687 u92 92),(R u65 Z233 65)⟩,⟨(R u90 Z1267 90),(R Z4890 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2237,Z5868,Z2237,Z2237⟩,⟨Z3073,Z6659,Z3073,Z3073⟩⟩,⟨⟨(R Z484 u26 26),(R Z4032 u72 72),(R (R Z7843 u44 44) u116 116),(R Z484 u26 26)⟩,⟨(R u90 Z1527 90),Z5125,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2390,Z6134,Z2390,Z2390⟩,⟨Z3226,(R Z6971 u92 92),Z3226,Z3226⟩⟩,⟨⟨Z691,(R (R Z4297 u22 22) u86 86),Z691,Z691⟩,⟨Z1809,(R (R Z5367 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u49 Z2598 49),(R Z6256 u83 83),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7463 u44 44),(R u65 Z28 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4708,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨Z2912,Z6548,Z2912,Z2912⟩⟩,⟨⟨Z300,Z3828,Z7729,Z300⟩,⟨Z1349,(R (R Z4948 u22 22) u86 86),Z1349,Z1349⟩,⟨(R Z2292 u106 106),(R Z6038 u83 83),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6682 u44 44),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4100,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5174 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2477 u44 44),(R Z6160 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3249 127),Z7023,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4332,Z712,Z712⟩,⟨(R u68 Z1853 68),(R (R Z5393 u22 22) u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,(R Z6290 u83 83),Z2700,Z2700⟩,⟨Z3437,Z7172,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3683,(R Z7626 u44 44),(R u65 Z66 65)⟩,⟨(R Z1048 u22 22),(R (R Z4761 u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),Z5785,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,Z6572,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3866,(R Z7762 u44 44),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5031,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2331,Z6071,Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z6700,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5317 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6196 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R (R Z7063 u44 44) u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4456,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1905 102),(R (R Z5410 u22 22) u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,Z6344,Z2750,Z2750⟩,⟨Z3495,(R (R Z7234 u82 82) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3735,(R Z7656 u92 92),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u88 Z1159 88),(R (R Z4831 u72 72) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2159 u44 44),(R Z5842 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6611 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3922,Z7796,(R u65 Z447 65)⟩,⟨Z1482,(R (R Z5073 u22 22) u86 86),Z1482,Z1482⟩,⟨Z2360,Z6098,Z2360,Z2360⟩,⟨Z3208,(R Z6896 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4266 u22 22) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1762 u106 106),(R (R Z5349 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2542 49),(R (R Z6223 u82 82) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R Z7117 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4534,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5591 u106 106),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u63 Z2811 63),(R Z6454 u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R (R Z7267 u44 44) u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R (R Z7357 u44 44) u83 83),(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R Z4660 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2029,Z5704,Z2029,Z2029⟩,⟨(R Z2880 u40 40),(R Z6515 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z244,Z3774,(R Z7702 u116 116),Z244⟩,⟨Z1287,(R Z4914 u106 106),Z1287,Z1287⟩,⟨Z2274,(R Z5887 u82 82),Z2274,Z2274⟩,⟨(R Z3092 u44 44),Z6666,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z496,(R (R Z4058 u22 22) u86 86),(R Z7848 u44 44),Z496⟩,⟨(R u90 Z1533 90),Z5144,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6140,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),(R Z6978 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,(R (R Z4301 u22 22) u86 86),Z696,Z696⟩,⟨Z1814,(R (R Z5371 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2610 49),(R Z6263 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7158 u44 44),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7485,(R u65 Z32 65)⟩,⟨Z934,Z4724,Z934,Z934⟩,⟨Z2089,Z5763,Z2089,Z2089⟩,⟨(R u49 Z2927 49),Z6555,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3832,Z7737,(R u15 Z309 15)⟩,⟨Z1357,Z4979,Z1357,Z1357⟩,⟨Z2300,Z6050,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z6686 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4112,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1606,Z5178,Z1606,Z1606⟩,⟨(R u104 Z2497 104),Z6166,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3253 127),Z7032,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,Z4356,Z716,Z716⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u49 Z2717 49),Z6311,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,(R (R Z7182 u82 82) u83 83),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3701,(R Z7633 u92 92),(R u1 Z100 1)⟩,⟨Z1069,(R (R (R Z4787 u22 22) u72 72) u86 86),Z1069,Z1069⟩,⟨Z2135,(R Z5821 u106 106),Z2135,Z2135⟩,⟨(R Z2987 u26 26),Z6586,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z406,Z3875,(R Z7767 u116 116),Z406⟩,⟨Z1452,(R Z5037 u106 106),Z1452,Z1452⟩,⟨Z2342,Z6080,Z2342,Z2342⟩,⟨Z3182,(R Z6705 u116 116),Z3182,Z3182⟩⟩,⟨⟨Z595,Z4173,Z595,Z595⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5322 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6203 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),Z7081,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4470,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5414 u22 22) u86 86),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2775 u22 22),Z6412,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3506,(R (R Z7243 u44 44) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3742,(R Z7666 u92 92),(R (R u68 Z189 68) u72 72)⟩,⟨(R u88 Z1217 88),(R (R Z4852 u72 72) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2210 u44 44),(R Z5846 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3037 63),(R Z6618 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,(R Z3976 u72 72),(R (R Z7809 u44 44) u116 116),Z455⟩,⟨Z1494,(R (R Z5078 u22 22) u86 86),Z1494,Z1494⟩,⟨(R Z2369 u38 38),(R Z6104 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3213,(R (R Z6905 u82 82) u92 92),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4272 u22 22) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1772,(R (R Z5353 u22 22) u86 86),Z1772,Z1772⟩,⟨(R u49 Z2546 49),(R Z6228 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7122,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z754 79),Z4568,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),Z5604,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2823 63),(R Z6462 u92 92),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3578,(R (R Z7283 u44 44) u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7413,(R u65 Z20 65)⟩,⟨(R Z810 u72 72),Z4676,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u104 Z2061 104),Z5728,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6534,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3810,Z7710,(R Z269 u38 38)⟩,⟨(R u90 Z1333 90),(R (R Z4937 u22 22) u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2278,(R Z5935 u44 44),Z2278,Z2278⟩,⟨(R Z3097 u44 44),Z6671,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z507 u106 106),Z4076,(R Z7852 u116 116),(R Z507 u106 106)⟩,⟨Z1542,Z5153,Z1542,Z1542⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6150 u44 44),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3237 63),(R Z6987 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R (R Z4305 u22 22) u86 86),Z704,Z704⟩,⟨Z1821,(R (R Z5376 u22 22) u86 86),Z1821,Z1821⟩,⟨Z2652,(R (R Z6274 u44 44) u83 83),Z2652,Z2652⟩,⟨Z3412,(R Z7163 u44 44),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7586,(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R Z4738 u72 72),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2096,(R Z5771 u106 106),Z2096,Z2096⟩,⟨(R u113 Z2943 113),(R Z6560 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7754 u44 44),(R u15 Z318 15)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4997,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2316,Z6059,Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R Z6691 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4126 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1630 u24 24),Z5186,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2510 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R Z7043 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,Z4368,Z720,Z720⟩,⟨(R Z1892 u38 38),(R (R (R Z5401 u22 22) u86 86) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2731 113),Z6320,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3463,(R Z7216 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3710,(R Z7644 u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1074 u86 86),(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,Z5827,Z2144,Z2144⟩,⟨(R u90 Z2995 90),(R Z6592 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z423 1),Z3879,(R Z7784 u116 116),(R u1 Z423 1)⟩,⟨Z1464,Z5042,Z1464,Z1464⟩,⟨Z2347,Z6086,Z2347,Z2347⟩,⟨Z3195,Z6710,Z3195,Z3195⟩⟩,⟨⟨(R u68 Z606 68),Z4188,(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1726,(R (R Z5326 u22 22) u86 86),Z1726,Z1726⟩,⟨(R u113 Z2533 113),(R Z6212 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7108 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4492,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1955 102),Z5431,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6431 u44 44),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3524,(R Z7251 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3756,(R Z7677 u92 92),(R u1 Z201 1)⟩,⟨Z1248,(R (R Z4876 u72 72) u106 106),Z1248,Z1248⟩,⟨Z2217,(R Z5850 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3051 127),Z6623,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z466,(R (R (R Z3988 u22 22) u72 72) u86 86),Z7817,Z466⟩,⟨Z1499,(R (R Z5083 u22 22) u86 86),Z1499,Z1499⟩,⟨(R u102 Z2376 102),Z6112,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3218,(R (R Z6914 u82 82) u116 116),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4282 u22 22) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R (R Z5358 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R Z6234 u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z7126,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4580,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1975 102),Z5628,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2837 127),(R Z6477 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3585,(R (R Z7287 u82 82) u116 116),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R Z7426 u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2068 102) 104),(R Z5735 u106 106),(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u104 Z2899 104),Z6539,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3817,(R (R Z7724 u44 44) u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R Z4942 u22 22) u86 86),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2288,Z6032,Z2288,Z2288⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6676 u44 44),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4092,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2454,Z6155,Z2454,Z2454⟩,⟨(R u63 Z3242 63),(R Z6996 u44 44),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,(R (R Z4310 u22 22) u86 86),Z708,Z708⟩,⟨(R u104 Z1845 104),(R (R Z5380 u22 22) u86 86),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2664,(R (R Z6282 u83 83) u116 116),Z2664,Z2664⟩,⟨Z3432,(R Z7167 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,Z7604,(R u1 Z45 1)⟩,⟨Z1023,(R Z4747 u72 72),Z1023,Z1023⟩,⟨Z2108,Z5775,Z2108,Z2108⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7758,(R u79 Z343 79)⟩,⟨Z1401,(R Z5014 u106 106),Z1401,Z1401⟩,⟨Z2321,Z6066,Z2321,Z2321⟩,⟨(R u127 Z3154 127),Z6696,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z568,Z4140,Z568,Z568⟩,⟨Z1648,Z5192,Z1648,Z1648⟩,⟨(R u49 Z2518 49),(R Z6190 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),(R Z7049 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4440,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1897,(R (R Z5406 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6335,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3488,(R (R Z7229 u82 82) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R (R Z7649 u92 92) u116 116),(R u65 Z129 65)⟩,⟨Z1142,(R (R (R Z4796 u22 22) u72 72) u86 86),Z1142,Z1142⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨(R u90 Z3006 90),Z6599,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R Z7789 u44 44),(R u65 Z437 65)⟩,⟨Z1478,Z5050,Z1478,Z1478⟩,⟨Z2352,(R Z6091 u116 116),Z2352,Z2352⟩,⟨Z3199,(R Z6889 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4256 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1736,(R (R Z5344 u22 22) u86 86),Z1736,Z1736⟩,⟨(R u113 Z2537 113),(R Z6218 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4512,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1959 102),Z5442,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u102 Z2793 102),(R Z6440 u116 116),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3542,(R Z7255 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3761,(R (R Z7681 u44 44) u92 92),(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),(R (R Z4884 u72 72) u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,Z5860,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6654 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z477,(R Z4012 u72 72),(R Z7836 u44 44),Z477⟩,⟨Z1510,(R (R Z5087 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u102 Z2383 102),Z6127,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3222,(R (R Z6927 u44 44) u83 83),Z3222,Z3222⟩⟩,⟨⟨Z686,(R (R Z4290 u22 22) u86 86),Z686,Z686⟩,⟨Z1791,(R (R Z5362 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u113 Z2575 113),(R (R Z6248 u83 83) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,Z7133,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),Z4632,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),Z5643,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z6488 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3594,(R (R Z7333 u83 83) u92 92),Z3594,Z3594⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35650 ok35650)
