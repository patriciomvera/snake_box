import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s28246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1098989367538319434) (lf 57349)) (node (lf 6510092321) (lf 138551888470140) (lf 6510092321) (lf 6510092321)) (node (lf 13490495621) (lf 819754091852234796) (lf 13490495621) (lf 13490495621)) (node (lf 16846250155) (lf 134148204101727) (lf 16846250155) (lf 16846250155))) (node (node (lf 84122371432583) (lf 3539325) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816082649227) (lf 8265006115321614434320) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583948817) (lf 9298239976024551850036) (lf 7583948817) (lf 7583948817)) (node (lf 16980582645) (lf 1044909887589253128) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161207443) (lf 864780749122306076) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 8855274908481676066840) (lf 12148170917) (lf 12148170917)) (node (lf 50033349713947) (lf 1008926176720978010) (lf 50033349713947) (lf 50033349713947)) (node (lf 70926889558109) (lf 9002812838871671652388) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6107144219) (lf 1116999921649516590) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780468) (lf 9298140883638609985564) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990891) (lf 1044940127917113380) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 7231952432688632627242) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3293523) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 1117012567442522202) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 109964048203820) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194347) (lf 7305649318299359805448) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400971) (lf 878300893047848976) (lf 1400971) (lf 1400971)) (node (lf 11745452175) (lf 9298167898639304491024) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 8043744286519220420662) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 7231889370199221420052) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 13423370280) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 8855364980474223640600) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810525) (lf 8855419057754612645974) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8117459195324550135844) (lf 1056863) (lf 1056863))) (node (node (lf 10478164982626875818004) (lf 1135014320561684532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138001260109995) (lf 109962840096808) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 909832139498405930) (lf 6778560549) (lf 6778560549)) (node (lf 3473689) (lf 8560118010396182773810) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3195235) (lf 13221568645) (lf 13221568645)) (node (lf 25841275035655) (lf 8264825971336519286800) (lf 25841275035655) (lf 25841275035655)) (node (lf 129207314800843) (lf 1080981565829988396) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 6789167505832317108232) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301739535) (lf 878287699444989976) (lf 5301739535) (lf 5301739535)) (node (lf 16107700368) (lf 1008889885857480728) (lf 16107700368) (lf 16107700368)) (node (lf 65426781003847) (lf 1135017069743407162) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130805) (lf 8117459186528457113620) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642899) (lf 102265520603180) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 1080949679992406044) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 860288693024784392) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 1098968476817391652) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 864793393975787578) (lf 270363) (lf 270363)) (node (lf 138551351525532) (lf 1116992771199516712) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911047) (lf 909834883244310596) (lf 16040911047) (lf 16040911047)) (node (lf 3326245) (lf 8117450199120411656248) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 109960826814480) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 900825490670485556) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7453367386077380771848) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 963877532842246168) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1482805) (lf 900818891721572376) (lf 1482805) (lf 1482805)) (node (lf 16711950551) (lf 8855446067257749012544) (lf 16711950551) (lf 16711950551)) (node (lf 8389615707) (lf 7453232293481722200100) (lf 8389615707) (lf 8389615707))) (node (node (lf 84122774184073) (lf 138549404860460) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279119897) (lf 8855301932278463594524) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321697) (lf 882786897200971796) (lf 6510321697) (lf 6510321697)) (node (lf 17249050873) (lf 7453367402570055188518) (lf 17249050873) (lf 17249050873))) (node (node (lf 1269903) (lf 1080971125838446656) (lf 1269903) (lf 1269903)) (node (lf 1441222253865320480) (lf 136352864600104) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 136904835899593) (lf 1004423676739420234) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326259) (lf 7453376426261984362564) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1044956067077619804) (lf 155655)) (node (lf 15100813469) (lf 1008919579315667022) (lf 15100813469) (lf 15100813469)) (node (lf 12027664488512300269574) (lf 963869282075574316) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8389533805) (lf 6567707497755597504520) (lf 8389533805) (lf 8389533805))) (node (node (lf 7379382255801213173892) (lf 3539327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944578863022218) (lf 1008916277358231568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7584096273) (lf 9150422830154240180278) (lf 7584096273) (lf 7584096273)) (node (lf 16712114357) (lf 6567779561946705330196) (lf 16712114357) (lf 16712114357))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622757) (lf 8043645190834743672856) (lf 12416622757) (lf 12416622757)) (node (lf 121510733439179) (lf 1080987069293920352) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227619420) (lf 7748461263454904713252) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361555) (lf 878301994975412276) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120764056) (lf 9298239962830412316700) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1990819) (lf 1098983323445657636) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 7453367404769078444074) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 1117015863829921888) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012103) (lf 1080969471201902636) (lf 15638012103) (lf 15638012103)) (node (lf 16040943823) (lf 8560027915313891016712) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 864780748316999696) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 7084252369413516525592) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810629) (lf 9150566945342316298294) (lf 1810629) (lf 1810629)) (node (lf 16577781943) (lf 801722104780570644) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 123158389325864) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 9298140881439586730008) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 9150666047623862812768) (lf 8389369947) (lf 8389369947)) (node (lf 974943) (lf 8117477209723059650596) (lf 974943) (lf 974943))) (node (node (lf 1279072873855819796) (lf 109964250497078) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 12953542813) (lf 864790088797028392) (lf 12953542813) (lf 12953542813)) (node (lf 16443547813) (lf 945860937054306354) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 882803390747803698) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 702640709660016656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 1135030259721961516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255348851) (lf 8117333079141820743688) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956875) (lf 783715955561054232) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319406406334308386) (lf 810731499300421656) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 14430134423) (lf 9298239979323086733370) (lf 14430134423) (lf 14430134423)) (node (lf 17249018101) (lf 8117513229723985657876) (lf 17249018101) (lf 17249018101))) (node (node (lf 7896026202252887867526) (lf 113260637044780) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 1008892084880769052) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353181) (lf 945860934235734024) (lf 16980353181) (lf 16980353181)) (node (lf 9445859000902036996286) (lf 7305676356389798494246) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221207) (lf 1008908582051905594) (lf 221207) (lf 221207)) (node (lf 532543) (lf 1080966172666970152) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 990899676537126980) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 8560181064089500958776) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241161) (lf 900815592649768976) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 927851486481334324) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 7748524298456525225992) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1187977) (lf 1080971123154092056) (lf 1187977) (lf 1187977)) (node (lf 29140480991253) (lf 9297969744653746339864) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843401) (lf 9298239982621621616704) (lf 1843401) (lf 1843401)) (node (lf 16980599019) (lf 747687705345048612) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416393367) (lf 819750800632234030) (lf 12416393367) (lf 12416393367)) (node (lf 66524279021593) (lf 963880281889751068) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 105013293449236) (lf 942181) (lf 942181)) (node (lf 17249018097) (lf 9002893904764476096550) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564823) (lf 113263120769102) (lf 1564823) (lf 1564823)) (node (lf 17248559289) (lf 1008923970718318632) (lf 17248559289) (lf 17248559289)) (node (lf 1080992019110461640) (lf 990907379560972370) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3506487) (lf 909834884116725828) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 1138821) (lf 1138821)) (node (lf 15100813457) (lf 1135020366734786638) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 837769590141796396) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 8117233999950018412552) (lf 1957999) (lf 1957999))) (node (node (lf 900803498022609028) (lf 117660831105059) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 164933992292394) (lf 8265069165716397735952) (lf 164933992292394) (lf 164933992292394)) (node (lf 50033618214931) (lf 8265006136212335362102) (lf 50033618214931) (lf 50033618214931)) (node (lf 9298276040563618513076) (lf 7453223277486374420500) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29139004497941) (lf 10939105320) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 9298023787849274884120) (lf 12148056213) (lf 12148056213)) (node (lf 138003407855819) (lf 1135039060915486832) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599029) (lf 9002839860469435924516) (lf 16980599029) (lf 16980599029))) (node (node (lf 12550627475) (lf 109964250480692) (lf 12550627475) (lf 12550627475)) (node (lf 11585104751532957843482) (lf 105557411594280) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 882810541465698342) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 9002893906963499352106) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 1117024662070427760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495625) (lf 119860189937708) (lf 13490495625) (lf 13490495625)) (node (lf 16040714415) (lf 6789149491433807593480) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771571773572) (lf 963859940119330832) (lf 85771571773572) (lf 85771571773572)) (node (lf 16174817455) (lf 9150287705672744402968) (lf 16174817455) (lf 16174817455)) (node (lf 1613973) (lf 9150666024534118629430) (lf 1613973) (lf 1613973)) (node (lf 66528440393833) (lf 7453313349478921994260) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 136352529055784) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418983) (lf 9150666008041444212760) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510321693) (lf 105015709261880) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 8117513238520078680100) (lf 2105595) (lf 2105595))) (node (node (lf 14832345243) (lf 981891933365026870) (lf 14832345243) (lf 14832345243)) (node (lf 16980074653) (lf 1008905279020367912) (lf 16980074653) (lf 16980074653)) (node (lf 7449944167) (lf 882810542673657912) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9002920932959310135346) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 864770297587630096) (lf 127005875364007) (lf 127005875364007)) (node (lf 893003) (lf 6715425586424339398702) (lf 893003) (lf 893003)) (node (lf 7718199347) (lf 801715507710803976) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 819744752580083736) (lf 11745222795) (lf 11745222795)) (node (lf 102816619602099) (lf 109961363685400) (lf 102816619602099) (lf 102816619602099)) (node (lf 118211661586583) (lf 1080973874617516096) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018089) (lf 1044916484659019796) (lf 17249018089) (lf 17249018089))) (node (node (lf 18143619751945) (lf 119859854393388) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772715033) (lf 8264961085922410414108) (lf 31339772715033) (lf 31339772715033)) (node (lf 778331) (lf 105012488142856) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 801732000385220646) (lf 8658067553) (lf 8658067553))) (node (node (lf 778263) (lf 1135014320964337722) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 1080969471201902632) (lf 1581247) (lf 1581247)) (node (lf 66528037642281) (lf 107759388057668) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457325) (lf 909828287046959160) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 22541666164743) (lf 22541666164743)) (node (lf 57728185999369) (lf 8264952072126085890064) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998050958) (lf 1117002670831239220) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724918087124272316468) (lf 8117477194329896861704) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 89620667007004) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864357) (lf 7600878297068635340824) (lf 64325255864357) (lf 64325255864357)) (node (lf 1646745) (lf 1008919579651211342) (lf 1646745) (lf 1646745)) (node (lf 16846315707) (lf 7453250307880231714852) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416393365) (lf 927837191689322542) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 1117002669220626460) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 860285396368900132) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 909818391442309158) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214830097) (lf 123158725419104) (lf 2214830097) (lf 2214830097)) (node (lf 614467) (lf 1117015860944044072) (lf 614467) (lf 614467)) (node (lf 1925227) (lf 115455969452114) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 909835983628353606) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 1008906378532012076) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 6272631650169745866760) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 89619861667856) (lf 2885902347) (lf 2885902347)) (node (lf 61026049777679) (lf 8265105194513416765456) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 1008916279908368438) (lf 14698602707) (lf 14698602707)) (node (lf 8121147479) (lf 6789149498030877360148) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 100066497314856) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002839869819446395028) (lf 1080973871933161496) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191345281055680184474) (lf 9298167932724164952142) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980549853) (lf 8117450188125295378468) (lf 16980549853) (lf 16980549853))) (node (node (lf 14698373275) (lf 981891933230809140) (lf 14698373275) (lf 14698373275)) (node (lf 12550758555) (lf 123151745122344) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 1044940128051331110) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 8560199070791429079082) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682161262724) (lf 5756068777307456864272) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663051) (lf 138551887888428) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 8117315064743311228936) (lf 7584194665) (lf 7584194665))) (node (node (lf 10470113412) (lf 1008913528579162128) (lf 10470113412) (lf 10470113412)) (node (lf 16107700398) (lf 819738698689347608) (lf 16107700398) (lf 16107700398)) (node (lf 16443482261) (lf 9150449853951027707962) (lf 16443482261) (lf 16443482261)) (node (lf 13872496543863466164280) (lf 828743702544842772) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893319) (lf 98966985670700) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 864776894657396764) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218715) (lf 860268901815189512) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056439) (lf 990882085223497764) (lf 2056439) (lf 2056439))) (node (node (lf 1319069) (lf 1080971125167358006) (lf 1319069) (lf 1319069)) (node (lf 16980025501) (lf 109963377033256) (lf 16980025501) (lf 16980025501)) (node (lf 16040927463) (lf 101162318291000) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 9003056040948131495986) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 9597689991) (lf 9597689991)) (node (lf 1035923583015338118) (lf 1080943082922639376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 761925) (lf 6863008549512073887796) (lf 761925) (lf 761925)) (node (lf 16577880275) (lf 7453313342881852227592) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892968591) (lf 109964250251288) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273753084066) (lf 1116976278525018136) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1761481) (lf 8855365002464456196160) (lf 1761481) (lf 1761481)) (node (lf 9445854497302812360888) (lf 6567788577942053109796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 131952334995500) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542169) (lf 900822190524940316) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827035) (lf 860278798225293332) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 8117396146029278461990) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319063) (lf 927848738507571264) (lf 1319063) (lf 1319063)) (node (lf 1581121) (lf 117661166649384) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 990900776048754758) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 990893080339775544) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 8855274904083629555728) (lf 32438747504683) (lf 32438747504683)) (node (lf 925775) (lf 9150512901047276126260) (lf 925775) (lf 925775)) (node (lf 136905641320629) (lf 945830695786921992) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 878300893853155356) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741415444) (lf 9150404799263056248856) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16711753881) (lf 981902379933450326) (lf 16711753881) (lf 16711753881)) (node (lf 9298289549712696230074) (lf 6789203550022498926628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789122479188201341064) (lf 1008913530592428078) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184565) (lf 9150512887853136592924) (lf 136902151184565) (lf 136902151184565)) (node (lf 1925351) (lf 909832139095752740) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 1098969576329019430) (lf 3187075) (lf 3187075))) (node (node (lf 4362346521) (lf 131954818023491) (lf 4362346521) (lf 4362346521)) (node (lf 1663171) (lf 1135043453861691432) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 1098999263142862940) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 8117513259410799607882) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 990907373990936658) (lf 155653)) (node (lf 10805813401) (lf 963883580894396494) (lf 10805813401) (lf 10805813401)) (node (lf 1026930679425286276) (lf 864790088797028396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 6051198663690790535176) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432581) (lf 3359103) (lf 84122371432581) (lf 84122371432581)) (node (lf 837765199679471754) (lf 9150449830861283524624) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 925793) (lf 9298276004821570879540) (lf 925793) (lf 925793)) (node (lf 139104933028021) (lf 1098953083654602760) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 109964250284060) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 9150422813661565763608) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608357357961290) (lf 1080983770759037018) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 7231952429390097743908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107127827) (lf 1135002774548742190) (lf 6107127827) (lf 6107127827)) (node (lf 9150449853405433594008) (lf 8855446047466539712540) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1925315) (lf 90167201751076) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 8117396148228301717546) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3342675) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 1135026965952036954) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 963875879145439276) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 7453223270889304653832) (lf 16175194343) (lf 16175194343))) (node (node (lf 1663115) (lf 819744752043212816) (lf 1663115) (lf 1663115)) (node (lf 16040452267) (lf 9150666003643397701648) (lf 16040452267) (lf 16040452267)) (node (lf 1810643) (lf 8265105215404137693238) (lf 1810643) (lf 1810643)) (node (lf 16712130743) (lf 8117333085738890510356) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 113260637044776) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407757334) (lf 9150512885654113337368) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321755) (lf 8855446079352376918102) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 8560181053094384680996) (lf 1007735) (lf 1007735))) (node (node (lf 10478164982626875818004) (lf 837769597188259894) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 138001260109979) (lf 1008901980485435432) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 945860936517435434) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 828760195219259442) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1220741) (lf 3260771) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 8855121781696298680336) (lf 56628003282983) (lf 56628003282983)) (node (lf 1053962173398212802) (lf 1080983764853276716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952553) (lf 7231889363602151653384) (lf 17248952553) (lf 17248952553))) (node (node (lf 5301723147) (lf 107212584583192) (lf 5301723147) (lf 5301723147)) (node (lf 1466419) (lf 1080947480969150488) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 8855364999165921312826) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130793) (lf 891794097328144404) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 105564055535660) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 1134992876326158364) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386013) (lf 882810539452432392) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 6567806593440074252326) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 109964250529850) (lf 270359) (lf 270359)) (node (lf 138550948823196) (lf 1135007169977434152) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040911015) (lf 1004413780731969604) (lf 16040911015) (lf 16040911015)) (node (lf 3162407) (lf 8560172056890246201400) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 927820693310373904) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214727) (lf 8265006135112823734324) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187983) (lf 981891931351760920) (lf 1187983) (lf 1187983)) (node (lf 31339638579237) (lf 8264952076524132401176) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711868617) (lf 9150593972437638709312) (lf 16711868617) (lf 16711868617)) (node (lf 8389615675) (lf 7748380198661611896868) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715094462613) (lf 138551552344108) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953443865) (lf 9150449837458353291292) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695200) (lf 990873288056496148) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 7748515307749944885286) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564827) (lf 1116998271643877440) (lf 1564827) (lf 1564827)) (node (lf 1581241) (lf 138551887888424) (lf 1581241) (lf 1581241)) (node (lf 136905372803273) (lf 1044946171204460618) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 891820485607211076) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286739) (lf 3342661) (lf 1098999263142969436) (lf 286739)) (node (lf 10805780625) (lf 1080977171206242382) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 1008905279020367916) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 900799099506311300) (lf 107212852977692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695749628042) (lf 1080973871396290576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890732048) (lf 900825490804703286) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 16980549861) (lf 6789140490831622602772) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 12416622741) (lf 8265006119719660945432) (lf 12416622741) (lf 12416622741)) (node (lf 138003542139083) (lf 1117015866312949856) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227553884) (lf 8117396144929766834212) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361547) (lf 837768497676632116) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 95660598984744) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 860280998456541222) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 8117450191423830261802) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 1117015865977405536) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13490512009) (lf 1116998268757737516) (lf 13490512009) (lf 13490512009)) (node (lf 16040943791) (lf 738665112927502344) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 878307490117713936) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 900805697581842456) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007261) (lf 9298140897932261146678) (lf 2007261) (lf 2007261)) (node (lf 16577650871) (lf 9002812830075578630164) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 131952334995496) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 8855446045267516456984) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 9298240000213807661152) (lf 6241869853) (lf 6241869853)) (node (lf 974911) (lf 8560199067492894195748) (lf 974911) (lf 974911))) (node (node (lf 10537361557) (lf 927841589735833654) (lf 10537361557) (lf 10537361557)) (node (lf 16980123835) (lf 109963242799144) (lf 16980123835) (lf 16980123835)) (node (lf 15369543845) (lf 990896933328093234) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 9002893911361545863218) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 8264843985735028801552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058124478159274122) (lf 1117024657037197356) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 8560054936911655288840) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731956871) (lf 878297595049787416) (lf 9731956871) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 819738698689380376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 927851487286640704) (lf 16577650887) (lf 16577650887)) (node (lf 16712114409) (lf 945837292856688660) (lf 16712114409) (lf 16712114409))) (node (node (lf 1253401) (lf 117658683621420) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 1080949679992438812) (lf 35737953558569) (lf 35737953558569)) (node (lf 1135030266232520860) (lf 990866691188293640) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105473) (lf 8560054953404329705510) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 1080966176089964602) (lf 221199) (lf 221199)) (node (lf 516155) (lf 109964048203816) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1044942878508122180) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 891813888537444408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7305658333200028598407) (lf 3473785) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 8855220860888101011472) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717199) (lf 981894682009878580) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727597867109) (lf 8117459179931387346952) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1319057) (lf 1116999920173121560) (lf 1319057) (lf 1319057)) (node (lf 64324987412517) (lf 6863008534118911098904) (lf 64324987412517) (lf 64324987412517)) (node (lf 2040033) (lf 9298276011418640646208) (lf 2040033) (lf 2040033)) (node (lf 16980599003) (lf 9002758795676143108132) (lf 16980599003) (lf 16980599003))) (node (node (lf 88520954912905) (lf 837765199141748782) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 981894680399265820) (lf 106115288719541) (lf 106115288719541)) (node (lf 942183) (lf 81371108990996) (lf 942183) (lf 942183)) (node (lf 17249018081) (lf 8560181054193896308774) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826967) (lf 113263121031246) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 1008926169741606952) (lf 1597507) (lf 1597507)) (node (lf 1117020816129425608) (lf 990907373118521426) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522871) (lf 990899677409542212) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 1135020368882270286) (lf 15101075617) (lf 15101075617)) (node (lf 113812943986823) (lf 864791188308672556) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584211051) (lf 666607518889443336) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 119859854393379) (lf 1138699) (lf 1138699)) (node (lf 164933992292388) (lf 8855364976076177129488) (lf 164933992292388) (lf 164933992292388)) (node (lf 12470512453668972421186) (lf 8855301946572114755638) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 8117306064141126238228) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029701) (lf 13086588968) (lf 29138736029701) (lf 29138736029701)) (node (lf 16443154597) (lf 927851484602286104) (lf 16443154597) (lf 16443154597)) (node (lf 120410684874907) (lf 1135043458961997944) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599005) (lf 7305793448880598712356) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 927840490224205876) (lf 14698111123) (lf 14698111123)) (node (lf 12550824107) (lf 13422133288) (lf 12550824107) (lf 12550824107)) (node (lf 7047258181) (lf 909832139229970470) (lf 7047258181) (lf 7047258181)) (node (lf 3195157) (lf 7453376411968333201450) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 98967120789636) (lf 1135039058432458864) (lf 98967120789636) (lf 98967120789636)) (node (lf 128106595131529) (lf 123158724870188) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855513644349823500462) (lf 7231871349203642138632) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571773572) (lf 963877532305375248) (lf 85771571773572) (lf 85771571773572)) (node (lf 16174669969) (lf 9297861658262689251352) (lf 16174669969) (lf 16174669969)) (node (lf 2007189) (lf 9298276005921082507318) (lf 2007189) (lf 2007189)) (node (lf 66528306077753) (lf 7748461254658811691028) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 138549404860456) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418967) (lf 9298239960631389061144) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057693) (lf 107764958093380) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 8560235096289913225252) (lf 2105591) (lf 2105591))) (node (node (lf 14832345243) (lf 1008906383028650038) (lf 14832345243) (lf 14832345243)) (node (lf 12953493661) (lf 1080962874132037672) (lf 12953493661) (lf 12953493661)) (node (lf 7047274567) (lf 945860937456959544) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 945853785531105330) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 127005875298439) (lf 109960826781712) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241738821) (lf 900825490267832366) (lf 6241738821) (lf 6241738821)) (node (lf 16577896691) (lf 9002812823478508863496) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 878301993096364056) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 981868287690637336) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 1117002671636545600) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956185273) (lf 9003056024455457079316) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188949) (lf 123156241842220) (lf 31338296188949) (lf 31338296188949)) (node (lf 66524279136297) (lf 8855256896282189807644) (lf 66524279136297) (lf 66524279136297)) (node (lf 778327) (lf 74774039224328) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 9002812839971183280166) (lf 8658067521) (lf 8658067521))) (node (node (lf 516111) (lf 109964049014848) (lf 516111) (lf 516111)) (node (lf 1564859) (lf 1116998268757737512) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 122608700719172) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359023) (lf 8560235107285029503032) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940896786378440740) (lf 8855247882485865283600) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998018190) (lf 1135017069340753972) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781798452) (lf 8560199052099731406856) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 107212853051420) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 8043600154838469885976) (lf 64325255864341) (lf 64325255864341)) (node (lf 2039961) (lf 1080977173689270350) (lf 2039961) (lf 2039961)) (node (lf 16846250203) (lf 8117333094534983532580) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780617) (lf 963865988708352046) (lf 10805780617) (lf 10805780617)) (node (lf 136902151184567) (lf 1135017067730141212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990885) (lf 860288694903832612) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 8560280133385698639910) (lf 17248821441) (lf 17248821441))) (node (node (lf 4362346525) (lf 123158725681248) (lf 4362346525) (lf 4362346525)) (node (lf 680003) (lf 1135030259721961512) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1044956066809110620) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 990900776921169990) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 1117010368419266646) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 1116992771199516716) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960527) (lf 6567779555349635563528) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033517067) (lf 89619861700624) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 8855401004873196158992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430134419) (lf 1080973873946427446) (lf 14430134419) (lf 14430134419)) (node (lf 8121147447) (lf 7231871355800711905300) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931263069331460) (lf 107214597963816) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1499191) (lf 1117002668952191000) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 9150666037728258162766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 8560172045895129923620) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8043618171440365453450) (lf 1008905283517022260) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16845856939) (lf 131948911886376) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 105014501408806) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 909820590465564714) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122437) (lf 3514795) (lf 1122437) (lf 1122437)) (node (lf 1026919682161262724) (lf 684626310882066448) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6107553867) (lf 1008919572671741996) (lf 6107553867) (lf 6107553867)) (node (lf 8657969261) (lf 8560036922513145774088) (lf 8657969261) (lf 8657969261))) (node (node (lf 10470162564) (lf 1116982327450206224) (lf 10470162564) (lf 10470162564)) (node (lf 16107552912) (lf 864774695634141208) (lf 16107552912) (lf 16107552912)) (node (lf 16443285653) (lf 981894682412531770) (lf 16443285653) (lf 16443285653)) (node (lf 13872528070710259417144) (lf 7453367392674450538516) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282175639) (lf 107214463729708) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 109961632088092) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709890977949) (lf 860277697908342792) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056431) (lf 9003001990056021557284) (lf 2056431) (lf 2056431))) (node (node (lf 1286293) (lf 1116992774085738550) (lf 1286293) (lf 1286293)) (node (lf 105565599989916) (lf 927841584031383592) (lf 105565599989916) (lf 105565599989916)) (node (lf 16577798375) (lf 1098983324787834936) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 1098976173398786098) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 1116971880478474256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 892997) (lf 7084369478396991160372) (lf 892997) (lf 892997)) (node (lf 16577880243) (lf 8560117987306438590472) (lf 16577880243) (lf 16577880243))) (node (node (lf 7600842263877932630150) (lf 927831143637172248) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929043885775664726162) (lf 1134990677302935576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2040023) (lf 8265105220901695832128) (lf 2040023) (lf 2040023)) (node (lf 2056315) (lf 6789149506826970382372) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 131948912074796) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524816023605) (lf 9150422815860589019164) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827031) (lf 860285395295158292) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 8560118003799113007142) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319055) (lf 981890282822516800) (lf 1319055) (lf 1319055)) (node (lf 1441187619047669792) (lf 119860189937704) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 132506789404873) (lf 1044943972181205062) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195187) (lf 1044936275868319800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 25841543503883) (lf 9297996761853464100880) (lf 25841543503883) (lf 25841543503883)) (node (lf 647185) (lf 8855446060660679245876) (lf 647185) (lf 647185)) (node (lf 16980549875) (lf 8560280116893024223240) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 819744752848519196) (lf 10403094675) (lf 10403094675)) (node (lf 12416622771) (lf 9297978751853001097240) (lf 12416622771) (lf 12416622771)) (node (lf 1117015867253129368) (lf 1008923977697722454) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2072701) (lf 7453286336677250744356) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1080959579020197934) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 8265105201110486532124) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990887) (lf 945860936114782244) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 7231925411090868355114) (lf 3195139) (lf 3195139))) (node (node (lf 6509830169) (lf 131954818703472) (lf 6509830169) (lf 6509830169)) (node (lf 1728707) (lf 819750793317302316) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 127550597431391) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 8560280153176907939914) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 1044950569519480914) (lf 286725)) (node (lf 10805813393) (lf 963883583041880142) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 109963242799148) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 6124985639985762959368) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944579064422562) (lf 927851484065415184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 794641) (lf 7084387493895012302902) (lf 794641) (lf 794641)) (node (lf 16712114405) (lf 6125057704176870785044) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161240211) (lf 927848736091652124) (lf 14161240211) (lf 14161240211)) (node (lf 16443154611) (lf 900825488791437336) (lf 16443154611) (lf 16443154611)) (node (lf 104576584825608357357961242) (lf 1117012567778066522) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 7305739405685070168100) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3959644171) (lf 1135014320159031342) (lf 3959644171) (lf 3959644171)) (node (lf 1116994424628740248) (lf 9150593952646429409308) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925283) (lf 105014367191076) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 8560118005998136262698) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 1080987066810892384) (lf 1466531) (lf 1466531)) (node (lf 128106595147973) (lf 981890277923356716) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194319) (lf 7748371176069194350600) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 878301992559493136) (lf 11476787339) (lf 11476787339)) (node (lf 11745419407) (lf 9298239956233342550032) (lf 11745419407) (lf 11745419407)) (node (lf 1728709) (lf 8265123229802647207990) (lf 1728709) (lf 1728709)) (node (lf 16577880279) (lf 6789203541226405904404) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876933) (lf 119859854393384) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 8265105198911463276568) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057755) (lf 9150593984532266614870) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 891802893421166628) (lf 1007727) (lf 1007727))) (node (node (lf 1279072873855819802) (lf 864791194952532022) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 9224227823600260169882) (lf 1080959575597105192) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241477) (lf 1098983323848310826) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 9002839868166017318962) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1351813) (lf 3309923) (lf 1351813) (lf 1351813)) (node (lf 30239724199943) (lf 9150269686876188377104) (lf 30239724199943) (lf 30239724199943)) (node (lf 981897982089117834) (lf 1080987063388209196) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663541480) (lf 7305676339897124077576) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5301723143) (lf 89620398571544) (lf 5301723143) (lf 5301723143)) (node (lf 32439284441139) (lf 1116976278524985368) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104422856248573974) (lf 9150566947541339553850) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775456441) (lf 8117477200926966628372) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 13423108140) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813353) (lf 819740897712635932) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101304989) (lf 882780300131205128) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 6789167522324991524902) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 927843788759089210) (lf 270351) (lf 270351)) (node (lf 138551351476380) (lf 109963645501480) (lf 138551351476380) (lf 138551351476380)) (node (lf 16577781959) (lf 945863686705791044) (lf 16577781959) (lf 16577781959)) (node (lf 3211559) (lf 882806689282687032) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174537) (lf 1008885487811002384) (lf 31338833174537) (lf 31338833174537)) (node (lf 5302214671) (lf 8855301945472603127860) (lf 5302214671) (lf 5302214671)) (node (lf 2007157) (lf 882780301003620360) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 1008895936929988632) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 8855247886883911794712) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430052505) (lf 9298167925027583557696) (lf 14430052505) (lf 14430052505)) (node (lf 8255135803) (lf 8117315080136474017828) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893333) (lf 810743601377476654) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023593) (lf 9298023790048298139676) (lf 66524816023593) (lf 66524816023593)) (node (lf 1153045214564941984) (lf 990896931314827284) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 8560172046994641551398) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826971) (lf 1116999922857476160) (lf 1826971) (lf 1826971)) (node (lf 1581217) (lf 1008919572671741992) (lf 1581217) (lf 1581217)) (node (lf 9150666052579048063176) (lf 111057922941002) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 8117477227315245695044) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 1099005860212736104) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1117005968225271886) (lf 12953329817) (lf 12953329817)) (node (lf 12027736550504384708614) (lf 1080962874132037676) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584194605) (lf 7231790284410349322248) (lf 7584194605) (lf 7584194605))) (node (node (lf 900803497552822404) (lf 107214597963811) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403964965) (lf 1117002668415320080) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 7600923349557583544374) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7231862348601457147924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496403) (lf 1116999920441557020) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443187381) (lf 8855301930079440338968) (lf 16443187381) (lf 16443187381)) (node (lf 121510733373595) (lf 1135030264822464608) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050675347548) (lf 8560118002699601379364) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550643867) (lf 864790095440904244) (lf 12550643867) (lf 12550643867)) (node (lf 32439015923739) (lf 98959536521256) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 860285396503117862) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 8560172049193664806954) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 1135012667535654956) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911055) (lf 9002749773083725561864) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537279627) (lf 109962102702096) (lf 10537279627) (lf 10537279627)) (node (lf 8781505959233624260750) (lf 8264843990133075312664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810581) (lf 8855446061760190873654) (lf 1810581) (lf 1810581)) (node (lf 9150697582724241866934) (lf 7231952420594004721684) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 131954482479144) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 9150593950447406153752) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725718605853) (lf 9298276037806919712880) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 909817291930681380) (lf 909407) (lf 909407))) (node (node (lf 10537361557) (lf 963877534855512118) (lf 10537361557) (lf 10537361557)) (node (lf 12550840477) (lf 963869282075574312) (lf 12550840477) (lf 12550840477)) (node (lf 1099005867796758692) (lf 105015306715186) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490077) (lf 9002902918560800620594) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3309929) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8855139796094808195088) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 614469) (lf 1135039055815114796) (lf 614469) (lf 614469)) (node (lf 7852679219) (lf 9002776794681489833992) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745239183) (lf 810737553325326360) (lf 11745239183) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 837753097467297816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430036119) (lf 981894682815184960) (lf 14430036119) (lf 14430036119)) (node (lf 136905641238713) (lf 990873289130475540) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 117660831105068) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 900815593455075356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1044940126038065160) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 9002776811174164250662) (lf 8658067577) (lf 8658067577))) (node (node (lf 516123) (lf 1116999922454822970) (lf 516123) (lf 516123)) (node (lf 516151) (lf 927847081589604392) (lf 516151) (lf 516151)) (node (lf 66528037642343) (lf 1044942872669577284) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375405) (lf 8117477220718175928376) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 900818891184701456) (lf 57728185999397) (lf 57728185999397)) (node (lf 1071978770998051014) (lf 1008916279774150708) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 891787500258377736) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 1204243) (lf 1204243)) (node (lf 64324987412501) (lf 7084369463003828371480) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843353) (lf 963883583377424462) (lf 1843353) (lf 1843353)) (node (lf 16980598971) (lf 6789167521225479897124) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780629) (lf 864786796906020910) (lf 10805780629) (lf 10805780629)) (node (lf 101717107974297) (lf 1008916278163537948) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 1098983322371915796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018049) (lf 891803992932794406) (lf 17249018049) (lf 17249018049))) (node (node (lf 8191210140627507527822) (lf 117661167542358) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 1135026961187029032) (lf 565315) (lf 565315)) (node (lf 1117024664621465800) (lf 1044950575089516626) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3359035) (lf 1044942872938086468) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 8265006124671490523280) (lf 981902379597906006) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023109831) (lf 109963377033260) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 9002677715489687502856) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885804043) (lf 138551552344099) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 9150512881256066826256) (lf 1433647) (lf 1433647)) (node (lf 12470512451469747699730) (lf 9150449851752004452406) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147507) (lf 8560027921910960783380) (lf 8121147507) (lf 8121147507))) (node (node (lf 10182836931263069331474) (lf 95668450738216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 16443154581) (lf 981894680130830360) (lf 16443154581) (lf 16443154581)) (node (lf 138003407790235) (lf 8855446074954330406990) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249050869) (lf 7453367401470543560740) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550627467) (lf 927848737702264884) (lf 12550627467) (lf 12550627467)) (node (lf 12550824091) (lf 113254932512808) (lf 12550824091) (lf 12550824091)) (node (lf 7047258149) (lf 945860936248999974) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 8117459198623085019178) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 125356406513826) (lf 1135039060579942512) (lf 125356406513826) (lf 125356406513826)) (node (lf 15638012041) (lf 131954818023468) (lf 15638012041) (lf 15638012041)) (node (lf 1974385) (lf 7453232278088559411208) (lf 1974385) (lf 1974385))) (node (node (lf 9664807044) (lf 1008885487810928656) (lf 9664807044) (lf 9664807044)) (node (lf 16174817425) (lf 83565836828696) (lf 16174817425) (lf 16174817425)) (node (lf 16443482309) (lf 8265006138411358617658) (lf 16443482309) (lf 16443482309)) (node (lf 113643749955258445950943288) (lf 8117396136133673811988) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 138551552344104) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 9298275989428408090648) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389369885) (lf 127556167467103) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 945846088949710884) (lf 2105583) (lf 2105583))) (node (node (lf 10805813397) (lf 1008913531129298998) (lf 10805813397) (lf 10805813397)) (node (lf 16980123829) (lf 837769590141796392) (lf 16980123829) (lf 16980123829)) (node (lf 7047274535) (lf 990896933730746424) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 9003001997752602951730) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 927820693310341136) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315480645) (lf 1008916279371497518) (lf 7315480645) (lf 7315480645)) (node (lf 16846332147) (lf 7231952413996934955016) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 837759151089598488) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 1008889885857513496) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 1135017070146060352) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018041) (lf 1098959680724369428) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759285257) (lf 123158389325868) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1098983321566609416) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 7231952430489609371686) (lf 8658034801) (lf 8658034801))) (node (node (lf 86441664369572614215221262) (lf 109964250579008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 1135012667535654952) (lf 1564855) (lf 1564855)) (node (lf 13282160193960349040680) (lf 1098986074036666436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 945857084065988664) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940896786378440712) (lf 9150395787665754980368) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092016033906830) (lf 8265069185507607035956) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028083) (lf 909801898767892488) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422740499) (lf 783715955829489692) (lf 3422740499) (lf 3422740499)) (node (lf 64324987297813) (lf 8264961083723387158552) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950537) (lf 1117005970708299854) (lf 16711950537) (lf 16711950537)) (node (lf 16846250171) (lf 8560054952304818077732) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458905) (lf 981880387217866798) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 8265069172313467502620) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876163) (lf 882810541331480612) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 990883184735125542) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 6509830173) (lf 131954818023459) (lf 6509830173) (lf 6509830173)) (node (lf 1614019) (lf 1117024657037197352) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 120953527591004) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 1044943972449714246) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 1135007169977434156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960495) (lf 6789140484234552836104) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171595) (lf 783715955024183312) (lf 1171595) (lf 1171595)) (node (lf 11142328850567594819598) (lf 8855446040869469945872) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309248211) (lf 1117002670965456950) (lf 16309248211) (lf 16309248211)) (node (lf 7986896983) (lf 747678909252026388) (lf 7986896983) (lf 7986896983))) (node (node (lf 99516071190675) (lf 105564055535656) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796967) (lf 1135017067461705752) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 9298239990318203011150) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 882795694166409252) (lf 1056891) (lf 1056891))) (node (node (lf 1286173) (lf 1008913530995081268) (lf 1286173) (lf 1286173)) (node (lf 16845856923) (lf 136347495268392) (lf 16845856923) (lf 16845856923)) (node (lf 7852564549) (lf 1098983323579875366) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 990885383758381098) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 1368103) (lf 7084234350616960499728) (lf 1368103) (lf 1368103)) (node (lf 7181393995) (lf 1080977167783411756) (lf 7181393995) (lf 7181393995)) (node (lf 8657969257) (lf 747672312182259720) (lf 8657969257) (lf 8657969257))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1171471) (lf 1171471)) (node (lf 131954281660560) (lf 109961363652632) (lf 131954281660560) (lf 131954281660560)) (node (lf 1098999269451923604) (lf 1008916280176803898) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13872528070710125199416) (lf 882786898073387028) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429659287) (lf 100066497314860) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 981870486713860124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353243) (lf 860278797419986952) (lf 16980353243) (lf 16980353243)) (node (lf 2056415) (lf 1044925280752042020) (lf 2056415) (lf 2056415))) (node (node (lf 14832345237) (lf 1135007172595253302) (lf 14832345237) (lf 14832345237)) (node (lf 138551351525556) (lf 1008906378532012072) (lf 138551351525556) (lf 138551351525556)) (node (lf 15638257863) (lf 891820484734795844) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 7305793459875714990136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1134986279256391696) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 893021) (lf 900819993112264756) (lf 893021) (lf 893021)) (node (lf 16846315731) (lf 828737105475076104) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 927848735823216664) (lf 1187857) (lf 1187857)) (node (lf 8929061900174174208146) (lf 6715425574329711493144) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1761433) (lf 8855419045659984740416) (lf 1761433) (lf 1761433)) (node (lf 8389615731) (lf 7231871364596804927524) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598984) (lf 136350381572140) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339638497305) (lf 900825489059872796) (lf 31339638497305) (lf 31339638497305)) (node (lf 1827023) (lf 860288693830090772) (lf 1827023) (lf 1827023)) (node (lf 8657969217) (lf 828753598149492774) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564833) (lf 1008911880586788928) (lf 1564833) (lf 1564833)) (node (lf 1441222253865320504) (lf 123158724870184) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 136905372803301) (lf 108858899685446) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 9003056044246666379320) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098951421958) (lf 3473789) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 58827026571307) (lf 900825488254566416) (lf 58827026571307) (lf 58827026571307)) (node (lf 7584096335) (lf 9150593965840568942644) (lf 7584096335) (lf 7584096335)) (node (lf 139104664576181) (lf 990866692060708872) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013707411) (lf 878301993364799516) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 7084387477402337886232) (lf 101716973740197) (lf 101716973740197)) (node (lf 1794139) (lf 1080981571735781462) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 8560090981101837107236) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378259) (lf 1080971124630487086) (lf 1946378259) (lf 1946378259)) (node (lf 136902151184537) (lf 8265123215508996046876) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892547) (lf 990896932388569124) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 801734199408476202) (lf 3219847) (lf 3219847))) (node (node (lf 4362346513) (lf 136352865214584) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259480481796) (lf 109962840096812) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 1099005865245966440) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 990902975944425546) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 1098993765584830546) (lf 548869)) (node (lf 12953329821) (lf 1008919577168183374) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511682) (lf 927840484519739436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 68726792478765) (lf 6272559592575707807752) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 981894679593959440) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925713) (lf 8855274924974350483510) (lf 925713) (lf 925713)) (node (lf 136905641205941) (lf 6272631656766815633428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 7600923333064909127704) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357895706) (lf 1135026966287581274) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020102025499227619436) (lf 7453313358275015016484) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107389979) (lf 819754099167117364) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120780440) (lf 9298167905236374257692) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990851) (lf 90167202013220) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 7305793452179133595690) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 1080987068958376032) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 1008911876090232876) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 8117306057544056471560) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 6715317487938654404632) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 8855419040162426601526) (lf 2007251) (lf 2007251)) (node (lf 16577880247) (lf 8560090972305744085012) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147957909) (lf 123156241842216) (lf 12147957909) (lf 12147957909)) (node (lf 101717107957911) (lf 8265123213309972791320) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555816989) (lf 9298167939321234718810) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 9002902910864219226148) (lf 974959) (lf 974959))) (node (node (lf 1279072873654468628) (lf 109963377926198) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953542837) (lf 819754091852234792) (lf 12953542837) (lf 12953542837)) (node (lf 15638241445) (lf 882810542271004722) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 7453367409167124955186) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3342691) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 702640709391581200) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053955576127045770) (lf 1117015860944044076) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 7453250292487068925960) (lf 1990771) (lf 1990771))) (node (node (lf 5301985295) (lf 107212584615960) (lf 5301985295) (lf 5301985295)) (node (lf 92484965266054652776169490) (lf 1134990677302902808) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14430134471) (lf 9298167921729048674362) (lf 14430134471) (lf 14430134471)) (node (lf 141303956283625) (lf 909808495837659156) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 13423370284) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 109961632120860) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103322218653) (lf 891787499385962504) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 7231889380094826070054) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 981891933633462330) (lf 778273) (lf 778273)) (node (lf 1564735) (lf 1008908577555300392) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 945863680263340100) (lf 16577781927) (lf 16577781927)) (node (lf 3309863) (lf 8117459206319666413624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999399) (lf 1080943082922672144) (lf 57728185999399) (lf 57728185999399)) (node (lf 7449731143) (lf 9150449850652492824628) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867123) (lf 9002893888271801679880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10805715081) (lf 1008913529116033048) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864371) (lf 9150395792063801491480) (lf 64325255864371) (lf 64325255864371)) (node (lf 16711868569) (lf 9150666030031676768320) (lf 16711868569) (lf 16711868569)) (node (lf 16980599027) (lf 8560036937906308562980) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893321) (lf 878300895061114926) (lf 10268893321) (lf 10268893321)) (node (lf 66524816023577) (lf 927851484870721564) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 990873288258060308) (lf 843877) (lf 843877)) (node (lf 17249050817) (lf 882796793678037030) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237135) (lf 1135012670153392192) (lf 1237135) (lf 1237135)) (node (lf 2105537) (lf 1080977167783411752) (lf 2105537) (lf 2105537)) (node (lf 1117024664621465828) (lf 122609103372362) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 8560199085085080240196) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 1117005970372755534) (lf 12953329809) (lf 12953329809)) (node (lf 118211393167559) (lf 1135006070465789996) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389500973) (lf 7453151213295266594824) (lf 8389500973) (lf 8389500973))) (node (node (lf 900803498022609030) (lf 13423370275) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 164929764409380) (lf 1135017066924834832) (lf 164929764409380) (lf 164929764409380)) (node (lf 63228026216531) (lf 8043645207327418089526) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 7305649324896429572116) (lf 16980549813) (lf 16980549813))) (node (node (lf 15944596496389) (lf 1135014318951071772) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702591025317) (lf 9150449835259330035736) (lf 134702591025317) (lf 134702591025317)) (node (lf 138003542139035) (lf 1117024662405972080) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025498824900700) (lf 828752498637864996) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14698127515) (lf 878307492533633076) (lf 14698127515) (lf 14698127515)) (node (lf 11585104751532957909018) (lf 100059182366760) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315726437) (lf 860288695038050342) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 882798992701292586) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 1135030264486920288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 113263120072748) (lf 15638012101) (lf 15638012101)) (node (lf 16040911023) (lf 6272640657369000624136) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537279621) (lf 109964250185744) (lf 10537279621) (lf 10537279621)) (node (lf 12953444497) (lf 8855139800492854706200) (lf 12953444497) (lf 12953444497)) (node (lf 2007237) (lf 9298167919530025418806) (lf 2007237) (lf 2007237)) (node (lf 2039929) (lf 7305739396888977145876) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 136350381572136) (lf 1677910035) (lf 1677910035)) (node (lf 100617327796375) (lf 9298167903037351002136) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389402717) (lf 105012488036360) (lf 8389402717) (lf 8389402717)) (node (lf 115457138689183988937637950) (lf 9002920925262728740900) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286299) (lf 981884785264377910) (lf 1286299) (lf 1286299)) (node (lf 16980074677) (lf 981883680853491752) (lf 16980074677) (lf 16980074677)) (node (lf 1892455) (lf 1098983324385181746) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 909824988512075826) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 9297861653864642740240) (lf 100617059360903) (lf 100617059360903)) (node (lf 761931) (lf 1135043453861691436) (lf 761931) (lf 761931)) (node (lf 7986896979) (lf 6789203534629336137736) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892722831) (lf 878300893584719896) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 864774695634173976) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 16577650839) (lf 1008916280579457088) (lf 16577650839) (lf 16577650839)) (node (lf 16712114361) (lf 9003001981259928535060) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759301641) (lf 119857706909740) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 7084369465202851627036) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1044909887320743944) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 6789203551122010554406) (lf 8658067569) (lf 8658067569))) (node (node (lf 516119) (lf 1135009371618508858) (lf 516119) (lf 516119)) (node (lf 516143) (lf 1008911876090232872) (lf 516143) (lf 516143)) (node (lf 66528037642341) (lf 107764958199876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391789) (lf 8560199078488010473528) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3539321) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112224777) (lf 7600869285471334072336) (lf 57727112224777) (lf 57727112224777)) (node (lf 999912930287337614) (lf 1080973873812209716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306044981) (lf 7748542312855034740744) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1812111379) (lf 107212853018652) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 900819991233216536) (lf 31339638464533) (lf 31339638464533)) (node (lf 2040009) (lf 981897981886939214) (lf 2040009) (lf 2040009)) (node (lf 16846315739) (lf 7231889378995314442276) (lf 16846315739) (lf 16846315739))) (node (node (lf 10268876937) (lf 109964250431534) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297269) (lf 1080973872201596956) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892581) (lf 860278799299035172) (lf 1892581) (lf 1892581)) (node (lf 17248952545) (lf 8560199068592405823526) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214830105) (lf 119860190797914) (lf 2214830105) (lf 2214830105)) (node (lf 581699) (lf 1080987063388209192) (lf 581699) (lf 581699)) (node (lf 1117024664621449416) (lf 1044950569250971730) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3391803) (lf 1098986069003436100) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 1008923977362178134) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 981884780365135916) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 6125057697579801018376) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 878285499884830736) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 9298086833846011674640) (lf 25841409253391) (lf 25841409253391)) (node (lf 12470512453668770955282) (lf 9298023804341949300790) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147495) (lf 738671709997269012) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836929063844724740) (lf 107214463729704) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702322458773) (lf 1008916277895102488) (lf 134702322458773) (lf 134702322458773)) (node (lf 9224371956933029675210) (lf 9150593980134220103758) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249050845) (lf 7748515306650433257508) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111115) (lf 963877534721294388) (lf 14698111115) (lf 14698111115)) (node (lf 16845856947) (lf 117653515894824) (lf 16845856947) (lf 16845856947)) (node (lf 7852630117) (lf 990896932522786854) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 8560181056392919564330) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 1135043458626453624) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044945627757707400) (lf 136352864600108) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211053) (lf 7748380183268449107976) (lf 7584211053) (lf 7584211053))) (node (node (lf 10470162570) (lf 1008895936393117712) (lf 10470162570) (lf 10470162570)) (node (lf 12886327440) (lf 810731499300388888) (lf 12886327440) (lf 12886327440)) (node (lf 14832672917) (lf 8855301948771138011194) (lf 14832672917) (lf 14832672917)) (node (lf 13872528070710259515448) (lf 8560117993903508357140) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893331) (lf 95668450738220) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 85764860084252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 12818677855) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 8560280132286187012132) (lf 2105535) (lf 2105535))) (node (node (lf 10805813397) (lf 1080963977066709046) (lf 10805813397) (lf 10805813397)) (node (lf 16980123805) (lf 864791188308672552) (lf 16980123805) (lf 16980123805)) (node (lf 6912794663) (lf 1044940129259290680) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 1044932977333436466) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (node (lf 1035927981531652258) (lf 1008885487810969616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628107) (lf 1080973873409556526) (lf 7315628107) (lf 7315628107)) (node (lf 16443662515) (lf 7305739390291907379208) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706439) (lf 878307490654584856) (lf 13892706439) (lf 13892706439)) (node (lf 6863008549520194945170) (lf 1080947480969183256) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1843415) (lf 8265069192104676802624) (lf 1843415) (lf 1843415)) (node (lf 16712016057) (lf 6272640672762163413028) (lf 16712016057) (lf 16712016057))) (node (node (lf 84626873552489231146975240) (lf 131948911886371) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953542185) (lf 9297978754052024352796) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843423) (lf 860277698713649172) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 7305739406784581795878) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319067) (lf 927847087293972544) (lf 1319067) (lf 1319067)) (node (lf 1564847) (lf 113263120072744) (lf 1564847) (lf 1564847)) (node (lf 13282196222757368004648) (lf 1098986069003329604) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440943) (lf 8560280143281303289912) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9739988966106397196292) (lf 3391869) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 900822189719633936) (lf 1400875) (lf 1400875)) (node (lf 794703) (lf 8855364995867386429492) (lf 794703) (lf 794703)) (node (lf 16712114419) (lf 8117513223126915891208) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 5570453523) (lf 5570453523)) (node (lf 11363716797751741530132) (lf 8855256894083166552088) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711950489) (lf 1135020369217814606) (lf 16711950489) (lf 16711950489)) (node (lf 16846119099) (lf 765702103854563364) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393353) (lf 1008901984982138926) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 8855364982673246896156) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876131) (lf 882795693293994020) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1044926380263669798) (lf 3162371) (lf 3162371))) (node (node (lf 2214797329) (lf 131954818441328) (lf 2214797329) (lf 2214797329)) (node (lf 1630403) (lf 1135039055815114792) (lf 1630403) (lf 1630403)) (node (lf 7449960491) (lf 122610311331932) (lf 7449960491) (lf 7449960491)) (node (lf 3408193) (lf 1098987168515063878) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3277139) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 1008926176385433690) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 1080966172666970156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449731119) (lf 7231862342004387381256) (lf 7449731119) (lf 7449731119))) (node (node (lf 1269899) (lf 878297594512916496) (lf 1269899) (lf 1269899)) (node (lf 11745452199) (lf 9150593946049359642640) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 1135017069474971702) (lf 14698569875) (lf 14698569875)) (node (lf 7986667575) (lf 6789167512429386874900) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339658901) (lf 13423108136) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424767508531) (lf 8265069170114444247064) (lf 65424767508531) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 8265123247394833252438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 9002893903664964468772) (lf 1056887) (lf 1056887))) (node (node (lf 1279039888305635348) (lf 1080971125033140276) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 102816351084699) (lf 138546786959400) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 882810541734133802) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 9003056036550084984874) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 900803498021683216) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 1008923970718318636) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 9002758780282980319240) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 3154255887) (lf 3154255887)) (node (lf 131954281660560) (lf 927825091356852248) (lf 131954281660560) (lf 131954281660560)) (node (lf 1761367) (lf 1080973874214862906) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 9002893894868871446548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 107214597963820) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 1008892084880736284) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 860280996443275272) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 9003056033251550101540) (lf 2056383) (lf 2056383))) (node (node (lf 1810589) (lf 1135014320695902262) (lf 1810589) (lf 1810589)) (node (lf 1135012671697354908) (lf 1080963973643681832) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 15638257831) (lf 909834881834975295) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 7453367412465659838520) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 31338833174565) (lf 810727101253910544) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315628101) (lf 9150404814656219037748) (lf 7315628101) (lf 7315628101)) (node (lf 16846315699) (lf 9002839845076273135624) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973577) (lf 963859940656201752) (lf 1140973577) (lf 1140973577)) (node (lf 8929061901273685835922) (lf 7084360455804573614104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15101255881) (lf 9298140903429819285568) (lf 15101255881) (lf 15101255881)) (node (lf 8389615723) (lf 7305658340891777351716) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345582600) (lf 136352529055788) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279119913) (lf 8265006121918684200988) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 882810540257738772) (lf 1843297) (lf 1843297)) (node (lf 8657838145) (lf 9002839861568947552294) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 1008913531800387648) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 131954818023464) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 132506789388489) (lf 990902975072010314) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309875) (lf 1098979471933669432) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740061028098951421956) (lf 3506557) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 90068884478223274941366282) (lf 7600923328666862616592) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510206993) (lf 9150666023434607001652) (lf 6510206993) (lf 6510206993)) (node (lf 139104933028069) (lf 9003001974662858768392) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013723795) (lf 878304192388087836) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025331) (lf 8264979098121896673304) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 1135024767264325718) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 801730900873592868) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959660571) (lf 1116988376039227438) (lf 3959660571) (lf 3959660571)) (node (lf 864792845495992472) (lf 9150566931048665137180) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892515) (lf 990882084351082532) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 9002812842170206535722) (lf 3285391) (lf 3285391))) (node (node (lf 6509830161) (lf 138551888207996) (lf 6509830161) (lf 6509830161)) (node (lf 15369576645) (lf 1008901980485435436) (lf 15369576645) (lf 15369576645)) (node (lf 16846250187) (lf 134153237332076) (lf 16846250187) (lf 16846250187)) (node (lf 3522881) (lf 1044946171472969802) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p28246 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xab223ac55d08e90a0e1118282850f088c143428584460a12201c3f50805145e2ac851688970fe4225444587f21112237c55d08dd11b62ae846c88e71574239433987aa0ce219ec3d506790cfe1ea833e874b0f4c1d2425b8442096a12bc22104ad0976110825c8513088c14442d7844a0b5a16dc22505b512861fd84a084ab088412a441f87ee107a26ac55b09a90cde1ea833686770f5419d42df844a0b7a16cc22505b10b7611282dc8517088c145442187ee108220ec3f7083910661fb841888370fdc20d444787f2111a224c3f90891147e2ac851e8a37156428d45198ab2146228ec5590a3940661fc90188acb155c2b240d587ee035286ac22321a90c5e2d483168473087c11c5089844a42220b5c3d502d5413e110904ea233168c348511782b2445641b879f90d21e7a0e5c1f101c2072c0cf42598b9209623d9c7b303a9444e01b83fca223168c2f3910f8af61a423e4c8690f9144363f48829907620a23f3c8690fcd442e33883fd1012217a884c0f12191441e3cb885e85571d2415581ec81ab01a42e4842081a30354068802a87fb0fb41fe5105802e15d411b51038afa007c85251018a9e1d7c2b150dba202436c55e834d1771436e1b190daa2032c146458351179543fe0bf81a28f5f20043d750998402426287ec20b02f13c5e799842f1e2d43ee2df85eaa1f3188c310858aa1ef0f5409d8336a1eb062401550f3906e219e4348866a1e343c48798abb069e2ae2879c36706aa2eda878c36906a60d9457650ef8b7e179a863c5ab218d43b63ec8802a1cb1ccc39c871aa1930fb401b811721920ff264acc9521c943ae3b1908d21be162a84cc54f0ebe158c84c901ea1d30fe4301858aa1cf075c0ef8178992b32541b1834d178132565e983511929439657c8ac506962c3a871c017003e021a870c01b010d437e2e385c30e910b2e10e82caa1bb080c0bc508d8ec6423286dcaef06962c1286cc5b300aa175c03d884d909a1e264188788a1af08842df8256a1ab180c0558288a1a71d343368708a037164c2eb462b8c5e18ac2c54c5f8b260ff2573d01b15ce434c62d836718bd434e1a6835518cd2b9e80d8ae715ba0d3c56f423b843e08ea404c831101108e62d5804d047143462d48690a19f03cc01a82f520da419408b479790621e5a866c6430c821d22119c0450465432e112813901fe096c2bd82da8477011411d50c990161e663f98798a18f013411b50c58af215ec37c50c38ae215cc37c50218b924082238c557019e11c2860c7730ac90f863a883c904020f8285bc75307bd0c5e10f8317216d42fe3e587b8a17b169c78e50bb81761d843a446d38d8a1b4c3a450b9813609fa3ecc8710fb131263068609189142de0248238a16b42d413582651db942d67aa82611e053c7e78f859f0b363fba78fcf1d0b2e3c7a859c10709410c861e68320a1631e1c402500f8792403a857c3f700c603642104259844201a41538258a15b028c22250ab831e062c22250a98ab60514015818903d9429e3fa87d3910a1f4a3d4c8350dcf21e43d440bb8dd21b9c2c540b7816e004405d50a584420962851c0a3088d40861109020888717fc223844300461bbc2c550a18b461b342f3509f8302141a823c55d01b2411a84ec0a30891426e377849d0a3542663fe8839907620e284bc5a7212b011411b5093879a0d2c80750918dca061c1c7508f87a61bd4846c6210e91422e2ac83d30dee1d22025c04b08054226330810705b5421e2ca822ea10b0984116908380f242063dd878790e61e1a83fc6ed0e9141f60df80b8a0f71d8c38d507981ba02d283bc26f045941d63818672a0e700ec07480b4a0e30e640f640e781ce02c23bfc77f10ba19ca0b5c6ab028e0cea0b0c16b02c207b2837c0f3023141b62cf82f5046141ae0fa81d50ac61ec44428832a0d30fcc32580f3092d419e08c90658f7a1e5642887948d8f1afc3638748a0c7011c201506182661a6482fc15d0d7641763d1883b10d9416e21a808ea0b30f34098869b06461aec82bc7e5110a218a82ac6eb0a3508d62d38234a0a702840584091843e088c70c408f8122003c04750518d861b443a4504f8b7e0ca4032825a82c703ec0f681630255413618983011d55412e050829f050d4126095802101f603ac05840fb81f603e40f6503b8fb221c442d47c3a0761f0a823c63108e141162ae863108e9410e033802aa08304ec1b6817890271574238480d9062204a3bcc779101940fe00280010b6a092281ec80d207721c44244ef18bea17cc77847cb90e21f2a81cc3e30711207e3bf881ea06f001c000884b8b66102a3bec77d10951f763bf87dc901f1df440750358b4e08da3e2c7c510e61f6a819c8730f8940c62d185a51e3d40be10f8232a05b1d5435b4237843e08da815c8710f8540a610f823a8f1b215c3c64145828205140155027828604fc01550258ab2033c065802b093e146c28c85ff088d04de09c81370055408e375818f0a354086034825a83a7074c0e586e307221c2c3f6888510e9407e1e483e0a03b40741ad834306ae2f0280ed01d192a0d145e9501d86920d7c5db501ba03640741b0834915d9407680d8c95068e2c3a80dc35b06860d6457c50198316063c224422d842e08b280bcd09090a2a2a80ac35906b623aa809c48308f233c2808c06100ca07b2807c20107bd) (q (ReplayFast.packedGroup 6 0x7ec0ac879b0f46209443684c50d7610148f8c5cb086d47be0cc86f70a3543063a890c081930324065802aa3db062c0c48083010200aa8f5c17f0dc60e3a2abc2130aad47a6354833ea3cf1a7c09a8322a3cb09e48b951e38a6606928f0c1330d32130a8efc7c10f6d47762d083fc99eb343c23e8cf4a3b711f45b751d983ea06042939135a26a158a2f7c1f50bdd475e1aa81310d360c8a8eac14709a9474e0fd815ca3a31a6435b4101820a04040f64c4f8c1a18246274b818a5e14c42918b80a39f2b6c3048ad6a39b183459951cb83f21d4c1ac83de952b472c54f84771529472e242847b1a2d47261e9818d03d9471e29d8564a3530ba474f5193850e18a48c951418c6203642395139826a46a2633c27918cd1f362448d0a853744e414841c58c3209e414887cd0fa21f4c3fd829b038a45028e2d0a7053544de1009136a3871fb41c84c838dca320a8e0cd0b151a11fc67a4a8588ee121454245ef82fe1b9429383910fe206922f6c5ed0ade17ba8dfc03b016146f6029824aa377180414451b9822207bc0d151b78dc21c2a8dac7a30fd146ce01e8088a3630b141c751af81fa0b5a860c56321821c223f5c7eb0e5d46b625084bc83a709e40e951ab87f60fe428c51a98d3e0c828d3d121033d46963988735234714740f08812a34322040d247f18f5a1fc28cfc1e10a394676323883ea33714948805171841245c28ccc03d00b600aa8cbc05b010d46563cf87f907bd464e3018812a323171420f518f8422448e3b29122a31b16a411d518b841246263b7911aa30f407c8c2c1a523071eb43fe5167a2ce0ff28c0c0af215145fe0c4818b005545f6098815ca2f707b419782ac8cb7196c3a451798c3e0a6a8bbc5d70efa1eea8bac741055945ce0bf86e3072145c63b78564a2df1d4c8b6d01f22d71c2c8b4c8510fed447e3b2911ea2cf1f04405516583ce05e28b1c6e50876141a8b0c3df223a05728afd027067942e637b851e98ff126428f4c7d8dce069263cc13b067531c602180b291031ebc4404c67830e1b941c84a75a17231f463f8c670ec612146388c7914e9426e84d909ca26719ec38d4c83830e141a633d13318ce320c85c8c7d0a5e42628a9c13b067944ce85c8c7d22a644ca8aec05d2149456e0e08390a24b1dbc89251598c4e19128abc5bf214945560bb808ea2a70ad463f5151826605728a7c753203d45360c7851ca297172420f5149830214b48a3c6e10a0d074e371870b03a621d43e9829aa28b066437b851c98ff31fc638514383e6450263fcc7f09d2120c63e51418eba407a89fc2010ebe407c3fb913d8f9e0a3a88fc547223d44ee80f829322731f443fd51378ebe407a89ac7a9034944ce2428a7498f311dc2418c7918fe033c3128473226310a4322512f8b4617aa896c17f034944ae05180b8a2531bac28e48598ffe2162893c2110ac9449610891238a861592890c6e70f39447e1048564a23b1e8c3fe511b837e1592885c4d7083d43c630f829c8f331e643db50eb8b7a17aa867c81f100d14163708504a197158c38590c190a220d285cc4e918e142de3fe88392201202640487b4a13f016c01d808680b7016402d81eca1271e043da508d8c160a4a843c1d5108942163128472a0eb00ec058906d8032021a835c59d22154166312864490bb1b8442e504d8ea214cc2b1504b820e198416e45978e12165c3855049844243aa812c0c920493256021904885570f5c1554c5f8a9e41aa444c0312109221e2cb9074910b0d5482c48838066317a43cc6e9211921de8788c948aaf155c86048738276432a438c3c9216d21a610b90ce8bf317e485c485d8aa2427a425c3ef1095215e01a906c9077085c84348318ebe424a221c3f9088520be188904c9003088c82542c7843a0b1a14dc3cf053509fe10d827e880f0fbc203440d87de1032191c3cd0645092e10c824a848f0864123424984320922126c21904990a761e7829c845f085c117422b842e08aa118c21704610b3e10e82ce859b087416642c9843a0b221efc3c907bd0f761e483dc87b70f241ed449587e61252204c3ef0811102e1f7840a89270fcc24945078aa2141a281c5510a051ec640087b08fff20043ff47eb90021faa3d2c8010f49075641d81d48f5b20ec3d647f3907620ba3c7c83b0f1d1e8e41d87a2801b1fcc00647c18fe61f023c5c7f30f151f863f987e08f0320c43c0481990622062410c8311041215642b88548fa3215c3e847e390d21f8a413c869104d214643c88768fdf21e43f747cf90f21f3a421c88510851e0e4428782905b22144164825910a20923f6c8850fd91f9644287e4908f214442e481790e6205a41fc871107d1dde4388776903721c440d472f91121cba422c8870e5d210e441872e8adb210c2b64841908215b241fc83f0ad91ede423856c8f6b21142b641d58f6a07523d8c7b703a91e0e3d881d4801b1e0c00647818f0200323bdc77b00191dde3bb800c871f0f2c1c7439187960e42282c5510a09130e2a984c2898b154c262449787e6125a2b1c54f0ac544061009100a0ab156482a50e9844643a285ec5a5217908ce10f8232a01f1d7c80750ab87f242aa856c3f9215942ce33090b2a13b0fe484e50918796424211ac21f0469428e1fc90a280970fd4025506387ea418a84dc5592135408e2a09022a063169c81842ad87ae) (ReplayFast.packedGroup 6 0x3a469c42ff87a60f5417f4bad807e098469782f5175934be0748d2e85ff195c17f82d89a5f0f541e88d411aaa353436682ff07012eb601f826100721984402823101d234bc04b8d48900b487401f826101d234fa0eac64705161984161803f1a6637146af8035100a48ec6d28d5d012e08bc1308bac812f192c07983f3007e08641e387b90f7e1ef440d8797108e125424b906f022e19c4339869902661b84296818103de1d3435d906110da014c3f981d50eee025c2834d5d81ba00d46ae803e9b4b03741618805006a00fc8bb8dd505fe36c46aec25f045e1efc3c48075175b03a46a1407580a6055403a480585c20bd48bb464787a60f5418191ae851700fc1e983d504c62eb401c828b235e0b84323428b975a0a2c01c83ed007e16d413183d507a2369469c80531106200c405880520561e2c3e0877d049601ec41d901b0692052c17086af070635726d2c039007e16d413183fd100a1df492885d485172eb41458039007e098c323d16710750a2e5d68039007e16d413183d307aa0f5c17082f505ae0b6401086470b02195c1458da5245a08b41468dfea45b0fb401f82190f7220fc2fa8dfe975b0b0c1e983d5175a0b848d7917705ea357a5d6c6611b8a0fcc01f85b504c608641e983d507ae2eb416b91af05b200846af86470b0200d4145883b1b3e1ee441f85f51b9d2eb601f8263175a20ec01a83031abd2eb65d6922d1a85494631a83d707a203a415e4bad8f761df43df8789007e16d413183d707a2014c0188baca1b316cc02a85d500f21204205403f8e8e1cdc01f90d8a49f18e42ea524d80f2492e42685d49a7f34fc1468d50a493367c1468dcea48f16cc2ea5245837602e2921c0dd016535c607880f31ae219846bd524180660ff48588078901b128c28e47b5901a1ed291fc77f102148f61aa8367182548ee1eb83d1056d48e61e983d501fa0b7a91bd05d02b10c5e18b8ba6a46b00d40aa826b23e948ce2c08690a417052c905522f80724892909c3d307aa0f5c9098254a44b459c117521380360b7c2bd8256a41f01540aa807aa2ef0f4c1ea8dd52426369a832d16704592eb603c8bad0ba936762fa883e807f356401f4d9b801e100a6cbc4951b2b207c4084d938b2a45dc41d4d918aaa031c0ea47818f021efa542ca8519e211ec5444d5987aa0f5c86b44b7806a0bbc0aa9064807f00fc6ac84b70962364225bc4b71b36365a25bc4b71b2200fc6ac844d1b26010c0de912a896f00fc25b8d589b1b16cc2034d8b8a1242726b7c05f083d34f60df83c0807f486c6b782171a7a367401f8d8b10ad00fe69e8d9d1b1a486c6b7859f1b2a00d401f82e11b1f1efc3de8797108e489269ecd95243635bc01a803f05c248b469e920f0f7e1e5c08b81551b1d483e69e921b1ade00d4907922ea46310bc2f6522fa43635bc01f82e1045e09ac6c7c30d1b1d48b61eb83d1243d366e22f8d9aa44b046433986fb244948ae0df83d307a21c641e050d987ae0f4486c4d8ba43a362c1468d9aa44b06741e983d10781363632692251b19365607980f11b2a19846c648858e9a2212330c3d307aa041e083866105bd10ce2198041080548a62d29227885e418a912c3d307aa191c32582df020e3652911cce706aa324a910c5a9046d487e07482b6a43b0f4c1eb9208983730ac1a68c1aa4371d1c39b83d707a2486684b90d8a42f045c8838670a427195c16c520d87a60f441dd5065822e419441d520b8d5e0e0a903c5b31b3301542064c51806a045c832822e807f31446c69207007d316642387bc98a336646b783d307a200fc1748d59180306ec1dd403f87aa0f5c01f8c5107a6316460082791b16482605082829b3346349088d8d04723644904803f07aa0f446ce920b1ab2366401b920d18b6193416587df0fb21e5c42d81170ce2052c1b3837f1b1d48461e983d505b20b5c2b980132051483690382ed1b19482e6ce83d307aa0f448d78049241a363481482e70b4e363c9058380a41348446ce859f0b3a4822908d213242235ba909c58d047548462d084af1b21483e2cd8d9aa41335bc11c8d90a21b193433850d98c8a0ae26ccc3d307aa03b407882d71b192eb606e8635057d00fe1ea83d124220dfc0a58341007e35bc90786af241205c436b817709ce35646cc8d3d006a165413790d9175a1a7c09a91e7221a1312908d20907a2363c18b84f3241d0c5e18b834b06a22b7a18bcab7069a2ea201fd20f241207a40ee83d124260c5c2d48d59205200fc69e86cf2422363a909d20f07aa0f44909921589e60dfa909d209241a356490781e90e6e07743a183d11b1e1b642d39029007e34f4908c17902aa2adc1a58adea41f48241ea83d114ea0e046c7834f06a62ea2906cd9d07aa0f4402490290b4e36649058a7507021acc6c7520b8e6e0f543a183d124161b62904d2071b1a0f4c1ea83d1241235bc17182e905d6363c6ac8d9d06fe0e040908681077d48269038d8d07aa0f449048d9d05da0b9c6ac8d8f241705c41bf5209a40e36341ea83d1062e35641728d8f0d9e0e02903c3d307aa0b6416b91af0ae6195c0098d592052367417a8d6ea40b017412a520387961b8c42152018fca1fd232dc65f0cb547fe371870aa3fb07c40d251fb8ede449a8fcc67b0d1618aa8fbc81f0ad947d603d9081045d410e0f68101208547ce34c81330eae))) (q (q (ReplayFast.packedGroup 6 0x146a938c2ef05e638b2331c7410e76198c87c526f8afa15d42f2526d80ce106a935c5fb089549a62e0841ca4cf018c0f65265840a032c0f652638b6a0922769ced31f720bd47534ed385d60ba47694db7807e098c12f8db6a4c307940f1925f8cb60b7292ec55d019e07b292dc1f902b12386293856291bf237c470858aa4b318a42c552578aca075c0ed851d0e76204a92ac0a90a1a1122929c0a10511494639a873b0e3548ee09b8178a47306040fa81a4a45b07cc896522b8eae4742912c64d059519860798660a43f03c417490c8a0cf00d4833822ea4230bbc5c6520f904a218a8fac2ef045d471601d91c4a3b71d5c8ec51d5861a40e28e2c05d21e542fe27880868bf3085c42b90bf0bf146be1f18380a32b11e45f25187805e483a8bcc3e306fd45de137859505de12dc0049234a2db06ec6385167807603a4045514b84de08ba62ccc59045d1e4e3c38792a22f40ac3c2510781420a1a6fec1bb1bf943ce0748086902b1e2c40a50e180a647d2819c045206542de2f9883e9b3b086c2c78d9ca16706ec1e2507f85b60e9283bc35920c346540ac5033861240ba80dc0452441222602988889c37118c6e54e098b6a014c13482489bff165483b404980920c448174dfd87c60c2c1e24ded84021d7c85b83de9bd30f8c1604dcf802643826e5c0570b6e102a6d1c64b1b4641ba6e2c7570ac643cc35d4dbb826607ec3a891170ac536d61b490609b6715c41444dab80a61dda3bfc77f100d36a632b82dc9643006405840c589062c82061c0c3018a1dda6d2c3930775368e88386729b1f031c8bc4d89818e187c8e24d7d8ab215748564d7b8eba0f726bcd1690e1135c61fd90b29adb0bd41174d698ea61b848b64d658a5e1adc87985629abf01a48a54d5ba3b62d9a6aac76320fd353602b82489a930a7c8524d439a860bac1768e029a87382417a8e1a9a7316f420e482190361e423efc8210fbd20163a086448f7b0f8c1de473f8dd6145a338c57921491926301844882eb05d40b481ec8c8f16cc02a840a8ad316d48de42c78b66175a145c6ab23a9091e117824b20661eea08bc117060e01d414582470f7a0c6401c83d307a20b1c3df87970ce21cfc1e9873707a215a438d83bf033a04640788dab08be36b2123c24705c235243244247848e48ac2b4424780720b1c3df8797243a0f4c1e88247100a067432383ba900b046407984a71b510b1e2d080391a71091e0788039007e1ee43df87d910361e5c08c82c7063a097c12382ca858f129c2558db31b6a14ac69f42478ca203c401f8247058e1cfc0f183d5094e12ac28d8de91b4614ac13c8c1685170c1c08b807505151f1669a86b685170a2c22d8d6885170a2c3de87c5100a116c6ff480581e2168401c864d100a363c118480587ae0f444028d6c8f8b116c6d647bd9aaa356c17a8dae8c9319246b482e91b5919262b482e91a9915a66b2845f1ad10a2e18683d307aa0f441de86810701045e1838075007e0f4c1ea83d11b4e357c01a82e901e215a418e8db1243a367c1458dcf051a08c43df87970232045c0ce814b0c92375418683bf0d020e0a324c03500ea369c07882e9243a367c14682310c9a363a2b4c03f07ae0f442b48261243e350a2b4c03505d203c42b48dd5094e371432882cb0fba1ef4145822e8ad3167c326822f05961f643dc42478c921ee411785690ace0b2c3e282468c9340ac3ec86489adb00d42cf8d8f045d35760f98759230d355e0f991869aab0bac1748d6c9a7f03dc69f4d4d88be36aa6a4c3d307a206fc38c83be9a7f194424b4d3d9b22211269cc3d707a208bc1188805900a0ada69ac7ff10dd1f8616687e10f6d34c63ac86b7175b21bc3ff83de90bf1d641ef4307860e35d2338c1bf0775198627f84968c93091c2b582ca8c8f1a3c1e0430788b6361203ac0750c8e19c418383051b110c1e03a86471b0a01d433086471af6192c183867105c235d432492391aae0f4c1ea82df002603b4010885f0ce61bec1e888871759217e01b885f0f2e04640ce80b88c9319246c247038eee1e42324c6491ae20c0c6ab46498b0219846bd864b05c2192442f86730df61c0a324c64b0c911c0e1e983d10e062eb669e8d7c8ce319841e983d5235e0b6432b83d307a20eec0df84bc8c93208424b84fd08aa42746bc464786024842183c075060e16442ce8dcb212e35d2183c0750c8e164c1838d89212e37f2183c59907a60f5432b82d9060e3612323c2c31aea45dc1838dd480eb01d42d0828b8b36373a03ac075247507560098021016902ce00c80b4812f0084059407583aa191c01f809704be34e401f809704be03740ea80390c8e0bbc11787bf0f7a1e5c3c4884700ea0a2c01f803901ba097c177822f0f7e1e2403a879705de00e4074866107a60f546a48d5501e6195c08c82df033a0bfe009802101710a2e33080e91a9203cc325906f022e19c40a986650cc20b0c1e983d507a20d541b38c8502fe12f429081a50f4e1fb41c791eb0c9219ca04bc1d50c8e0a2c5d680dd007234e404b8d3105fe0bd491242ff85fe037401f8d2f1aa934c601f8d2f1a81025e69c80390cc20f4c1ea8d351a6236cc04b8dbb0cae0c1416c4d358072198417f8d3f1a6a37b46fe809785ea025c1174d3f87aa0f440bb86d7070d34e606e803f01d234e4697c05324812eb601f8261175a) (ReplayFast.packedGroup 6 0x2aa41a78aa695d72bf41a78aeaa6cf07cc06552b78e8e1d143a0833f03da4adc97ac7470e8a03fc97a532787ee4c9a98ec11126394d962e08420901b203428f53639d2e0bb477f532787f24c9c9b0c0cf08dd4d7e3ab875919c14d761758ea896eb11e45ba40cb8eb24afa035c0cb00d5488e57b834f161932c66589222a5831d64960535b86c24c6296dccd11a1e0d9c58c5015840207d40fd8aa898cb4b6c63249e58b8210624c7c0cb028601aa319c56f0c65235e46b901514ea0d9c46748d7931e27941b088d696bf2c2c0f78b5ea0c304cc83053598eb21d7468753578d32328a966d2cd090611e466b46338ae218ca662c18102fe3312999c68b24a1460e0f993332306067a993c57d264d4d5604f809d03d92956242847714a94d4e02380b0a0e31d1c3a2933d262e41c29a8c5fd050d4d3e1629138a69b029c0f652e5826e4b94015534b86020e920d5c1ab01714d262fd90a2a68f003c00c80b8a6274c4c66749df93be11dc4ec53458956128c33153438e9a14bc2b1534186ce14c46f6533f8a8a47ea2a3c54723f5068e370852d0302068a88dc3fb23de288a3d4c5330f52446a99ec5fd050920a641487fca46f1a6409992370d75127629f849ca56b04c434d92b4a677148425e51b5a36a479a99cc23f23cd46d68da91d2a66f16e42f45335803a1072999c1f307bd4b9608e8178910304440f783df0ff21ff43cf87ad25c9068e0d1888121a54cc613b83a4a65f0d6453a494d87f60fdc145894ca0931d1c39d87450e8243e48248223044a4c92996c33b0672050c852532b8ea20444299931c85ab1cec3a082d5264b4c9419f532986ce472c33687c4a6331d340fa9318a64f160c319532583be0e92991c04302554a663479298a64308841128338a63f17f4883531d83de158c41b88350f3e1b9c972d2e502b14c66299866d2632158a98dc5b90bcd49663169258a47b005c01280b8983b0d3460e449d893a49ca830c1f920c124fe1fd83f7129a0a2c49f50618222418260dd23d1835257e46288c70b1525564ae895f0b151c7e4a989550b1506c60d880b88d7b0d3c94946b98d7a1c7c35c5319906e20d443388510d6e1c8c8695317814a0a1a98ac88103454b4609992d0a62711dc665531186ce21c2983c86710a219b4983530ba61613ea987c0f320cd4c366198477185d4c2e24c828aa24321448db45418a8245320abd12102ad4c2691b86b6a58b008400d80da9e7f0b440b54efd828e0cfa769c3730db11ea63d485629d2b3b4c74a8efd1e7d481e02a9207102a01e20e1c1c325894c1e38387230d6d4c161d382df06314c0e08881589dfb0bb417a8efc8fd70f3434f87eb23cd32c61b3834d19614c06102925ca5ff14cc6f6505d82620d5482e9292a5f714c497d52fd82620c823bdc0790f0e1dea97dc1f52259346e68d84771a514be608891a6898b1a64262486590a2219274aced31d29469e0f791a702b143d604f85770aea02bc87a516990e245a48db415f8222057a426c055109a491a97bc39f03d91fa634d83550d751e8e3f481310f454bd608181eca5e7033c979505da0ba0572979c09f0146497495c846ea5e3126427d523b8aee15d491d52ef82ba417435b47a38f460572976c14706794bae01c822ea5d3006c0444d4d8b6e3532973c103256d46860f988709c2b06048d091b69a871b5c2f641c3844e350c70a82e91ca506a621a808c834f0e4c18c415f834e07040d4415b82be070c0ad52e58392068a971cc7714e611fc63d52e189f6128c26a52df837e0f1296ec75925a14a8e22692a2a5b72c341b08ce6a5b30da458652d7875a02e296ac06504b54b4e5618bd1069a2efa968c1f922c14ab604f92aca59f494c1d49052a59b338423b8cd8a59706641d25291a5223cb478e84531e714b2603490a4a58f0c343678388a553019495447c38b6a38243e185d4a58b350c71652018eb207e490052c3952611dc54e52c183f24afe1ef8d350d754a6639d873525314af633691d0a57706640c783c2a573019c266841ea56f0e5416e52b58f3e1f9c433832102b20bb435b52b38e9a19b435b4b21801e2c82958c36117194abe00792a6a55b06bc05840978086025a955c6e110854aa6194825aa54f027c0d780b8a54b1f9c8f352a3a1463cb210ac21503d94a8609d8c79060605e2900d1d724020f7a437c86310de1f943ff832303860f7a94fc3990511303e3048c0ea53b06fc05b529b8a9202da426c84d00f14a662a1871aa52f19b47ef40978376025c095529582021282949c69b0d754a469488f1908ae3c52948c45508be3ca2947c86710a54a3605080b4a5071f9494147038e060462945c0ff05b54a2601980531c12445c03c52879736183c5fb528580be1072912c0f124494a0e43186b6a49f0064143502583c2409291ac58f249d12de13884b6a3c70bbc91a511b83ea478a104c20922354986081926091c307d447052398a4e48e28a5c595229546fe07491bea3eb00d48fa51138b26444a6aac3d31aa936461e78d90a2c7061c8b14dff806237fa2b4c2690ad1471e10491c6a50307cc8a7488387da220a42bc21710ad408e06790848ab31564811527f844a088c93ec3bd078a06341d2527b808e44aa93cc5b90b761d226a4c5bf1a9110ce2d28432a4ef169483143218d360c8293acd01150e11fc6775273831e)) (q (ReplayFast.packedGroup 6 0x4cd24a2c945128e00aa9cec05f011535e63a98d7923954e5e39d93958e62191205dc5db0bbe02ea628c5dd0bb202ea08dcd89226d04560798c508007046c001811495eb0d8c1a58af48b3316842cc535f8eaa4d7a97ec35525f9452e018914a893b1bbc24e45418dd61502976c6ab25d94b262e492c8a0870fdc82147e1843a1f826b2c74d1ac945ee1eb917aa72318c431282b89e2f3c5c645d39106a60d946455391993a0d2c66953838ba24da66848d030a4e2dba9a2c7570ac50936074824ca51311447df51959e460a347cb50c98b7216942f450bd890611e4503427584ea1f243fc503197be120c5ee4f7382ba44741ed4f718152144c0cd4be797ce3da624191949ec70d945964e3585fa0cfa5b3cb6708f22dba33ece350cfa09bc1308f729e87170c12b4c9199220d445854f2799260d445864f1797962f841a78bb89dcf2f2c5f0836715793b8e2d385e89d373c341468f849cdf165402a90829cd32e4455a83671739399e7338e8104ce38f2733c27104ca3dda2b5ce5d1eba3f142b58fda9c9b399c7878e4d1c55399e7338e4d04be38f2733ce5d04c23d72726c26b04ca3ba25f3cbe708ee2fba68bc4791a2d1d163a28f771e7a098474047458e8a38ac1318e3c8e8b09bc3a24e3b898e042271bc4db083138d671c8e2704c639ea711c26b04c23d7a70cc2651dd519f679b82691dc9178609b90fc849b19f412685e10d1e1cec39a8e189c2f114471147459dd209a479e45e18e761d043a38745219a10dc31283b90bc117e671285f91c52385c1338e1c8bf317e4136825f1c7517e62fc8e5a9c4b3894138826504d63b9a712ce251db609a47864e2584de09847ad424d8e761cd4126868f1c3312a438d4e0d889a116c73a45998b32164c79e4b798b2a166c2d08fec96b711347b848698b864292126c67d09de093498d83b9268e0ed433e8437057218c471a468d8b860a9c85245f984c638c2126c67d07fe0ed415c8631077219f41269097086e17869a38e348ad709a4944424d8e6a1cec346871b095a19f45bc84290bc215c439a873b0d1a1c6c1da82b90c62428c14a80eb273a038c1d792530ae6163437d82e101ba13c42518b5b063609342fc856b1c56387c7128e191c4117e6706845b1c25093621485e10b1a0b842fc824d10d23a5c74884551d1921a62c6802f07fa00bc21485cb0b1a42f48188edd1e2a3c5c7778f131de2086402983f10136192c07993908bf30b8494c85f91d3a116c74d45f980620b8494c85f907fa200c40588070fb21f044238869046117e67b38f611e8e17e47b44e199c2e38647118e2d1de20fb432580f30b6e015c01b82190136424a2b5c0351cce0ff4401880b100e1de43e08847046215ac339864b1cd238dc70d8e6e8ad739341468e82849b200c403902b108e3b8c029856b04992d6e1c38b5a8ad715ac2db86731e4d3b8e7718cc51dd521a601882e1253221a40aa8f4d05f60e1c18d8f429e9b3d741468f449e873d8c1468f43244a3d327b1cf79202a3d42733ce651cce390c2fc8e6090d34a6443483fd2192202c004878b00ed21a67b18f671e8e3da41468868a53309849cb50158c9a19ca71ac4d926c93316325867296ff09849ca47f397ae11dc5ee467d8e8e1cec3a287350e824a6486682b50566188c3129383075e0ee49c2923d0cfa1c6c5bf852106120c0436c932d202a14f498987f326d22db233ec68d0cf92dfe94c873b0e821d1c3a290cd077248f49c287350e362dfc66282fb095216b49a24b7f8e6a1cec38d84a927064a6415a86250e761d043a38745219a0acc31183b9268e42941d787350e36148480a9313261a1884851931f21322dfc9cc8e34a707449494c47f383e61fcc1b2834b193940565f08bcb167640545e2467d8cfa43e294cd2990e761cd41da82b90c621a3c38d8521202642649c153a5973242645c853a3870e0bec77e53a18c5242749b05013a02634229cfc47719e54e7615383b505714e6e5ef847917ad4e669cc826904de3b5a9cccef504c23d2a71ad3991c6a098c711844d1c3d38d671a844d1c654e66731844d1ce54e5e0299082a72b014c9c9c59b210700c4841822ea72316dc849538f80aa014c7b6506b806e41aa7b7c4631edd4e362cc8f1ea71739041468e1ca7133e041468f028bf30a342fc4b798d1a16b25adcb5b06312d7e5bc8b5ea70f120c66750158eb22ac60bf8d568f03026c3c04aa7954e2ac25afd01516bd4dde3ac937707bd2a9e1b38aa6a70b005401180b8a707333c2418cd099772db49168cbc969b07e40f98aaa8fe70f6c3fe87f50f5a1fcc3f68759169a355c916818119754c56667931519a14e062939098a6ff1d741ef4cad995a0d34595531588fa332a947d28f0c7d4bd63d6819ea2c7215431f4cf58eba18fa662c7350e82319e34186d896ff315413c8cbc96b332f46808c6718a92d365b58b59169a319c5a34b79a02a07e40f98aac96ab4c543854ab196aa0d345584b5ba5ea0b7a3f9c7f30f5a33145bc8b5b22c62dfa662ccc50349322667a8d0a96072c0c1a68c88a6fb120c68d438f864207241c7537b8a7a1c6a9bcc47f19954dde69a86b8a6eb412c145537380ae092a9b8c10b02b14dbe20784d49a2b11ec68a50b7a16e1ee208fc11f21b94db634d834f019544ce39d873522654dae4f9847713d54da623b8b66954f) (ReplayFast.packedGroup 6 0x1052025c0e701f2071c26c804b0a9a1cd439d87470c4a136c24c85e50a2e378c25484a2838f154c2a7848b038e154c2a78cfb091713a424544a3889a3732245c4d7094614dc24544a389ae15442a98cf901f2128c8d292568947135c2aa855319d910562368813098e10540f0851f09271bbc379858a880f189440940f981f2012c24984071be5124e249845908ba48a46e84493a45203e40e8cd371b91071e02584f109de2c9469285530a9e071c1b48be8838f154c2a781c719b61ca439086bb03a221ac42a8493153201cc5f444938e5a1c842a9854f187e0ad4691860d0c7d071e39481c70e420d9c95f440788ba37ea10ac0cf08e503e607c8509095208542518dc6842b375c025881101f2142440f8493086a12a410a8819080d08566de82151a8d101e2aa8553080e10242b3800100aa433c6a24493903e15542a98ddb1bde353c2188dcd0b3a433c24980011a95353e6f7881f1bb615542a98d4f00aa124c6a5cd950811207e211842b0852353c6e68def042b00cc2ce90ce81f3085407c4811842a154c2a788110a6e33ea408c215091715442a98cf883a31ca40e381d10e42417a10ac2150916427210ac215095a204422d8d6a902308546eb88110b3a00dc8674811842a1424251c45b1be1085624590a309ae14f426c84a90a9e343410a8d090c12374210ac0e707f2122c025850b0a1a135c2548dcd09b2153c4f886a51a6614fc26d84dd0a9a18942518749102203743b884cd08d20852352c5bb0d4a162a251c50b09ae12a4699804b1b9a136426d84dd09160fe4073862509461ccc8758810902f0c048144811a7664b82251c6250a9a153c93c87490d4a132c2c59023116d122e2bc848b0a12110425184d70aaa153c29e8d190c1e30ea251c04b1bae15542a98dfb1be212a46e8859d0926207440790cf000200cc2048d531bba10d4942448b8aa2153c26b84d91a01012e6eb804b08b6204440f84a31b8e4a7431c80dd0aaa153c249881d102e122a411c29f2591204640880e71046108c83148238096116c9e948118096116c40893dd103f012c0738dd708ba011c41148118096116c40884a91b7920460258dd708b63634408881f094612a49f04d1f808a02c2411c403084612a42528dd91a9637aa025cd6101ce375c6bf8d77104620743e0880f1b1a37742118403009601346b58d1f1b0d35de6bb8dd69aff354c21890629ac337446eb859101ce35848678039212a361a6b0c4591be2128c6fa4d4b9b1a2066408881f0925039e0738dd71ac220646a54d67837e49ea40cc5ab1b1612a431c845108ba011c2aa854f1afe377c0518d670f7e206483c848a9acf452c17a8d67037649ea6a5cd611bae039c6c58d4b095211742288ddf014641ca6a5c45d0952352a6dcc05f084e02326c5c5ab1b0e16342588d6b1b160bd49eb914b1b72354c0bb80e90862023a6c5c7b9103635de24984a51be1358607385a51bf6358422e81bf1be5358607380470b4a37ec05c80a308a2378a073c5711bae15542a780e727be37442288dc11b16371c2498823103a1f0440b81bf248637342d38d7727c6122c30688571ac2010c89552439bae039c9ef8dd10ae211446e08d8b1b8e028c24981bf103a205c2aa854f0b9618e42d6848b008a490a9f1c0dd25394f862498dc6a7bf039c9e953dd88ba37229edc0dd016d4f4e6e48e0188ba37426f2c0a30169039e07384591a6f116c6fa40f98aa2154c2a780f89a3f0bd48a540f999f213a468f40e79c02375c2bb85750ae216342a693d3219e124c0168033006e20744078d8d08b611346b58ddd1a6e354c6f281bd27ba028c851802b01f2039a9e9c5210ae2116c22693d28593193417582c89c03375c22d858d1c0200e486793daa7bb15542a9804f00be10246ee53db88b24f6a700ce011bf54f6e22693daa19f0ff48678492a7b715c49e9cdf51bca362c6f84e018b4e361a073c03b213a11a4051850d01ce07b2249c64b0aa2154c2494df9814200aa6ebcdf927a6375a6fcce0108ba12a46fc53d9813a028c4094d8d8aaa154c6c653d784da47d29eac76f20b14f4e22d8e009a5f16841308d2e8ca3194416553d18912120463a45398a72155a9e7c3d50d461d226dac1f700e636d2324c0ab0c914f1603493c4a79b17742ec858aa7971a8436c53c9802a008c05a5011a02209729e3cae100e629b29e2c5c90839126e1fd849b01a146ee1cd91baa78715e42b885eaa783196c16c465d9d9a3af42298ec68cb3197432c8748a77f0bd48335155886a455232ac5bf04b5194e32a86530e914ef637683a4a777178c32250f1818e43c29dcc7f9104e131423f9247207a212a88ec36322394ede34c86ba86f70dec2f653b586ea454a9d9c1e708e5447603991d3223a403a262c13309894eae06c86312756411a9d8c7610e3544c61b3900e8d7f008c224455da262033c3128813204615743b18205015e1afc9d890350c894ec62ae862527661d8c322927727611afe3a185c50d7e406484e81ed00fe156235fc7390ec615c432285eb0d7e06fc38d5131a04618943b19130a7671d8c43c87490dd642729d8c1bb022d1346114829280ff1344033841e80fb01fc000807ca75f17143a445e5a4f217929d6c22105594eae86a82aca2eb45d419f406380c6106a9d4c1fd203d4e9e09d81789a6b34d41ee53358afe)))) (q (q (q (ReplayFast.packedGroup 6 0x271c4c240c58cca03144768a3703f61d5c43684ab1be2288c38485230ac521b60628a370eae23b40fd8665121e21b429085630e1320dc433870890db2eb44f089851a7a21b4384c70906d224d269ec75703f60fdc1fc83fb1072238451191ab0a2e03e40bd81df0e72284c6c884d502662872384c75707ee0fec3844bad8eae07ec1fb83fb06ce2eb4384c6b724561a6c4ea40c5818a12ac384493f935a13644d448f78d321a6c49f47c587ee0fec34c869b1fcd1c2633287090ea2157c2a783f707f20fec29989091182243407391ab0a2e07ec47f817b03be078439c86db0e760f2c23a84d5120a241c0998699138e23dc4f0931106ce1f124e3c61f1a791c2638488ab07f20fec93086db0dc61b8428b83a7138d1c261fc83fb040244048608835107a1b6c37088510ffe145c95f88e2818b1994255852f0ea20fdc1fc87092202158c45581ff03f6225c15a936101891c266f88751106a20f442887ff0e1207ec94292bfa622486c51047099be2238c3708708a5770d9c942c3b3115549862f290c103f6230292bc2b51171493e45f89d9142549261fb83f908fa4d844f546118c2211b2922c3c9079e27844bc5243941237dc4bc52338a8a2432917c5451205217621d885ca4371b843a98708a42f0f241e789e112cd47fe0f28748a3bf168497551c38d460ce2118c2170b3617cc8ef8230a33f28bc2948a1ea2d700948df513585e235da4efc5b726e527564df828b143924c649a8917123624c41a49318915722ac4ea89d987ee0fe49b049d593aa277a455c9e1057a22ac6f9847b13b1275627489d4a25f067491e4df387ee0fe46f94efd92123bf448749e1a08a0acc82282af1bee276423c89e0a23b14fc6f850eb84520f8c70e49c387f20fec4e180e713dd433e4d089990e9e182c69150b986a226e283cc3f707f604c40999065936a0a2c50b505f8c1647fa822c025002e02d277ecefd145d3f9e47e828b120d3bf62938a229c2b1d542e88db49c030fe41fd873e921324242968533143d24264858525121137ee0dd84bc9bf304a425e453b8a7637c26fbc63107ee0fe406c84749beb0fdc1fc862508e937ce312846c9be3063c8d54def81b241126f5c2d1052d1a361b986a307aa0cec19c81eb02861a343a44de38a5e37b26f0c2032391377e95d839d2189377697f8b3a9bb70b441c44dd986e243da0cbc17f0a62065a6ebc47d17ad2ebe2918bae8a23144425e4bb786b20d1c5db4dd582620d548e94dd19a462faa6e6c3611751367e2d08d9e9b930cbc97b4dc78d0e16b26e0c45b1b7b114478a4db18ae248ca5bcc2ef1aed16665bc85991e3a163c78d4da78cea19fc2c54d9f80724192539cc7b090a29ca6cacbf506c22eca6c6c22300be0fdc01d8df89b1706ec9914d8788b611447f34cd788f6335a6bfc47b17c90b3632682cc9aef16849174d758c4a4d926b5c0cf080d35862df8d4e9aa70d4c62d4d4f82764b52004c64d05ce00226a5c6ab1df9351e10693a69a8b1bd41d24d378bfe142c2244d338156180c1434d258d464ed2691c52d1c2933c69ba816a99db0d348be4ce78af615cc2f54ce1a3861e9a66dc65b05bd331632580f3242d32b615290a4991f0e5416f44718422028c23887470c5a4bca62cccb1166119c614f867110011ec61e681310f612c7e0628b2b08f22c7a062c4770189313e3a981810a5a355a61fd0c7086d3006307829297f70a0c142802116492ed6029859324812d1612b82550af2493a052c283014a4d32592c5790b020b7499646518a8a155a07bc0f70ca12bce2d085951f8521ae1b292d890c72cc41b18ce68b57313c625860f1a590f1e2bc85710bcd0e362bf85770bcd0c7611193ac862b15e422442978d460cea115c5a50b7a10942f5404d809a16ac20140f5845603d490d83d307a2300408b422ba43635d490e924881eb0b84431921b1aea34cc01f83c707aa0f5c1e880751b4e0c745fd8c13022e48740858d9f071a0a5c1858315037636c46ea8b4504be167c32681f30456067c3dc87a70fb21e0c07a82ca863b01d46d3921b007e0c746d8830b022d218e90d811710c600fc1e983d100ea06ec6d383bb063a0c2c6d84863a436045c1ea83d3243635d401f8863061636c412f8bb490c70f4c1e88c0090ab16d42ea481f8d9644ba40cc1f903fa2902408c7f910ce209c3cf836709121d5c2628133276e48ac88e91d30b2201549dc424b82760f543a4824b22a51cb609d83d50d564bb43a4824b867e0db41d19260801316d418e82670bae212481587d9049600241654729890630ea390cd7d1bc211446fb46ef8b3e316466246bf80864912342c75306b621c43fc93070fed19de32584968c7f2b0c5a0811117650e3e1a482c50d361b8c1c7886325650e3e3f287ed071d179629981f52181159e38387250c7d155634286770b15065e0fa91348327065c0c9454d8a9a0d9c1a78af28a9b2c241aa8c8e8a3b2db458b811118d9071e0e3847283a3124c2c584410a39012e0e884ab0095074602584af03a114266568ce083a314240e8451f94ae121c5f7450988b238020c9c1930055128e8b583de89171afc2c5441588da11bc3a081c783ce135207cc46d08de1cec8cf40e7833242e2025c48b0aa2153c0e384d91a02122c0e384d90aaa153c67880e701f2122c0e384d90a9e012c23683f713e2) (ReplayFast.packedGroup 6 0xda453a4299856a02c212ec575000a161c34883f507f606fc6fd421d83f64d0a08cc119061e45aa08cc30f023222ac4f080050aea13b400b902909e20efc1f1843b095a09742ba801720520fe41fd910313fa454c2fc8739122e24a428b866d0439097600f857d04ba17e414c430f823222ac0028575002e40a409084f1077e0c3c1f1843b9156278400f857d1a8e09742fc8920877f15d42be85ea861f0094839429991de24c4494421d924a23bc0e6c6e10bc904661ec800509da0fe41fd811901ce44741df41198b0e15d4002869107ea0fec08c85211dfa048425e4119a13228ac4ce8a1f039a0d6c336921b10ca4aca002c00509da001408c81cf89e2280208cc119247a073c1009284839f447400287510052007c012801709e227bc2928563106a21444a2860f236d046600280f989e227ca002c005225e03e44858119223a287a08cd12f000a03e44858a2f14561d3447385870aea160c2be84fd0232289c95d919f039e08741ef871f0fee183c890421d804a005c45582b50169073e0fc81f724ae22aa08cc00501f204620e6c3f707f61a6434d9064823311e450489d9090e22e207cd12f01f2046427484d7120613a493783eb07ea0fe41fd853b025215144fd89fd111e27b44f785290c1219748048feb20063ff42e685cf2226123c21e880883431d3c3a68a30830b154c2a88a14823313a408c88af09d24cfc481411989d2236406e8df3003e005c04489eb05c20fd41fc83fb120648bc29d812913de12f421d85291fca3b14738815500e63f346bb830f1e5103e62748a00818b030405f9242800b44bc002400b8ea207d43d4400583421d4406283f507f600144608129097a148429f88e30dc2002c23b88dc801723ac2a785870aea160c2be83f707f237dc46583cf11b213644ec88df112e1a640ff8563001620ca002c1a1018a0fd41fd8005121a04a425e85210a7e288407c8a1b09b227f207cc1fb0ea2158c419813301f21cac08c818388ee283a08cc1fb0a9e37dc4ec8981117a02fc3c18187075a273207cc7510ac61b84419854f07ee0fe423b8a0f1bee26041e7800b8c22210a002c1fb03421d44062855f0a9e0fd41fb83f907f600143cd879f104a20dc2b18521097a04a43e2890901ce46ac28b80f911fe077c39c89052406135423384c5120d00160fd81a10ea2031417083eb07ea0fdc1fc83fb030a0a2c14c861d025212f4290853f0ac620dc4198867105a001434a86970d32224450a800b0d7219ac0e791d302b200bc08c87910f2a1de441f8807087a0ff46cc8fe08233046483781830a09002e34c872303f61d442b1883510a21ac4382860f129900160fd87510ac620dc433882707ee0fec14583f507f21aec0e680050016086410e8893112204cc6dd84c523a604643c887950ef2201c323888308763e9c7b083251f7d07363a881fb0ac620dc43386b70cd6199c35d8833105a209c1f581cd0e4a16c40e791d302b200bc21f91e1142a141428180ef087a1e6408c443f805e16c4079906f0f221de440d883f092a186c32384c4839f0fac0e48133025e28542829147092a10f48fb41cd8ea207ec2b1883710ce1aec35b8833105a209c41c854f039a1c2421f815d039e04cc327470983f61d442b188330a9e05646dd81cf0c9f4aac50a41cda3c228543708505039a211221fc02f0cce20dc413883907d60fd41fc80f320de1e443ca87791036201c33b849511061b84262884500aa191c6df843f0eed18760fd87510abe0fd41fb83fb0f8a241c09991d302b201b408584bd09f614842b1883710ce47c435d429986ce0da445583b311dd06160c2836906aa246a0c2c1fb0ea2153c1f583f507ee0fec14c84bd0a42158c41b883310ce06144168dd502ba23f4446812d0392073c099812f0a7e26b44d884d50dc2451c2828693108610f432786b70d7616c424a866b23ed0a66085812902b204c447e418583f61d442a782e107d60fd41fd87e7030a193c14c81310d364bf43f491d702b21adc10e80f10b2209a42da8053021600bc83784bd0f22148481587d9107e158c93187b11066187490142998ea20614327882705c20fd41fd88fd025212f4290829901e600bc08c87910ef2206c24a84c5276e11dc323464f8c9e199c35b42999b7624fa0c2c7e7104e07ec17091e1030a0564098893e830b07ec3a8854f07ea0fec085802f097a14842b18833107a0a6407781190f221f640c28709030e24fc3d8c69b25fa0b3435b418587d60fe41fd80e70a7e23fc44588fd030a36ac8eb4299905a148401783f907f6141438480e70a7e23fc3e288fd24061aec97e87b123ae0a642d880f100a209a412481190f2e1f1a384ca1509b227ba0d0c8ed146e07ec3ab81a10a42158c419883d0ffe271c487853f14461c244878187075a27424e3c3f907f6271c0c0817f1446039c4e849c791da07ec51b8757034214842b1883d0ffe20cc384c8ed10da28dc0fd854f0e12261489889e08e130f3c3c180bf018e493a0d0c8ed146e03141fa83fb097a042c094890f0e1220d437381a090db0fdc1fd8133026227520d0c90f138e07ec43681a0938f05ec0c091ab144521b6487855f1dfa46ac0bd819e8e131d5c0fd854f07ee0fe41fd88e11446446c8d5851713a203e40bd81df0e721b6c1e58a1309aa11fc23e8a1d117e28d409986990566)) (q (ReplayFast.packedGroup 6 0xa1c1e7cf4d1db50e46073801f011a15f412d800507ee1b5c4fd892111b226a4159807112de08fc1c88f6b04de441476f4391811a26a44fd82b312de08fc1fb902313d60fe41e78f6f0b260e421e7c3f507f2118c7b04391847e02fc00286af0b66174c42490f10ef21f5c952840c81cf0f3c46c408d800a02341b7837307ee0fec14581850dae039c4fd89910aea005c81488ab07ee0e4481182b3087600942c18287220607e405f8029003e005c1fc83fb124227b44a2896f13d64e64099822904f20f6c4e187fd0fea36443e990f104d23ccc2808f2a887707e405f89ed02663dca1c8c8ab03f202fc1c887f90f3e0f3c0ae813313d90f3e457807312410e4645580bf201e0c84002408d800a023427789fa811b0e440468005087603148818df721c60f3a21dd0e303ce37d41e7c185124223641e78073115d0f3e05f83f707f2395c72c846313d502360468185128d023600284ef0722005c00f808d220a02fc012858307ea0acc1439103077e2484726845b21690efe9c58e5c872313cc00240bf817e039e002818509e6236205fc3bf017e0d040028587005215f41e782dd07221a8c07389e12659039e07383cfa08a06141e7843b2492140a21dc3cf030a41141a0849511560d8c9248928879f0614822834108760f3c24ac5750afa0f6415a85e909290f3e0c283cf115510ee282843b1155141682282b5217224b2281c9b506a224a2271c6cb0bf1125600286a30afa2784455876d0db20c14996449189c6001221fc76118cd10ee1a6836312350f3e1b18920877f13ac002432189d627ca05fc0bf06c60726490818589de0012073c36306b2245a062c6a3067902fe45583a9074e02fc47c835d11dd02fe1fd83f901ce0fdc4f088ab06820c841d483a707220a2c0c281ef03920d7408883bf124a0604062886d130a22fc1e780bf082b1e0c3d3819e818b07bc00281810a5a46e43d386e7106a0fac06284eb20f1031600284eb01890fae3a88562877f0ad449a8925125a244c29686e103021d3c21f41c983de0fec1fc80e707ee0a2c0c280050d4622ac1d383210eda27842be89a11332259c90b89970a5a060409981c911420ad4881932d067a0e5c0f59327279d072605f81c887230e444c4835d12350e461a88347122d0c861d588aa85ef1b7c36e884084bb1a6c1a786b6830706042958d5681f307e49bf400d8a86155a002c00d000a03e45154005800a00340c18a0f117a12246f98a308307003400288bd030611fc5154183801a03e627489fc800b003400280f9145500168c7800481f300341fb83f926c2060a006c00d09b209741fb800d07f20fec20a936a801b003417b8a1904ba120c07c42f98b26444c2d9880885ef097407c800d1be611dc502425d801a135c27489ec81f3003450b84d913e50036006825d09da03e212ec25d001a13c4167c8af08fe12244f58df313f5097600684ed07ee0fe4278936126d5090e3b2912684830d9c96e40c59216491445c8181018a1e0a0e7c75906ce0f7a0e4c7b30dce47f2006c00d2479068688a9344825f164491f884a801b0034002812f223e26740d084851141068688f899d07ee0fe49b08477132904be2a483f507f61a3c6fc400d801a04bc473848508ee225c4ec88dc825f04bc88f8004825f0034002812f05c200a41fa801707f604ac46084bd0cca068447384e911b1068670088e305c21d5c470883710ce48ac1df88c2825f003400285490a8614f446088e723b6238a006c13306c21a64002800d11561d6483081f90eb20d841fa83fb07be41dc3fc87fd0216219c41c86b70cca12f429085490a8644044854119a3a2415c190400d800a0edc91e40058232258c0028119134228dc09788ed06c221b42c385750d220fd41fd800d11561d6416781f9121e0f7c83b87fd021620e425e85210a8a4404517400d87c600942c183d913c20a1c08c89850aea005c0029029134228dc09788ed06c222542c3869107d60fdc1fc83fb220624d41148f111e0e3bb47848edb0cde19a413c827d04f60904121823f13a21edc4df80e70516288c50e84ff09223c2c00684ad02263a2a097c1cf0233001408c81a11156235c0978a75119e07e498887fd107207244ce84e913210726880852525fe266488e88f8825f001408c81a1115609743a988d70aea005c81485870d2204bc47591cb0ff21ff43cf8839059e24340e4911d1456466c51042cf80520fd400b83fb033a2204095933a83930fd41fd9233097a135c0858a1b0266496a097c753025e072469a92b28393161c2ba85830afa0fdc1fd86990d36237c14588d2825f19b43a983eb07ea0fec8e581f926521fe43fa86850e461a5434b869b0f3e1f8c3f68607271a35e429084bd0216496c17c82f7039204bc10b828d0ada0e443ee82ce84bb1d4c2c385750b0615f449d88c712aa23dc99441a1800a04642c385750d2200a42c183f50afa005c1fd825d025612f40d0893b118e2554479935b03de044438f81a30a6e25420d0c3e307ea161c2ba80050d220fec00b81190052097409584bd0a4240a41fc83c301ce10ec30781a111d6233c3368fdf1daa0bbc7a041a18b0e15d434881a1092a267c47c81ef219d12561b092968343068453a890d144228c40f781110dc2060421fc60b16a910ee12e8025002e0a621dfc30f11d60d7c467430f86ba) (ReplayFast.packedGroup 6 0xf7489b81f90682249c0fe88e4870b008c00a831d875202c20fec34b21ee26ca0abc21f04420f8c2fc40e19d2e0b9477f40bd82ae02f4070831d03fa11fc44c431d83460acc491847d125507f60d1892281c302f418e8926817b055c1fc862705660c7405e88b7115a0fec15988ad09aa13c411082b3056222a445d8365201e1fe44338627043e03842e585f90c8a0e141c340e18ebe089411093b711621af46a588a2817b0884111815707f2189c15681e705620c740d1843b13ba27c405e8495145a1d8c9dd8a290eb24ea205ec15703460fe4110862704460ac415680bd03ce10ec18e89dd03fa1ff43c784e711ca01cc07044f5a77a0eea273c15703460fe4110862704460ac415681e708760c7427889f089ab0acc00e8015217d12563a993a8887711fc21d89e889231d8c322443b93ae0894110843b1a960cdc19f8a0306821a8c8078a0d1022124221dc9d7135610ec248c4f111b510ee41887f90f3e01cc6ea8a0d07f71da49dd43f9863a055c0d183f9141611dc51243f9863a055c0d190bc87ef33d442c8d7a87eb0894110822303be07848ba431d863a055a1c2c2250442088c3998735067e0df60f382ac863b4f240d182b3270a03a488f831d06fa0e144ac860f14650e16306860912c10df610f8577044215fc3a28e4d0dae179a18ec92b08f2248a0d1c0d90c620c720abc1570572001449b815712da16242bb85850afe4e149e481bf22e225dc100847712e235ac2ae848b13060094307852f034625aa14cc5252131056e088807302b507362f1905883471b8c8b74157926e24541be88c907ee25a40988299034625ac1108351039a0f8c1908965076a0ecc4c188f5070a1a241fa8e2302160fec0ab43858532087c3448f10839b0e141fb8969039a0c341fc438587ee25a41be81a312d625941c28320839b0df446483b50766260c0e688f487ef0f8c1be88c9044a08846a589730266068c4b591c306720cdc4bf86930e82079c1fb8983076e0ed447a896502fe0d8497c43f786fa23244bf81330532068c4b586e30e9a0fdc4bd843b092224da21dc37d1192154c0d1896b079621ec43a88271086131430b840508e625c21fbc37d11920a6415a889d122a07dc039836925dd0df6112822106fa37644b4437d804600541fb8965076602c41fb8965076a260c21d837d076624dc10f802304420ad448a897b0c1646fc72644918e9e182c38343f788760df40d183f712d510ee1f1891507f325fc10f822306a60fe44bd838d0ba23c347c28fdb051a24da1fcc1a312d6008c00a82b5126e0c844b28391876602c2190c2c507210a661f1832112ca0a644c1866d12fe068c4b582250442470c4b483f7858a24dc48a8391844a087c1a282291df10a6614c83b711e90c8614c83b311e90a6614c898306420ed44b241cb8f3a1e84373878d03950c8e011801501610c8619188c9064225fc0ce8027002a0b841b0811102560f8c112821f1d4a0bac7454323864225fc14c8983034625ac112821f04420ed44b283e321ee25a449b8349058a3be411489148643199414c8983076a068c4b5819d004e005427988c902560fda14cc19d034625ac011801506420c8c46481ef07f2042c49b83fb21fe1eb443f8391053225ea1fdc53309d625da1fcc665034625ac1fbc3e307eb089410f822123860c644b48965068e0b140888ea486470c8437d866506450e463a7905e86470df40d1819d0786089410f812706310c863328225043e25fc3368965039a232409383770631073629a891503de25fc0d1896b044a087c1108369064207344b48d4b06d625cc18c813326e107360d1896b12fe07bc1908369039a45f2190c17f18fa1e720abc1ef02ae43fa0e6c21f0aee08842bf8073113a0f8c71282b50bcd068e1d38965075223d4012897503020eac4c1852d039a23240f791b90222068c3d7897f09d60c844bb41cd92ca07342768976839b0eac4c181cd0cda13cc4bf41cd8756260c1d488f5004a07344ba4321804a25d429381f5107a0faa012c19900490b4e387871d0e190b3e16983a483930014057917e830b168494c415d8c02441a096d3b7241e1312073c29f057102fe36086c90e9102360de80a318e100a600286f10dea4f32012c22504461bdc1d2401f856a0e1a00bc59d07f9001600284eb002e00940024017802e0014277801e804b13bc4f9401fa4920b3a00bc01f0392005c04680bf0052039c248812d13c222ac0ae82b5114a0094459889f112e04d411f91b482bb13a492b412d892200141fb815d20460acc27884f5030a26d44bc823f0259061605f8201201e1fe43cf87e7030a26b48a888d2830b02fc2c385750b0615f40c288df2672232a0c2c0bf22f9057600285e307ea0fdc01290e3086d039e014801f039202340c280e6825b02fc00283f707f6282487887d70f3e1f9c8f38a1709ce1a8426a88e7025a07e40ae4185817e00141fb89a9115e408c15989eb12de031c30f823f053a1f5c3e987e70fea479c41889ed09c227ca073c8ab056a22ba014c9fb011a26e40e48017017e001424884f109ea28644748a270d3e04d48e9879b0f3e1f943fc8323047e25f441889e0804b13e4002401f830a037400282cf0641005e00284f3000a13bc04680e7072227ec00f857d04b60acc05f8029004a160c00b8921135225bc11f9105128a))) (q (q (ReplayFast.packedGroup 6 0x4d12011c0bd047e024414a8589044a088449e8d4b129608a4011834107c607ac1ba82b9056e250c09d895d02ae082c07181fd256e1a64478849103e6172c0654023812224e41108225017a0a542c4801d043e15dc011857f002a43dc8e1932d118a1a4c190808711360aec058809700e60fe434881c2845302441108225017a08fc49e8295004615fc00a81a9118a08a48e1932d0d26099c190c09112ba087c2bb82210afe03a42fc85cb0bce154426a42298122088411280bd047e24f46a5894b03522314099834107c60dbc4a1895d03f2090434c8269019506a6112822106da43da048c0bd052a008c00a83210e0a024405e823f043e08841c88edb06960e1413c8321045203a472684e7056a06a401289c089cf02f414a82b9074e0ed44e5860b139d06a610f8391044202f4048823f06423b6c1a58353070a09e411481a902ae0ad44ed89e3138224040c084f7075e277400589e687230c8407486dc870b02f4048823f043e088411183851dad02460d48225044243dc1908229043e088c27383911dae024404289a687230e4405e44e78352089411090f7045202f41c2839184f2268c35c83ad004a0e9c34643858642088411183851e8a09ac07486c8870b0c84111826104be03a4720432184520c7605e829500460054133c391056d08a60d480bd052a08940118221002a1b0487b8669056e0aec1338321063a262c11486b0864302f411f801d0442088c00a838b04f20c8427386b11e8a1b741a9808b0bc629d2133c0bd003a087c1118015130e08a41c289a304f23bb413386b706be022c2f189ba8cd306a411282210d8243dc05e8295043e008c00a8669045203a472686b704f21c3436f82b50e111c3605e821f044208fc1a28eda8e13268c4db83ab0e1919a60d4822504421b0487b821f130e19a44c682b50e1203a42fc47098aee15fc2f484f907191b06111822507c602f414a82b70572055c1dd83c5277a079437683d3035215dc2bf86c10c821b4c27885ea8d8300141f180bd052a0adc15c815707760f143b181a90b1215dc322904909e60e02273c0bd0442088c11f86b10452139c7a5826d1e891ac605e823f043e08841118edb1dae0d1427341a98d6206a40f580bd052a007410f8023002a0adc04386dd01620ea435b827909ce229c46a807306ba43aa35bc21f0442088c0488ed68d6306a40f586b1044a15dc110857f01d21adc15a85e7238602f410f82210dba3934384823f0d823b6a384c0bd043e088c4c389b711a2182c1ae89bd1dda0eac13c89a28d6f02f414a86b68d73268c1d789bc8d1b269434688fa8d2f03c432687e0835302f414a81a90d711a3662789ae864702f414a8225044215fc111868c8123087c1118eed04ca02420d4c6b103520ecc1f183b5074e1c2435880bd044a087c2bb82210afe393419182b50bce470c34b823f136e1c3630589bc8d2f02f410f822104463b6c76b82790d2d1c2605e8295003a005438482b7010e0f8c36e4709817a0a54011801501d21b74382c3e30dbf0ae40ab80b88dbb087c11082231c9a0a34364826104d63d32364c2210446390412f8e2e8353007400a81a883d702f414a83e303d60ada360c351068a23320f5c0bd052a0f8c0f58157057107ae00280bd052a0f8c15c8589044a15dc110917907120eec1e286a320920cfc0f58d548d7b093424846b1817a0a5435883e30d730adc35bc2b902ae4e12358c01d043e088400a90f30bf11a5e4d1835111a9099e10f822104463b5c1338ef48d1b0cdc99681df0e720e92334c0bd043e0884111823f06960f3a280cd4b070d134601f8d8104ce35ca0abc0e902ad078e0f191fe83fb089411083810a0249fa0abc157037e087c11081fd0aee15fc26885ea82af13cc110821f02ae13440df81fd8cfa11743a24157844a087c2bb82210afe07f42f585f902ae0e1c6a58495a67e13ea0fec7690cd20fe410f8221037e07f433e9059092919a610283f9017a0a541128027003a087c2bb857f002a1b0c36b881f265a0ad420181af03760c6408b927f0e7a038c0f684db02911976294885c8c9f1db4346461d8dd64dea2b1c7590ac5154e1518552859f0644167461186de37aa303c103191d174e1b88d468b9f16549eb45cd840220622d8c0a326a5161e05091ba81a3001414a80bd01a1160e1a492b48afb07ec6b24575a74208522b6c3d9154d158e1b390608aa717f4838455186ce4b022a7c3591101151e2a987ea8a7709bc7374505869a4802281c7590d79140639c833e89a307f41fc84292046134423b82b513ad134684c849588ee14bc50841fd892a0fe40df91fb145a183c26887d10ff607f415a89dc83fb1d4c0fe44d1817a0a44268827913360eb44e44495892a462c4a94495892a135615a8942892b0fe484c852f12c10fe605e84d507f2151c2ae849504f2254c23b8948892b0fe41d8855d0a8e12521fcc3b707f1139e05e898b04f224e226ac3b7017a0a5415b83b107720edc05e85470aba135428084e71286046c4a444e7876e0ec42a3855d07721354280822909cd140605e89c913ba281c1ab8d8f0faa1f4c3f787f503fa0f6c38e915a89cf15741db80bd227e275c6c7913d0fa9135605e899b131a046c4c94495939211dc4e2443b819e204a14ed137214e0a721fdc29505790fe605e8295056d07f61128221203e) (ReplayFast.packedGroup 6 0x49320b9c16702e607b2468c88b0169233e25c81ec919b03ac07181ec9183124c46048c5918a2982465c0ff02912326658922318b123164628c2e918f1b5c2f691fb09f5231623f8c3291871dbc27d45898b3e00d46b6401d8036007400c85d90b1123062ff844a8497349445685eb0b76092a1efc6cd061a46ba13ac27507bd22fe23f8bd6917b4de453e48bb8dd6066a45cc3d300521d2245bcc6f18d211f463648b3832a064401244d389a64642458c879268d22be0ed9164915b0f5409d81ec9157081442e48a9841603340f648a597be294c5ee82151bad047e1b6811e910b03441564847853e34ca403c06500c207b23afc1e1215640643148472859700d400b8807108e200c3ec80f10c9a22943af88850595229e8f4813f094122962d0921e8e5311e439448a381b24212450c6a31da5179637185e4913f227c61a86091871227e306860f1a21227622384450bfe146a390d01d174e29d41a78ba88e1f1c8438746b78e421ada44dc721232d2266390909e8a8f1c842a340bf8e4202fa44bc721278122563908de091271c846e448918e4241420bac72102e9029639080a4911f1c8466d424b8e42092a446c72124bd222e39093548cb31c8432c46538e42194a441c7212021220639093ce82c31c840b048798e42499243ac72124f121be39090cc90db1c846aa465b8e42196a432c7212085217639091c882031c8408041fd8e4207f242cc72122f5016e390805a85571c8415548458e4221e2420c72121bd1b4e39086d283871c840e146c78e421b1a418c721211d058e390816281f71c8407d48258e4232523a4c7210e9107b639081ec90331c8432c9294901300ec879469da08e464a261c7210d6e1072247c48f0d3a130a343c6871a2d1fbe2bd85730bd11cae81e8e1a8e431fbc6be872b0e4212a46e1845b1bcd1fbe228844d0fdd1fc60fd86991b891fbe39587210952374a3f5c7bb0efa491a3f2c5730bcd1f8e0188d928fc309bc6bb47dd8062098487047b78b3a1eda3ebc30104691f563258d9c8f8f00c48ee90b10f8b00c4029826100f51ede17691088f6b12cc36c40fd860603f23d8c16f0f5303a482d412b82560d741ab8b0482572af41ac8bca807b00f409547a1876e0b023cec5bf0bd11e6e2bc915c8f3342542b888008f2b15c484a478f89e21e3636691d48ebf167c17590148d9313bc27883868c3f48541c0429d83f21b22063c0c70c3e0a72059d2290c89022e01d80b301151cf600c808a8cdb2fcc3368bf08e5b003c059472b9afa11742278de68a23142c28843f786ca17441fb44d19b6e134238fd36305ea4d72343c55f26f919e6343867900451c3e1e887710cb11c3615a887681fb03f46c5470985e60554662470585f60b6a36fd1e50fe244b236ec6db07491b0617a8ea48ad337fc01887b90f7e1eec81587890efa15a418d86c08d9304cc83b43fb8c6a0fea360c5d7241601ea35cc01512211ade03392668d631a043b0861c8d4b0154849468d81ae0092334c0ad015e04da331c7530c1e45a2315d2c9208e4f12201c5a5008e109420145e18f6a102a24bc0f3092d17062bf85770bd5162e00a891c8b1317740148493033507960f2872c8ab71d64281834f0d3621ba0d5c09f035515563a087350db1151e2e093ae800b00146d344f7800a15520e8c00503a1124e002849289cf00143524193800a064a26ac005230112e6002917e8917001462843f9800a457a05dc00501750e4600293cc870b00142f04375800a4b92191c00524b10c860028662863b00148fc4267800a47b2064c005019108a6002862a83fb00148cc41eb800a43e20e1c005217506a600290a8828b00148134137800a04da043c005204900ae0028144804b00140154023800a162a00ac015063a009200ac015012216242bb85850afe008c1a8835312be13cc4ae40238122008c01283211282005405e8087076a0ad44b0895906ea1b8c30c874f0a8e136c4a54157885217a2043c091004600941908015007e02f414a82b91286055c11488f10ec609340f983db0ff21fd43f387d323ce43c44a589490ab6408c6b580870dd6132c3a44087800a16242bb85850afe122a012c015012202f414a8939068a021c15c82b71286055c1dd83c511e200940f9894f07b61ff441c912512a61d7c4704087802a024449c83450046089411083e30e1a3d3c17482c505d63a644a08f5f004a0ea41d5894f11e2258425c852d1eb100560118091044a00741108015127a06a449c81c3064643dc8e188c506ba0dd40f5889b010e0e420d4c0910442089449e8d4b1296008c05e8295003a005413381a903fa25741b48375070a0adc44d808707c60e460398e30870b02441b4832112821a6409982e1004602f4112821f0442055c15a822911e2250c37d81ef02fe1d642a8824107ba09bc03887f90ffa1a3c76c8eeb104e3644326812f09890dd6048895d004602f414a822112b20ae41c685d107c63d6a190c3ad075e00941d388f112c2253c6278942839b1da40e642678b1215dc2c2857f127a06a44af422982ae0ad41e041fd844a08841b791c283d7055c04888c5061e257449c8027002a04ac1dd88f1056a04444ac838d0ba23ada0e1c091017a0a541a083e303d60dd415c82b7128604ec4ae81570eb207f41dd88f107ba00940f987fd129e20e489289530a4e)) (q (ReplayFast.packedGroup 6 0x13c18393c3048a3c7407581e5048e03ac32093d91ad611642248f390a16495412542478b7a130a0f2c04f212e091478e9023089a07947964245a12e013c18393c30c8203ac22d8245048e4f646b5845d08923c64286850b049711a443742478b7a425c075830709850916027845b212e408c6de81e5a786428a03bc3c5078201b617d895e809f0acc4d78247134a339c06e80e301d601dc2de85eb0b1a168c027806d01ea3d9c7f7929905d60bd41708fa913523af2036c0dd01c60ad4320864301d616f41ef81e50595013e03b85bd0bd6163406e9097134a091c07582b500da39345f08bcb009e3d9c7e2835b2531013e159806d212e39345d085bd0bd616349e180dd009e35ac12283d525da107c4a59019268d091678b8bb91eba0914920404f8b7a17ac2c68d39009e490203bc0dd212e266c4d2824701d6190c32082b501c600c410b82b32786339c811938f0b8201dc7f18f8f1ece0fbc1308ba100f22f5c13d82790f0a118c3bb8bc520563fa407689df0146112c18d870512bd01de01893c319ce0f7c18d82cb029622b41b6824b00ee06bc97383bb0b4611343c2838b21461f6480082c91f5d0b2e2e5878d07120b8417d830b030a3d4474e8f790c9a0b2c83543df8b420e1c8d783df02960b8417d830b0fba3d4474e87b71ef117069c7803100da39345f0807917961e143c3902b0f7617047f18f671f8a0d3c4ef45c1a3be11341ad90a31fa1091e15989af048d0b3e007806500c203ac95381ec848f269407482471cc9079645681af03ca2682123c99b05660ad43208643048e35449e189a2848f168401c80eb01c6170467390971cda091c4d8898f11d6052c456813b06da092c04f81c925ce0eec2d18e51059e3a0c3db80431c2523ae4d8831b0f1a0e2474182e105f60c2c72888eb1c2526c61c391af07be052c17d830b1d0639443db8e12848f38f42db80571cba393478b8be117960c6c1ad8246934b0acc4d289af847a435c8ab803f135b050c00789aba54e23324d3c26b05e24e4a4d2c28d133603a44d28ce701ba269c2de85eb0b46038c075845b01ea3d1c7c88b7f05c20bc417582f51f023dec75089a9a5ce010c0dd8162934f0a344cd82b301d2269406e9023056a116c7a38b7f04c22f845e58ba117ae1d641ad8d8907b926964cd845b1c85268e2de92b9119a06bc075888b0c86190426193471ad6107c22484cb0a2a1d224d0d347083d267e721828d1c3d2676710828d1c89266e9e182b3220d2666048891e932f0f5401189150cb64cb24cacf631615130e69c92af0985254e36187690446487445c88910c02494a08dcbcb17ba2f5c08d8ba091ab1adc46a81ec91eb0e2447a42fd8d56051c19e82fd1a952546180895e82bb25441ea815d0732254a4a8c3d5050a0294300895093272adc55d835b1589264612b82550ade366a4c6c72114ea0d946a9498b97862f541a78bf8931317e4268884104ad261e819830126590b5616a92b6930b16ec3564983849e00924c0c1bf12c925fe925807c8e571cac923497d83ee292a4bdc915067525e61e0934b07891c3e1e8870f0ca612f24bbd16d02ca222a053c0a7253d2486329892092eb259c1e041e983ba07a40bc4965878a25941e049358d8622e243cc205035e02bc43c88de923b2d7c49a9313123a183c6e88b3e923721d485042cfa2ae009448d82ce92e72f1c3718bf292e3176445c81c3078125be3aa86ba92db1d5c3a68d2a8deb16742d0938d1e811bc61d286f10de91a462d186530d2106ae02181aa92d70b441e0496981424b5c904496787a61d24495c8311255181639c860491fb23f4052496585f60e924b1c1010941135605684d48c0b181448a4961820e12f24afc6f7259524460dc891092bb00ec9568898928f251c4404959911602e24aac32705b5241600c890492a707b44a8c32d0e91253e1d283c088d3134c23481ec91431db4450494da12a15bc996494b8d6e107a4a4c80704a9246e39c8397067d1c4e389891a928f1ce41cb833a928b0f0412683ba85db3c4477c82ed1d1508ee1da83ab205e08ec0088db2928702bc46f4941867a0cfc17d8388927f2f2c5f18ddd17b9242678789091d7110fe351836f087d24f63b08880927714cc6dd493986da31e249bc34d178524d65a18bd5158e2fe49a08bf29263210412d492d86561d220fec0fb03f924ae378802292533ea41748ebc924b0114946492383f628f2490c659097924765c08dec8deb1bd40114907851215e4483491b8e2e1d2248bc60f2399245635486a70045244e14a80bd07ae0a041cc813703d92436241890c9223075405a81491115243e2ff8748921b1214961490b8ed61592484c2e91f45241e2c086ac920b00840a44903899e13ea480c749074a196c35648ff87320eea47ec39903d923ee267814891f307840f380d11c7642ba3cac795220d23de32f86f889a7019c26948f5a5da13ea479c0330b262132478c16502da07b2004c6b30b220022477c4cd086d23b604f80b085f3193417c48eba44a23a6876801691cf1a8c36c48e5992e0d5458848e38146111c05c85792156220a0d8c09f036123861b392cc910708f401f81ed028a220a46fc25b097205140f648dd89b6357a46dc7390e621b6227cc4cf0b8e0cd40a484f90d59236607993be91af0bd46bb48d5899a106a469c0530b6a) (ReplayFast.packedGroup 6 0x13c22d8f8c873f40cc123c45b133d061608d80dd048e06141f0839f119a22ce02392a6873f037407180eb218e011c4498f0d0b1e22cc2fc82cf073d22ce426802f09623a2a449d0c7008e03ac3db8443028a114422e80a309523ca2221c1df129217e4307898a87c3046c21b899908860f844668883808a4a9a1f0c0450466077c1f080ad0e311f6613488f28e330c044a74443886e110c466878d0e323c5a221c43708861e3622d93888887110c78b4185830a011c8638e1d0f6e1e344d547b78b1602444979321069e24623c6c78d028a028c70b478d90ee385c05181368f0f3c5c3c384438276051c27d4185888610dc1f7878d0466425480d8301062215bc4a682571e2e38c47208e551cbe393c705821903091e3622d8e1e8f0f233438cc33b0d8f06bc1ca83c0888738a472d90c7046610dc180894d1e2d091e146859b048e01540278f8504d6269c03a8f9f095e10da123c59b051a089c1df8e4b04da01d49238437109e1f042e784b11c0d046e07580e30236028411180eb01c6091c38487951a663702123d1070af2028411180eb01c6110c3848246809f00c4027424784ee10dc123807504de1b1c22d8f648887441c2bc80a1044603ac07184430e13011c382c8fd0d43051409b8386888709dc21b844300ea098c35086c7a55223f2350c45b1c65046e88385790f2a482405082770446037417c85f900ea10dc02384cf0b82046c7ab8f051f92395c2cd844580620f7a08dc7951a66046c1cfc4511e0d01d65eb8ba117962f7403a8be285f3095c449932c8237441c2bc87952412028411180dd0b36046c02384cf04ae17e41cf924710921de42e0844500620be2222cd330889170643b872106ea04dc03544459cb2386c718439f9a6611141cf44cf84464cb444983f8888b015412b85f9272640742288fce873f34cc2288e72823710dc13b811b265a0e7c1688893115a23d208dc2570bf2046a221c45b1cc50f8609b802b09f50f7e13488d2860f0e1c105894885f3163c42640818102099c165c8b30781092e13888f2830b17d417c40f592be0f0203acd8f214e0f82027c26f10990076320801d00ea03d4027909708060c1c2f189990bba176426740f5809e178c03a8d6b088901d600e804f0bba17642f19097204601d46c28641133203d405182ca81eb425c00e8075009e178c796844d24ee3c7203ac641003a425c02785e300ea49dc18383de80eb013c2f19277003a425c6e04027805e1c2200ec641004e028c2218403009e0acc964801d0bba17642f1909701ba03a44cc824b0b820f541e9803f01ea01d413081851b5a2ee41628bc48b83013c2ec85dd004e178c4cc84cf912217fc249909c8497092c2ff8493089111162ec8e368887013c2f19097004e028c93b84430d7e045a221c04f0c82178c01383df8bb2028c81185dd07bd092e7328d510d8e1b4c7418e4d226a3972013c04f0bc649dc02785e3133203ac07182b30bb2009c8ab800f00324a9c4414027803a009c07484c30496013c2f189990c820acc3b484cf04c22e8413c89351789092e7c7844d1f35009e02782b301424d444a9401d809e110c1258403088a03ac32082b5003a028c2ee85d90bc61da43618891257249741ce81af0a2a25c4013819a803b03ac2f185d908321a8469c86b710de06bc00e4443809e178c93b8443088b116c07a4443809e408c12585e3014617742ec864107bf2664165c8c11121092e14682b301d60b2c125853d22ad0b2e90e84511b41092e32080e9009e178c84b80dd08b61b2c36b8953049649dc2cd828d1e8e4e247c882f12531092e14685e324ee390a027c04f0852092a100c201227509ee7e289091aed092e13d9097049636141599023009e177c2ed85c11e5a028c69984432146111443785810b0a0f7c0238f1d08b20b2c79c45c1889a10bc78e43df81720f7c0c788cc849703ac159824b0b6f08f48ab803f0a7b003c95388068497013c21782170c86190415a82b301d2408c13d804f0bbe176c84b80dd0a7a34cc22185b700624e3c2e0826100f21e1438280f51fc63e3c125886e8e0b09ec2db938f006203742e0826100f21e2c40591dc8b830374027827b01d20acc15a853d1a6600fc7b3845905963dd22dbc2b301ba013c13d80e9056a14f46998e651aa211641658e7c8a7b130c018938f099e098403c87850ef240ac29e8e1b13be3fa418d8185203a0b841c08fd08a7b3f8c2268ff0899f2d6c7b344c39c1a3992125c0f520561de4261824b0ca63c7a261d02b0ef20fbc02b85b71a9a092c13e919c859f0884471427b84f608f401f82b3059e455a13dc04f085e09ea206c0ad07810cce7238d671c9109ee027909704f60ccc183845d08b6114478c8f1508520b2e05181bf270a34dc43786430c820ad42ed9023088a0b2c29e840c897f0b2c206c40d07810b2e16582c9919a133c164440d814602bc0d790a3119a16041efc4cf028a2612199c27b01ba0a3422e845b08a23e2c7a38f89037e03a415a912b1c86010c5bf8ea105c20bd41e287191f210b2e0cc90ac859323341d28333120109ee15990971a66370405082b3241234cc07480dd08ba116c2288fe51cc23d840df8b7f072602e47d3804305d23aea125c5b7081a277c25f831b1309013e93b804e848f0a34130811a848b4a8c78e41e586d20d8c669404fa12e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bb43a587370ec61dbc38688d503921b1c1e0895f1239013e07580e3056600cc90e804f00ce23f2027c01d0566487407482230142013c883857901c6464c019842100ea03ac47e40758056011c477404f803a0acc8838185241220c43b7921d108a15e407180a123261e5413b80eb01d200cc96482b5083a019c02783870bf201d20c2c7331009046e11f8504814b15e4210404f814a0cf46ed833e8067007415a82b30c6a037401986450c4603a407180eb0236013c7fa8e6d030a3c948638233212a10dc2c685a9043106163a380dd006216541ef8f6d044221a4007801900ca21e44ac404f803a03a408d80330c8a0acc3109023056a18d406e81b1218e42542d4818520661d042aa804e83630074074811b0066191415980eb0c421d1c811863501ba08bc02390a3048a091c19985b31e5a118c22786471e721de40d884b510923d042c885d50e8a201c4344247848a015479e8fff0062113c80481bf268e21a43a28f7700f2205470d42459d0238ac73a8595089e39f40df934710d21d143958e3c845f0074074811b0066191431090230c6a03740c2824b066609120c2d0a30985046e00e80330c8a0acc0748623056a18d406e811b218e08cc84a84370b1a16a40c2822f04331d0410c422f8e8240cc4c38e570aaa3c5a0c2c635003a0acc15a902300661914074811b212a16a4119824d263e1d1c39d8741206615540c2820911061c6210cd033130e15542d7411b803a00cc32282b301d61d1c10c801d00661914159931f023646542c780e9133a18d406e822f1dbe0f7c22d802f1e2612c4747422f8b1e0a3401883df1e91046e31a801d0566408c01986450c4203a408d874701d6086629e886882370fbc98f80dd0236163c2d9822f2146091c1998ef1059e086413483df248e25fc0178849029620fc2288e9101fa3bec25d864d1e5d0b3e19984511dc1091e70b828d07c108be08d85b30b1e4c7c06e8437045e0ccc123826907be23cc3e1897f17ae00bc77782790296118c7468bc51e2a028c93580fd12bd091e06e833308b63b72117d31f048d046e98f90a302360a34471411b88a23caa063c4a923f500ce811801d056a0acc31a874b0e661cc439b87630ed21dbc074811b006608bc06390331e49031e7368ff501ba00c42ca826f07be3db418388cd018e22cc21b40c797ae2e845e580c717b908be0198e6d1fea3f2c3db8271045e3c9461f8592845f39b47fa8fcb01d6038c06e80310b2a0f7c7b6822f008e0b3c95388cd12920cbc0a283a508190b3e88392090af20be2117cff5086e133a019c0dd059e08bc019844b0b0a037486383330b82011c2cf809111a626aa2c2c0470b0a3ffc22792a713024022225d0c708960ccc78782710b3e17062c884af1e81167e199884d005e12c474b4593979608045ee444ba18e015479e8fdb04fa167c257900c84fb09ac8f190831da20b84859403381ba10dc027903313320fbc06e8599006616cc1998f1d1dee23cc3a28307119a0d046fe81af0d8e0a4c74b83c507823bfc3e882e1061a0e2c3fd8f410d2e0f7413e8c5280673fb40198dfd11a63b4446681af0d8e0f141e08fb705c20c341c580f1201a23a4166404f886e013c11990950ade15c412589871e2e095c7e287d91eb9092e7f6844d21463ffa027c599009e3cf4787824b1e39013e02a804f1fb609ac8418be106b62f2a117c2cf1d02112c02390c71c5608bc1df85851cea113c95389811cf908be2ca826d248e212442787790f82173c70981bb24f60f1473a82e108c640dc117444b9d0216cc16783ef086e39944cc85930b82130c0518dfd11a6384c46681af0d8e01dc1e283c11ca2112c170830d071617c434b8e828b833a0472e8f17099e38ac11983011299133e13687f2859f03ac071822301420b3c26787090f2a09dc21b80750e8a0c1c47e44cfa20e15e43ca9209014209dc11180dd05f21d1403a8437008e133c2e08f0f1fb60cce2ca804e859f482488385790f2a34cc050822301d6038c71584c31d02011c38282231cba0be4267826d0b81046e00e80e90ede1da43b187370e66408c15a82b30c6a0ccc08d90c7086e0b3c81990950b1a15bc8638437046603744c385af9e2e095c7e48fbd1eae0e7e01983de859f40cc3c38e568237046c06e899d073e011c1678f230b1e16bc6fe8e8f005e0f7c76f8307135516be791858f008e03ac06e8f050f6e09c4449888b119a1b1c19d88770b82052c12b85af12fd0b3e02380eb01c60374146859b00623e5c1ef8f49059e11447c9439f933a10dc1cf845b1e250e7e146807504de3e5a199c635003a0acc15a90230e661cc439b87630ed21dbc074811b01ba0fbc0c2839f218e37f42c2833311d63bc42288f2b1d22163c2d9802f109a024446988cd035e1b1c1e283c11df60b84186838b0d2e3cba475c28d0b36013c471c4511f310cce86383331c2d161602392a7214623342c288d286670a341f0843908ba0cca1f0c4511c8d0e7e31a801d05660ad481187330e621cdc3b187690ede03a40c2903301ba18d400e82b3056a1ccc39b87630ed21dbc07490230e62046c0c28437073e16641f0845113320fbc6fe88d3119a06bc3638077078a0f04170830d0716238c2d990ad1de23cbc77d86971d21238e22d8f1a91a7077c4b280ad118302bc350430783be0ca418343e1851a) (ReplayFast.packedGroup 6 0x172c15a838707aa0d0400386b9017613a45af8380881b01ac12687630dae19120f5d13303d50e8e35e806a87031c6c3a485210d260e8c0658ded188d057603582b5077205741c4838107aa04ec1f0415d80d61b3c36b93970a924ec2035c15d09da01aa059c5790b021ab4418406b80d605740598169056a0f0426e8007261a0f4c1058d6b20464974111841f033215e484e43e1835e2332059c15d02e205a415a80b3077a0f4c0c688cc81670c240d788cd022e1cdc3a380b2839330846f68c3282bb0724035815d23f6001c15a83cf8a6e0e7e61c8c21168e313c618415d80d6057415a838707120acc00384fb0d564e8c9648253a0464c320e4c2b502ba0e241c3806b092a1aac9d182b3092a051c10283d5000e1ae410c82530392233217cc0c7261908c61f8823082bb01ac36b8769000e4164275930c80d713c4277806b085e0574035842f272e0ad4277838707aa0e2400386b9056603ac023896911a625620aed397056a0e1c1ea8389000e1ae4159820501c602bc0d7896911a607b2035c2b500d60f141de83d3031a13bc1c4838102762332035c0e909de0e7c2ef85db085213c43218641000e1ae415a82b3070e0f5407580e302ba0be400c814300d60cac43c897485f3038c1ea90230c86190400386b9056a0acc8ab82f90e7212fc30242f981d6001c35c82b512ce0be41e0439f81d213bc00386b9056a0acc0c29397086e4b241cf84f125920e1c4a081e70286234c88380a10af2464c21043a3984e308c61587f1159d0e7e27284cb274507960f28b0506ca2c6a1cec59107bd064e0c98518867f148c2988b3c85f302b405782f8862b4f6421041b18a5e06c2183c1ab11e10bf61d1810305bd0be61ea8145004a07b4081833e85ab12b408b42cf97aa0d4464b427d8ea2432a125c1af0cd22332123cac1179e0d345de4245873a0f040c790c284830f141e082d11271088e0078222845f2fac2958b3e843314f485241b18a6a2cfa09bc30f026e0d5c1af8b0e826f04dc53a41a9a0764432020c0411b7104de1b4836515bd0246099824080670f4c0f6401da03a2632003c01d000e1da4322862320b200cc2778e36809f1a049d8400781d603a40198007009e08cc00fd0950ade011410f9033062205e41c2801f014635aa027c01d01c606c40038137009e01d60d78174809f007415a803301d2038c003807505664b243a280eb0362013c0488137068213740d4817b09e208620d4c1b10d6e25946ba9394826f0074159803301c603ac0d88007009e4b240748075030a0ad431a80dd22a606a42788f1681230074159803301c603ac0d88007009e4b2407480750e8a061415a863501ba1d8c82c86450c46093400f88cd035e02448a98721035101d600e81b1026e2334459800709e200740d88137119a06bc15a8245078201d4363895f01d6222c1178033254e003c20d841f062a35aa10cc2b5043224fc29091fa848b00740d88137119a06bc03a800701d20614159803325920ad431a80dd0ec6024432291530bf209141268720826f08bc03a8007003a06c407482b300664b2415a863500ce35d43228763048e011c211899924da4f6409b4247827605a407580dd088609162cc83bf079e4e241cf8e9a845f137400341b18e6e1d1c3224091803a03ac07182b300664b2415a84910d7a251416a838080eb001c07580e3056600cc90e804f8142441c8c9857911fa007e033813d0841001e00e8185056600cc96482b5000e0e1c1c4804f043e4254022801f05fa15bc03386a1084235d49ec404f803a03a41598033259201d43a2801d056a001c1c483870682013c0c282b300664b249d1894100ce35d432287310ec61dbc469858b124e378c4994075803a0ad40038389070e013c0c282b300664b249d1894100ce35d432287310ec6234c048860f1265001e00e80e9030a0acc01992c90c6a0374003821f218e08cc84a80450ade16340d8870d00ea08ba0d8d2ed067a0fe403380a31ad6108203ac07503620c4412283df08b600bc756424588b63d5203ac45b1ca9001e03a804f003a03a40c282b300664b2415a863501ba17e400381a910ee4bb419e833900ce35d43228763048a091c21180fd0b32092c02983df248200c478e424b9dd245dc74e42479e7a3ddc02984230b3209f2122ce2b084603f47328b791c2506a61df8f0f03520f3a003c01d01d20acc01992c90bf2061415a800710ee4bb419e80670c1e35d4322876317aa2fe41b38ac6800f007407482b300664b242fc804f0c6a03741df8e9b0b1e0f3c1ef85b508b6001c018802f246a4e247768e8b1092367407e84bb1df21934788422f9eba3f6c72e839f1f89007e71a801e80eb00740198075001e03ac11786450e6e088a117c03300ea003c075874704474a9c35b421997c22f2c6ae8b3a8363116c7e141a984323f6a03ac01d01d6038c0198075043e4254022856f083a107c82c8d6b0e6e028c0d480b880eb00740c282b300664b2415a8075070e250400e82b500ea0e1c01981471aea230c3224075809e00740748185056600cc964863501ba01d482c8d6b0e6e06c4466833d0e1a0efc11185990f1a3c3c7ae84451fb5088e93d90f520c506c600e807520b21dbc0d884fa8433165422241b1899a00ca03ac01d01d20acc01992c90bf2013c07580e3056a4cd4934841b0c8a)) (q (ReplayFast.packedGroup 6 0x65483f418d859e2c420b8c937158d048e5de8bf317622fc41c78bc6823f07cc3a984a2823b122c369411383f21a12059c8072149020e05680af004902062288e6080d70f1445583bc803f04cc8b040078c8a188431184f6800b01ac15a8007003e00145c88b8d0102020c5ce875906b60f743fc87f510ce1f4c05981130b964a4c35d8b8f0d26454a089c06b000a02040038083173a0ad45c8801f171a0d6c3ac83dd0fea1f4c0598113171e06148a94113800e0ad45c8835b0eb20f743fc88670d364acc5cf84ed17324e9400384770a622e542ae8b36810713cc040c007003e00145c682b5172201ac31a80dd156a07e41ac83db0ff21fd43e980b301022e743ac858301060b52040c005000e007c0408b8c8167001c15983031715020e3ac835903f20f6c3fc8867104e0a748e884c5276e4b44089866f1099020600382b517222ad41ac81f907b61fe43cf808102b204cc26d8b968103001c15a8111166e13ac5cc93a508ee14bc5ca855d173d001608e820b00d6007c041823501d20204002813b274e06ac4664005823a01ac00f8083046a03a404086430c82001400386b9056a0acc071824b078a0eec43686ed0b760c1c87e90e7027a0b240599106823b0014035801f010608d407480810566047408f89ad22ad047e00382b5018e39349148208823b001c15a800501d2020c03582b3048208ac811842f05f1020e00f823301d201ac15984d10bf2020c3b186450c460f3a041c2b3056a01ac00f80e9010617e426883c5077a08140c69397043215e488383e1065e0e92041c5f904aa095c11f8019003615e42bd81d7040a0a1c16d802989ea0f12002c01f00d6001411a80e90052020601f825304ca097c69d4029803e001432080070d72020432080070d720ad41de8029112102062458890800b1da4035811d09a2048c1058005023e1a8c3da93a6800b020c0728769000e1ae415a81850c8a1b64310862302e60014040412380d6007c08e82b50566001c27780e90bf208f4964902318422ff46028ad1185e0d5c0fc90f1214e0f6a08fc11d0ed20acc9cb8988823b1da480d811b8aaa191200fc007023601ac0b8801f0b960e8c55a820b173a0ad45c887590d7203a4200834f171e04ec08f93a7166e042c091811d03e6032480f88ad0ffa05ec97a44018eb20f743fc88670d76140c34992a1171d0e8e0038b9d056a2e443ac82b317160d9c1ee87f90fea219c3e993b7172e1fa45c792ed060708f496490f120462e5216acb9725da2e3a08dc01f02e2046c16a822b20460be600382f885ab046c00f817100d6001c35c82b505660b5410580e906060f549d38123023a0324183430399160c0a1c0ce3304be387a181d0d707010b5608d801f02e201ac15a82b3000e03a412083d505aa4b242df82192046084498642d5800e0ad40358171003e03a41d14241818e435c12085a70445046e00f842f05aa0f5408d801f0bb601ac1598401041604ec9d3821906060cda200c007056a05c416a83d50236007c2ed806b05660e8c1e7c0eb04310e8e0638381a12e088a16ac2b3003e435c08d85df02e201ac00382b509e20902129c03f1a8209846b94241818e4254111ce4d0413116c85a8e54823710d400fc00702362e4c08d801f0d7a05c415a800701d2088c1048007056a47ec99f83ce84471af415a813b023e06141204209818e082208dc2b5000e088c074806b0702431c2fc801f218e0f5425784b108020c64953832f1199031e0638c2b06c62b62063c36506d22b3a00fc06b003e03a486382b50566001c08d89910bf2031c16a411b856a001c08d822389d20b5208dc06b003e03a486382b301d608fa00fc1710702046c276801e82370ad4159800718422e4c5fe8c37182a046c568401f870203a403582b50566001c16a8223041608fc00f8252847f17e42688255255e2522111c38102e208fc1dc8222803f082c00f438189d20acc0748437259201ac15a800705aa17e41c087370e8e48621c0c6bd00d60acc96480e9000e0ad416a85f920361ae49cb80eb01c60c440228795254e1c6405681bf10ca12f216acb99274a14bc2988b9f07722cda165c4b9059508fe15a8007184230dc6198ad126822d1a111c2b5000e1c34104cc391842378c619417184121a0c0b880070d72122c9d88641112212a484b82d4841305c43208769000e1ae415a82230d8622e410483c08447136c15a81710ed2190400386b90d8622e41e08171245205c42f18129040a1da432080070bb20ad41598253083e088c90c811682e301ac00386b902bb1da432286210c4619e42aa406b8702137420d838102ba01ac1a082b5000e05c41dd83d30dda110c11f85cb10de1a4c6108c3726ce2d1a11fc0070d720ad427687630c8a10340f5d33303d505c620d838102e201ac126830906da110c1d18ce7130a08fc22791fa847f106c1c0836d08860e8c2e58341000e0ad415981c908c6309c5ff8b991832311c11f855a88c715846108c3726da3052227c7130952045a225c23d04ae111601f8840888713c41c0441b89e60e060358763056a4b1c003838102ba0eec376871b07120d042778543081b14840e4438180d609343b180070d720ad420683870c8a0f5417d92c702ba0acc1c086ab1a9621bc38992c9017647ec12943818ec619141c084fb0a86231a1c0c7630c8a) (ReplayFast.packedGroup 6 0x416468f80a3053a231440287df0fca0e9c0398a6904f229da1afd09701ff02941af80ff0bf213ec97688770ee200142c541c7917a333a07fc4f906be029400284fb25da0c5c43b880507664bb415c8ce72786190400293c911520e9c35480ff0b46129c27381c689f31c3c1afc35f014a17e427c458ba0b2201227ccbdd000a1214529435f814a00149e181d7056a02dc29f909c86b329742428bf2867b0d7c1ac833d16150d661b0835919c5114e4a883c486bf29d4631836715c50cf61ad8b2c84330cf4469845f04310cf67e28fd908a63f42052c35f000a162c39987350ee20adc21b88790bf223a427c887725da0cf419c8941055a0b440524879a12a08cc1888045124a0c042b788f90559127e24f9272814b43540a180a524a5162e1af84d90d160ae40d781b90c8a10dc35b8d7483e307c452044e583fe07d451c435fa12e0d7a18bc3170b1613921afc8e9085200141af82b71146231c387ce4d08b624021afc4d9057210a42ef85db0c86190400293c906be421423693d903ce4a748b6870f10f20cdc05b81d507520ecc446435f91d2001447a835f11e2160a480d0b5070123d600286ad876e02da1afc00511e6231c726830f0d5a0d7c3078ae891e70014478c3b3016d23ae2e680ca91d31a2c0df81d691c74e247e2468b800a02da33dcfc31caa09bc78140238cf61a2c01148d59cba3d741348fda91a73f0422b8fbe8687397c17a8e0a86070d0c1b18302868728f41b28a44862f0d0c272410386ae040c18b48c794aa35fc52b42b5856a4a247e24315a04209440a383150289133e5cd8609173d0636344918c82e3063426781708df3180437c48c397be182c5f148bf879e02ca45cc0b901421fa2459c76f22b122ae3b890589153189400293d918e1224e12782b691072f845dc8349175521e601189850ab921ae2de894a90c711cc06b9156904b06ec05b46318c622092426ca53090a2f723f9c7f3157921061a88369193920c68e083690539209606c82ac902b28ec52d836714a1201652988bf17b91fce5dc835517c11aa66738b210b7a107c69c85eb25da4f642d18c7101fd0cf697681e7215e1aa419e47df9caa113472c429d947e2c5c23f8b12850b0a7c15b83a7050a0a7414146ad948a1f7c5964353853e2d1216fcaef06a62c6a16ac7490a8e1ab207fc31905aa0b7c009802101fe233405847f18fe2389c12f8e388fe309ac1328ee48bcf168c2f347e9856e0b0407182ac8fcb3e1472082691e891c6638c82b703c20ab23f1c0a101711e4e1358f1c80071e4c00147df88fe2c8a3ecc2b125911616071882486870d0c562834915710d0e1b085848207040c1a147d381421f0e151935086af0d5c3e18adf06962b723e1c36306a2316a3dbcc491c991ed67118f108f1b097c7024787827e03123acc80722ad1cf68ab801b16491cae23e8af0868b1cac39e834506ba2bba3a3c00514d9164e2c9830f16360d7c57042b987a20ae22c1c583061e2b641af8ac88b27164c5f047218eda1c8239ecabd068e2ee239bc73706ba0d145654737956a0d1c5c7472b98ba2b841a88baa8e431da4160470d83560b72384c60d250d162e187835f0b1511ae2ae84470a2611ac0f64705890e120c5384323864611b21ebc54b12c612f215cc3d7056f0ae415b46d3a1aa411a35ec64905591aee074808e8d73334c2e88cd08d2f120c2978d108d0b00ec8e288848d07121c68a45c18b82121423b8a7e8b83335c540459f81d21702240c59f0d062a842408d188d0711f42448a968cf31834148466f890611e463a46298c520b0215cc0050571198e31893648cbf1924823464da7224d92052d0470149191e0028629a2b20ada303c74d1a45181682380d48bf711bc10a862924a9170601d82f9016912ee12392d308fa12ea2d7c1b9035e07b22d4c56f221d139653a84e514ea2e9c1aa8ab68b3f2a94695847f1a39166623b8c3c835703fc0d5434395720d0c55d44e586d213922c9cbab06c22af22c7ceb71e1a0ba47d0410386ba2eda019c10301fe00cc16c458b868a2be22c2c30f068e2f021abc35d06ae0d145764583973a4ac455a45818ec21b622b0cb07161a11f4585455d8bf6243a2adc4a90892129428d453d8646085228fc51f090a120c52c44f7a5c64f44537847d14e1094e27b8554848331ec23b8c7682570904095825318c104de09b84f9932613e4282c367265d13e66e68bd289eb19fc0e144e586a62b72268c53116e5133e1b1834b15f505c60b8818c892b133c561849517a1133e4358862898725ac18c44bf8af61f9225dcabf17760d345e644b99ab62db225ac32308e5128e39d8472892b0d9c5fa41e583ca3b9a231d0c5079d115603284f8889f1da445c444584de1f8a221c5290cc5106e3068c0e84bb1d6412e440d8eaa25b2200c1f520990fe61eb88a885fb197c17e43dd800a4f221e7c23d08890e8e2e38748871f0c3c6ca430784d21f0a181c36915050be6008906c818f031c73442b588b611347e841d7856a075a16ac60706310b3e008873c84a70d8c57040f79a7e1f7c07b424b84a6092a164c97b04420cda15ac45908ba3f12159c42f09790a762bc80192149094e4ca836306d2338a125cbcf17e20d9c560424182562eaa11fd32107f108ae597834d195d086622a8fcc83af3f6422d8fc08357040c0f641958042))) (q (q (ReplayFast.packedGroup 6 0x142f682b70df240c48a090210bf1039e0748163000a13cc27890e721fa0eec1e286ed032a17b415b84ed01ce3694439820d0bf21c12073c5ed0052039c20cc5f92061065610f804520520e142b9819482c7038c10584190022027c25c8127241a058a25cc4192066027c053811702e9106635f841886db0db49af8c888833001427880a72066045c0ba84ed07c610641cc90d50d3a1be220cc2b7000a083437c43f989860f1216cc2b902e50b266af82ad0c62279209ec59d0efd029e09e80ad015e0484053820b09e2418c074923a827b03a409e4179a1ee1e6c164413d8416029c0bc813d0272079c002927b09e213b431686f882f312c40bc41ed857207b2064c3e3052a0ada053c0a704160324112866909e2418c2b980e3112a0bec0d788ad05b104261f182b68193029c09084f102d212948318577015e06bc08480c907eb0ae42d7437ba68e064a120c66f04810dde15c895886db4c548c184b8832347bc86a82890de6145a053c3e3014e05a425484af0c3e082c15b80cd07f2027c02383f5078a0eec92889130322260c156435396da333c0c18d00814f431c27884a502ee05a427984ed09ba12a493d80e3000a0dec1b683770682082c15c82b703da411c0bd80a706a6322425c931526be07cc6ab855323b617349c180cb26da10622e6c73f00ed154e3ad85cc86a70adc823858706a6145c33e8c8909724c549c181f30b9a032c9b691db08331a6465040a782f6001406e84b9014e2f740058be3049a1fa46af88a4814f001406e8553014e22942bc84188eb71744684472997be18245f145998e5216646224705800a2f9a0cac0a1032917ee06785fa8d7b30c42948c388b9b4db49ab80ca83ff17340ff41e98b9a07a40fb8a808cb32fbc310c60917e507c60f781f0817702ec9cb41d189de13c40e8903883d317340ff8b0a83a323c405b812909d213bc27884d906824f240ea929d097a07442e584290bb6177c84b81170c86190415b865911461284249886f0d2621e20e8c4d90e5a13c447884ef03d210dc6ba9397016e04a494e84bd27921b2415b83090b5a074406a84210af21c14851914c83a306bc3ad904701b2074443686bc83a312740e843db8c420f6a44ec57904a247a4144837c8103020473241ff83fe248a441c89d0a3121e62e088eb152921b61ea8329259242bc2d743ed87da0fbc7f046cd861a1b34888475b8bb61d6a0d8c1b110da2d0a2fec5fd17022e1c2948b7c8747095c7a190c5074521b62988bf290d72bd46484831886e4b24003462391621cb22fec5310c450cfe2af833e893f14fc24f42a98bfa0aa2414d3c9000a289240ad3c9000a282a2b4d3c9000a27da134c2690ad1201610289428e87088446f45e187de1782234c74308d11f0e3e187488cbf197c31847e58fca12142418a6689cb07ec27242a985524c5a3f2ca65090e31123efc1ab05ad188e29a862283d307a41c3462d902611bc316841e8d531aa463740d7a08e4b2406b41b7802a247a02dc1b7035a016a009c01325d110362068483090a2a92311c52b1a4d01ee34c86228007000c03d4795891211fc661475b882210da38cd017090e120c544470fa09612f2302c605086d1c162bd8d71114d1be68098483273d035e237846d01ae21a2263c4c701a91a0e48686828d1b13a42f646838d062a4423c92c2881b2a842438d2a867f10343a8875b1a59034e069868c845f0cfc11746a994da122463646238eaa4a3c4b7446388c64292310c829098915b60c7851885fb484c12b894905fa0f3a082c1051ee100ce01982da841b4504810863083d30db42cf41dd8e0a29ca0edc12121b9069e2ff90a28237095c1e786ed047a00fc12b825512920f3c00c801b1175001e08d84f3000d046e34580070242001c345820302364e9c474856d034e08cc2fc8882834f23a42b680070d16080c9d383b31e2d05b648a91528237001c2768005016e001c0908005000e190408d856d02f2439c45781e9027a188208dc0070406076c2b6820d0c820adc67382ad02360eec1e28da510da43dc26e8984823719040ed820d056e0ab4003816d0ada4f0c0ee8643212e494c2c3811b034d08362b68007041a0f44320800512ee137487388af0c4321ac2398a848b1705944458c708adb13c400340278d661644013435586aa321227cc395066d094e32286210c46094a003c1c3000d0c0e1818814838700148c580b6823721d440f40a5a13a0862003c0a503861da408d80a503861da400293c9000d139e05b80b50032244224dcadb183a30b2115c22b19c90e461c88ad487430e8437c4391984e0d3460c415d800a4f240ae435f8ed200149e4844f1119070e05286c30c821da400293c905721d241af82b70386470c062865b03be07640f383910c0221620e1c35f014a177400293c90bb2190436182b90386113c1de80a506be1b0c2ee8005279219042ec82b90386113c36583c1212e06ec0df896106310d7e05287690c820ae400293c90d86113c47985dd0bb21d2424981c30d960f0c04b81bf03aa0a7626d8921235903fe2b68b4f15520d545b140a581fe425c14e80a503ca13ec3b892ed0fe6001482c8830853b0d7c9cb80a509f603fc00293c90466406c022829d056e18a431387630092249438c82ad037e126c25e429d81fe08cc1af80a5000a0ac43b883b30f2a) (ReplayFast.packedGroup 6 0x4c7c7bf403980a616548f185b504c6452c3ee84450f721eec815877d237a175497e869b0c7a4a0a000cfbb0caa3c0403c80351d5600e47d58001005a01049e481731ea602347dc85b504c616546d786390baa21243bc902b207e0a54064805f1f5a386c2058fb108c2028c2d880590ebe06d40fe405f80be109c04440c980f21954780803502de3aaa03cc04102e63d4c0468fb90b6a195478082630b2a3eec31c85d5109e1f0441d80db02c1015e0468fb90c723eea020c0e9011a3ee40208fad02e63d4c02b80dd0b6a195478082630b2a394c018807925320f7c90387850f1618f4815884f237a0b1c09a83490231010606480411f55032606e81731ea602347dc86551e0216546d780e91ca6032494c82e108b206f47da4041803a12c402080c98caa3c04755803501ba05cc7a9808d1f7216d413185951ca6014c03c91e30f0a3e9481580c9049105e62de84250bd1023604680dd02f2196c32a8f0102e63d4c1168d2f1ca502360bc8261011a3eaa130c4b102f108b63d88178811b11642268fb5011a3ec20bcc179045a394c13084031f5509860b98f5300a6195478082611d5616843e391e31aee052c7d282e107c61b5c334422d82f203a4216803b273905e60b98f531f5a19547808eab1f7608b47d281791ca6098413f92291f5505e675581791f7608b47d2800522a908b632a8f010b3605cc7a98fad00ae478c72984330e0905e67d681791f5608b475586551e020ff47d2831905de10bc5d543fd8dae48c2116c1731ea6195478082610866394a0bcc6551e023aac01a81731ea616841fe880310161de43e08e1b1f6208b47d2827f04c2394c07481791f7509fe01a85a107fa200c81580c91a9908b612f91f482f319547808179051a0b047bf803b0c064b3a0bcc6551e0205cc7a98d9f04be37a47d2416180760b8432a8f011b5e3e942e792ad1d56025c8b6809d02c1017602e916682e705cc3438fb90b7e3eec22d8fab0b4a10bc2f541738d0e3ee436b8179053e3dfc14a81731ca63eec32a8f011f4a09ac018859b051a17d411687b90f9609fc04986bf1d560c64908468782f20a7c7bf86551e021a1c1468fba8d0f195478081731ca609bc01885951bfe1ee43df87bb0ef21e243be86870caa3c040b98e5304de2e4c7dd84230e0b116c7d5417382f200ec1528daf238a03a495681728deb165413787eb1bfd1bce08483188da71a8c2c04687a1b23eb2337c1bb0cde02da2d7c1bb0b17107c04b417982123e942d78fb90caa3c040bc8e5304de16546d792c9056e3eb41f2805523c63aac0dd858b09623eac3f0924105c2037404b458b803a162a0bcd15d238a4814084856f027605e2337c6551e0206ec6d7841f05c21f8432dc4b11f5516be32a85bf04ae455c00c85af056e0dac35f83188b5f19547808fbb22ae01942df82570cb616bc1e388011efe0a3415d801d0b0604247d245afa2ae01840328daf000a16bc5904669871204dc7d2465b852e0dcc15b46558466195400e80051f7640cc7d2909701d23ee472982710c722b0c0aa882e8cab01147dd929d016a3ed405184571f6118ce40386548c3f4bb49648cf08c03023c00342dd83aa0b722e9c2c91bdd17362d2879c8b3f236c38d45538aa6120c6064553800a297c2af847f180e302c56487570b3e22ac6058ac9000a154c52f459f800a297c2e58db51719154e2a98c02823b00149e486c5023a113c1de44f587e61f520e8c00503a100fe11e803f044213d22cec4ab0aad16160fc869906ce34c20d0cb4709d206845a44553902244c20d0c483090a2d2c0028a4882b307ec0d08158837b06f420f4033864e00ca2a3c01d000a2c7c1b192cc8a2f46ec3e14515876e0ada284c01d000a1422266c68f0c390e16266838482ef30d453084891865036e0bb859e80b3016406d44cf88322dca261c32b04ad12e638484ce883f00742c242878c020a1a20cc5350a522daa1ebc4b1086d0f5600e80051632120c58b43d38142464a1e8cc35090630ca1d0cb7119a634146278d12873b33445b78d03189e34421c2c06702910dd600e8005122d0db6017839c84cf196c1d0874884170fbc02a877a83c71c8c35a41958a8e107a054c6871a350216054808503c505962bf85770bd1058e369820c82731bd478f4025844201a401241179f063c2c1468fd881cb18cc99b40a78e2e44a2042c515089101d6153892c803b01d415c80e5003a02140b981b704cd01d600e80ad015e048403a821f20660e1203ac4f1003a02b4057812100ea06dc1c2407581c6029c00e8121022e01d2093c89f1ccd0076074801c824b2dd45c140e796de120c5b6401d803a04ec10583d501ce04944ac40e7803a082c820813b09da13c426e85d3056e0f5446680e3000a0eec47f8199059215d437c401d803a0f440738125041605944ac401d81ce0494093810b09da13c42798165003a0eec1e9820b000a038c15b88cd122608340bd836c81cf03a40b184ed09e243f409c90e7115e082c26e80e707a2029c0028419076a065410f804524420dd405182370ade15cc95c83d7101a1cec23686f8883308cc0cac16309e613b427880e7000a17b487383d10416001415789490831039e07480e702c6082c00290fd21ce04e40ca821f008a0dd405084b9046e15bc96a87e889731cec1268978832b058c27984f109da)) (q (ReplayFast.packedGroup 6 0xa64123c86b048d0a660e3829924e9167e32087390ba5159e1a085670d02040c00283b70b3d040e2b384ef0ace0d041db87a107721ad40b281030d86003e007823e8d6b0ee42b3868106820edc36981028b3f15243b0871b0b3e4f2424582c08acf0ee41db8136847f0f8409f8082801f003c00c8893047d14360f783612605142e24585d283c71d3c285886703c61ad443e872722c5142e3a7885310f6159a234c0d70a1614343ad4399a08e018c055851721aa0e64234478b803a00145a98aaf069a2d823c1cb8d0c1a2eca39bc52f17d50ff612b83fd132d1b6636c88db0d46112a377c5b31cd514061f182fb0a011a6e2a18a848b9f00149e483bd0b9e49f22c4c0350b1119fe7968ec70b1316243df87970f72206c17a86ef20d214b4837460385de180a33ac43505070014045414f829e1a6c0108283035508a633f8675045224f235ccbb109062eca0b7c5f902dd0f3e1e790a485070a8414145c7895e001a00dc3310b8e096c00d86b887f7038c1fd414f85464cf2025c04b029d00de02580368e5f012c901471580961eca2e1c04b0f051666025872e8acb012c42144e38e2a1c4431e42ab85561d6a20dc73f04b50dd609d859886af120c2b442379fb218e47eb41158e621d8c93e410185de055408a401581d20052063d3610b6101e627780c6802b04041a080ad015e038c00a8205003a00140df83f5028a083411b90350da2159403c8357076e393420d873706ba0dd220dc41b181a183c640407987660eb415b816300f108de27185f90aaa08cc11b83b3075a15c492987e889c7406c271420d90ee0ecc18b4101868202b405780e3002a081400e92a7037606fc1fa80590e7e051401581491196100c3a181010ade170c157820d110642541ab887706320ee41d690c5017d1b3600e80051e4e0074002836306962bda2d0c6cd0e2a16823c2d39720f51d1e39d8d3710251c2648385168d8310a42178595086a001a20ac73f0e8d0bb657382b985da0ae413f82e900010ae617586c0829f053c0aa841482cf077c0b3870883c30ae40f0477f85724c02134c2b904d1016e15c805a8b5f0ae42d7411d85720472319c2b90c65145e15c8516883f0ae420f419585720652133c2b904cd01d615c80748ef70ae43ef40b3857202ca273c2b909cd0e8e15c83a28eef0ae44684425857210923adc2b9117d0b5615c82d48e1b0ae438641ab857206aa1fdc2b907f5157615c855c87c30ae41f0471385721c4a3acc2b912411a4615c86908e930ae44ae44038572100a3a3c2b912611d0e15c89488e7f0ae440346238572188a39ec2b90e851c8e15c88cc8e2f0ae440c46b785721ada384c2b911351c1615c8898817f0ae405f46d78572225a0bac2b902e91ae615c888e8d370ae444646878572222a329c2b90ca519de15c925c8cdf0ae443a4669857221ba32dc2b910c9040615c81008cab0ae442240fb857203ea31ec2b90e91181e15c87630dd621d2301c2f104fd17d60fc8cec8bd34b24434821480f3001403c45d58d722f2a2e9c2b91121173e39c892a8b631be40028a8486bf0ae4320835e8b430ae448d87110d99166615c8203119d05ce8a08d3302e51656312914110c5162e1468d9e82f316940bc40d589b2035202cc2b900b1078e0f187068ac30d8495e44f983be13e20f0c1e1031e20622a9cd590eb1151e6cb8d988a4b1da48ac44d581a611ba268c005003a2b0a01bc151029a421a00bc037002d025602287e280a3014404a877688f707cc42f413d94a611ec5eb4017827a005a261c5b30b6a3b0c8108e9c892b011405c447d967e13a459d446d846a406c2c041e38e3a078a235c0ed0ced06f62cc8005037911361828da8888b028483e443388a2361c22e84a91ff510b61ba801d000a473a1f8c0d90ba507fe0308cac83d307a42af81fe83e307d40f843ed87e20fb2213c2b90b1510963a0846a862b088418a4403844220121fec73d21ad0fee10284d482b70d740ad4383842214dc485434998da31a445b847f0e8d0496092848308ee2dda183c45b08b211347fe42c98eaa1d3c68942c788fa323215ec2790bdd0a76254855681131d3c044427f9daa0a7413f42a98b4e1e7214eced509521174767427f88b63afa13ec27d0a6a14bc5b6427d89a23432134c68105390986370852504f9018e6af863100c60b22124c7710562118a116cf3f1abe0ce20a1c143066d07f62b790a483a70b0415b8627055906f60de8a6508ee298a0dec47b090a30ea0dac5230a522fca0b9c46d055211ba0b7c16f1c3a3c347818bb51db505be5798d9f1caa22247aa41618496120c24a41358c723c3208cca751816154c60440c982520c62046c6a317f60e6c1c9864e8113186430581d28083010414082d10e821cec992407d803a00142b040798a8e2f9a02fc7390e660f3c2614059853e19c415b806100ca0f9447e405799aa33343038b5c80a72a542e08365118d010601080110502221201cc26f0b9e0554840807c800300e4755808d1f7200043378e5280731954780808d1f7205cc7a982630b6a00047298053008216548f18fa507c600e43e287850f1640ac4278e0907f6175201cc1731ea6000472980530caa3c040468fb90b2a478c7d2803905c216d413183e304d201040a580570baa0c1c424829520560af48de831b07061da47dd8645051a) (ReplayFast.packedGroup 6 0x3a4001803309d20102049c047006a0acc0f3928d03a5017602680370582011c01a82b300ca08840268037095e079c0dc81bb218e034c00e80e9010608fc0018033035613a4277857506320bb4120404d806e011c01a82b303ce06fc863922901a6155c02e80e900660104032804c80bb0a642378682809b0884157823f04a901062fc851f0aea2f9a01bc4a5095e011c01a82b303ce06fc0dd90c72452034c0029171251a0a6405a872d08de15b401b85b109e213641ff8905008201341db83a9049217e4463404d800a4f240f381d3065e0c8408a86448083079c1d98319065e074a01ad0c7006a02da01bc431059d00d601b84b1008e1f8c91480d3000a007407480eb000600cc2548575095e13a426c92a7268e0bfc1bb814900820f8c01a824117ce06b415c82711d29010600283c50052494419787e8806f02dc074803709d2000a01bc0d3000600cc2ba80eb003a001402387e32452136425783d701724d1c17f8377029200dc18c83e302120ca43f48041128900de17d8035865e17e45f340338952034c01984a524e615b439d8035034d00ce0239385268e49ec25281928007034c2549063094a15c401980030ada49cc05184470e7600d610a82988063001444f4003a0c615c484e80d3095e12a425280330062000c02382b303ce11bc44f91710b6100c68318571008e49442ac911f056642740f380308067034c01a80b724f64d840194035a4f6418c2bb84a50952011c1bd80470fc6000c831858d094a12a425884af009a48a4069829d00ba39dc01b8e7f006a389a02ec7e3053a10cc02e827f1d923b041128e931d8a192c1f985b31bfe085c85b405d853a1f8c02e809308a23fe2049c0f3005e0a743f184b701263e547e3828d07c60e7a049c26f042e02e404993db041501760178f311e763cdc7948ef31de23c841f980f30c9616cc04d821b0d4900d601a864b05ea017473d8e711c920a34377823080bb0bd4325888710b6218440d87c10cc2099c42b40379c22115c7074003a0c615c425284a9096212bc0269229008e034c0c881df03ce000c3f1803700ba418c2b880d30146111c251855a80bb146414e8ff31e72402c8018ecd201239f47fe8f9d07de015410b82f5006a03cc3c0914a806f494482a909d016e11d4019d18f0b61000e0c881e720c615c425284a9095e034c00192510ab2447c84e803188ea16c2013ceb904ae3f7a001c4b10322067483185730b1a15bc25284af009a48a407680031c263a0c7408e2b11b21d1413692a91cb9000e914804d095e12c425290630b1a15cc0c8819d095203b42b780031e7a4024064874504d64aa47ed4003a452013425784b1094a418c2c6857303220674076856f00061d14137827125523c3a001c3f3095212c40ce90630ae21634257804d01a6009c17083ad24a600c474b8f391b063d047928ef701e600bc6d1864b20de16cc02a821b0e021bfc2a3879100061c0c2608051107e02642fb8036806300c48a587b90f7e1eec3bc87890efa4c3c86c8ec2804f12a425881e703b2418c2b9858d094a12bc02680d3004e3d04805827f1fee04040788fdf05d200cc0004027895212c48318571094a12bc02680d300ba3a5c79c802f004e095c1f181690f7a47bc84e86bd0cfe13fc6838b15199a1c040a8913a80bb06740f381d920c615cc2c6804d11b23b3476180f10e3e180c0d582db064e0172078c53b18e6037429482990ada31aa076d0071e6a3b2c8028e7922ee0bd41378fd520ce03b40788fb305f625520c8c04703220ace1f081b90eed06460238191016d0a7614e852b099d0a7620c8d06832303ac1bb40ab8156064432440d38846418c2b78047053a001483185770ade011c069429da5724a9c391862322161c62069c72d03aa0a6420e80d3080d032680685891da1031606480c4844b3a8c749828d1d99041e1128145020d0a660238de484cf39d41468e4684c71d0c0c783a284af3f642c48f0e83c307847568eb908ba12a475a405d9d5e3ae431c82631d3201747058047009a095c74542639d66098c0268e8a84c7192c1f9804704c616d475c859b042e18e442a88490ef2206c27a883f1d3e17c42f980a11d62112422384fd08c2372c75782671c1600c41ef80dd2519099e2358d8c84af1bd4199828d01ba4a3474f41e188b63ae20abc5bd02ad06ce12b87431bbe112a0d6c1ad0c060d0a0d6ce1d24e2380a095c5c900d21cf207dc04301f60092064caeb06ce0d52062cb03197102ce1a080b3018a1ea49138006818b00142ef85a50c0102ce2df80c50c860d0405983b310ee19042b380c90bd6168c2d2812b0d563cfc31e90c3238e4c2c09485110c5504ae8c584fa81930d0436080c50166001427483b300a502ce06286410c86159c1a081370d220c5c10383a9056203243ec85bf016633c40d981ad03c245c415984fa8193031409b8341062e4bb406487a9085e001a064c00509f6023c14e8006818b190c32085d90b3e00149e4844f0bba03142f1834101920ff4095932d068904ae32080052792113c32186d70f0e0d7a064c2b10255031614c83b3000a4f242ec85dd0c82190c2cf863d0926159c1a082b70192470c062826706f903261a08299212e1b2c06485d903fe0cbc1fa42998c8200149e4859f089e0ecc15b81630bc6159c0b885d90bba190c31e849309d6)))) (q (q (q (ReplayFast.packedGroup 6 0xa5405e852122f20e2435187610d0202b4105823f056e093c92887e8814b008c017852102260292078c023005e447c5d78bb0814b0adc1608295017a042c0ea83b9012e02941678388814b06e411885670c4e1d8c88f80330eb203c400382a507ea029422a8902814b19540524113804600bc88f8290821715041d890d5056e0a5405e85590216044c18e9250822708140c782b7000a0a5405e86eb093e1fa439f808282171bac16084a720f500be29081130aae008c089810b0a5e00bc01a849d024620941a083b317620ea41198b9905ba183c28f82b10279064e1b081b4827b2e645e38ba3241209e47be821b1ded048e1d98bb1093a048c1d4823317320b7430783e31211048e1d98121012d044e2908023005e042c2978123006a0b04463884d08ba07342788ac1179e1d4c0894123805e0b048c580228217042c1ac802f800a00bc0918bf309062fda091c02f006a008c290852f024504a6002903082470014818800517de249c0c78129076613bc7b4877f015a02bc1d48145024504a60028bef0e9e00745608659179e13bc089c1b5039e1fe43fb882710a204f48f789730e0e19943368bb10252064a017c4e917c6008c27581b50a4213a42ab801d000a0674294822f157a17541b384d7039e1fe43cf882710ce1ca45ec8bdf022604cc34c809123c240b492d802f20de2084834422f89d606d42748557003a135c5e58abd17b21a642a84023804606c4274822f0a6a2cea117c0230362042e2748be28047148417482ed004608bc08580b6852313c4426410b803a2b0408583b51762044414886b1158212645f48133036a04f441587a50a190a460028bef1732183400e8ac103de1bac8f7851b178e05ec0cf87ab0fa20a4413c82af1745042e00e8ac103de00145f78bcf1732450c30684790ff21ff43fb8be5104e1f9c3d687cf052209dc179817b0332067c5e3810b022209e45d88ba30d1e0934318823d05ea06d409e819285eb1bac3b084db11022fa412391e717790bce0028bef22861fe4413801d1582415409e86b1036904f6246849923c22fa2011c7650a42449c17684e90a562f6c29c852105da14ac27482c117b6008c09e42ed88fa0ba629882e909062d02174c005090a291a173c6cb103e16a42dd85b909c50b96019843685b7119c39742d9891a1562167c68120f6122c3c242a98a6a46148d0416da78643ec78b816d03c90a66019800682bb2c9c1a68ca4816332ac1a68b28813b001402280b5013a028c946872d212e08cc184815d01620ecc9e482990ede431c84a82b703a615bc12d837505f20a740a382b2853b181427d4299800a08cc0589097076618a2136c2a50e7e1cf2058c233061201140028b21016223b404e826d0562425486381fd000e0b64133426da12e011400288ed20a609b44bc87310c5109b600290970ec618a2134c30b061a12f200dc7330035059e0ec8166810b1574042426781d241d20a8c01102a1040e0028102839f07e40e740f3800a03ca12bc311062609fa046c3730119019e033831484931cd42124241815a100a116c2d1045908d6317889c846303a43a4408b81d2022a112c13710ee0b4419b419185ce0bcc744400184fe000417282b880470014011407f8abe0644002807f0a62039a0d9c1351e1d01fe0c885210abe16c40d9807f042a033c0028357093a12d4999869680ff06cc2af85b10322063c3bf82050d6e08943758559093e01fc2bf8082844b06440028696832306cc2af85b10a421c6411280238dd618948d1907b08824f24011860703210896242852f151d07ae6b78d5f000d06ce24284830a462a1c0028d028237046c0d941b5836a12140f58a5a84370b8c8d4420b85460a24374863c83d700142418bf4836b2fc42748be0835b4f1c5d54193806612f20c8c1eb092105a62d882150e31054601080a1110900fe01f8580827f31942828ae506b62cc208acd4512be1122080c76b11cd014e2d880050b96178c0299377152903ce3138625258903c63b0826881db0ac41d4861e81b705fc8d840d3a5923d0c23940998b7a0262064c36711c902ee2e983c681371f346874093817224141bb4029a12e16fc04c80650136096c19781d9209e455c15880c90126077c6a485950176207c18c8349231200a205dc4e9209e019404d91570b7e096c1978d49066a190c11085df0192358433480bb0bc602642ca82b1000a172c0f485cf0632199454a93770b81026e04d80651a9216fc04c80c90126019482781df0442034c36580ed2282096c09f832f0632036c27584f681db01948ab40d38b7e019485285ed0b7e0264064809300ca413c0ef822104b6179c09f832f0632450406980db855e020c01440d389d213da064d04f096212b40eb409b8552169c27790ee813310a495c409385c2019482785bf04b6353c09f832f046a024c40f85bf00ca096c197904f1a9e04fc17082350126026427785e681270b84049409980ca455c14f85bf04b60cbc19a82210c860ac433485df0176173a049cd8b057101762e9866f0bd5013619282fb211101060748704804f009c7ea4037815a05141fa4035836a1cdc5f64033806600d402382b307c6036c0018037015a0adc14a80bd028a1b2201bc047006a0acc0f3928d0066036c001816907c61364273832903a500ce863922901a600dc026805d0126) (ReplayFast.packedGroup 6 0xc606e80c7056e0a540748069006215aa034c0c7056e03ac84a856f008a044c05681af04d9019e15b82a700d2019c1658722818f08cc1d980c7218e40cc089c0450225049e6848b6f00163442089c19b0171031e074820f212a15bc11983b30602431c84b9033008a0074089837701724d1c17f80a3024e024c1c288ef018d049e157816b265a049c21087410875049e074801d26c210dc12984fa822701140748233076644ac84a856f0602425c819901b055e00149a381fd02264cb43a0843b09d2049c9cd4113841e0074049811309be08c2143c005050313ac346427f82220d740f041cb803a00140e58b1e81f74b24066825901d6010c07d80670d0d09e61da823284bf00742b3842c845b1c4c121410183ca040486d4225819e007441191930d3a4354157822510ee04dc269822c84631fcc42082de843713bc2c141d9815e00da02fc29f00be086a02dc7710752016a020c041011502fe05f8db0808313c4118825f03be0764020425f800a097c21a8dcf0c8e0adc39a868505420fd2118c2070461053e1c9814e84bf0014047425d885e07420f5c5e30a49071e37d83d903d62a2c00e8b1909d6227c0f781c71a4507ae0ce93da838f0b240e3874d19a6008468741c799aa0084688416da5b6079431a85690682097412f816d056e13b42b785a5000a071c8a084dd03d5097e002825d14fa0adc4598485199d097612f81e5003a097413c84851a1509e612f83650251097e27681e484bb294c1b28a8c81ab10ac211800701aa4f1212ac4d719fd04f61ee813c84a713ac2d84061a2820182127c25f1c7d08fe25c83b50f0508be03f90988317062c787422b8502145a10ec01d07220074284860b0455086e05087d3056e0a1c1f4863c84170c442d741f1869a2d5a070c0e11e1d07b617782e31d5107a670c87b483972384054419b81460ad205ac047016905fe1848388810338ac7928ee91d2e277c88b918680a7014c36582e7061a17b4029881f0b7e05fa029c4ab09d20204029819b085e072c2d1805301021b2c27493c9085202dc0ea868303d20c1c19184d50fca103432b80450086183c94883b3125207720f4c0b70ebe0ecc88c8db12135014e21780530562176c04084350e5a42941f1800680a713a404084290cca0adc8a084f103d2014c2e041cb810210bc35686cb016e0ee43c784f1026e075a0cdc429057e4504341408189d2001421a8429085e1b2c2d190ef26360f1c255821521460204183819b212a42d45f3419b800a16820c8c11103c1062e72e88891eb900a62df8d4f016600a2040ce0d010105fe33a85c682bf1e7c413886700ab048c8a8805502bd05de13c819725f605fc38e8ce082bf1d4c1e493b7098a161434c8591248e16cc33388490efa1de441f82f71096186c2cc4129825221320adc1f109ca25f2069c6370dfa1662030c25500c2034a0acc4530781026e04d8a8c8287120c56a413d8ed2094a02dc05b0dad02360a1851f027a2f4405282af174a13440ac8b4103de02345fb84b9001e056c1d386df1791056e007808d17ee05645a0813d17a2134400e8bb30c7e057c3d587ad0fa221fc60082d305d60bc41f18fa301fa07820acc13d17a20ea45e480a5011a0abc5d28279037e482425c800f1f39023609e8bd1011a0edc5a0408d89a204f45e883b5176604440ce82af083e04f45e880a507562f245d2827907c60ed45d984d103c20e3c1a38681177e180c351808d08da3a1a09ec13d028713a45ef413d97de003c84c412383f20f6a079c07302b604440e5405b85ae03cc3bd403d800a4f24362844e8027004c8d9805b0079044e3b693ca81132fcc5d18089178d043e81087e88217066c39141039a1e0d9c66840bd803a0c5a052c0a5017a13bc0858ad70206312a05ec11307a10296089810b15ae04f40f780a5188204cc4ad8957188a14c4091814302b231342008751127620dc4198835021e04343cf87ed10a245440bb80bd07961b8c2f291eb22e605fc62f8597221a014442d417783de100441b879f22a220cc4168867104e24ec3a886990afa199c33591e1098a4edc02a85b302ee125c40e880f08ee102a0bbd1490cba10f42f0415982863034622813d0a620ed40914143988a04f429880a51882042c56b81330222056462584ef07a104f60a1813d1895050e0d08143022631120a1c143189a05dc1db8c2882ef042c0a18c4d0ace2b5c0528c41226237b43fc8523104e310c16c91e082871d5c0858ad7014a310410e8837107a219c3ff8561226230341d98c28817b307c05e83a7181902f60858ad7017a4caa09ec4ef1869048e84c8c28822713a461a410b89da0074278817682070da45cd40f186ce04c4281825d0bea475c1b6925a817b0d745cd40a589b230d2000c2b900020bc40c8402f805e1acc74081551da100be13f81551d05008e1cc914080431944345400f804600bc1db8521004600bc08582b7014a00740818205019a0ec41dc80f10226003c3bd8021015a02f411986bf057102f614a80bd063a138a010c00f056e0334102801d02460064010818b11f607b2091c739001e013c15b8005223e40c43a087390e660ec4066820509b21c2415681af0829003e1dc83b1056e0334102800f0d4e1c34091824f0285048e15b8295017a08fa007c2b7052a02f4007411387720ec415b801d000a)) (q (ReplayFast.packedGroup 6 0x549b4807d1a220eac65f86e50bde0af406d9091190609dc62b8c9b058610e41b8816b07e101f60258c6f0012340c0358b6f001a342491c87ad10fe00549b486e121a613cc687404b80aa0024681806b16de0604006804a802b0024681806b16de060402a800d002a012e1da8126802b01bc04780091a0601ac5b7800d1a122c64545818103ea4da402a801518de025c0888d631c220f8c0f080df009501be02a82af18ae00340048d0300d62dbc0c08d09024e30d41d582bd197d01ae006806b003a1c62035c00d1a122c640fd80550012340c1db8d11113e098202accd1001a025200ac00d0162002468180150302061c5b783a9197d00562548521001a3424035801d163207ec02a8d1107d620cc41683e30012340c3708507087202340938015056901ae006871880ab15245b78521001a342438c909919a20abc62b8c35075605dc65f400d80aa34442a180551a221d948938a8b09d6343c0358b6f001a334402a84ed02da11ec3fc8867104e1e7c3fa8b1903e60024681818126b20f2426b8cfd026616142b1812322a2123c9db85c300de03040974055801a3344035805509da2c62035c00d19a213b458c81f90012340c88f8d1109d605b422180a4801b19440048d0316de071c0068d10801301f4275807f19a201f40048d11223e2dbc3b2806b1632135c67e8d0f0ac61334637407f80fa002429c8d1080d713b403e400980fa13b4004808700d601f426b8cfd09d601fa035c06b00f9021e004807d09ae33f429b911f09da13ac688855700ff343c3a68b1903ee27d44fc8cd102da4ea404887f90ffe01cc0af407d8012121468440099516002466880871a22463c062400980fa344403f806b00fa01fc1f180e9055e16c444f93470bd202340048e4c80ff01f41f1801d0ad2063c29f85570766227c68485b100fe1dfc05780ad1fb205141a240879516007458c856903f2015429f80af010e453c04a81d90ff213ac64d879f0fce219c0788d0e818b01f4058ccd1012b08bc684407d876e2dbc00e8b1907c60ed40468c6f084e09fa035cb6f038e340c29b855680ab07e43a9901f0ffa20e45b7806b16de313c1ec86fb073a07e43a9901f0fea1fb43fc88670fce209c3cf87ff13ea27e426b853719fa13ac6878103012201542b191e100e6123407891ef01ee47ac65f406b88023422034c4ef11b900c60758045006200240028233212a0ed412683af0ade15c492987e9254e106a018c00904f200c2033c0e9006f0b942d84031a066002410f901b008a038c0759097006e1b4c01890c704660adc180824d02d61254074801d0d0e028c19a822d053900c6071821f008a00dc00480050062093445c40318012406c84b86d301c6087c0228037003a001411c83bb09f21c8c0a280a3056a04fc241918f0679002e00e8247000a12ec03e86cd06a20b1a004c0c7043e011407180690466087c063901b008a038c075801d041600241c583c1037e06bc86380ad03fa425c02280e3043e00dc00e8031018e03a417290da801303ac07180450062031c00e8005044e087c00481bf075a00dc062890b001633242418cc6801701ac002800b069a019c608406b800a32d42418cb680cf07e41a687532276182c643400b803a001412f8b0115fa2bfc566874f0401002684b901b006240cc063801d000a089c1e080c903be002c0048067012a05644bc806b0db6236c07f88c90e9e182c14987d110fa1fec38592810a5a2c22033c01d000a2c4424d8b3315662bec8a1834f0fee2cd43e788db26620a3a004c0c9001600c4063801d001205c2005c1df212e011480d80312066031c074801d043e05143f189790e721cec46d833927b2019c0e582e5020100260638009012a0562004c031018e001400580090f16060466e834d194d002600581c105c2425c80d8031018e03a400e82270e9e002405881a102ba054a058c0ef02aa06042a680d30351002600580c903be031c1e082e1003a082c84b901b006240cc0748257001205f40c0854d0162034e3058c25069a305a058ced11c263aa42c88271059a1f6c3be84c30bad002600481a0801703240ef80c707820b8400e820b212e03ac80d80312066089c0058257016206843c5800981fe182c46d8ed11d520e943cc80091d390326075804506ed02c600281ef033e1eac37387d10fee4a040588c13211a324a058c1ef033e1eac3e887a7105a1ebc373801d000a0f3409887150162232466e8555229210e4232843b19b102c63a780b10526348c61240b18e9e0f340698639063e3a9a005c00b016207c45b240b1803a03240aa80e9021a06a4089834d016232cc9c084eb0439044e0028ce919d6337c31d84eb23b20872005c15501d2089c0898153021a002c118802f035108c600e8005043a08c430584eb119108c62758c1a835339447408e83059a16440d44153969e0d4459c411382a60d341b38753022606843c5815d8c1644ea089c753203e1ff43d6801d189e0694005852102ba242c654406b83422b4c5678c4f15b500c68199097218e00c2034c301102e0f140358573006e4a2a024cfc51fb63d745da8e5c806342542b9804901c6011480d80c701d2087c0758069006210dc08980ad037e06bc0fec65b0979044e0748437056e03ac00283c1254e1c8c35b88ef0cc60ab40a884e909de0e6c0a2877505a9) (ReplayFast.packedGroup 6 0xbc2148011042a1cd40298575000600c400e803f0c3a4e449b080a30d7e03ac8a080050bf606fc2348723268e0bfc0a4831b0092016425c80810c061ae202cc005011a0044005802f0852450401a802700060e9c2418088809303a40028e4d085a0da42d5403f800a002c01884bf005e10a4008821527224d8405186bf0aea03ac3a08053007e4dbc1458141260a02f201fc4c90491004601f802f000600740028b1f17ce0da4008403f801600e4005802f085e0ad201cc0052146069c9a480ba806b00e40d08003003a002c00280a501d200bc21481bd2282050c9b08215006a014c217813901464d1c05c88690086023c0f081112722082411f4039800a002c018838d005e10a42178053000606f410a93610ebe02bc05693910efe06ec0df802b007212f201ac02f003a01e4157820f001616dc0028003014a03a401a83b509061edc5cc4035805e007410d403189de00be0179097001500be01880e900160014013800301ba00bc2e681792192229425487f0805f00bc0028003206200c40748027006a12b43f84035806203a401a803f04ca09ac742403f8f1a380a01ac0e91c9a00c401a845b070100d6001815507a900c60058005004e000c018803f055e01242dc90c901ca033c1e98035022e06fc9a38129214a03a41114049801600142f6803f041e1b4436180950876085404c80850ced00fe00185b10062002c00285ed0d86009c001803f03924e442e9843b0e261bb486a8116807f002c0028165012217b4368803f01324e442e982450efe0f041cd8947021d00fe9c88214807300c4001801d015e0ea41d981070002046201ac003000a0f42013c00f0016425c0748027005e1174726402f805e002c2df80e3048202bc03282b2805f002c00285ed000600bc153806902d100be005934722ad009e005842f212e1484074845d08b2075c3c98e64802313bc054400b81d6002c001812901d20b940028be7081e00cc02c801d004e004405193d90126035c3a0833901fa00c4017819a804f002c002800300b200cc04684950172010c013802f09062e643068048805f002c0018129000a002c04680e900060074241800f17322b04306803909de06d41b0802f1aee12ac79c402780b202e402184950016000c09480e905ca00145f38411268e00cc04690a504b619c406b8259055e00d403f8331007e009c0f081b301063f1446b84e31fbd020e31c8f850b163f0a03fc00b00060014046807f066a00fc01381b304f618e47e1858f1aed01fe00e805900062d7c0058005011a0a5c19d81b5004e1a4c0d9827b0c723e14065828d172100d6005800300b20014046801d07820f141fc82d1095604544af81df006a18440b0823680b301640058003000a033c5f34059840a0014005808d01d2000c094803317ce10dc20981bb00b2020c00d81ab0062120c5cc860d001e2e640378bb1075a0ee40b1808880b3120c493400b81d202c4001800b019e033496480668017088402c81d900150166001805901820184033405981d24084058400b812e0304005805900fe4d1c852407f80060abc01340598442000c2b7857b0b9214f4033400b812e030400180590016083c15783e702361a2436c4059818200c402c822100fe10fc06283c1056e1844168825103be1bc40198dc6818b0abc45092c9060a031203fc6a30182088403f820f055e0f9c45092c90d020f0c062832f072e0e5415540c58006193c39d821500cd01fe35183c5056e1604388822880170074123902100c201fc0054097812e030607480b1806217e204bc03101d2001404b80a50162396c31c8e5c8163001405281b304de3f6c074803308b619ea04bc0e900b20efc019867b012e116c787409784de3e141468fda812b000c00286f8812300143f781570a7901fe1b1834b003a1cac3664027803a00140b040038062000a00dc0e303b1000e27584e90006167425784ab00fe075a001c4eb09d203a40138211003a000c00d8091026e448c96f81d6812303a4001801d0aae0abc0df93470b2642942f4857921460ad200dc0270422006c2ab8773055e0e9c1da83b3095a1bcc17e9347065e118c1e7850f0e45006e17084e909d6009c10882b7054e025418c809104860ebc00d871281230adc153828505c200142f680e3003a1b1c42c902110ee024204ac4e909d600142f68027003a03ec256824303ca024644f80e901ba3f6c72e8f0f0a763f2a01cc0e901ba3fb475e8e6500723c7203fc01d03c9009e013807f000a02540489391056e08543f481510cbe0e0c2748224812b155c3b981bf01c64d1c04884e909ae14dc23885750e8e0652048c00509d24e6a013c07f000a0a1c0468091095e129425884a903c2009c11b8639026a3f742c48fd2812303a414384e900fe00148c780dd02de230c024c0e901ba0122047c0e901ba062a043c60d1f8a3c3c46b8fde80ff03a400282810bf101f62fc805300fa397c1278e2c80fb388c0f4406f921207b4070406b800a4f24285405583a213ea00ac015000a4a6a00ac005016e001400a93c9059e447c28a81b9035e0ee41db91af071222b4025c0d909e216c200ac005002a010405b40158ec6001405b85150066001c15283f500524562006c13b0082076a004c0a5009631bc0068d0900de2a2c0048d0300d62dbc91c847f19e61e9c41687ed00aa))) (q (q (ReplayFast.packedGroup 6 0x22ac9ea81cd0102019c0eb408184961214040406580a60972025cbe300e600fa01ec3e300c6019408486270136012c01e91d5070e02440c280a907ea0ca40a38151014e0152054c1e7054a2502048c3e300960194084809b007a0e241c391d500c6190c9148091054a140402a403d8c4e14940f5811d007a16c41b781628097026c0848063035e012c0ba409180ca042431383e307ea0ca419680908137070c03240918122054428b40038006026a053c0030169029600181ac8147000c0ad409f80061e82009c00300250266001869a800b00141fe40978006059a04ac0030e41024e00188248123000c0e9408f80061f92044c0030d51021e00181dc810b000c272408380061cb2040c003060501fe001848080f3000c6e74077800a113a03ac003251901b6002849280d3000c0ea406780064a72032c0031bd1018e00180b680bf000c160405980060aea02bc0031485014600188b4809f000c536404d800629e2024c00314f5011e0018a928087000c54f403f80062a3a01cc00314a500d60018a3e8063000c530402f80062a62016c003153500ae0018a9c804f000c52b40258006290200ec0031499006e0018a4a8033000c5514017800629aa008c003149d002e0018aa0800b4f24001c00501c60044005802f09de000a008c00b09d242f440a84771051001601782b703460042001c00507ea02b4460800280230014001801d056e006c1bf83ad02c50016001801d005e009c1c48019075e093417d8387000a0adc01280110e460ca419687e902a2145c86a80a680230064001801d005e009c1c482fb049a0ebc01286eb056e1bec186830b05c205fc1c3801116be00ac1a0800502f64a9c0168047027200c411e805f065601d4389874b097a123408291a5259a049458f80a9098e0f240e7806707da1fe43fe87f50b96209c3e487ad04ea15449bb91e104e6067c038814d0d2a085c08685c30ce6005c42d877900a2030c2048f868063077c001801d07120c341c389410e661872012c0eb05fe0094343810a804b00bc15b93470006007401383870022001419481470fd2054432f8289046a10841e380668033000c00e802f004e05fc1c3802b002203a400c854b0bfa00940239229254e19f41948722803300bc1e08011000a009c3ba8003003a00641c34025804e000c00e802f07120c2c18682b7097a002c1e082ff268e001426c8025097e10a4250914100724512012c003003a00bc013838906160c3425e80e301d60f0400880050eea05fc01285ad0c9a1d6438b8077211645142e290e88057003c017802b000a0234008801d09062f3c5608b3f17e61d742a78ab117620ebc5e3402b8df600440d8800307c600740088b5f005609dc002808d00060d0424186fb179e2e64310829b10e100ae015802f855e0424001402b8df600440018341003a2d7c0158bcf167e21c43fe87ad245a06945e3817b03022fac37b896480570014241808c804f13bc005402581d210dc005c0050016002200cc0770332028428b832d0e450046008800509d20022008c4e90017002c304802a8017009400c80110016000c1a0801d163a009c2758d130a6e135c8938cff0e6a00c2015c00b09d6009400c80110016000c1a0801d000a14dc26b91270e621cd40158b4d26fe1fe4413802f0a3605ec1548b6716e22aac5b48031842a1014091402f803a000c1f1817f000a17b4074848d005e1d1402f804d01e900be55e81b523c22f62015c00307c6063c05780ad0e4606dc350402580220094013801900060d0400e8479162633bc0fc8443185d009e23c8cf6804b00440028027113e0092013c00b002213ac0018575080a00643ae8341003a27fc58e8d071a26048c67f841707f6060c5b94025801613ac001800b0aea101400c8341003a00942948b151a0a135c0918cf8804b002c00183e30aea11c40678019002208441a08025004e02bc095865f056d009e00e8b4d1ad22daa012c19d189e047c1d08bdb0e4a0fda00cc0110016000c1f1801d000a2c1466a84790c12332c0128b5d0a6a07bc27585ed19a6015c275800307c6001429b8018804b000c1f1847113a602bc01291c7031e1b54350877e804b000c1f18cd50422001466685290a8a242c6a180198baa4022008d18f001716c40db800307c60d0400e800509060f549c380f90eba1ff43fb87ad0f9e00440058047008602bc1e880e706a6183433c82770032148413e84590dd63af4027851d25e209a200cc54f197601b46364011819e000c1f18019013e028c05693d90c5a0d4c39d8c7e8017000c1f1938706820f5407c87f50fda120c00283d101720044015800a8023033c102872310ba063c0c4857516b2009432f400b890633ec05c8205000a0f44306800307c64e1c1a083d501f21fe43f387f5019e077c0a28c990d3e44e4161800b2282411c031865b088a02aa005c75d07920f4c62a8619038a159436e8cbc8007002c84b802f01d2002c2148011006a05cc00180eb004e045c8a082150e6a15d4234842f000a00c4111808c806300bc074800b0852004401a8173000603ac01381172282085439a857508d212b40f0842f00a61834726808680070044074800b005e10a410a80eb26c2028c39d8735228210bc0138053000a15d435f861d000612f4289875b0fe212e48058feb226a3ce2001c0e90016) (ReplayFast.packedGroup 6 0x12c48f9800c8013000c26c800509e213bc042806b0016004401280150012005c242801c802f100441987ed090a01348f28016802b00542008837106620d441386e7003600b400c804d008e1a6416d84c4803714cc8968076802b157c02f40118906000a005c00300160044277806b032e0122008c00309de001403584890052065c00a400b8abe00140208010800713a4001800b09de00da005c4e90006016400f800b0036182c01e8063085245042778d168037000c00d84ef09e200d200dc003003613a402c802701e6012c1d380090041009e2778042804303cc02583b500c1002e2748026800701bc357801b09d21364002809b006600843aa800317d22fcc34c81330ece0ed40258111011e4c248d38665030218745f540038eaa026c2e88369005600bc00592370222000a015c3690ba21d5407980731c2a012c027905d06d6328a010c021005602340798002806700cc015808d00e60da400740338e9a182c01385d106d2003c0f1807300e219ac3338051006600ba013c487004d00ce096807b0c2e184c30a85e0803713a400d4023804a01cc00e401b800a006c2788aac8037001400d805509b22dec59f801f00e638545c2800f000a015459f801306820d741a8808916a22e1c8e1860b00c61f5c726400f87c6013a002c09f0026019402c8001000a007c1d9803d00ae06fc036809100a63894011800f022d008e15180a10b0e02fc144400980264eaa002c033212e011401f800109b210dc009806900ea020c3318884800300040038013014604a4318904722821dcc10990d50046132c1154001800e0f8c00280010ba21abc02d801300ce18c42d8803b001200e47ed4067800e022c00086af00b6004c03185f90476002201cc03f1ccd000e1da804a800300fc00084eb007a00ec004805b00c606d2000c0030026001c02c80390d020ed41f18001047611b4318809921c90006003803907c60ed434083e5012a016400980930002053c31885b08073002402c80070b6204a48a0803f00ce00f401c85bd010d019e00983e31c9900e601f800900c600e4243800480c7004c73388d48027004c019800707c6018c03380570431000618c8001009501be278802480af0d041d980788027004c02c82a7000e0204423901b07c60f9c329806900c600cc03280670766027c226807900ae238c22f81168027025c00380810d9e1a0403480630126019422683b30096004c0374097831a0202047c04b061e064a040c03d000e018c1d9806c80f301b403c806500d2113203cc1bf0aae012c1198093010201bc1db8079076e012c278802506c20272040c3b7012613ac277806f00f30024047406d846606fc025803301260194387800080cb0ea40314041970e12240144025804a01940368485008101b60318651000d0196243802480af012c86884b300dd00d659a803b1659009602b802509d200d2012c4830049012e036804b09d20012027c01f0121012e243806d09d2013a01fc01f011500ee2a1803a8063001424380308077155c003401f80b200ec04b84f100f220240688064802713bc004c0090c160012004c0091a1a004c2768b1c8027004c5f183691a2600242758d0c802700fc0fb80091a1a0014025801f0096029404880811982052c1d483a700262dcc0c88c72814b0f8c05240818096020405280a9000a0de416480a681530204052804b007e07dc0558c9f0f4602a2055c0091a1a00fc002837317c6344c70a8254815331cc0048d0d193e0b149a792fd19fe138468940a7807e07dc002837906d62f8c6898c9f0ba24172052c04b007e07dc0048d0d003e0012040c04b0102024200fccd50eba007c12a4009807e1224002c0050011000e0028002814700149cd408d800a023204fc005013d027600285aa811f00141e84087800a3b8a03fc005011d01de002879480db0014043406b800a0cfa030c00500fd017e002812480bb00141c7405b800a17b202cc00500b1015e0028056809b00140264047800a011a02ac005170501060028b2a805b0014016402b800a00aa00ec005003900660028018802f001400b4037800a34a2014c005171100860028d2a802b0014664400d800a3482003c05f000b00141418005008213c41334005807a001c3b48015001a00842f185dd0bb2014c04986c30052017403b909700da0a640ff8005063223dc2ff88130b61001603b85dd0ed20014158806a80531904010c13d000d0036275800780c6462c019806300420adc00382a5001a00a41fa400d80420adc00382a500c600dc0068055028e0fd202ac4fb00aa035421b403780c6070c02d81210406439c019800700c24084319803680b7018c0d781b900b6008415b8063013a0eb40b185b0813b008400a92df006621dc0eb405b814e00cc0038633086d0086031809d002a1dc4158802107660ea410381af0376028c0548091015603b4131805b000e12bc00084d9014902ae27d8033000e154c41840a98766008410680b301da13ec0198830814f108c81080068147003410187430531024604880331ca9024622d8e5c80d7190403583bc8113024427780150111024604883b5056e189c035c06b0921018681080608137052c05140058b7e0012048c3b500bd02060a586ba80cb0fd49a3405589e2015403286c080ab00cc9ea81cd09b202048ea80548103)) (q (ReplayFast.packedGroup 1 0x4c00f802509de02341da804b00ba0014332918d07c601f2002c4d9000600943b380050c3a0f8c007802300e600641b08757003e044498e81e10a4e) (ReplayFast.packedGroup 0 0x84e9000601fa000c059000200c2001c00700ca000c24184f10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28246 : (runProg 6 (evenMask 217) (s28246,get4 s28246 0) p28246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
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
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h84 h86 h88 h94 h104 h106 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7817 u118 118),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4588 u36 36),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z1753 106),(R Z5327 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2744 113),(R Z6711 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z172,Z3879,Z172,Z172⟩,⟨Z1063,Z4855,Z1063,Z1063⟩,⟨(R u40 Z2040 40),Z5585,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u106 Z3003 106),(R Z6881 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4146,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1319 94),Z4999,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2313,(R Z5779 u36 36),Z2313,Z2313⟩,⟨Z3189,Z7226,Z3189,Z3189⟩⟩,⟨⟨(R u15 Z622 15),Z4364,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u84 84),Z5186,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2534 113),Z6222,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,Z7424,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4704,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R (R Z5363 u36 36) u86 86),Z1817,Z1817⟩,⟨(R u127 Z2834 127),Z6755,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3996,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1158 88),Z4900,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z5638,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7072,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4216 u36 36) u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1364,Z5033,Z1364,Z1364⟩,⟨Z2348,Z5854,Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z7261,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z693 u6 6),Z4420,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1491,(R (R Z5212 u36 36) u84 84),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z6318,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3436,Z7575,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3767,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z923,Z4747,Z923,Z923⟩,⟨Z1911,(R Z5405 u86 86),Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z6781,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z309 15),Z4052,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4933 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2203,(R Z5671 u36 36),Z2203,Z2203⟩,⟨(R u108 Z3100 108),Z7141,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4266 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R Z5070 u84 84),Z1394,Z1394⟩,⟨Z2384,Z5982,Z2384,Z2384⟩,⟨(R u127 Z3257 127),(R Z7292 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4470,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5245 u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2632 113),Z6539,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3496,Z7648,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z973,(R (R Z4789 u36 36) u86 86),Z973,Z973⟩,⟨Z1977,(R Z5532 u36 36),Z1977,Z1977⟩,⟨(R u113 Z2958 113),Z6840,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4100,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1288,(R Z4969 u36 36),Z1288,Z1288⟩,⟨(R u108 Z2274 108),Z5747,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3127 63),Z7180,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z593,(R Z4310 u86 86),Z593,Z593⟩,⟨Z1410,Z5145,Z1410,Z1410⟩,⟨(R u40 Z2469 40),Z6131,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3291 127),Z7354,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4544,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5275 u36 36) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2687,Z6616,Z2687,Z2687⟩,⟨Z3561,Z7733,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7849 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),Z4636,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1787 u36 36),(R Z5334 u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u38 Z2767 38),Z6735,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z189,Z3886,Z189,Z189⟩,⟨(R Z1074 u86 86),(R Z4864 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2050 40),Z5596,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u106 Z3007 106),Z7040,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z455,Z4172,Z455,Z455⟩,⟨(R u94 Z1325 94),Z5007,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2326,(R Z5783 u36 36),Z2326,Z2326⟩,⟨(R Z3200 u30 30),Z7232,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4372,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1446 u84 84),Z5191,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2538 113),Z6230,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,Z7445,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z4714,Z875,Z875⟩,⟨(R u108 Z1852 108),(R Z5370 u86 86),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u127 Z2846 127),Z6761,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1171,Z4910,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5645,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u127 Z3062 127),(R Z7105 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4240 u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1375,Z5050,Z1375,Z1375⟩,⟨(R u38 Z2356 38),Z5869,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3242 63),Z7268,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R Z4432 u36 36),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u94 Z1529 94),(R Z5224 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2576 113),Z6426,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3452,(R Z7595 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R Z4752 u86 86),Z940,Z940⟩,⟨(R Z1922 u102 102),(R Z5414 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2917 49),Z6789,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4062,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1257,(R Z4938 u86 86),Z1257,Z1257⟩,⟨(R u108 Z2219 108),Z5706,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3109 108),Z7159,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z562,(R Z4282 u86 86),Z562,Z562⟩,⟨Z1398,(R Z5084 u86 86),Z1398,Z1398⟩,⟨(R u106 Z2393 106),Z6006,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3263 127),Z7298,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4498,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),Z6555,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,Z7657,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z980,(R Z4803 u36 36),Z980,Z980⟩,⟨Z2016,(R Z5543 u36 36),Z2016,Z2016⟩,⟨Z2969,Z6850,Z2969,Z2969⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4112,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1296,Z4978,Z1296,Z1296⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5751,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3152 127),(R Z7186 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4318,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1414,(R Z5151 u36 36),Z1414,Z1414⟩,⟨(R u49 Z2511 49),(R Z6162 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3295 127),Z7361,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4558 u36 36),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R Z5299 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2696 u84 84),Z6658,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3578,(R Z7746 u118 118),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4646,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R Z5340 u86 86),Z1797,Z1797⟩,⟨Z2806,Z6744,Z2806,Z2806⟩⟩,⟨⟨(R Z193 u84 84),Z3950,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),Z4879,(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2096,Z5604,Z2096,Z2096⟩,⟨Z3013,Z7045,Z3013,Z3013⟩⟩,⟨⟨Z471,(R (R Z4190 u84 84) u86 86),Z471,Z471⟩,⟨(R u94 Z1331 94),Z5011,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2338,(R Z5787 u36 36),Z2338,Z2338⟩,⟨(R u94 Z3210 94),Z7237,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4384 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1471 u30 30),(R (R Z5197 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),Z6254,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,Z7452,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z889,Z4724,Z889,Z889⟩,⟨(R u108 Z1859 108),(R (R Z5377 u36 36) u86 86),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2852 127),Z6767,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4026,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u88 Z1217 88),Z4919,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5650,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3073,Z7110,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R Z4248 u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1382,Z5054,Z1382,Z1382⟩,⟨(R u38 Z2363 38),Z5907,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3248 127),Z7279,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 Z706 70),Z4452,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u94 Z1536 94),(R Z5231 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2595 49),Z6454,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,Z7611,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z961,(R Z4773 u84 84),Z961,Z961⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5418,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2932 49),(R Z6816 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4070,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1262,(R (R Z4942 u36 36) u86 86),Z1262,Z1262⟩,⟨Z2230,(R Z5714 u36 36),Z2230,Z2230⟩,⟨(R u108 Z3114 108),(R Z7170 u118 118),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z576,(R Z4296 u86 86),Z576,Z576⟩,⟨Z1402,Z5123,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6022 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7330 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4512,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5265 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2665,(R Z6563 u118 118),Z2665,Z2665⟩,⟨Z3531,(R Z7665 u118 118),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z149,Z3866,Z149,Z149⟩,⟨Z990,Z4822,Z990,Z990⟩,⟨(R Z2027 u104 104),(R Z5549 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2989 u42 42),Z6859,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4126 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1303,Z4983,Z1303,Z1303⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5764 u36 36),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3163 127),Z7194,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4338,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1426,(R Z5155 u36 36),Z1426,Z1426⟩,⟨(R u113 Z2526 113),Z6182,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7375 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4574 u36 36),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5308 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2700,(R Z6667 u118 118),Z2700,Z2700⟩,⟨Z3595,(R Z7774 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R Z5348 u86 86),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z6749,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3982 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1148,Z4890,Z1148,Z1148⟩,⟨(R u106 Z2110 106),(R Z5613 u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3024 63),Z7056,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4202 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1338,(R Z5018 u36 36),Z1338,Z1338⟩,⟨Z2343,Z5834,Z2343,Z2343⟩,⟨(R u94 Z3222 94),Z7253,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4404,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1481 94),(R (R Z5204 u84 84) u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2547 49),Z6282,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,Z7465,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z914 u84 84),Z4733,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1871,(R (R Z5381 u36 36) u86 86),Z1871,Z1871⟩,⟨(R u40 Z2871 40),Z6775,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z4036,(R (R (R u70 Z298 70) u86 86) u102 102),(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4924 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2181 106),Z5661,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z3095 u44 44),(R Z7116 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4258 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1389,(R Z5062 u84 84),Z1389,Z1389⟩,⟨Z2377,Z5958,Z2377,Z2377⟩,⟨(R u127 Z3253 127),(R Z7288 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),Z4460,(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u94 Z1545 94),(R (R Z5237 u36 36) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2621 113),(R Z6487 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3488,Z7631,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R Z4781 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5509,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2952 113),Z6821,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4084 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1283,(R Z4950 u86 86),Z1283,Z1283⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5729,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3119,Z7175,Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),(R Z4302 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1406,(R Z5128 u36 36),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6106,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),Z7339,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4524,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1606,(R (R Z5271 u36 36) u84 84),Z1606,Z1606⟩,⟨Z2678,Z6587,Z2678,Z2678⟩,⟨Z3553,(R Z7683 u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,Z4846,Z1025,Z1025⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5564,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2995,(R Z6872 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1314 u30 30),Z4989,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u108 Z2288 108),(R Z5774 u36 36),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3175,Z7215,Z3175,Z3175⟩⟩,⟨⟨Z612,Z4356,Z612,Z612⟩,⟨Z1433,Z5170,Z1433,Z1433⟩,⟨(R u113 Z2530 113),Z6202,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R Z7397 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z764 15),(R Z4579 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5312 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6699,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z7804,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7838 u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z4626,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1761 u102 102),(R Z5329 u86 86),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2745 113),Z6731,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z178,Z3880,Z178,Z178⟩,⟨(R Z1070 u86 86),Z4857,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5586,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z3004,(R Z6883 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),(R Z4152 u36 36),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1320 94),Z5000,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2316,(R Z5780 u36 36),Z2316,Z2316⟩,⟨Z3194,Z7228,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z631 15),Z4366,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1443,Z5187,Z1443,Z1443⟩,⟨(R u113 Z2535 113),(R Z6225 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7430,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4708,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 Z1846 108),(R Z5367 u86 86),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u127 Z2837 127),Z6756,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3998,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1159 88),Z4901,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5639,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3051 127),Z7078,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z499,(R Z4222 u84 84),Z499,Z499⟩,⟨Z1366,Z5034,Z1366,Z1366⟩,⟨(R u38 Z2350 38),Z5857,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3237 63),Z7262,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4422,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1492,(R Z5218 u84 84),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6326,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3437,(R Z7576 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3771,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z924,Z4748,Z924,Z924⟩,⟨(R Z1918 u102 102),(R Z5409 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u88 Z2903 88),Z6783,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4056 u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1235,(R Z4934 u84 84),Z1235,Z1235⟩,⟨(R Z2212 u44 44),Z5684,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3105 108),(R Z7143 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4270 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1395,(R Z5072 u84 84),Z1395,Z1395⟩,⟨(R u106 Z2386 106),Z5990,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3259 127),Z7294,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4476 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5246 u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2633 113),Z6540,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3498,Z7649,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z974,(R Z4791 u86 86),Z974,Z974⟩,⟨(R u40 Z1978 40),Z5538,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2961,Z6845,Z2961,Z2961⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4104,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1290,Z4975,Z1290,Z1290⟩,⟨(R u108 Z2276 108),Z5748,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u63 Z3128 63),Z7182,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z594,(R Z4312 u86 86),Z594,Z594⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨(R Z2477 u44 44),Z6153,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),Z7356,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4546,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5276 u36 36) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2690,Z6619,Z2690,Z2690⟩,⟨Z3566,(R Z7739 u118 118),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R Z7851 u118 118),(R u1 Z15 1)⟩,⟨(R u79 Z789 79),Z4638,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1788 u36 36),(R Z5336 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨(R Z190 u84 84),Z3902,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1075,(R Z4865 u36 36),Z1075,Z1075⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5598 u36 36),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u106 Z3008 106),Z7041,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z459,Z4176,Z459,Z459⟩,⟨(R u94 Z1326 94),Z5008,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2329,(R Z5784 u36 36),Z2329,Z2329⟩,⟨(R Z3201 u30 30),Z7234,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z646 79),Z4374,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5193 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6234,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,Z7449,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z886,Z4716,Z886,Z886⟩,⟨(R u108 Z1853 108),(R Z5371 u86 86),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u127 Z2847 127),(R Z6762 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1174,(R Z4911 u36 36),Z1174,Z1174⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5646,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u127 Z3063 127),Z7106,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,(R Z4242 u84 84),Z506,Z506⟩,⟨Z1376,Z5051,Z1376,Z1376⟩,⟨(R u38 Z2357 38),Z5870,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3243 63),Z7269,(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4438,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u94 Z1530 94),(R (R Z5225 u36 36) u84 84),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2577 113),Z6434,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3455,Z7596,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,Z4764,Z941,Z941⟩,⟨Z1923,(R Z5415 u86 86),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6790,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4064,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1259,(R Z4939 u86 86),Z1259,Z1259⟩,⟨(R u108 Z2223 108),(R Z5709 u36 36),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3111 108),(R Z7161 u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z565,(R Z4290 u86 86),Z565,Z565⟩,⟨Z1399,(R Z5085 u86 86),Z1399,Z1399⟩,⟨(R Z2398 u102 102),Z6015,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3264,Z7304,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5258 u36 36) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2647,Z6558,Z2647,Z2647⟩,⟨Z3517,(R Z7658 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z139,Z3862,Z139,Z139⟩,⟨Z984,Z4810,Z984,Z984⟩,⟨Z2019,(R Z5546 u36 36),Z2019,Z2019⟩,⟨Z2976,Z6852,Z2976,Z2976⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4116,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1297,Z4979,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5752,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3153 127),Z7187,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z602,Z4322,Z602,Z602⟩,⟨Z1421,(R Z5152 u36 36),Z1421,Z1421⟩,⟨(R u49 Z2515 49),(R Z6163 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3296 127),Z7367,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4560 u36 36),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R Z5303 u84 84),Z1659,Z1659⟩,⟨(R Z2697 u84 84),Z6659,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3579,(R Z7764 u118 118),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z794 79),Z4648,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1798,(R Z5341 u86 86),Z1798,Z1798⟩,⟨(R u63 Z2808 63),(R Z6746 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3954,Z194,Z194⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),Z4880,(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨(R Z2104 u42 42),Z5605,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,Z7049,Z3018,Z3018⟩⟩,⟨⟨Z473,(R (R Z4192 u84 84) u86 86),Z473,Z473⟩,⟨(R u94 Z1332 94),(R Z5013 u36 36),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2339,(R Z5788 u36 36),Z2339,Z2339⟩,⟨(R u94 Z3213 94),Z7248,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4390,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1478 94),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2544 49),Z6262,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3413,Z7453,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u86 86),Z4726,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1860,(R (R Z5378 u36 36) u86 86),Z1860,Z1860⟩,⟨Z2855,Z6769,Z2855,Z2855⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4028,(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨(R u88 Z1218 88),Z4920,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5652,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3086,Z7112,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),(R Z4250 u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1383,Z5055,Z1383,Z1383⟩,⟨Z2364,Z5915,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7280,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4454,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1538 94),(R Z5232 u84 84),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2597 49),Z6470,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z7621 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z963,(R (R Z4774 u36 36) u84 84),Z963,Z963⟩,⟨(R u38 Z1929 38),(R Z5454 u36 36),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2940 113),Z6817,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4072,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R Z4947 u86 86),Z1273,Z1273⟩,⟨Z2235,(R Z5715 u36 36),Z2235,Z2235⟩,⟨Z3115,Z7171,Z3115,Z3115⟩⟩,⟨⟨Z577,(R Z4298 u86 86),Z577,Z577⟩,⟨Z1403,Z5124,Z1403,Z1403⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),Z7331,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4514 u36 36),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5266 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2668 u36 36),(R Z6564 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3536,Z7675,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z158,Z3868,Z158,Z158⟩,⟨(R Z992 u24 24),Z4823,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5550 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2990 u42 42),Z6860,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4128 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,Z4986,Z1304,Z1304⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5765 u36 36),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3164 127),Z7198,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4346,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1427,(R Z5156 u36 36),Z1427,Z1427⟩,⟨(R u113 Z2527 113),Z6186,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z7392,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4576 u36 36),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5309 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),Z6691,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,(R Z7792 u118 118),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4688,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R Z5350 u86 86),Z1813,Z1813⟩,⟨(R u63 Z2820 63),Z6751,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3986 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4891,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2113 106),(R Z5614 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3025 63),Z7058,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4204 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1341,(R Z5019 u36 36),Z1341,Z1341⟩,⟨Z2344,Z5835,Z2344,Z2344⟩,⟨(R Z3224 u118 118),Z7254,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z669,Z4406,Z669,Z669⟩,⟨(R u94 Z1482 94),(R (R Z5205 u84 84) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2548 49),(R Z6286 u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3432,(R Z7466 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3763,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z915 u86 86),(R Z4734 u84 84),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u38 Z1873 38),(R Z5393 u86 86),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u40 Z2873 40),Z6776,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z4042,(R (R (R u70 Z299 70) u86 86) u102 102),(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4926 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2182 106),(R Z5667 u36 36),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3096 u44 44),Z7129,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4260 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1390,(R (R Z5063 u36 36) u84 84),Z1390,Z1390⟩,⟨Z2378,Z5962,Z2378,Z2378⟩,⟨(R u127 Z3254 127),Z7289,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),Z4462,(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z5239 u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u113 Z2622 113),Z6490,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3489,(R Z7632 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z4782 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5510,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2953 113),Z6826,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z349,Z4090,Z349,Z349⟩,⟨Z1285,(R Z4951 u86 86),Z1285,Z1285⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5739,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3124,Z7176,Z3124,Z3124⟩⟩,⟨⟨(R Z589 u44 44),(R Z4303 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1407,Z5136,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6118,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),Z7340,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4534,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5272 u36 36) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2679,Z6591,Z2679,Z2679⟩,⟨Z3555,(R Z7685 u118 118),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3876,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1026,Z4848,Z1026,Z1026⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5581,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u106 Z2997 106),Z6878,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1315 94),Z4990,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u108 Z2293 108),(R Z5775 u36 36),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3177,Z7219,Z3177,Z3177⟩⟩,⟨⟨Z618,Z4358,Z618,Z618⟩,⟨Z1436,Z5179,Z1436,Z1436⟩,⟨(R u113 Z2531 113),Z6210,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7413,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z765 15),(R Z4580 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5314 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6703 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3617,Z7812,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7840 u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z786 79),Z4628,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R (R Z5330 u36 36) u86 86),Z1765,Z1765⟩,⟨(R Z2750 u118 118),Z6732,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R Z1071 u86 86),(R Z4860 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5587,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u106 Z3005 106),Z7037,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1321 94),(R Z5002 u36 36),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2318,(R Z5781 u36 36),Z2318,Z2318⟩,⟨Z3198,Z7229,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z632 15),Z4368,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1444 u84 84),Z5188,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2536 113),(R Z6226 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,Z7431,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4710,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1847,(R Z5368 u86 86),Z1847,Z1847⟩,⟨(R u127 Z2840 127),Z6758,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4000,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4902,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5643,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3056 127),Z7095,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4236 u84 84),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1369,Z5043,Z1369,Z1369⟩,⟨Z2351,Z5858,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R Z7263 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),Z4426,(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨Z1499,(R Z5219 u84 84),Z1499,Z1499⟩,⟨(R u113 Z2570 113),Z6346,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,Z7577,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3773,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z934,Z4749,Z934,Z934⟩,⟨(R Z1919 u102 102),(R Z5412 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6784,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4058 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1236,(R Z4935 u84 84),Z1236,Z1236⟩,⟨(R Z2214 u44 44),Z5700,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3106,Z7148,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4274 u36 36) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1396,(R Z5075 u86 86),Z1396,Z1396⟩,⟨(R u106 Z2387 106),Z5991,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3260 127),Z7295,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4482,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u94 (R Z1552 u86 86) 94),(R (R Z5248 u36 36) u84 84),(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2634 113),Z6546,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3500,(R Z7650 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z978,(R Z4795 u86 86),Z978,Z978⟩,⟨(R u40 Z1981 40),Z5539,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2965,(R Z6846 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z385 88),Z4106,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1291,Z4976,Z1291,Z1291⟩,⟨(R u108 Z2277 108),Z5749,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3140 63),Z7184,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4314,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨(R Z2504 u104 104),Z6154,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),Z7359,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4548,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5288 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2694,(R Z6623 u118 118),Z2694,Z2694⟩,⟨Z3572,Z7744,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z7852 u118 118),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),Z4642,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1789 u36 36),(R Z5337 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u38 Z2769 38),Z6738,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z191 u84 84),Z3922,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1083,(R Z4866 u36 36),Z1083,Z1083⟩,⟨Z2083,Z5600,Z2083,Z2083⟩,⟨Z3009,Z7043,Z3009,Z3009⟩⟩,⟨⟨Z460,Z4184,Z460,Z460⟩,⟨(R u94 Z1327 94),Z5009,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2330,(R Z5785 u36 36),Z2330,Z2330⟩,⟨(R Z3202 u30 30),Z7235,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z647 79),Z4378,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1464,(R (R Z5194 u84 84) u86 86),Z1464,Z1464⟩,⟨Z2541,Z6242,Z2541,Z2541⟩,⟨Z3395,Z7450,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z887,Z4718,Z887,Z887⟩,⟨Z1854,(R Z5372 u86 86),Z1854,Z1854⟩,⟨(R u127 Z2849 127),Z6763,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4010 u36 36),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1181,Z4917,Z1181,Z1181⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5647,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3068,Z7108,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4244 u84 84),Z512,Z512⟩,⟨Z1377,Z5052,Z1377,Z1377⟩,⟨Z2358,Z5872,Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R Z7270 u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u94 Z703 94),Z4448,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1532 94),(R Z5229 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2593 u118 118),(R Z6442 u118 118),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3456,Z7604,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3799,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,Z4765,Z943,Z943⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5416 u86 86),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u49 Z2921 49),Z6792,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4066,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1260,(R Z4940 u86 86),Z1260,Z1260⟩,⟨(R u108 Z2224 108),(R Z5712 u36 36),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3112,(R Z7168 u118 118),Z3112,Z3112⟩⟩,⟨⟨Z567,(R Z4292 u86 86),Z567,Z567⟩,⟨Z1400,(R Z5092 u36 36),Z1400,Z1400⟩,⟨Z2401,Z6018,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z7306,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4508,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5260 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2652,Z6559,Z2652,Z2652⟩,⟨Z3527,Z7663,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z985,(R Z4816 u36 36),Z985,Z985⟩,⟨(R Z2024 u104 104),(R Z5547 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R Z6854 u118 118),Z2978,Z2978⟩⟩,⟨⟨Z406,Z4120,Z406,Z406⟩,⟨Z1298,Z4980,Z1298,Z1298⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5762 u36 36),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3154 127),Z7190,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4326,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1423,(R Z5153 u36 36),Z1423,Z1423⟩,⟨(R u49 Z2524 49),Z6166,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3297 127),(R Z7368 u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4568 u36 36),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5306 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2698 u84 84),Z6662,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3589,(R Z7766 u118 118),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z810,Z4676,Z810,Z810⟩,⟨Z1808,(R (R Z5342 u36 36) u86 86),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6747,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3970,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨(R Z2107 u42 42),Z5606,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3019 63),Z7050,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4194 u84 84),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u94 Z1333 94),(R Z5016 u36 36),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2341,Z5832,Z2341,Z2341⟩,⟨(R u94 Z3216 94),Z7249,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4392,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1479 94),(R (R Z5200 u84 84) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2545 49),Z6270,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,Z7457,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4728,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R u108 Z1864 108),(R (R Z5379 u36 36) u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2859,Z6771,Z2859,Z2859⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z4033,(R (R (R u70 Z296 70) u86 86) u102 102),(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨(R u88 Z1228 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2179 106),Z5659,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3093,Z7114,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R Z4252 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,Z5056,Z1387,Z1387⟩,⟨(R u38 Z2368 38),Z5943,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3250 127),(R Z7281 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4456,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u94 Z1539 94),(R Z5235 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2598 49),Z6478,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7629,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),(R Z4776 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1930 38),(R Z5469 u36 36),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2943 113),Z6819,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4074,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z4948 u86 86),Z1274,Z1274⟩,⟨Z2241,(R Z5716 u36 36),Z2241,Z2241⟩,⟨(R u108 Z3116 108),(R Z7172 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z579,(R Z4300 u86 86),Z579,Z579⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6026,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7333,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4516 u36 36),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5267 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2670 u36 36),Z6566,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,(R Z7676 u118 118),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z162,Z3873,Z162,Z162⟩,⟨(R Z995 u24 24),Z4824,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2029,Z5562,Z2029,Z2029⟩,⟨Z2992,(R Z6861 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z420 1),Z4130,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1308,Z4987,Z1308,Z1308⟩,⟨(R u108 Z2285 108),(R Z5766 u36 36),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R u127 Z3165 127),Z7199,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4350,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1430,Z5168,Z1430,Z1430⟩,⟨(R u113 Z2528 113),Z6194,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,(R Z7393 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u15 Z762 15),(R Z4577 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5310 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6695 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,(R Z7794 u118 118),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R Z5351 u86 86),Z1814,Z1814⟩,⟨(R u63 Z2821 63),Z6752,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3990,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1154 u24 24),Z4898,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5615 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3030 63),(R Z7066 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z488,(R Z4210 u84 84),Z488,Z488⟩,⟨Z1343,(R Z5020 u36 36),Z1343,Z1343⟩,⟨Z2345,Z5836,Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z7255 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z671,Z4408,Z671,Z671⟩,⟨(R u94 Z1483 94),(R (R Z5206 u84 84) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2549 49),Z6290,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3433,(R Z7484 u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z917,Z4740,Z917,Z917⟩,⟨(R u38 Z1879 38),(R Z5394 u86 86),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u40 Z2876 40),(R Z6777 u118 118),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4927 u36 36) u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2187 106),(R Z5668 u36 36),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3097 u44 44),(R Z7135 u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4262 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1392,(R Z5068 u84 84),Z1392,Z1392⟩,⟨(R u106 Z2380 106),Z5966,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3255 127),(R Z7290 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z715 70),Z4466,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z5243 u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u113 Z2623 113),Z6535,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3493,Z7643,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z969,(R Z4783 u84 84),Z969,Z969⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z5511 u36 36),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u113 Z2955 113),(R Z6827 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z353,Z4092,Z353,Z353⟩,⟨Z1286,Z4966,Z1286,Z1286⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5744,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3125 63),Z7178,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4306 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1408,(R Z5138 u36 36),Z1408,Z1408⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6122,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7341 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4538,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5273 u36 36) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2684,(R Z6595 u118 118),Z2684,Z2684⟩,⟨Z3559,Z7686,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3877,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1027,(R Z4849 u36 36),Z1027,Z1027⟩,⟨(R u40 Z2038 40),Z5582,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2998,(R Z6879 u118 118),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z440 65),Z4140,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z4991,Z1316,Z1316⟩,⟨Z2295,(R Z5776 u36 36),Z2295,Z2295⟩,⟨Z3182,Z7224,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z619 15),Z4360,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1439,Z5183,Z1439,Z1439⟩,⟨(R u113 Z2532 113),Z6218,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7421 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z766 15),(R Z4584 u36 36),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5317 u36 36) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2739 113),Z6706,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3618,(R Z7813 u118 118),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R Z7842 u118 118),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),Z4634,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1786 u36 36),(R Z5332 u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2762,Z6733,Z2762,Z2762⟩⟩,⟨⟨(R Z188 u84 84),Z3885,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1072 u86 86),(R Z4863 u36 36),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5595,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3006,Z7038,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1323,Z5004,Z1323,Z1323⟩,⟨Z2319,(R Z5782 u36 36),Z2319,Z2319⟩,⟨(R Z3199 u30 30),Z7230,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4370,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1445 u84 84),Z5189,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2537 113),(R Z6227 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7444,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z864,Z4712,Z864,Z864⟩,⟨Z1848,(R Z5369 u86 86),Z1848,Z1848⟩,⟨(R u127 Z2841 127),Z6760,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4908,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5644,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3057 127),Z7104,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4238 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1370,Z5047,Z1370,Z1370⟩,⟨Z2352,Z5865,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z7264,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z4430 u36 36),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u94 Z1527 94),(R Z5222 u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2571 113),Z6410,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3451,Z7589,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3774,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z939,(R Z4751 u84 84),Z939,Z939⟩,⟨(R Z1920 u102 102),(R Z5413 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,Z6785,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1256,(R Z4936 u84 84),Z1256,Z1256⟩,⟨(R u108 Z2217 108),Z5704,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3108,(R Z7150 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4276 u36 36) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,(R (R Z5078 u36 36) u86 86),Z1397,Z1397⟩,⟨Z2390,Z5995,Z2390,Z2390⟩,⟨(R u127 Z3261 127),Z7297,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4496,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1553,(R Z5254 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2635 113),Z6547,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3505,Z7656,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z979,(R Z4796 u86 86),Z979,Z979⟩,⟨(R u40 Z1983 40),Z5540,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2966,Z6847,Z2966,Z2966⟩⟩,⟨⟨(R u70 Z390 70),Z4108,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1292,Z4977,Z1292,Z1292⟩,⟨(R u108 Z2278 108),Z5750,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3151 127),Z7185,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4316,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1413,(R Z5149 u36 36),Z1413,Z1413⟩,⟨(R u49 Z2509 49),Z6155,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3294 127),(R Z7360 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4550,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5289 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R Z2695 u84 84),(R Z6624 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3575,Z7745,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z4644,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1796,(R Z5339 u86 86),Z1796,Z1796⟩,⟨(R u38 Z2773 38),Z6740,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R Z192 u84 84),(R Z3934 u36 36),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),(R Z4867 u36 36),(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨Z2095,Z5603,Z2095,Z2095⟩,⟨(R u106 Z3010 106),Z7044,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z470,Z4188,Z470,Z470⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨Z2331,(R Z5786 u36 36),Z2331,Z2331⟩,⟨(R Z3203 u30 30),(R Z7236 u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z648 79),Z4380,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1470 u30 30),(R (R Z5195 u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2542 49),Z6246,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3397,(R Z7451 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z888,Z4720,Z888,Z888⟩,⟨(R u108 Z1858 108),(R (R Z5374 u36 36) u86 86),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u127 Z2850 127),Z6764,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u70 Z284 70),(R Z4012 u36 36),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u88 Z1216 88),Z4918,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5649,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3071,Z7109,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R Z4246 u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1381,Z5053,Z1381,Z1381⟩,⟨(R u38 Z2362 38),Z5875,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3247 63),Z7271,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),Z4450,(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u94 Z1533 94),(R Z5230 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2594,Z6446,Z2594,Z2594⟩,⟨Z3458,(R Z7610 u118 118),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z960,Z4767,Z960,Z960⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5417 u86 86),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2926 49),Z6806,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4068,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1261,(R Z4941 u86 86),Z1261,Z1261⟩,⟨(R u108 Z2225 108),(R Z5713 u36 36),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3113 108),Z7169,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z573,(R Z4294 u86 86),Z573,Z573⟩,⟨Z1401,Z5116,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6019,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z7320,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4510,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5264 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2658,(R Z6562 u118 118),Z2658,Z2658⟩,⟨Z3528,Z7664,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3864,Z146,Z146⟩,⟨Z986,Z4818,Z986,Z986⟩,⟨(R Z2025 u104 104),(R Z5548 u36 36),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2980,Z6857,Z2980,Z2980⟩⟩,⟨⟨(R u1 Z411 1),(R Z4124 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1302,(R Z4981 u36 36),Z1302,Z1302⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5763 u36 36),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3162 127),Z7192,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4332 u36 36),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1424,(R Z5154 u36 36),Z1424,Z1424⟩,⟨(R u113 Z2525 113),Z6170,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3298 127),Z7374,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4572 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5307 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2699 u84 84),Z6663,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3591,(R Z7768 u118 118),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4680,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R Z5347 u86 86),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6748,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3976,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1141,Z4882,Z1141,Z1141⟩,⟨(R Z2108 u42 42),Z5607,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3023 63),(R Z7051 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4200 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1334,(R Z5017 u36 36),Z1334,Z1334⟩,⟨Z2342,Z5833,Z2342,Z2342⟩,⟨(R u94 Z3219 94),Z7251,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4400,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1480 94),(R (R Z5202 u84 84) u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2546 49),Z6278,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,Z7458,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4732,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z1867 u104 104),(R (R Z5380 u36 36) u86 86),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u40 Z2862 40),Z6773,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z4034,(R (R (R u70 Z297 70) u86 86) u102 102),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4923 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2180 106),Z5660,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3094 u44 44),Z7115,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4254 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1388,(R (R Z5057 u84 84) u86 86),Z1388,Z1388⟩,⟨(R u106 Z2375 106),(R Z5947 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3252 127),Z7287,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4458,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1542 94),(R Z5236 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2610 49),Z6482,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3467,(R Z7630 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R Z4780 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1932 38),(R Z5470 u36 36),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2947 113),Z6820,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4080,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1282,(R Z4949 u86 86),Z1282,Z1282⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5728,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u108 Z3117 108),Z7173,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z586,(R Z4301 u86 86),Z586,Z586⟩,⟨Z1405,Z5126,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6102,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),Z7334,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4522,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5269 u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2671 u36 36),Z6567,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3539,Z7682,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3874,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,(R Z4839 u36 36),Z1023,Z1023⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5563,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u106 Z2994 106),Z6870,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1311 u30 30),Z4988,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2287 108),(R Z5767 u36 36),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3166 127),(R Z7200 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4354,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1432,Z5169,Z1432,Z1432⟩,⟨(R u113 Z2529 113),Z6195,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7395 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z763 15),(R Z4578 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5311 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2713 49),(R Z6696 u118 118),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3615,(R Z7796 u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3703,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4696,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1815,(R Z5360 u86 86),Z1815,Z1815⟩,⟨(R u63 Z2826 63),Z6754,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3992,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 Z1156 88),Z4899,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2116 106),(R Z5616 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3037 63),Z7070,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z497,(R (R Z4214 u36 36) u84 84),Z497,Z497⟩,⟨Z1345,Z5032,Z1345,Z1345⟩,⟨Z2347,Z5853,Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z7256,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),Z4412,(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨Z1490,(R (R Z5207 u84 84) u86 86),Z1490,Z1490⟩,⟨(R u49 Z2550 49),Z6310,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,Z7487,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z4741 u36 36),Z922,Z922⟩,⟨Z1886,(R Z5404 u86 86),Z1886,Z1886⟩,⟨(R Z2881 u24 24),Z6778,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4929 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2189,(R Z5669 u36 36),Z2189,Z2189⟩,⟨Z3099,Z7136,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R Z4264 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R Z5069 u84 84),Z1393,Z1393⟩,⟨(R u106 Z2381 106),Z5970,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3256 127),Z7291,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),Z4468,(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R u94 Z1549 94),(R Z5244 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u113 Z2624 113),Z6537,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3495,Z7644,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z972,(R Z4785 u86 86),Z972,Z972⟩,⟨(R u38 Z1941 38),Z5519,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2956 113),Z6828,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z360 40),Z4098,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1287,Z4968,Z1287,Z1287⟩,⟨(R u108 Z2273 108),Z5746,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3126 63),Z7179,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4308 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1409,Z5144,Z1409,Z1409⟩,⟨Z2454,Z6130,Z2454,Z2454⟩,⟨(R u63 Z3274 63),Z7342,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4540,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1629 u30 30),(R (R Z5274 u36 36) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2685,Z6615,Z2685,Z2685⟩,⟨Z3560,(R Z7687 u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3878,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1046,Z4851,Z1046,Z1046⟩,⟨(R u40 Z2039 40),Z5584,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z3002,Z6880,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,Z4998,Z1318,Z1318⟩,⟨Z2300,(R Z5778 u36 36),Z2300,Z2300⟩,⟨Z3183,(R Z7225 u118 118),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z621 15),Z4362,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1441 u84 84),Z5185,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2533 113),Z6219,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3324,Z7422,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z767 15),(R Z4586 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1752 106),(R Z5323 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2743 113),(R Z6710 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3619,(R Z7815 u118 118),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28246 ok28246)
