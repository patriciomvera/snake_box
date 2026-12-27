import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1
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
private def s24835 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785697394393132) (lf 90117) (lf 90117)) (node (lf 32438747504683) (lf 864786790262145070) (lf 32438747504683) (lf 32438747504683)) (node (lf 14765605004) (lf 8707610890496253411364) (lf 14765605004) (lf 14765605004)) (lf 7986798647)) (node (node (lf 11611119757) (lf 1116971880478572560) (lf 11611119757) (lf 11611119757)) (node (lf 385041) (lf 9150449851752004452406) (lf 385041) (lf 385041)) (node (lf 50033349713947) (lf 9002857875967457067046) (lf 50033349713947) (lf 50033349713947)) (lf 9445872513900345131228)) (node (node (lf 14429905047) (lf 7084387477402337886232) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 1004406082002976804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925349) (lf 1062950674377801784) (lf 1925349) (lf 1925349)) (lf 3490073)) (node (node (lf 1319063) (lf 8043744272225569259548) (lf 1319063) (lf 1319063)) (node (lf 106115557187757) (lf 765688909446594572) (lf 106115557187757) (lf 106115557187757)) (lf 139104127590573) (lf 3440987))) (node (node (node (lf 2483200005) (lf 105564055535668) (lf 2483200005) (lf 2483200005)) (node (lf 3020251173) (lf 8043645202929371578414) (lf 3020251173) (lf 3020251173)) (node (lf 1513271053890756686) (lf 6936804524210208047140) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 66527500640313)) (node (node (lf 5435957261) (lf 9150548910053085855760) (lf 5435957261) (lf 5435957261)) (node (lf 32439284441139) (lf 8855365002464456196160) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057693) (lf 1062940778773151782) (lf 68725987057693) (lf 68725987057693)) (lf 2056439)) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 105014501376038) (lf 8120639541) (lf 8120639541)) (node (lf 7852564549) (lf 6980042820) (lf 7852564549) (lf 7852564549)) (lf 3359023)) (node (node (lf 2214797329) (lf 8043564137036567134252) (lf 2214797329) (lf 2214797329)) (node (lf 516155) (lf 1062926485121990668) (lf 516155) (lf 516155)) (lf 16040714415) (lf 3178861))) (node (node (node (lf 1138699) (lf 9297843639466133225488) (lf 1138699) (lf 1138699)) (node (lf 59927477723173) (lf 9150666020136072118318) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698569875) (lf 1062939679261229092) (lf 14698569875) (lf 14698569875)) (lf 8389615707)) (node (node (lf 12013756563) (lf 6420241640352802766872) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579237) (lf 9150566958536455831630) (lf 31339638579237) (lf 31339638579237)) (node (lf 16980353181) (lf 1062942977796407338) (lf 16980353181) (lf 16980353181)) (lf 8658034753)) (node (node (lf 51129237069837) (lf 774704901304713244) (lf 51129237069837) (lf 51129237069837)) (node (lf 1531963) (lf 134148203995204) (lf 1531963) (lf 1531963)) (lf 13282196226605860044900) (lf 3350935)) (node (node (lf 352291) (lf 8855256905078282829868) (lf 352291) (lf 352291)) (node (lf 1153027620231151776) (lf 8707610881700160389140) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 7852679219) (lf 3506553))) (node (node (node (lf 9887652990688889487364) (lf 9297933711458680799248) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 963883575726948404) (lf 1433647) (lf 1433647)) (node (lf 65426915254355) (lf 765703203097755686) (lf 65426915254355) (lf 65426915254355)) (lf 68727329235005)) (node (node (lf 86321931657349) (lf 8855220865286147522584) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325524299797) (lf 9150666047623862812768) (lf 64325524299797) (lf 64325524299797)) (node (lf 106390194929471084095537184) (lf 846777891995222072) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3219847)) (node (node (lf 121508719730837) (lf 8855220867485170778140) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026805) (lf 134155384815720) (lf 35738222026805) (lf 35738222026805)) (lf 68727060930605) (lf 3359055)) (node (node (lf 3691307015) (lf 9150512896649229615148) (lf 3691307015) (lf 3691307015)) (node (lf 50033081278475) (lf 1062930883168305172) (lf 50033081278475) (lf 50033081278475)) (lf 68727597867123) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 1080958476085461027) (lf 286731) (lf 286731)) (node (lf 102816082665643) (lf 1008901980485484590) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028331806795) (lf 765702101975515172) (lf 61028331806795) (lf 61028331806795)) (lf 16712130743)) (node (node (lf 3154255887) (lf 7896044212248988041232) (lf 3154255887) (lf 3154255887)) (node (lf 532525) (lf 9150666024534118629430) (lf 532525) (lf 532525)) (node (lf 121510733439179) (lf 1062940778772856870) (lf 121510733439179) (lf 121510733439179)) (lf 1056887)) (node (node (lf 48930482233365) (lf 7896071238244798824472) (lf 48930482233365) (lf 48930482233365)) (node (lf 35737953558581) (lf 90166933315620) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990887) (lf 103361072889916) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 1269911) (lf 9298122869240100470812) (lf 1269911) (lf 1269911)) (node (lf 139100906021021) (lf 828739304229896204) (lf 139100906021021) (lf 139100906021021)) (lf 1957999) (lf 3318163))) (node (node (node (lf 1220741) (lf 963883580894396494) (lf 1220741) (lf 1220741)) (node (lf 33538124898341) (lf 9298023799943902789678) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728595) (lf 8117396144929766834212) (lf 1728595) (lf 1728595)) (lf 113643749955258445145505848)) (node (node (lf 10805715085) (lf 9150593946049359642640) (lf 10805715085) (lf 10805715085)) (node (lf 92487031301390908245950482) (lf 8855419045659984740416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101305051) (lf 828755795830571050) (lf 15101305051) (lf 15101305051)) (lf 2023647)) (node (node (lf 10537361555) (lf 9298122867041077215256) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023577) (lf 105014769811498) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 1062960569982451786) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 6510092321) (lf 9297942734051098345516) (lf 6510092321) (lf 6510092321)) (node (lf 1564859) (lf 6936714443421567451156) (lf 1564859) (lf 1564859)) (lf 7584194665) (lf 3285391))) (node (node (node (lf 5033517067) (lf 9150287701274697891856) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 864791188308672564) (lf 130303739125925) (lf 130303739125925)) (node (lf 133605092909203) (lf 90166933454884) (lf 133605092909203) (lf 133605092909203)) (lf 16980599019)) (node (node (lf 1220629) (lf 7084324427007554584600) (lf 1220629) (lf 1220629)) (node (lf 64325524299827) (lf 8265123247394833252438) (lf 64325524299827) (lf 64325524299827)) (node (lf 778327) (lf 8117396152626348228658) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 51131384569869) (lf 7600833263271384809500) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 12818645072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7315742795) (lf 3506497)) (node (node (lf 1400995) (lf 8855274919476792344620) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 801722103438393364) (lf 680003) (lf 680003)) (lf 7718199347) (lf 3375485))) (node (node (node (lf 86321394720907) (lf 7084333429808762830864) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 1008923970718318644) (lf 131403384971431) (lf 131403384971431)) (node (lf 12618104422856315822102) (lf 801732000116785190) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 114852675792889672121417788)) (node (node (lf 702645114753925252) (lf 837753097467363352) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93091568025198314593222676) (lf 122604942589964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709958095008) (lf 101162049634360) (lf 123709958095008) (lf 123709958095008)) (lf 3318163)) (node (node (lf 8117414157133615939732) (lf 963856087936040988) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570860085) (lf 6272631652368769122316) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314407980) (lf 3211601)) (node (node (lf 126455515504802) (lf 9150548925446248644652) (lf 126455515504802) (lf 126455515504802)) (node (lf 14698537163) (lf 1098959680724336660) (lf 14698537163) (lf 14698537163)) (lf 13724936101522781798452) (lf 1116982327450206224)))) (node (node (node (node (lf 1335429) (lf 1135001675037114412) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 7600878309163263246382) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879407095822) (lf 9002776810074652622884) (lf 12322920488879407095822) (lf 12322920488879407095822)) (lf 16577650871)) (node (node (lf 5301985295) (lf 8855301925681393827856) (lf 5301985295) (lf 5301985295)) (node (lf 7583834157) (lf 8043744288718243676218) (lf 7583834157) (lf 7583834157)) (node (lf 8191345281055680184474) (lf 91266445082662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1007711)) (node (node (lf 10330573028833030774806) (lf 9150449835259330035736) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 66524816023607) (lf 1062939679261450276) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876069) (lf 103361072988220) (lf 1876069) (lf 1876069)) (lf 3473695)) (node (node (lf 1826967) (lf 9150593952646429409308) (lf 1826967) (lf 1826967)) (node (lf 139100905906333) (lf 846753701665669132) (lf 139100905906333) (lf 139100905906333)) (lf 16175194347) (lf 3473761))) (node (node (node (lf 11074183301) (lf 1080987066810892384) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 8855401021365870575662) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404365078690807826) (lf 846766894463025188) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 140754200477940)) (node (node (lf 5570207763) (lf 702645108243398680) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 9298239982621621616704) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853149) (lf 8117414162626811232298) (lf 14832853149) (lf 14832853149)) (lf 9445859000902036996286)) (node (node (lf 12550627475) (lf 9298140881439586730008) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 1098976173398679602) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449944167) (lf 1062970465587003472) (lf 7449944167) (lf 7449944167)) (lf 3424567)) (node (node (lf 15100813469) (lf 927836086473228332) (lf 15100813469) (lf 15100813469)) (node (lf 4362575929) (lf 8707601874500905631764) (lf 4362575929) (lf 4362575929)) (lf 140753663541484) (lf 3195253))) (node (node (node (lf 13624254603) (lf 6862963493724590800912) (lf 13624254603) (lf 13624254603)) (node (lf 103915460010125) (lf 1116994970222805044) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443400341) (lf 990882084149723172) (lf 16443400341) (lf 16443400341)) (lf 16846250203)) (node (node (lf 10182728842672787832836) (lf 8264916047727113371672) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33538930286629) (lf 8855446079352376918102) (lf 33538930286629) (lf 33538930286629)) (node (lf 1827031) (lf 97863514849330) (lf 1827031) (lf 1827031)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 8855211860285916020764) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001394393259) (lf 6980100184) (lf 138001394393259) (lf 138001394393259)) (lf 16040960235) (lf 3195205)) (node (node (lf 88255274414894044026257412) (lf 8043645201829859950636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 828743700665794580) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662515) (lf 3506557))) (node (node (node (lf 10537246859) (lf 8855220860888101011472) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260774) (lf 1080983764853276724) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332287348761) (lf 828753597881057318) (lf 53332287348761) (lf 53332287348761)) (lf 139105067049149)) (node (node (lf 3691192343) (lf 981868287690702872) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 122605479460884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 101162049732664) (lf 876645) (lf 876645)) (lf 3457297)) (node (node (lf 270359) (lf 1134992876326256668) (lf 270359) (lf 270359)) (node (lf 68723839311925) (lf 738667311682322444) (lf 68723839311925) (lf 68723839311925)) (lf 16980484331) (lf 3162451)) (node (node (lf 466983) (lf 8855446056262632734764) (lf 466983) (lf 466983)) (node (lf 14698504331) (lf 6936723459416915230756) (lf 14698504331) (lf 14698504331)) (lf 16980549875) (lf 1134990677302861848)))) (node (node (node (node (lf 89070240874628) (lf 864786796906020910) (lf 89070240874628) (lf 89070240874628)) (node (lf 8633859947400709554314) (lf 9297978763947629002798) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 801730899531415588) (lf 62128917192783) (lf 62128917192783)) (lf 66528306077785)) (node (node (lf 11745222795) (lf 9150512881256066826256) (lf 11745222795) (lf 11745222795)) (node (lf 925713) (lf 8855446063959214129210) (lf 925713) (lf 925713)) (node (lf 1810525) (lf 91266445148198) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 10805780629) (lf 8265069170114444247064) (lf 10805780629) (lf 10805780629)) (node (lf 4362543157) (lf 860288695038050342) (lf 4362543157) (lf 4362543157)) (node (lf 7047258149) (lf 103361073053756) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 2214830105) (lf 6715398563727063498796) (lf 2214830105) (lf 2214830105)) (node (lf 9298023808194401632412) (lf 990868890010124300) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16040943823) (lf 3162467))) (node (node (node (lf 1187973) (lf 684626311687372816) (lf 1187973) (lf 1187973)) (node (lf 4094009357) (lf 9298140893534214635566) (lf 4094009357) (lf 4094009357)) (node (lf 14698602707) (lf 8707709969688055742500) (lf 14698602707) (lf 14698602707)) (lf 140754200477880)) (node (node (lf 12013707411) (lf 8264843990133075312664) (lf 12013707411) (lf 12013707411)) (node (lf 1089973376620322978) (lf 9150548944137946316878) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 15101304989) (lf 93465468338218) (lf 15101304989) (lf 15101304989)) (lf 8658067553)) (node (node (lf 14698373275) (lf 9150666008041444212760) (lf 14698373275) (lf 14698373275)) (node (lf 1116998273120780440) (lf 12818645060) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16577781927) (lf 129749620686936) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 15100813457) (lf 1116987273641361452) (lf 15100813457) (lf 15100813457)) (node (lf 141300197728417) (lf 7453232284685629177876) (lf 141300197728417) (lf 141300197728417)) (lf 17181843694) (lf 3252619))) (node (node (node (lf 13624500363) (lf 8043555114444149587984) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 1008911876090232884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16376283284) (lf 1062939679261524004) (lf 16376283284) (lf 16376283284)) (lf 68727731888189)) (node (node (lf 10182836931263069331460) (lf 7084333434206809341976) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 64325255864357) (lf 9298239994716249522262) (lf 64325255864357) (lf 64325255864357)) (node (lf 70925010280529) (lf 1098976173398753330) (lf 70925010280529) (lf 70925010280529)) (lf 17248821441)) (node (node (lf 103914654638229) (lf 6715398554930970476572) (lf 103914654638229) (lf 103914654638229)) (node (lf 9224227824150620029082) (lf 129755190755432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943819) (lf 3342661)) (node (node (lf 125355399856260) (lf 9298023798844391161900) (lf 125355399856260) (lf 125355399856260)) (node (lf 1892567) (lf 8707709960891962720276) (lf 1892567) (lf 1892567)) (lf 16846315699) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 927820693310439440) (lf 95118293082253) (lf 95118293082253)) (node (lf 385069) (lf 1135030259721961524) (lf 385069) (lf 385069)) (node (lf 1549291054346977304) (lf 846767994779959334) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 139104664527069)) (node (node (lf 12282175639) (lf 1134990677303001112) (lf 12282175639) (lf 12282175639)) (node (lf 101717107859607) (lf 747687704472633380) (lf 101717107859607) (lf 101717107859607)) (node (lf 876579) (lf 990893079266000952) (lf 876579) (lf 876579)) (lf 3375385)) (node (node (lf 188431) (lf 8855301932278463594524) (lf 188431) (lf 188431)) (node (lf 33538661785629) (lf 747674510937079820) (lf 33538661785629) (lf 33538661785629)) (lf 16980517101) (lf 3424599)) (node (node (lf 7046897701) (lf 9298239971626505338924) (lf 7046897701) (lf 7046897701)) (node (lf 14832722061) (lf 7748380198661611896868) (lf 14832722061) (lf 14832722061)) (lf 16980549861) (lf 783720904101576748))))) (node (node (node (node (node (lf 155653) (lf 927836092177694764) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622626) (lf 927837185984856110) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15839346828) (lf 9002758795676143108132) (lf 15839346828) (lf 15839346828)) (lf 7986667575)) (node (node (lf 6346382602072256233604) (lf 7896026197850478526480) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 925743) (lf 8043744286519220420662) (lf 925743) (lf 925743)) (node (lf 104576584825608357357961242) (lf 91264834371622) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513900345131196)) (node (node (lf 963870386017198226) (lf 7896044216647034552344) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 90166329376804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990885) (lf 1098979471933636664) (lf 1990885) (lf 1990885)) (lf 3375389)) (node (node (lf 1319055) (lf 8265105201110486532124) (lf 1319055) (lf 1319055)) (node (lf 106115557187741) (lf 8707628891700623392780) (lf 106115557187741) (lf 106115557187741)) (lf 15906676909) (lf 3490139))) (node (node (node (lf 4630683653) (lf 136347495333923) (lf 4630683653) (lf 4630683653)) (node (lf 4094009387) (lf 8265006131814288850990) (lf 4094009387) (lf 4094009387)) (node (lf 1513262256791076880) (lf 828752495953510436) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 113643749955258445950943288)) (node (node (lf 5436088337) (lf 8855419019271705673744) (lf 5436088337) (lf 5436088337)) (node (lf 63225878454323) (lf 8043744292016778559552) (lf 63225878454323) (lf 63225878454323)) (node (lf 1567305453124927516) (lf 1098969576328986662) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 2056431)) (node (node (lf 3959660571) (lf 8265105198911463276568) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119897) (lf 122606687420454) (lf 66524279119897) (lf 66524279119897)) (node (lf 7852564517) (lf 129749620686916) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 4362346521) (lf 8264925065921484406828) (lf 4362346521) (lf 4362346521)) (node (lf 516151) (lf 1098955282677825548) (lf 516151) (lf 516151)) (lf 8855513644349823500462) (lf 3244397))) (node (node (node (lf 2885787659) (lf 6346382602065745772560) (lf 2885787659) (lf 2885787659)) (node (lf 59926403915789) (lf 9298239972726016966702) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 909817291662245924) (lf 16309182611) (lf 16309182611)) (lf 8389615675)) (node (node (lf 14161240211) (lf 774702702281457688) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864371) (lf 8855446074954330406990) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826911) (lf 1098971775352242218) (lf 1826911) (lf 1826911)) (lf 8657969249)) (node (node (lf 33537050976269) (lf 6715389547731715719196) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064487979) (lf 111063493050442) (lf 33539064487979) (lf 33539064487979)) (lf 1925227) (lf 3375425)) (node (node (lf 417827) (lf 9297978762848117375020) (lf 417827) (lf 417827)) (node (lf 1153027620231119008) (lf 9002758786880050085908) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7986896979) (lf 3539321))) (node (node (node (lf 9887652997286160605194) (lf 783705503489703952) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3154468903) (lf 1080977167783411764) (lf 3154468903) (lf 3154468903)) (node (lf 48934106587159) (lf 8707628905994274553894) (lf 48934106587159) (lf 48934106587159)) (lf 68726792364093)) (node (node (lf 10537345173) (lf 9150368770466037219352) (lf 10537345173) (lf 10537345173)) (node (lf 64324987297813) (lf 9298240000213807661152) (lf 64324987297813) (lf 64324987297813)) (node (lf 106390194929471084095471648) (lf 8707709980683172020280) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3252619)) (node (node (lf 121508719730829) (lf 9150368772665060474908) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738222026781) (lf 1099008059235991647) (lf 35738222026781) (lf 35738222026781)) (lf 13429788193594314408036) (lf 3457359)) (node (node (lf 30239724199943) (lf 8043744281021662281772) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175256455500754599946) (lf 1098959680724140052) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 68727597867061) (lf 774708755769425936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080958479508570156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218878664843) (lf 1080959575597154350) (lf 96218878664843) (lf 96218878664843)) (node (lf 44535523139599) (lf 765702102512386084) (lf 44535523139599) (lf 44535523139599)) (lf 16577880279)) (node (node (lf 5301739535) (lf 8855274904083629555728) (lf 5301739535) (lf 5301739535)) (node (lf 368657) (lf 8855301948771138011194) (lf 368657) (lf 368657)) (node (lf 138003542139035) (lf 1098969576328691750) (lf 138003542139035) (lf 138003542139035)) (lf 1056879)) (node (node (lf 10330428900450345598996) (lf 8043645190834743672856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 105014367158308) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 909830485801779260) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 1269903) (lf 8265123215508996046876) (lf 1269903) (lf 1269903)) (node (lf 106115557073053) (lf 8707691942095406694412) (lf 106115557073053) (lf 106115557073053)) (lf 7584211023) (lf 3375457))) (node (node (node (lf 1351813) (lf 1008919577168183374) (lf 1351813) (lf 1351813)) (node (lf 24741897609229) (lf 8265069182209072152622) (lf 24741897609229) (lf 24741897609229)) (node (lf 63228026216531) (lf 828752498369429540) (lf 63228026216531) (lf 63228026216531)) (lf 113643749955257345633878072)) (node (node (lf 87970662170764) (lf 9150666003643397701648) (lf 87970662170764) (lf 87970662170764)) (node (lf 92487031319405306755432466) (lf 8855446067257749012544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103322218715) (lf 828755796904312874) (lf 139103322218715) (lf 139103322218715)) (lf 2023615)) (node (node (lf 10537361547) (lf 8265123213309972791320) (lf 10537361547) (lf 10537361547)) (node (lf 8120639513) (lf 122606955855914) (lf 8120639513) (lf 8120639513)) (node (lf 16443547813) (lf 115455700910160) (lf 16443547813) (lf 16443547813)) (lf 3424565)) (node (node (lf 10805813401) (lf 819749693805723692) (lf 10805813401) (lf 10805813401)) (node (lf 1564855) (lf 738671708118220820) (lf 1564855) (lf 1564855)) (lf 7584194641) (lf 3457393))) (node (node (node (lf 9597722763) (lf 6420241635954756255760) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1080963973643681844) (lf 103915460059277) (lf 103915460059277)) (node (lf 1089990970954113170) (lf 1062939679261327396) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 16980598971)) (node (node (lf 15944596496403) (lf 7600833261072361553944) (lf 15944596496403) (lf 15944596496403)) (node (lf 29140480991253) (lf 8855419057754612645974) (lf 29140480991253) (lf 29140480991253)) (node (lf 778319) (lf 9002839868166017318962) (lf 778319) (lf 778319)) (lf 17249050849)) (node (node (lf 85835946946058649289785356) (lf 7895981168451274506268) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648939) (lf 14966128720) (lf 103916399648939) (lf 103916399648939)) (lf 7315742763) (lf 3522881)) (node (node (lf 1466531) (lf 9150422824656682041388) (lf 1466531) (lf 1466531)) (node (lf 178127595151426) (lf 801722104512135188) (lf 178127595151426) (lf 178127595151426)) (lf 16577896691) (lf 3391869))) (node (node (node (lf 95117487743115) (lf 7895990169053459496976) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 1080981565829988404) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430134423) (lf 6936804525309719674918) (lf 14430134423) (lf 14430134423)) (lf 114852675792886373586534460)) (node (node (lf 1237015) (lf 864774695634239512) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1098955282677751820) (lf 1499191) (lf 1499191)) (node (lf 1153045214564941984) (lf 1098979471933341752) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 981870486713958428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33539064438813) (lf 6789140486433576091660) (lf 33539064438813) (lf 33539064438813)) (lf 13429788191944845590572) (lf 3244369)) (node (node (lf 126456052375714) (lf 9298122878036193493036) (lf 126456052375714) (lf 126456052375714)) (node (lf 15772278987) (lf 6272640672762163413028) (lf 15772278987) (lf 15772278987)) (lf 13724936103172250566708) (lf 774708756306296856)))) (node (node (node (node (lf 1204363) (lf 95668450787374) (lf 1204363) (lf 1204363)) (node (lf 129204361715851) (lf 8043600166933097791534) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339945998) (lf 6789203550022498926628) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 2039929)) (node (node (lf 9731956875) (lf 9150449830861283524624) (lf 9731956875) (lf 9731956875)) (node (lf 7583670289) (lf 8265105217603160948794) (lf 7583670289) (lf 7583670289)) (node (lf 9224371956933029675162) (lf 1062940778772955174) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 974959)) (node (node (lf 10330573028833030774804) (lf 9298023787849274884120) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825655833) (lf 1098968476817285156) (lf 3825655833) (lf 3825655833)) (node (lf 7315726437) (lf 1062952873400860732) (lf 7315726437) (lf 7315726437)) (lf 3490079)) (node (node (lf 1826959) (lf 9150666010240467468316) (lf 1826959) (lf 1826959)) (node (lf 864795044787617948) (lf 8117414146134136815628) (lf 864795044787617948) (lf 864795044787617948)) (lf 16175194343) (lf 3490145))) (node (node (node (lf 2617368583) (lf 1117024659922944112) (lf 2617368583) (lf 2617368583)) (node (lf 4094009381) (lf 9150548926545760272430) (lf 4094009381) (lf 4094009381)) (node (lf 12470512451469747699730) (lf 846766895268331556) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 1153058410315284664)) (node (node (lf 5570453523) (lf 7084252369413516525592) (lf 5570453523) (lf 5570453523)) (node (lf 133602945163411) (lf 8043744299713359953998) (lf 133602945163411) (lf 133602945163411)) (node (lf 14832853149) (lf 846770195413827626) (lf 14832853149) (lf 14832853149)) (lf 2105473)) (node (node (lf 14698111123) (lf 8855446045267516456984) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184537) (lf 122607895380024) (lf 136902151184537) (lf 136902151184537)) (node (lf 7986815079) (lf 129749620686928) (lf 7986815079) (lf 7986815079)) (lf 3506487)) (node (node (lf 12953329817) (lf 963864884029063212) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268288241696) (lf 6272640663966070390804) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140753663541484) (lf 3228021))) (node (node (node (lf 11476787339) (lf 7084324422609508073488) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884133) (lf 927847081589604404) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443482261) (lf 90166933520420) (lf 16443482261) (lf 16443482261)) (lf 16846119099)) (node (node (lf 10182836931263069331474) (lf 8855211858086892765208) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 33538930286613) (lf 9150593984532266614870) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827023) (lf 1062947375842721842) (lf 1827023) (lf 1827023)) (lf 17249018049)) (node (node (lf 103914386186381) (lf 9150359765465805717532) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001260109995) (lf 14966128728) (lf 138001260109995) (lf 138001260109995)) (lf 16846266603) (lf 3227973)) (node (node (lf 125905692565637) (lf 8265006130714777223212) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459221259480481796) (lf 828743701202665492) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880275) (lf 3539325))) (node (node (node (lf 11610988683) (lf 9150368766067990708240) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260750) (lf 1117012562409111604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 66526426882073) (lf 8707691956389057855526) (lf 66526426882073) (lf 66526426882073)) (lf 141304224719085)) (node (node (lf 5838675991) (lf 1008889885857579032) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 1098959680724262932) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 1062950674377605176) (lf 876647) (lf 876647)) (lf 3277077)) (node (node (lf 778273) (lf 7084387479601361141788) (lf 778273) (lf 778273)) (node (lf 35738221912093) (lf 8707601870102859120652) (lf 35738221912093) (lf 35738221912093)) (lf 139104127639725) (lf 3227987)) (node (node (lf 860199) (lf 9150593961442522431532) (lf 860199) (lf 860199)) (node (lf 129207314800843) (lf 747687702660694052) (lf 129207314800843) (lf 129207314800843)) (lf 139104933028069) (lf 1134990677303123992)))) (node (node (node (node (lf 1409392645) (lf 1008901984982138926) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 7084387489496965791790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 801730900605157412) (lf 53331750412305) (lf 53331750412305)) (lf 66528306077753)) (node (node (lf 13892706443) (lf 8043744265628499492880) (lf 13892706443) (lf 13892706443)) (node (lf 7583834129) (lf 9150666026733141884986) (lf 7583834129) (lf 7583834129)) (node (lf 68725987057755) (lf 1062940778773020710) (lf 68725987057755) (lf 68725987057755)) (lf 2105583)) (node (node (lf 12416393365) (lf 8855364980474223640600) (lf 12416393365) (lf 12416393365)) (node (lf 35737953542169) (lf 860290894061338662) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852630117) (lf 1062952873401057340) (lf 7852630117) (lf 7852630117)) (lf 3424553)) (node (node (lf 2214830097) (lf 7084333445201925619756) (lf 2214830097) (lf 2214830097)) (node (lf 1135011022429847708) (lf 76972793921548) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 16040943791) (lf 3309923))) (node (node (node (lf 1253509) (lf 7895891089861657165840) (lf 1253509) (lf 1253509)) (node (lf 7315365933) (lf 8855446057362144362542) (lf 7315365933) (lf 7315365933)) (node (lf 16309215443) (lf 9002857874867945439268) (lf 16309215443) (lf 16309215443)) (lf 140754200461496)) (node (node (lf 14161191059) (lf 8855139800492854706200) (lf 14161191059) (lf 14161191059)) (node (lf 1089971177395601554) (lf 9298122896727891165262) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101304989) (lf 1062942977796210730) (lf 15101304989) (lf 15101304989)) (lf 8658067521)) (node (node (lf 8043618171440365453450) (lf 9298239960631389061144) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136351858475160) (lf 6980100164) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892519) (lf 1062970465587101788) (lf 1892519) (lf 1892519)) (lf 3440955)) (node (node (lf 15101075617) (lf 1135001672419278892) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118368) (lf 747678907372978196) (lf 869299194305118368) (lf 869299194305118368)) (lf 17181843692) (lf 3375481))) (node (node (node (lf 1155085) (lf 8264916043329066860560) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 1080969471201902644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134155184259220) (lf 1098968476817358884) (lf 134155184259220) (lf 134155184259220)) (lf 70926889492541)) (node (node (lf 86321931657363) (lf 7895990173451506008088) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 9150593986731289870426) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287299617) (lf 846777889579302968) (lf 53332287299617) (lf 53332287299617)) (lf 9482761497348356702400)) (node (node (lf 103914654638221) (lf 7084333436405832597532) (lf 103914654638221) (lf 103914654638221)) (node (lf 9224227824150619963546) (lf 129749620686943) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040943787) (lf 3162443)) (node (node (lf 1026915284114751620) (lf 7896134299634698403884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15436792014) (lf 9002857866071852417044) (lf 15436792014) (lf 15436792014)) (lf 16309182643) (lf 3441023))) (node (node (node (lf 10537279629) (lf 963849490866274320) (lf 10537279629) (lf 10537279629)) (node (lf 3154485265) (lf 1117024657037197364) (lf 3154485265) (lf 3154485265)) (node (lf 1549304248956297240) (lf 846767995316830246) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 139104664527037)) (node (node (lf 14429659287) (lf 7084369463003828371480) (lf 14429659287) (lf 14429659287)) (node (lf 135802102669479) (lf 1004393987374891044) (lf 135802102669479) (lf 135802102669479)) (node (lf 942115) (lf 101162049798200) (lf 942115) (lf 942115)) (lf 3408153)) (node (node (lf 778263) (lf 9150449837458353291292) (lf 778263) (lf 778263)) (node (lf 68723570810925) (lf 8707610877302113878028) (lf 68723570810925) (lf 68723570810925)) (lf 139104396091565) (lf 3277145)) (node (node (lf 860217) (lf 9298276000423524368428) (lf 860217) (lf 860217)) (node (lf 15906463885) (lf 747687704002871332) (lf 15906463885) (lf 15906463885)) (lf 1135043461982863588) (lf 94568939159596))))) (node (node (node (node (node (lf 286725) (lf 963864889196724268) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 963865983540690990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15839494284) (lf 6789167521225479897124) (lf 15839494284) (lf 15839494284)) (lf 16712130791)) (node (node (lf 1171471) (lf 8855256889685120040976) (lf 1171471) (lf 1171471)) (node (lf 7583834159) (lf 8265105215404137693238) (lf 7583834159) (lf 7583834159)) (node (lf 104576584825608357357895706) (lf 91265371242534) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9445872513900345000124)) (node (node (lf 1253401) (lf 8043618169236979400728) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 90165859573796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 9003074058645175894072) (lf 1876131) (lf 1876131)) (lf 3391773)) (node (node (lf 1564833) (lf 8855401011470265925660) (lf 1564833) (lf 1564833)) (node (lf 139101174472891) (lf 6936804511016068513804) (lf 139101174472891) (lf 139101174472891)) (lf 16980484269) (lf 3539291))) (node (node (node (lf 4630814725) (lf 136350381572148) (lf 4630814725) (lf 4630814725)) (node (lf 3020251149) (lf 8855301942174068244526) (lf 3020251149) (lf 3020251149)) (node (lf 1513271052884099088) (lf 828752496758816804) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 113643749955258445950812216)) (node (node (lf 10035389081661512728588) (lf 9150566924451595370512) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 92484965266054652776169490) (lf 8265105220901695832128) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1567320846489067548) (lf 9003074048749571244070) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 2056415)) (node (node (lf 6107144219) (lf 8855401009271242670104) (lf 6107144219) (lf 6107144219)) (node (lf 4362543129) (lf 1062954526560845862) (lf 4362543129) (lf 4362543129)) (node (lf 6778560549) (lf 134148204068932) (lf 6778560549) (lf 6778560549)) (lf 3162419)) (node (node (lf 6509830169) (lf 8855220876281263800364) (lf 6509830169) (lf 6509830169)) (node (lf 516143) (lf 6125057704176870785044) (lf 516143) (lf 516143)) (lf 1974385) (lf 3309933))) (node (node (node (lf 5033271307) (lf 6420169578360718196752) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059301) (lf 9298276001523035996206) (lf 103915460059301) (lf 103915460059301)) (node (lf 133605361377491) (lf 90165859713060) (lf 133605361377491) (lf 133605361377491)) (lf 8255135803)) (node (node (lf 14161436819) (lf 6715389545532692463640) (lf 14161436819) (lf 14161436819)) (node (lf 33538661834789) (lf 9150593980134220103758) (lf 33538661834789) (lf 33538661834789)) (node (lf 794719) (lf 6936804531906789441586) (lf 794719) (lf 794719)) (lf 8657838145)) (node (node (lf 51129237020685) (lf 6862963500321660567580) (lf 51129237020685) (lf 51129237020685)) (node (lf 94902964506261946789871642) (lf 122609103339594) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7449976939) (lf 3408193)) (node (node (lf 1351843) (lf 7084387488397454164012) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 6789167512429386874900) (lf 565315) (lf 565315)) (lf 7986896947) (lf 3187075))) (node (node (node (lf 9887652997285959254020) (lf 6715398548333900709904) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 91277957943849737030778894) (lf 1117005965339246644) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12617996333166656897046) (lf 9002776811174164250662) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 114852675792889672658419772)) (node (node (lf 10268876933) (lf 9297942723055982067736) (lf 10268876933) (lf 10268876933)) (node (lf 93089501971846011145191444) (lf 14966128703) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 106390194929471083827036192) (lf 9002857885863061717048) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 837755296490618908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 68723839311931) (lf 6789068428839538032652) (lf 68723839311931) (lf 68723839311931)) (lf 110016824881924623630630956) (lf 3490127)) (node (node (lf 127005875364007) (lf 8265105209906579554348) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328513094792527882) (lf 81370840498196) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13724936103172250681444) (lf 783715955024183312)))) (node (node (node (node (lf 1138821) (lf 1080958476085649452) (lf 1138821) (lf 1138821)) (node (lf 129204361732267) (lf 1116988373152989230) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556239) (lf 765702103586127908) (lf 61028197556239) (lf 61028197556239)) (lf 16577880247)) (node (node (lf 5301723147) (lf 9150422809263519252496) (lf 5301723147) (lf 5301723147)) (node (lf 925741) (lf 9150449853951027707962) (lf 925741) (lf 925741)) (node (lf 138003407855771) (lf 909818391173873702) (lf 138003407855771) (lf 138003407855771)) (lf 1056863)) (node (node (lf 84628054252200188107210772) (lf 8265006119719660945432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136309) (lf 90166933577764) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 103359999246396) (lf 1990819) (lf 1990819)) (lf 3408159)) (node (node (lf 1826971) (lf 9150566931048665137180) (lf 1826971) (lf 1826971)) (node (lf 139101174472877) (lf 9002839847275296391180) (lf 139101174472877) (lf 139101174472877)) (lf 7584210991) (lf 3408225))) (node (node (node (lf 10000375941) (lf 981902377450422358) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964965) (lf 9298086850338686091310) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618214931) (lf 8707691955289546227748) (lf 50033618214931) (lf 50033618214931)) (lf 136905775554745)) (node (node (lf 1204243) (lf 9298239956233342550032) (lf 1204243) (lf 1204243)) (node (lf 92487031319406406267060242) (lf 9150593972437638709312) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 123709890977949) (lf 8707691958588081111082) (lf 123709890977949) (lf 123709890977949)) (lf 1958111)) (node (node (lf 12550643867) (lf 8855419023669752184856) (lf 12550643867) (lf 12550643867)) (node (lf 106115288719513) (lf 1098971775352168490) (lf 106115288719513) (lf 106115288719513)) (node (lf 134156258156708) (lf 6980042832) (lf 134156258156708) (lf 134156258156708)) (lf 3359031)) (node (node (lf 10805813393) (lf 837764092583641132) (lf 10805813393) (lf 10805813393)) (node (lf 1564847) (lf 738671708655091732) (lf 1564847) (lf 1564847)) (lf 7584161873) (lf 3482023))) (node (node (node (lf 10403029131) (lf 774698304234946576) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884139) (lf 1116992771199516724) (lf 130304812884139) (lf 130304812884139)) (node (lf 16443482323) (lf 1098968476817162276) (lf 16443482323) (lf 16443482323)) (lf 16846315739)) (node (node (lf 15944596496389) (lf 7895981166252251250712) (lf 15944596496389) (lf 15944596496389)) (node (lf 64324987412517) (lf 9150566962934502342742) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843423) (lf 9002857882564526833714) (lf 1843423) (lf 1843423)) (lf 17249050817)) (node (node (lf 85837127663781805736280084) (lf 8043555121041219354652) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916399648923) (lf 122609640210514) (lf 103916399648923) (lf 103916399648923)) (lf 8255266859) (lf 3547567)) (node (node (lf 1351717) (lf 7600923344060025405484) (lf 1351717) (lf 1351717)) (node (lf 178125514752004) (lf 6936804515414115024916) (lf 178125514752004) (lf 178125514752004)) (lf 16846332147) (lf 3416479))) (node (node (node (lf 9731940491) (lf 8043564121643404345360) (lf 9731940491) (lf 9731940491)) (node (lf 131403384938639) (lf 1117010363385823284) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 828753595465138214) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067245805)) (node (node (lf 1677910035) (lf 927825091356950552) (lf 1677910035) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 860278798225293332) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1153045214564941984) (lf 909828285704781880) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178765)) (node (node (lf 8117414155484147122316) (lf 1080949679992504348) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723570860061) (lf 738667310071709708) (lf 68723570860061) (lf 68723570860061)) (lf 13429788193594314358828) (lf 3260753)) (node (node (lf 319525) (lf 8855419034664868462636) (lf 319525) (lf 319525)) (node (lf 13893197963) (lf 6567788577942053109796) (lf 13893197963) (lf 13893197963)) (lf 139104933028083) (lf 783715955561054232)))) (node (node (node (node (lf 1335435) (lf 819750800632234030) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 8264961095818015064110) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197967) (lf 6936777502612443775012) (lf 13893197967) (lf 13893197967)) (lf 66528440393785)) (node (node (lf 11745239183) (lf 7896134284241535614992) (lf 11745239183) (lf 11745239183)) (node (lf 532497) (lf 8855401027962940342330) (lf 532497) (lf 532497)) (node (lf 9224371956933029609626) (lf 1098969576328790054) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 101715094462613) (lf 7896134288639582126104) (lf 101715094462613) (lf 101715094462613)) (node (lf 8120639543) (lf 860280998456541222) (lf 8120639543) (lf 8120639543)) (node (lf 7852597349) (lf 945859282820808764) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 8191210140627507527822) (lf 9298239962830412316700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1135012671898730668) (lf 846753702739410956) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16175194319) (lf 3514795))) (node (node (node (lf 2617434119) (lf 6346364587667236257808) (lf 2617434119) (lf 2617434119)) (node (lf 3020201997) (lf 8265123225404600696878) (lf 3020201997) (lf 3020201997)) (node (lf 12470512453668770955282) (lf 846766895805202468) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 1153058410315284664)) (node (node (lf 10134659219) (lf 7895909108658213191704) (lf 10134659219) (lf 10134659219)) (node (lf 133603213598867) (lf 8265105228598277226574) (lf 133603213598867) (lf 133603213598867)) (node (lf 1843421) (lf 93465468239914) (lf 1843421) (lf 1843421)) (lf 8658067577)) (node (node (lf 12550627467) (lf 9150593950447406153752) (lf 12550627467) (lf 12550627467)) (node (lf 105565532897432) (lf 122608163815484) (lf 105565532897432) (lf 105565532897432)) (node (lf 1958119) (lf 134148204068944) (lf 1958119) (lf 1958119)) (lf 3522871)) (node (node (lf 15100813465) (lf 1008900880973856812) (lf 15100813465) (lf 15100813465)) (node (lf 106115557171361) (lf 6936723450620822208532) (lf 106115557171361) (lf 106115557171361)) (lf 16175186156) (lf 3277173))) (node (node (node (lf 11476885643) (lf 7600833256674315042832) (lf 11476885643) (lf 11476885643)) (node (lf 130303739076749) (lf 963875879145439284) (lf 130303739076749) (lf 130303739076749)) (node (lf 16376365266) (lf 1062939679261392932) (lf 16376365266) (lf 16376365266)) (lf 9298289549712696230074)) (node (node (lf 10182836929063844724740) (lf 9150359763266782461976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64325524332597) (lf 9298167937122211463254) (lf 64325524332597) (lf 64325524332597)) (node (lf 1843297) (lf 1098976173398556722) (lf 1843297) (lf 1843297)) (lf 17248952545)) (node (node (lf 121508719730843) (lf 9297933718055750565916) (lf 121508719730843) (lf 121508719730843)) (node (lf 7010609527555859234970) (lf 134148203995224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15906726091) (lf 3260741)) (node (node (lf 94569074278532) (lf 8855301941074556616748) (lf 94569074278532) (lf 94569074278532)) (node (lf 1761487) (lf 828743702276407316) (lf 1761487) (lf 1761487)) (lf 16577880243) (lf 3359103))) (node (node (node (lf 86321394720901) (lf 9297942718657935556624) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664227982) (lf 1080987063388209204) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 66526963769369) (lf 9002839861568947552294) (lf 66526963769369) (lf 66526963769369)) (lf 141304224653533)) (node (node (lf 5838921751) (lf 1080947480969248792) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957927) (lf 747687702325149732) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 1098979471933440056) (lf 942183) (lf 942183)) (lf 3293461)) (node (node (lf 221207) (lf 8855274910680699322396) (lf 221207) (lf 221207)) (node (lf 68723839311917) (lf 9002749775282748817420) (lf 68723839311917) (lf 68723839311917)) (lf 15906726061) (lf 3277139)) (node (node (lf 466981) (lf 9298167914032467279916) (lf 466981) (lf 466981)) (node (lf 1053962173398212746) (lf 7453232293481722200100) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16980582645) (lf 774708756574732316)))) (node (node (node (node (lf 2483134469) (lf 1116988376039227438) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 8264979110216524578862) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 8707664933691781955620) (lf 62127843434513) (lf 62127843434513)) (lf 66528305946681)) (node (node (lf 13892968591) (lf 8265105194513416765456) (lf 13892968591) (lf 13892968591)) (node (lf 11216124835161132335120) (lf 7896134310629814681664) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 53332555816989) (lf 1098969576328855590) (lf 53332555816989) (lf 53332555816989)) (lf 2105567)) (node (node (lf 12416458905) (lf 9150512885654113337368) (lf 12416458905) (lf 12416458905)) (node (lf 66524816023605) (lf 105014501081126) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693637) (lf 6979977284) (lf 7315693637) (lf 7315693637)) (lf 3162411)) (node (node (lf 4362346525) (lf 7600842279266732589100) (lf 4362346525) (lf 4362346525)) (node (lf 1135012671898615964) (lf 1062926485121794060) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 16040911055) (lf 3211625))) (node (node (node (lf 1253521) (lf 8855121781696298680336) (lf 1253521) (lf 1253521)) (node (lf 7315234829) (lf 9150593962542034059310) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 90165859614756) (lf 14430134419) (lf 14430134419)) (lf 2056315)) (node (node (lf 12013723795) (lf 9150287705672744402968) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376418857106) (lf 8265123242996786741326) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2072797) (lf 945849387216158762) (lf 2072797) (lf 2072797)) (lf 8658034801)) (node (node (lf 1286173) (lf 9298275989428408090648) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780440) (lf 14966128708) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 8121032807) (lf 1099008059235991656) (lf 8121032807) (lf 8121032807)) (lf 3506491)) (node (node (lf 303139) (lf 7084369473998944649260) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 8117315071340380995604) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1990771) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 8855211853688846254096) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877763674252) (lf 1116998268757737524) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16376365204) (lf 765703200681836582) (lf 16376365204) (lf 16376365204)) (lf 68727329366109)) (node (node (lf 10268876947) (lf 8043564126041450856472) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 9298167939321234718810) (lf 33538661720085) (lf 33538661720085)) (node (lf 106390194929471084095537232) (lf 846777890921480248) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162371)) (node (node (lf 103914386137229) (lf 7600842270470639566876) (lf 103914386137229) (lf 103914386137229)) (node (lf 9224227823600260169882) (lf 129757338239080) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15772246187) (lf 3244363)) (node (node (lf 1368103) (lf 8265069181109560524844) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 81370840334356) (lf 1663051) (lf 1663051)) (lf 9224480056519836713138) (lf 3473791))) (node (node (node (lf 11611021453) (lf 1008885487811067920) (lf 11611021453) (lf 11611021453)) (node (lf 7583686701) (lf 1135039055815114804) (lf 7583686701) (lf 7583686701)) (node (lf 1794139) (lf 846767996390572070) (lf 1794139) (lf 1794139)) (lf 139104664395965)) (node (node (lf 12282159251) (lf 8855256894083166552088) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 860288694903832612) (lf 100617327796375) (lf 100617327796375)) (node (lf 106994141370981130044981282) (lf 1062950674377670712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424537)) (node (node (lf 86441664369572614215221262) (lf 9298023790048298139676) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570810909) (lf 9002758782482003574796) (lf 68723570810909) (lf 68723570810909)) (lf 16175177901) (lf 3359067)) (node (node (lf 1333122668064718884) (lf 819750793317351470) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 15906611341) (lf 8117315080136474017828) (lf 15906611341) (lf 15906611341)) (lf 8121147479) (lf 819749701120606252))))) (node (node (node (node (node (lf 155659) (lf 1008900885470511148) (lf 155659) (lf 155659)) (node (lf 90068884532266470469812234) (lf 981880382318608430) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 6936741473815424745508) (lf 1695823) (lf 1695823)) (lf 16712130775)) (node (node (lf 1140973575) (lf 9150404794865009737744) (lf 1140973575) (lf 1140973575)) (node (lf 7583686673) (lf 8855446061760190873654) (lf 7583686673) (lf 7583686673)) (node (lf 104576584825607806998102042) (lf 91266444984358) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 9445872513899808129212)) (node (node (lf 48929945346069) (lf 8855274908481676066840) (lf 48929945346069) (lf 48929945346069)) (node (lf 1515577) (lf 122606553071652) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 103359999148092) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 1826977) (lf 9150548916650155622428) (lf 1826977) (lf 1826977)) (node (lf 103916399599773) (lf 828739303156154380) (lf 103916399599773) (lf 103916399599773)) (lf 9298240007368016167084) (lf 3277149))) (node (node (node (lf 1155205) (lf 136347495456820) (lf 1155205) (lf 1155205)) (node (lf 7315234859) (lf 9150449847353957941294) (lf 7315234859) (lf 7315234859)) (node (lf 1513271053890756624) (lf 828752497295687716) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 113643491687329514818043960)) (node (node (lf 9731956877) (lf 8855446040869469945872) (lf 9731956877) (lf 9731956877)) (node (lf 92487031319406406334308386) (lf 8855401031261475225664) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 15101305051) (lf 6936804527508742930474) (lf 15101305051) (lf 15101305051)) (lf 2023663)) (node (node (lf 6107389979) (lf 9150548914451132366872) (lf 6107389979) (lf 6107389979)) (node (lf 8120705081) (lf 1098983323579875366) (lf 8120705081) (lf 8120705081)) (node (lf 16443613413) (lf 111057654382666) (lf 16443613413) (lf 16443613413)) (lf 3309875)) (node (node (lf 6509830161) (lf 9150368781461153497132) (lf 6509830161) (lf 6509830161)) (node (lf 1581247) (lf 6272631656766815633428) (lf 1581247) (lf 1581247)) (lf 62129722695761) (lf 3342701))) (node (node (node (lf 2885804043) (lf 8855139796094808195088) (lf 2885804043) (lf 2885804043)) (node (lf 95119232770189) (lf 837769590141796404) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410953375891) (lf 990882084149657636) (lf 120410953375891) (lf 120410953375891)) (lf 16980599027)) (node (node (lf 7748434236364146507923) (lf 6862963498122637312024) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661834773) (lf 9150666037728258162766) (lf 33538661834773) (lf 33538661834773)) (node (lf 778331) (lf 828760193877082162) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 51131384569877) (lf 7084324429206577840156) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 1098989367538212938) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8255283307) (lf 3440961)) (node (node (lf 1368227) (lf 8264979109117012951084) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 801722102901522452) (lf 614467) (lf 614467)) (lf 8255332403) (lf 3219847))) (node (node (node (lf 9887652997286160605188) (lf 6862972500923845558288) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 96218744414351) (lf 981902372551442484) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 801731997700866086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700)) (node (node (lf 10537312389) (lf 819738698689445912) (lf 10537312389) (lf 10537312389)) (node (lf 93091568025198314593337380) (lf 860278797688422412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140752589668572) (lf 101160975892536) (lf 140752589668572) (lf 140752589668572)) (lf 3293443)) (node (node (lf 8117288054694580748428) (lf 864776894657495068) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 33539064504349) (lf 6125057699778824273932) (lf 33539064504349) (lf 33539064504349)) (lf 13429734148749317144620) (lf 3178833)) (node (node (lf 100067236438178) (lf 8855401020266358947884) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175328519691862294538) (lf 1062930883168501780) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13724918087124272316468) (lf 1080953530431176720)))) (node (node (node (node (lf 1204357) (lf 1116987276527599660) (lf 1204357) (lf 1204357)) (node (lf 102815948431499) (lf 1135002771930906670) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 8707628904894762926116) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577781943)) (node (node (lf 5301723143) (lf 7896071233846752313360) (lf 5301723143) (lf 5301723143)) (node (lf 4362444817) (lf 9298023806540972556346) (lf 4362444817) (lf 4362444817)) (node (lf 9224371956933029675210) (lf 91265371340838) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007735)) (node (node (lf 10330573028832560988180) (lf 8855301930079440338968) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558553) (lf 122606553202724) (lf 35737953558553) (lf 35737953558553)) (node (lf 1089999768121016482) (lf 990895278289190972) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3440927)) (node (node (lf 1237135) (lf 8855446047466539712540) (lf 1237135) (lf 1237135)) (node (lf 139101174472861) (lf 846753701128798220) (lf 139101174472861) (lf 139101174472861)) (lf 7449927727) (lf 3440993))) (node (node (node (lf 11074117765) (lf 1008923975214694486) (lf 11074117765) (lf 11074117765)) (node (lf 33538124898317) (lf 8265105211006091182126) (lf 33538124898317) (lf 33538124898317)) (node (lf 12470512453668972421186) (lf 9002839860469435924516) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 141303956283577)) (node (node (lf 3422724115) (lf 6346382606463792283672) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 9150666030031676768320) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810651) (lf 846770193803214890) (lf 1810651) (lf 1810651)) (lf 1958079)) (node (node (lf 14698127515) (lf 9150566928849641881624) (lf 14698127515) (lf 14698127515)) (node (lf 136902151184567) (lf 122607492726834) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892455) (lf 129749620555856) (lf 1892455) (lf 1892455)) (lf 3408183)) (node (node (lf 12953329821) (lf 864785690750517292) (lf 12953329821) (lf 12953329821)) (node (lf 1581121) (lf 738671709728833556) (lf 1581121) (lf 1581121)) (lf 111225898279995991999184976) (lf 3178869))) (node (node (node (lf 11476770955) (lf 6715389541134645952528) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 1080966172666970164) (lf 130303739125901) (lf 130303739125901)) (node (lf 14832787605) (lf 945846088681275428) (lf 14832787605) (lf 14832787605)) (lf 16846315707)) (node (node (lf 29139004497941) (lf 8043555118842196099096) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412501) (lf 9298140915524447191126) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 990889780731052082) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 85837127663781805736280076) (lf 8264916049926136627228) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399583387) (lf 1098993765584724050) (lf 103916399583387) (lf 103916399583387)) (lf 7181262891) (lf 3178821)) (node (node (lf 3557138469) (lf 7896071249239915102252) (lf 3557138469) (lf 3557138469)) (node (lf 1459221259480481796) (lf 828743699860488212) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16443662547) (lf 3441021))) (node (node (node (lf 95118293049483) (lf 8264925050528321617936) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 1008926169741606964) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 828753596270444582) (lf 66526963769431) (lf 66526963769431)) (lf 139105067180253)) (node (node (lf 1677910023) (lf 963853888912785432) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855654) (lf 81370840555540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140752589668512) (lf 101160975990840) (lf 140752589668512) (lf 140752589668512)) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 1116978477548339228) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 35738221977629) (lf 738667310608580620) (lf 35738221977629) (lf 35738221977629)) (lf 16175177963) (lf 3342673)) (node (node (lf 7046750245) (lf 9298140892434703007788) (lf 7046750245) (lf 7046750245)) (node (lf 15772377291) (lf 6789149506826970382372) (lf 15772377291) (lf 15772377291)) (lf 16712114419) (lf 963859940656201752)))) (node (node (node (node (lf 1335443) (lf 837765199141748782) (lf 1335443) (lf 1335443)) (node (lf 8633913991695816810658) (lf 8855256906177794457646) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1071978770998050958) (lf 801730898994544676) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 66528440295513)) (node (node (lf 13892722831) (lf 8043708236831480463376) (lf 13892722831) (lf 13892722831)) (node (lf 925761) (lf 9150566947541339553850) (lf 925761) (lf 925761)) (node (lf 9224371956382669815962) (lf 945847188192903206) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 12416393367) (lf 8043708241229526974488) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136281) (lf 860285396503117862) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258181) (lf 990895278289256508) (lf 7047258181) (lf 7047258181)) (lf 3260709)) (node (node (lf 1318945) (lf 783720896652492844) (lf 1318945) (lf 1318945)) (node (lf 1135012671898730652) (lf 76972793823244) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175194287) (lf 3539297))) (node (node (node (lf 10268844165) (lf 6420151563962208682000) (lf 10268844165) (lf 10268844165)) (node (lf 7315234853) (lf 8855419035764380090414) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222074355730) (lf 846766896878944292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 136905708437688)) (node (node (lf 10403094675) (lf 8043483061248158040088) (lf 10403094675) (lf 10403094675)) (node (lf 837769598262853778) (lf 8855401038958056620110) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16980386013) (lf 909820590197129258) (lf 16980386013) (lf 16980386013)) (lf 8658067569)) (node (node (lf 14698111115) (lf 9298167903037351002136) (lf 14698111115) (lf 14698111115)) (node (lf 136352328261814) (lf 6376063044) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040911015) (lf 1099008059235991632) (lf 16040911015) (lf 16040911015)) (lf 3359035)) (node (node (lf 12953329809) (lf 1080958476085526572) (lf 12953329809) (lf 12953329809)) (node (lf 141300197728441) (lf 747678906567671828) (lf 141300197728441) (lf 141300197728441)) (lf 140753663541484) (lf 3309941))) (node (node (node (lf 13624369291) (lf 7895981161854204739600) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 981890277923356724) (lf 130304812884109) (lf 130304812884109)) (node (lf 14765670548) (lf 990882084955062308) (lf 14765670548) (lf 14765670548)) (lf 2072701)) (node (node (lf 10182836931262867980292) (lf 9297933715856727310360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339638464533) (lf 9150666042126304673878) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332555800657) (lf 1062947375842918450) (lf 53332555800657) (lf 53332555800657)) (lf 17248952513)) (node (node (lf 88521223348365) (lf 783712100559470620) (lf 88521223348365) (lf 88521223348365)) (node (lf 9224227824150620029098) (lf 122610311299164) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15906726059) (lf 3293509)) (node (node (lf 125355869642914) (lf 9150449846254446313516) (lf 125355869642914) (lf 125355869642914)) (node (lf 1892559) (lf 8707691946493453205524) (lf 1892559) (lf 1892559)) (lf 16846315731) (lf 3383707))) (node (node (node (lf 9731940485) (lf 864770297587728400) (lf 9731940485) (lf 9731940485)) (node (lf 8781505959233624260750) (lf 1117015860944044084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956297302) (lf 846767993974652966) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 141304224522429)) (node (node (lf 10268893331) (lf 1116976278525083672) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957911) (lf 860278799299035172) (lf 101717107957911) (lf 101717107957911)) (node (lf 942187) (lf 945857083797553208) (lf 942187) (lf 942187)) (lf 3326229)) (node (node (lf 221199) (lf 9297996768450533867548) (lf 221199) (lf 221199)) (node (lf 68723839311901) (lf 747674509863337996) (lf 68723839311901) (lf 68723839311901)) (lf 16175177957) (lf 3359063)) (node (node (lf 860197) (lf 9150666019036560490540) (lf 860197) (lf 860197)) (node (lf 15906611403) (lf 747687703466000420) (lf 15906611403) (lf 15906611403)) (lf 16712114405) (lf 783715955829489692)))) (node (node (node (node (lf 4630618117) (lf 1135002774548742190) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 8855274920576303972398) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 9002812838871671652388) (lf 62128917192721) (lf 62128917192721)) (lf 70926621024345)) (node (node (lf 1187857) (lf 8855401004873196158992) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 8043708263219759530048) (lf 1466419) (lf 1466419)) (node (lf 68725718605853) (lf 990883184466690086) (lf 68725718605853) (lf 68725718605853)) (lf 2105535)) (node (node (lf 828750302635278484) (lf 9298086838244058185752) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3825639449) (lf 945860936248999974) (lf 3825639449) (lf 3825639449)) (node (lf 7315693605) (lf 129749620490308) (lf 7315693605) (lf 7315693605)) (lf 3309867)) (node (node (lf 6509830173) (lf 7895990184446622285868) (lf 6509830173) (lf 6509830173)) (node (lf 532543) (lf 1062926485121859596) (lf 532543) (lf 532543)) (lf 16040911023) (lf 3309929))) (node (node (node (lf 10201727108) (lf 9150269686876188377104) (lf 10201727108) (lf 10201727108)) (node (lf 33538124849165) (lf 9298167915131978907694) (lf 33538124849165) (lf 33538124849165)) (node (lf 16309248211) (lf 90166933356580) (lf 16309248211) (lf 16309248211)) (lf 8389615731)) (node (node (lf 14161207443) (lf 9297861658262689251352) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 8855419053356566134862) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810589) (lf 1062942977796276266) (lf 1810589) (lf 1810589)) (lf 8658034785)) (node (node (lf 15944730714125) (lf 6420241642551826022428) (lf 15944730714125) (lf 15944730714125)) (node (lf 136352328261784) (lf 129749620613188) (lf 136352328261784) (lf 136352328261784)) (lf 8121098345) (lf 3522875)) (node (node (lf 319523) (lf 7896026213243641315372) (lf 319523) (lf 319523)) (node (lf 9445602264933595545760) (lf 747678908983590932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7852679251) (lf 3449251))) (node (node (node (lf 9887580933094851559428) (lf 9150359758868735950864) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1062952877763625100) (lf 1135012667535654964) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1761367) (lf 765703202024013862) (lf 1761367) (lf 1761367)) (lf 68727329366077)) (node (node (lf 10537312403) (lf 8264925054926368129048) (lf 10537312403) (lf 10537312403)) (node (lf 64325524299813) (lf 9150666044325327929434) (lf 64325524299813) (lf 64325524299813)) (node (lf 106389051217826615441096736) (lf 8117414170323392626744) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3187075)) (node (node (lf 121506572181645) (lf 8264925057125391384604) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548349) (lf 134148204068959) (lf 1548349) (lf 1548349)) (lf 1941613) (lf 3293515)) (node (node (lf 3691372583) (lf 8855364991469339918380) (lf 3691372583) (lf 3691372583)) (node (lf 58829979639883) (lf 81370840432660) (lf 58829979639883) (lf 58829979639883)) (lf 2007157) (lf 3506559))) (node (node (node (lf 10537246853) (lf 1080943082922737680) (lf 10537246853) (lf 10537246853)) (node (lf 532527) (lf 1135043453861691444) (lf 532527) (lf 532527)) (node (lf 51133398278219) (lf 8707709970787567370278) (lf 51133398278219) (lf 51133398278219)) (lf 139104127525053)) (node (node (lf 14429642899) (lf 9150404799263056248856) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 1004403882979688484) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892581) (lf 1098979471933505592) (lf 1892581) (lf 1892581)) (lf 3473689)) (node (node (lf 1319067) (lf 7896134290838605381660) (lf 1319067) (lf 1319067)) (node (lf 68723570745373) (lf 6789167508031340363788) (lf 68723570745373) (lf 68723570745373)) (lf 16980484325) (lf 3391835)) (node (node (lf 1400875) (lf 837765192095268910) (lf 1400875) (lf 1400875)) (node (lf 15839494346) (lf 747687705076613156) (lf 15839494346) (lf 15839494346)) (lf 8121147447) (lf 837764099630121004))))))
set_option maxRecDepth 524288 in
private def p24835 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c639852918ef00ac0ec4bb5976a31dc08d833e98ef0e9c70b4bb59c32387452e8e0f190231dc5da80231c43179c1e98e1f9ba21eda70ece091c31386e0578dee9c330cec19f83ab1c2f36c444083c10306384614c828114f615a45064e0b94fe2fbc6018bf11c16384470b832d14ba0ddc071896e9c2f29fc5f8866117fa2bec5f788f7067e113c5fd8d6914da36ec70ac47114ed38467058a7f17e219845fe865f18022e94708833f1c2625bc0a183fd16cd384e0d78a809c232fc453f832d14ba383e1ba837706ca26e44b78a51035604b40b2807980f2383614a88809c170cec19b8e0983662a02703ce011b1537b66f683d09bd737ac00c4e058d6209b40ca4e038a760f6a700c099003137fe1d5860901f20c026fec4c50d8a13826fdc4b709d537e6145828d112137de1d680950ad137d604981948e131d3438444e5898a13926f9c5930b22143a6f8c78f0f7b1efc3de43d1805200fa065c3c50046032c1e882a91b4a1d3a6f7c3c5004603546e283d09bdb00640d68deb812604ac0ca406f805607146f28019035a04ac0378164978732045e1814316f937a60da811e99db1b2467685390a1d379e2ae850e805f00bc12a8d4a86b30ea41ac4de5805600fa6f1c1eb0a7314e429b86b08553070c1544de18c960d62676c6c919d90d6e1d4835a9bbf157402c821a9bbb1ad42f186669bb706b403c80aa84eb0eb413a41db838a14ac0ed4dd98b3e166c2874d738daa13ba5ebc2311ae52f3e4c389e900ba22825e2c6d907852d965eb8b65178a35cc5e748e78f3a1bb2187c30911ce0c3c524832914990c3e187831714b9239e18488f711ce0c444754dd7806203a26eac6b70ccd03ee07d846c8dd30f1c2a786e91ba50f3e00f83ce9ba7070402482069b9707141288dca9ae714742a583c50382010c00f8d729ba31e243ab4dcf8a5617ea38bc0b100420b8c6b5871701a91bd63c486f49b9b00bc0ea4dcb805e076a6e4c5270cf617ea6e3c3c5028a35b466e8dc58eb21bde3a086f69b8714ec6c44dc1874e1b640dd83be9b7f1b642764dbd8d9a1a1a6ddc6d903762a026dcc095015536de1c78db58d9a2a026d9c6bb076536c60db8a809b5f0f141e7c51d079d36b632386c70d6136ae26984d107b536a636c8d9e9b4f01241024da58f8a1c926d1c1c5006207626d0c283052e21a26cfc4cd037613ba6cec0c508950bc61d182f09b3702741ed4d9985ea36226cbc01901fa0acc1804d95805e352a6c9c4d11a8e364600c812903291c863eb87209b1f1e34324c7cd0e09191e32486470a1d36362ac85a29b17071c0f44d89838e07aa6c3c3a70da60cbc1e14d83874e0f0a6c0c12509093556269809d1aa9105e20b83da9aeb193421f849299ff1d243c9c7950f2533f63228127068d33b62c886b08973133425c84ea99cf0764018845c82df176c06282ba82db05b40bf816e99bb0b3c05780d69953165c2db42c9859233ea31dc2830acd18de31d86990c6d1e8e3bb87d70df11b8e32e856a85930b2467e85291add0b26164851119ce0f2c3a986e319ba1e8c676805900a232a45c3854b0462159c2d38cee87970f141e54cdd99de14442a485a7059233746138ce719fe159c10f800d1b0133fe1e285110f461b8c3a983ca99bb157c6ba8cc7839a14b25e9c5a90acd1b7e2d385490acd0b261648d6e845306f416f822903a10b266ba8cff0a0a14a40158cfd0032360c2d4821f19ce14a467e85111b0e2e1c128824719ba32a432f854b0aca1e843d186df0dc61c943a983c51ada0f4c5e982c90172331a6c3c21f003e0f4c3a986e30f4613c42b3865f0a9633741228ca887a70f141e94d858cbe13c26c1c02b1b0314140ea4d7f82b605746ad80a7010535f61e7856b1af71d4c6bcc7b90f45056e0ad80a9010535de32f85e89aeb14ac6b7c1f7184d1c766b7871c9ae7081c38e86df0e9e0f4a6b8c61102020c023adc75b1adf1f143a74d6d8a42008c1e94d6b8a460b8c0e84d698c2204042364d6781ae1c5e38b86f38f521bca6b2c17d0efe1f343864d63828a019a6b0c0f30bfa04443148d5f8e021e543e04d5d8b2a16da2b6c183030209d435383028ad3165c13a4157809e020a0a8c4cd09dd040e282815102ae040a278c56d09e215a22dac5b50d3616ea6a7c5490ad5001600280031a9d356e05b80b503291dd611387749ab307140ea4d578e4a1f143d74d558b42105a6a9c3ad0b4209d26a8c3ad04e5040e0ca8d43016a03f40814ccb8396332a081cd470205353e2e082a89a9b134c20b4d258a5634923afc7c50eb50b26002800305921d7a3cec7c50e391dd600280010a960812372c6e50ee91b86370879c8ebf0d0c2e082aa8dd30f94374871e84df0eb413746e98dd21d7a6a5c1c503b51bc63d686f09a9306b403a81669a8f03fc00c40fd81fa00626a1c0f700312a061d383c091ff0e0c0d783c091f71cdc3eb87c886130c2447f8323061a23ea47fc30915020c2c4884309863a0c2418d88fe970708dc11a822117052dbe62a823d16dd33362d685ab1a01332e05c85d10575304e6098ccb1a8630ec1608ccc9827304c16a82bf05a2307a6a2c69f0d2e04b41ac4d4385860b6460a4ccb9a86304e66582c905be304a665cc2f058a332a6a1cc21198a0b346724d418b5616b468d4cd78b5616b466b43cd878a0f3269fc1a90765) (q (ReplayFast.packedGroup 6 0x72410e43bd874e0ef21dfc3a7077d0eee1d383ba892f133c24b4493899e124a248c4cf09211256267849489d3133427444e7899a139a276c4cd09d9368e1988dfe805f14a40174d718392377a6b4c52b1b4533160d78db698a313446b4416f839605ba61ac3ab1ae10f0e1e1838b1372336c1e18aff91ee0cec1c589b9076a0e9c62843c3878623dc57cc32d007a220461a863f851626e21e1cb07020a0cec1da83a70b7a20941e18bfb09de220470882990516063c53d89b9007e35cc1c0800f14ee0af423883050c2229b2277c82509de337c57c8a7708e229b43088101087a37021e1cb07020a0cec4b78199076a29fc31f82f5078622042758a77098a1ae42508aff14da03cc23881111b8a138257fc4c51ad210e42148a7307aa04942418a650efa106c3eb8e0a87872c1c4b7819906be29fc31f84ef14ee131435c84a100f2138460c878d0b820f063e687cb0ccd01e61d38e1515f20e6a002c00500f20f0466283c315fe2fbc47b83a7184e37d40d78383104a12e453b847114da370c70bcd691ae210f421d82bc9beb0e9c4b78d83030606dc4408df505020a6463b8273937228341398a7a9beb220401f805d004e2daa57cc03915f137ae13c828d14f628342a9c5970b710f0e1e08005076a331419d8a7f00f20f0c47b83a70aa60e2c4dc8c519c1e2c1c01c8c5117f60be413c8a0d012a06540a980aa98a312e453b882508e2337c536843d020237aa2a9c96f076a0cec47b83a70aa626e41cd8e0f160e0bac01c8af917f62eb417a8c5095f313bc53b882519be11c4536843d0202006409a8df48aa729fc47b833b076a25bc0cc8b07074e0e0452883a10246385c4408553174a2be45fd8e11020e0a0414c8085141a29ec0be809d1ae61c2c5328a770fae106c35c84a11c171e2c271455392de23dc583833b05d6209417a82fb05f200fc006800f004e07a453684eb14ee11c470544eb896a13aa0f4cd6907b210e421d81e9027638140ca865504ce154c12d4e17960e0e9c41284ef14ee385c5fd8cdf08e229b421e8611020210ec6e04e17960e0bac17a8e0b1c2b13bc53b8039104a337c2388a6d087a0f6400c81e900d636e2705cbad18a330640658c3c87870e9c62883d1036e0f0a6f6c10d1b8b1e3c37ec7bf0df931461da833b11ee0e9c4128029160e07544dc8c5101d212e453b8dc514da11c45fd82f91bd9371601480e9020237b26e0c2bd0609314647b8b070052356c01f80950e35075647b8b0700520ed419d835f07020e2c528896f01d2048c05d8c5119be0752583c4d1099a2c1c70a8a6c98a306640648499089e05346b4870514da1f3407986fb021507560ea8c5099bf35a4536847109de29da0eac4eb03a933161e083a703660f0c66289b919b700f47074cc587820cb40028c35874e00f44408dc305020a645068a7b0b2e09c4139c24d195107ae0f381eb0a6e09ca5d4ca0d050629ea1e0ca5d0782033257ecc2915fe309c2758a7709ae30921e0ca5d00f20014711833f03a72bf414b829504fe2ea453d8881141a09342cb809504e501e6002882500f2074c61a83c1074e09141e18183036e220463bc2810532283453d859704e530d60028a5d182b03345dac25317530a5c13f8b0194f632a450641d3904a074c1e0c9b903ae14a41e0871b84f228321e0cca9051a29ea0e9c33f076a09141288253104a1c6c63b81d30eae283414183c08eaf09bc04a803e8e37209463b88250e3636e46f2473185322202386c70d02f91c6e27f81e88b7711c453643c18b7629ea03cc0051c460e9c0d983c3104a388c03c8e19074e091401e888105020a645068a7b0b2e09c203cc32d1b8501be05d8d5b01f6366a002c06f0e6201e41d383bd000a01bc398871b00f229fc19d875719b60e9c1e082f51c2d1d5e1758bf117520bd460a80af05521c9c3c487571862008c1e947259b8a0f4a38dca7f08a6114403c83a70e360efc6e08c29035e29dc250896e8e3723dc19d872516022fec57d871a96030cec17a8cde8e4b2c0461a871b9ad229b42388a77037613aa03cc07914fd01be00288250a5631da002ca7f176a01bc398800500f20e9c1de807906760bac17a8cdf18762ea460a80af05521c943e287af0bcd01e652e833f18420dd41bb8365137225bc52880791989057e3df871a800b1cc40af83a7000a0efc0db83d0800b1cc40af833b05ea001466fc3c119b7384c4b743c1874e0dfc1b689b914a236c444083c102fe0d541408a0c800b1cc419d82f505d630ec60a85e70f5e1edc3e287890e4a1d5c00283d31861057e52e833f185e3084330837506ee0d9461489b912de29440af8cc59c420962398ce091c4509763df873083ab128453b406f976a209453f806f006207640ea852919b62974705833f198a01e466f836514a20974710c20904fe283266fcce519c6197425f8cde998b209401881d909fe25bc6eb8377015a02e467281eb198a179c1758d579aae0aa2705ca7f176a01bc7118cdb904a00c40ec852909fe36c444081e9053232a453d435584120d52037ce0b14ba388c19f806f019b0a244dc406f91ee03344b7807900de05945e6c1ad1c1901be47b80cd12de04a403740cd86ee336c6728bcd019a3882711ca5d1c3b0a5401e88809c3300ac0ea4e0f85162202705ce091b6237925dac82514fe382c5da8c7518d6) (ReplayFast.packedGroup 6 0x16ee14b829504fe29ec4408a0d012a08241e1c5971aa109ce2d08d5083d31e343da86490f161cdc1af838114a2048c3218349029e19a40ff805b0abe096a0eac2511b81074e3728754800b075452e8bb503aa297400285bb03a507560028d7303a5001666d81d30716209418381d3000a07541e141d383d209cc0e94a738f6a1f52139c1e904e5293633484eb8f6a1e320f4c1e911ee388c0f488f712de13ac1968a4d076a0c1c0028a7f0786077457f41e9820a0cfc0f484eb904a094412984eb15f236dc50641e9820a0cfc183896f14fe00141e18105067e0ed40f4833a83a7074c52e47e1874e2f12002cc7714ba2ed46c08c7714ba00142ddcbcd097229dc53f8325182a126424d8a73025e35d457e8dcf08aa1f8421c85bb05912bf624c832515f930561928c15097e30a26c0cc7714ba00140e9c39d03a62ed670e88f683a70c945da81d29ae706bc6c14cdf8366360a63bc00504e70e9c6c18183036e2204140829918ee0a2c1394005800a336e52e8e1d067d2c1e0388018960319042b640cb8afa3572002c00503aa032a412c02b1ab107560ee838b03aa26e2065c00501961444277896f03ba0ed453f8825065a293457fc1df15fe2832412c3b511ee0cec53f81e983ba07544dc838114a2190c09181f3160e06641d3835f104a2834140826311020d240a881e91601209658383a7104a22040f48c52960329dc39e86b909421e4c27040cb800a032c1968a4d03be28344b781dd076a29fc57fc03d110220960cd83a706be075414c8e11137229ec04e83810b2e35cc5328a5104e229dc20d81230c862092065c00503ba032c01581d91ab214a41228757141a2be61418a6d8b6a29ea065c96f000a077453f81d5019626e20eac279051a0a2c5068a7b1bee2202065c8f703320cec1da83a7060e0d7c1c081d514a2048c32180cb11020a641408e1114f6283404e85971ae629941388a77083620960ff86b90942138c1a4873f0f2d032e3218123160e0bac0cc815103d229dc5d686b90942138461e878b01961cdc1a34079818a176c15e4005860e0014288807909df00ac0ec44eb91020a641408b0080f301e41c589b919b62bfc03ccaf911ee2c1c19d83b5074e01e45fd81e911020a64140828b14f628344dc859704e20934600851d17e507a60a88cdf09de29dc21d85ba80f323dc19d8b07076a0c1c17d82f900f2220401f800d001e009c2758a7712de29fc25086b903320e9c1af882505320a041458a7b141a26e42cb83810d6207a431e8a6d1afa03cc23887cf1aff1bf4088407992de066453f835f00f2054453b86b9094213843c7878d02be1ed40fe85150a2619aa6bec6670a3619a2037c3ad00dd33b60e38cec9ad70eac70b4d63875a38126b0c3ab1b2d34fe1e28d7c99cf00b46bf4103805a040a0f5c1c703d533760e38de28fc3071467347df88e635823eec1c71c0d1f6e00d8d628dc7146c371435587520d523ebc4cd1bf51f361448df88dd3012437447cb853236823e3c4cd1b7d1f161cf8db28e2f06f438b47bf8046371a3dcc54f1b4d1eb636b85b68adb131c6c04185830a15b23cac0211ad508a6291822882b7009c0ad478980463372302c6050c610a960e182a48407070410142078382081a102c1c10409138e26284e285e70e8c17943e5878e0f92177c3a305dd0bb61d182ec84cb0e9413241d1837a0742156c1c305590aae0e182aa854f070c1534783873e34fa1d9c39f07651d3601183cc88670f24219442f879210ba21bc3c9086d10c61e48430890b131c242440f8996103a387c74d0e1d1d2e3a6874a8e7f1d3439f47358e9a1cd20bec79502f91c1e3ca87068ecb1e543b247418f2a1e0a380c7950e01002e3a0800a8e331d0438c46ef8e821bba373c7890dcd1eae3d687aa8ec71eb43b1472b8f7e1caa3bcc7bf0ef11ed63e687ca8eff1f343bf47398f9a1ce2394c7cd0e511c563eb87148dd71f5c375477d8fae1df23bbc7d70eed1d863eb87608e6f1f5c39b472d8fae1cb23d4c7a90f691e1e3d487868ef71ea43bd476b8f721daa3aec7b90eb91da63e3876889fb1f1427e46dd8f8a1b723b8c7c50ee11a563ee86948fb31f8434a47d58fb21a523cdc7df0d291e663ed86948e2b1f5434a44fd8f3213f2389c79b09f905f6389817c8e231c440be470f8e2a05f2385c70f02f91bae385817c80171bac00546e78dce002a36ec6dd00151c160cf84c509c61e343e68705024605343e586430cce1e2c3eb8737059e0d1a1a2c3a106890d1e1d0834686930e841a44487898e121a241c4c70905119e264846688cb13242324469899211a2209c4cb08251046265841087c70f1c1f143e7878e0f9a21ac3c90869138626284e089bb131426e44df898a137a6f0c1a91bf935ce2668d72978b06ec5e240fb89a203ea6efc1c91bcd374e1d48de09b9b14ec6cc4dc1838a37326dcc54f1ba536de0db8db89b3b176c6ce4d6d878a35b225cc1b1097133f61d08cfc9aeb133c6ba4569875a15a2138c3ad04e109de1d6827683b307140ec41d7838a075a10ac1c9042908660e48218842f072410b448f899e123a17fc3ab05fd0c0e1d58302860b0eac182435d87520d721abc3a906ad086e0e4821a856f072c15b42bb83960aea0f3c1c703cd11b6268846c86030eac18048ff875223fa15cc1cb05710af60e582bc843b))) (q (ReplayFast.packedGroup 6 0x12fc0b58e1902d201c406f80188fa720cc00283bb07061f4c6b58ad708e20c7c67c47d395360014544830b054233242b0c16f0572174422a427d84fa158445487d31125158614c856092df0fc409b8494913312d427447ad87d21eb2446cbb50295212609981948f5b1a5c34d84950e7b062c6a6470d8c86190454b470b8e12053a31ec7070e79158613e8aaf0fa62b821a3c6fd0e150a1e386814c84fb0d1c13e897b1326212414385bb0526254a13ec3470f5a22ac449856110e609f44b7885e8ac322ac250819f0d72195c2dd885f0ac2223444c84191c5e1e343da86690c7a19044528139095e125469883ef0b0e0fec2948b99046a311a446cda71aaa22941ee86410ada379c33447ad85321eb2443c4af09291eb61a387ad155d20fe13d8a408e3f00b404143478d7200141a38893155e2a344bd841f0e0b12843824347868e2832143c28712c516361058d50868f1ae4262800509421c7c455888d0742048c32187050832226452e88730b1a221c1a3819f065a20fc067814d0c921e34270847114ed221e09183a1098a360c34c869b14da0d1e44382a1068e1ce43ea860314ef0f544504a6d8246067c2628a770e06053406480cf14da20fa53bc1230efa03ac0428d4d07ba0fa42b688a494bb355413983dd07d207fc452834914ba121238fc4a1033e1ae400282991536190c382841b0e3e2b1a075c3a10e6e1bac1a380eb053e0c0252ec7410e791c7e09180a1029e1c0c39b834903fe09cc38f4a0d90920a644c949b9851a217a4b7c3811c520a0c43947ad8f5a220614589f68f5b0e04714871f85022902373c2b9056e03046ba4601887231422ddc3811c5109ce04e827285231d641e940cd8dce1c7a002c291110200146cb8a7b1c86297430080cc8af72e1411a8c2085232bfc50687ad12de15ec53d8291000a1b5c6dd8a77083616ec5328a7f1aba0dfc2be89b8941b15ec53d80051c791eb6002857b14f61eb453f86c9052a29746dd85bb14ed1eb64b78a0d15fe15ec53d8df903060a4405080050dae36ec53b84a108362e4c5328d5d0b2a1eb2506c57b14f6381c0c18a0d14ca16546a68aff0dae0fdc2db4a0d8522106c5064e078af629ec6fcc0051c6e2bfa2bdc29b0af629726a1c4d31b21343e08d83d0995310a422b4a5187d213a4273817f0d2e12522ddc291083629942ca85790b6115ee148841f1b5229da148c2910b7615ec0028e4314a2381c53d4a6d81f2047a148c57b000a0a446da8a5d019a15ec00282911b6a2974300829714f50a4653f896f0af600145368a5113720dfc68784a114ee36ec2768a5d0daa0a4453d4a6d92de001452889b906fe32a41fe8d130ac229b2654cb8f046a08f46198e051a252ea62948d4a94a315ec03e860114f637e42bd80051b6e390c5d44a0d896a29da413c3d707e9208e6a180fd06751cc63bf878c8c7f053c38387488b1f38441e9457b8af6383452e457b910215ec0028e391c5915ee440896f0e6218fc0028a7b0dae36ec53b88271046087c1408a0d195238a42bd8a510b1e29fa714ce2b04122a040bf81831c5105960d68037003204a406d81649c8b0abc00c4e438dae36c2712c1231c493906094812b003138fe09881949c4b0db47124db5836e36d26e2c4e51b8a044a71ece3915fd38ee2bc86868bab17543584e39835e38de36b8a809c6b00c40ed4e338062352a718c12306c6053a2c7c19b1c5e0db42c74e2f89421ae42714e2d853229ea715c2090d2e1a6c1ad818b179938a65e686a306b5389e0918e258c860d22711c6d5097138863da87449c3f038406d8018836312ec0d887c69bc704bc6f14e1d89ca37140884e1980fe039c0b347d78d961f5a70bc26f04ea166c10d4e118e321d62707c3b315fa04426bec0fd060518062be85b48b1f190c09183a109421ae40cf84c50f161e3439b86490f6a0d241a3814d029e19a43338d7d0086152c2e080af0ace1e843ce8da509fa081415486010b1e1c526f5c0f90601193e3278131056a0d726dfc095179b08246a8470d8c921c325e2c3f508051f4e25a87c68e131c243e9471b8c8a0d22002cdbf000a1b245e640cb807a0cfa002c0cb000a16ee52e828904fe0a544dc8a0d110207a604a8dda819700141ce83970b762972002c005071626e4707807b137236dc38d400581962f1453b8a7f0d7225bc0cf84a109c636fc36b8005039a07a46f547ad87f63532065cdbf0dae2f1453b87ad1102106c1458a65019626e23d6cdbf0dae00140e681b70f5a37ae6f589b8949b29342714e0b8daa1f5a5e2ce0b14ba38446df86d5051226e42bd8bc49c2b03cc0884e119c1629746fe839d0b760e5a705cdbf0daa367a3d6c3810afa360403e87ad1952024c12d85910439381e14689b89c0b14a40eb4dff8abe10126fec4bb1bf706c42744df9852e29726fac6410909379e3a087d09bc70fa424a4dc78cf611726dfcd9714f536ce0d580e302cd369e1f48d549b4306e40a84d9785320a3414b8283110226e452e8a0d1b1f06dc04a8d8180fa02aa6b9c0951aa1336e2bf85f90d0131de6c7814e9853048c0a74af98d8a2be260ace1f0bd500160028bcd979a2f142bc8a7a978b2f3453d8ca9141a09fc13c8bc489db06e42764bcd852e0a345e2ca5d071a26e25dac6490df52bfe14a8a5c8faf06e43eb4afd8e021d2257cc3250f05) (q (ReplayFast.packedGroup 6 0x236c382441d9696133426884d311b62ad4568841d007a227246dcb4b09a2134c46d8419083e00f444a48db89a2134c55b841b007a227a382c4d10e0a233441d828d124920ee356869d0b711c1626886ad0d3a1c14492857d0b651c1626884cd1246134c48a86ad0d3a1064361829905060a5c41d88db121236c46df838b11de0d7c1c68903116a1c144944e59899a134406a8e5788ea11cc5344e55858e035a729c0b91bad381629484ee84a7094c7024e5184a614a47194e4b8d7219aa329c65302720d6a58ec5490a3a2c726bbc5c70c860aaa6b3c1b30666360a5dac8b7176a22e211fc23f1acd11de30c84769acf0b740a18d6703a12f4e2038424968701140304b2986960af2593c6f701a92c9601281d08f871f0c31240b38166172421a4b218a4a00941e947c38e961f0a023c1bf008e00cc0054b1f8a96159a58ec3d31af6159a58dc5bf1aed2c66022847f07cd08762a58549165208745a1479f8f3e37441e5420183ce080258bc34313892c560798b9315ef357c0864aed8c7217ea1d4c04300c108761d483ad0aba016410e454f8a9613f21f2c54f07c92b9e23a8ac88e4f14541678726948f11c456d47278b821c9a4b8c525004a163a4b2c5a70acd1c9e30c85e68b1f163c0e847018e661c0408647178a262f4a355c04300c91a7e4b3896506ca25c230dc5c9016610ca10ac8f311e2126c47c420187520eac1d386ab0c362bdc10a8b17057205bc3738e4b0ba22c7c5768a4904022c9c10f8717020a0c9472a42158c362bdc1d583a70d3e0b2c1608aed1632046c19a420187560eb435589fd0752291c30d8af71356080458a8217042a155c0278b2504862b9a34fc3ab0d560e9c52483ad1ca1186e7268e53162e2c7459086ab07560e9c593861b15da2c6c011869f1492170415487271b4a1bd43d780d50bce04141948e55866a2c62729c3a907560ae415b8503001e076234fce4b059e2c5a30dcb2707520eac1d386e70c362c5c1618b190d3e0cda590cb21164e148458e4b219c9a2c8457b4e5184fe27f2590c5191641393e2e085e68d571aac57b81f716412c6e1d483ab015a02bc15b8b168d57393434f8b1b07560e9c0028337062a2c6230dcb2707560e9c590869f000a0cdc30d8b188d3f1a7c35586309637392c58b83a907560e9c7278af705820b2c16682c516322bb45938b1b066a0cdc07185f5072d393e7258b170d3e0eac35583a71c9a2c9c1618b190c620cda726c02b0a560762725c3a907560ae415b86e70a0617440078aed03b22c9c1718af683cf0eac1d681e69ad711cc6b54e498742190c38a45d98392071c13845d58bb21752723c5ff05420c341774e3d8c8619a25e8cbd119ea0b8c612458d803238042c64e398daa13b271bc5f10bf23762716c1831a9938a66f8862a881f069c045840f09c938760d983ba9c1b04e432984928f8f1b1c2fa863483631ae40d840938126006201bc037003106ee0dd87c68c1f183c1824e078d72126c2714df98c0603d41794de784ea385c34d88fe9bc70dfc1b689c89b2f12840a74d6b81e617f423347398e721f526aec5af0f561a52275c4eb0cd531de0cf8125093a31dc270463d833e18f2698c3171709345e18b80f10bfe0bca682c23d046e2dc267cc23d046e2daa5c5cb8b046a30b2667cc59046a2e825cfcb9f1a02187469e4b9f8c3218846824a6d82460db43218a6c929b126c250894c96df2dbc11b8235173d33260d28e1c976b126c45f46938c821a4a5ccc1a502212e4e2fe8624937f03c407989be970b03c456f40bf818602fc0ca493d927a11bc4944b0781e62b7a57fc94f051a263a56fc6bf034a11d470e431b83460dc435d831b07652b1e1d4812d03292b06096835a87df0fbc24a407f897e01fc20248a59582106c4524a9b927a126c4974a97897e386439a801894ff29fc4fb434986921ce43a24a8d809e29ea53fc9f3083e217a53dc557043129de10c8053009e02aa536c737069118f60918645093a0d2431e814e94bb03740728018949b009c0414a0d887211b24dcc6fd021515862d0856092f709bc0c78304915305340ba810a8fd31904334427d8c7a05320b6c27d02da1fa4557488184de084407e483f855e3802207c40f10671d8c3c847e98532224a39ac12901be059a386c2a119f91a8607a86a08dcf02e415b41b189c213ac333416d836205b2350c4c90742180c15082f107e31cd43ec416d87e222ac0b689b88d271ae4526416d8fd212fc1c5808102d605b4094812b01ce00621f8c29907e1158604e827487e32b841f889391066124407184bf023e0cb42b0849b15be04bc6d98e1902d201c41c180190dce11040634561897e1a4c1c583830ac11a4e0b6828b010227da248c4bf031203dc6d98e19160d0fc657081a70d7220cc25f870d09362b7c0978e190d261a8434b86531b062a04183838b07e22b5c07984710922387420d88a8892320fc4fb43f18872124423683f11a8d1a4e09781a7097e378c24a8493158e0f7421484390836022c56b80f308e213943c7878b0ef21d842338693081d1c363868a81071622022b0c9f71536001454482a10ac2333c13d841b148222a656387d39aaa35c4139470d95c21a7434c81a70d7220cc25f87d3076e345c2388ad7115204840c4812f025a11b456f870d08520f542418ac70efa106c3c584e29153) (ReplayFast.packedGroup 6 0x126c13188de850b133c13188dc81bf094c5788b57099a133c01082d3042a2d8406f8285161e0b3459782db057a0e262848daa85b72d5c010821516c20a1458782cd165e094c57884cd099e0b4c160815d15d20e1c1a588d704562caa142c2c104a62bc47288b5d16ae1334267802105a6057457486ad03261a742d9823d1276235c122838b1aa2244c14288e485832d5c010821516c2133426782d3030e063459a816b0cc20b7c587802f16ba020411d88d684a72d5c01080c916c208541678b2f111e116a10ac4cd099e0852010c6a50d3a0b6c0108b0f0582094c34042c180422c3c1c88af105b62d5c1c084cd030e06342958dcb15d2059c0a288b90bea0b0445e402187222bc416d80210ae204f41c483bf0cf60b445ae82cb0a3e2cbc2e882bd015a0344379875510d50efe16d8571071e04f41c88af10042195c5ab838115ca1a9434e84cd16c21a0429182e311e6036447586f50d8a1edc1df85fd0bd515c61c88af116ae1334267857116c20b8c47988f1093a22c22b8c39115e20b441658b2f0ae2223e26884cf1b3915c622b839185b62d5c26784d3072215c4587888f0cf611445ae8b4d167a147c01283d30e9e0c3c3b888a1802602e46d58b2f0a0e02cc1fa847f1689223e16d83910ae22c3c5ab86a50d3a133c5b08681111e2ba401683fb01d22d1405d80b9169a2cbc23f82cd11e1223e44782db072215c45878b57099a2284459849d046a2342459c4cf046a233a450c235115d223e15f82db0d4a1a74447889d8b0a1a02447c38d0bea0cfa2b8c6a50d3a39446b4868087230b6c352869d072215c45878e511c6a1a022b8c571165e0b6c0ae8ae907220e3c1c4835f057e0c1c44e82cd111e2d8244ec4cd099e23cc47888e911d6230c09386450d8a06a411583490765223e0ae8ae907220e04266867b16ba090c46885f5058223522b8c2db02ba2ba41c8838f0712195c05c82bd0b7a140c2e88e3316c22c3c291801d0ae2184c2f287b71ba221ae1e98b3c8ae30cfc15f42db96ae0e04352869d099a061c0c684cf0d0a1a1c16d857102d60fec5a28451169a17d423f8b5312561856237892e8ae30b6c352869d0d0a0afc0c884d1030e1aa426985f51c060c3c05c830515020ce2187c02901d10b6e352869d0d0a0b443438b3516ae13440c3818d099e134c5788169028e0b7416388b7161e2cbc6ce8b4d0b0a15c423f81db168a00341fa42bf857e1a9434e830f0d0a1a04354863316c22ccc5ab8ae5099a0b6c47b861511e61afc1df42db85b6223c57843bf8abe130c26784d311e223b424e88b1071215e447488f50c8a162c20c8d5c861f1a7435482bf0c662d845ab84cd099e0c2454d830f0936178c478430f96661a740c388f9063a360c4894309926e23cc2f18934857f0afc16842d3976a0b4c49584a112610b4e24e849f126d0b465ab8381099a133c47988f1093623e42fa88f7058311bc5a942bf96662d5c26684cf077e0b4c15f8b0f05a20b5c1608b3515e22cbc0ae85d101722ba415e838706962cac11588d1119e126c46b42bf96ae0efc1698b3303221a74354852b113a0afc18085d115d90afe2958e3305a62ccc34e86a919962cbc15f8b35071618e418742d396661a7426681870d52133c1698bb5166a21ac58781c50a56372c574814515e2375c01886390026373c6b08d83061121ae599819109a21aa426988a0877f2ccc5ab819109a21aa426983bf10d62c3c450c2d705822bc45978ccb1c060c0a435cb3305a62cd434e81870a56372c574886b15e205142fa88bd063a360c459486b8a56064434e86a91bae38cc31c80b9071a0c0418742d385a60afc1688af110772cbc7298b0e877f2ccc352869d030e06341df8b3502d61a1c168841d805e2c3a1dfc38f07122ccc0c886a90bea17e42f8830f113a0c0406f82bc87031a7426684d1030e133c1c08b33083a2484491883b16ae127424d88b5125221ac2fa892711de0c74484838f077d22760c3818d15e2059c0b48dcb113921ae352869d09a21aa43198685124e0e3c477831d121120ee59e84bd09a210741c08b330d3a1aa45a98639124e18745b08453089a2bc45a6802301621d343a787590ee21bdc21980d50b7a0b5c6e78b0e883b0e040c88187083a038c08f441d90760e0459981910d3a13440c386a911422ba4435841d0afa00f45a9811f0c72114c5e7861d16c121ae356869d10d5228641d86ad0d3a0ff4435489d85ae2c3a441c0af165d20ee1c0883b0322061c08f483b96ae2ccc26884cf01c6220c382883b111e2d842fa889d093a0c84566489d8642261a447c6a50d3a177c447483b89a2133c533849d12d11c1638284d1099e20ea441cb33099a13444418a68911f1a0434282d91113394458748838d3a133426881870d5218e4569831d1b062a92435c5b1083920ee567849d13111c1626884cf093612844c0438190761c1426684d1113a0e0446d8ad087030a6457283811106061c1418333065a1b0c0c98d8110d5220e14b84d1053200f4447486b8d5a064c26884c3099e134c44a887b113621ac44188a10b1609d45e685ff03ba2224723864507e10e0626684d107020a5c552438189a613342688ab50b16133c564869d030e130c196833315020e045348a8515a60d7c54985ff0d7a1ce632287390e19227626684d1113a27941468ad0913b)))) (q (q (ReplayFast.packedGroup 6 0x2d140108191030e11345a6811f01620f346d5874f0eb214243ce86f70bf60344199813d02862cd41ce8397043e09341a08db91655085610a8b5704862d8401083810d3a133435484cf09a603942278b3d169a2d4c318801f0a420f4c3a781d9085a0a1415f8adb007a22945a542bf899a133c2f1846f097a2b72142c4cd099e00142378a6e83b3134c2688e03164606fc3b885bf003a2d141e38021086a36ac27f852f023613f40ec8b3307be2c3c30e82d914c9090e5788b6109a2133c59e852108b2367414288831bdd08565b0801d168a01145ae82d3057e0854578814500ca1bbc3ac8242842b0b4c15f801d168a12645b08045167a14841e987590dde01940a48b35042a1152169c01f16790afe10f8b6109a2133c15f82d3169a02ec22585031c66094a169c49908521152168c4cd099e262c237898c857f2bc459e81450f7e35b45978759111e1bdc5a680b101a1090e6b68b3c842b13442678d9d165e394459e8b0f003e1484166858e803b1344267801d169a085457880bb0712112a10ac24315d21344267801d169a367459784d3042a2d742aa83f707ea2cf45ab80130f7e112c2e78b60842b2cf41218ae900361344267801d169a367459780af09a60f1410a83f50026112c2e78b61079e0b3c593875884871344267801d169a367459780af09a60fec0288b5d07f20fd45ab8b3d0a02147401183d30eb21bdc06880d5028e0b2c0478b34803b134c267801d15d201441fa82158a0e36aa047cdcb161d00761e48277011e2bc410a8b5d003a090c5ab8b2b0462152c6b48b61057e1b8a121c08f15e208541218b5c857f2cf43d28dd1079d090e13b8b2b0a960f240e084d109a6114c59e8b610a3a0f3c2df874f09fa14bc1ed401d961e023c578821516ba090c28f82771656010c2a5801d0dda1bbc3ce87a70c76081213bc4cf09a601642ae83f4803b00740478af1042a2d7412183a9167a0f24021854b04860f3c3a7879d05020812117c0b9045b174415e4215899e134c2aa8b4b07ea2cf40208059003e2cac1e687590dde05ac050806082d708bc11588891669023e058801b011e2d741fb8b3d16ae037e0a28214811f023c00d80b1079203443798755079e2cf2047c0b1019200840c884d1030e133c269814502862d5c59a808f16c219f408f8b3d0a3a37bc1ed803b09fe141c28481d907ea17ec587801306620b2c15d8b2e811f10a42ef803381921162010cb53004212fc047849907022b9434e84c30d522cf40198b6102d618c4290864101be08b435c846f117a0f2c092819f0eaa1ea413b85e706fa0a145a6845908c61184064814d0e061df43758715081a1212142c4d1099e36742278b2f059e2bc213bc4d1099e10ac2e08b4d1b3a2cba116c03316c21aa434e8631011e195c266830880672cf4010808f09320e0426684cf0bbe114c2268af1169a008c058846308c208b43a6874f0eb21d543a986f70dde1dec6bc80d506fa00cc495847b0c821ad46ee87cf0f7a0c843114033967a008c01084d1099e134c0198b4507ee0fe45a583db16ba2ba4283851d07ea016459582310a960ea420f85668067067c04786b909a613447018b23037e02c459e8023078a008424c8ae509860f7413b8ae9008a04fc36e80330dd61f24201855f0cd509de26984d11c062c8c0df8b3d078a00841c086ad0d3a133c1fe8b4b0b620f6c5ae852f0a3a152427e842b122e1064496422d8046085606886f30eaa1d3206fc4cd09a60852047c22d15e2037c5ae802109320e0457284cd0986133c26984bd097e24c43f887f3123e24dc45f8125033e09dc2268b3d169a2d4c0118daf0162118c3a7808d0dd61c443c58763011e104434584e2811f133449b84d3123e1ab434e84190b6224ea046c08d011e1b7213bc021097a1a743548631099a24dc268893d16a508b6010869d099a134435484bd08a624dc5a986311279085648c846f123905ae26684cf12560e0434e86a916a618c430a40df804212f40108b4b07fa064c266818709a6247c49b841b01562102010c0df00422d5c266893716a6135c5a540df96ae1334267802105a6061c0c6822d050a037c040816681bf2d5c0b584cd099e0084169815d1bfe2d5c26684cf00420b4c116828502d60e2c10a838706be037c2ef82bf060e1ab40c98b5d049a354413b827f11bd09de35d849b0f0624143a286430f6a199210ac4cd099e243424d890a82d72d5c1168285099a133c01082d30d4a1a740c3818d166a05ac3318b5d042a093c1b4837115020d6c480422d81be08b459a837b05a108b610f80df16ae1334267802105a6085413b839116ba148c0ae8af105822c3c11682cb16560d2c5974523843e061c0c68ae902ce090c71a8b0e87232d5c26684cf00420b4c06f8277042a0b6c1c88b0e877f38843324391846a08845748b2b02ba0d2c57882cb165d0b6e0c3818d1ca200bc0b3427785b62d7413b8b2b044a088420e8ae885b7087c11b823d161e2ba4160c52b1b2909de10f85270aae086c006804f1a962ba4129c235161d037e5ab84cd099e00841698b6104a62bc4160815d15d2037c32e8b5d1ca22c3c11a8b57004208545b082c104a62bc406f865d16ba394458782cd165e133426782d3057e0a141c3824d0dce0bd413b4285899a133c467849b11a109de59586ad032613345918277050a) (q (ReplayFast.packedGroup 6 0x126459e84d1099e2bc422b80231b3a2cbc057808f166a051c72a408f8066002426684cf011e033c00285f514de127c53c408f815e2cf40118033099a264406b85f70596023a071c00901ba11c401787550f0e1d6437b8499167a00cc2688187031a133c09e84a3094a038c578845702d2008c6ce8b2f004e02bc06b82cb161e14ac1288d4a81c700cc228815d169a2cd423f8663168a0fec5ae40dd805e1d4c6bc874f0ee21d7c0198009020a038c228802d169a039458780dd01d205740c883fb168a11fc218842f000e13dc1f340dd806611445a680ad017203720c8cb5d09321a9434e84cd09a22cd4343866304822b544f580810e09039659e80331c6a087c128824704aa2cd45958b5d0cc6152c28e856a805f2cf41e683cb004a1474587802f16b9038e267849908ae134401985cf0896004c5788d9d165e02bc0e18b3d00460f1435681930322133435484d31696135c55a8ac91c060f6c59183050a0e2a141fa8b4507c21b740f18275145d037659785c90865011e32086b908e206943b883c90162041c219808d0b861c3c3cb87d90812381a019cb3d16a600cc0118af1003e2ba45b0869d0d5218c40238b330c3a001416a80e303a1011e0128b0f003e2ba400481050d3a061c0ea8a81067d00ce02384290066037206fc481024e2d1413b83f707f22cac5ae8bd715d1037600484cd09a2037406f8e5716a5037e06e8047085211545b085e3001213342688b5308e611d425e8ad481bb2bc45b080470b7e037429083d30eaa1ea43ac86ef0e9e1dc41e2800915ca1a7426684c30d52134c2f285e701be2d5c0728b5d0cbe2cd40b08b530c62076405680b908662cbc079847103862b144c8808d0332049414341d98012041418741d18012041416182d9107503965ab864100121ab434e84cd0d52157c0728b4b033204941be814d16a618c438387d10cd21adc26c85b915c103961fe83f715d22d2c5a280450142017a06fc4cf09a611fc24f865d168a2d7413b83fb0aaa0fd45958ae9008205ac032404781ba2d8429083d30eaa1ea43a78da50eb20024572869d099a134426186a9099e2d346ce8b2f0b82011c57880bb089e112c5a9863116ae140c06f85e50bce127c24d865d0cc20b344c88b5d166a0b6c58740df96c20024352869d099a1344239847501be0b342f18b0f15aa227471940df899a134453440478b821bdc29083c5059e1e2405785e90bce06640928d7705560aa424f848306da03c43c0878504ba1cfc3878d17008e389a06ec0090d3a133426886a9099e2d4c31880dd148e2b3206ec4cd09a2133c2398ae6804311c45a9401d81e6069423886b91bda1382004c01d168a037c2a48b3d00122d5c06e8b4d08fe07440108b610b7e10d4003800307ce1d6c6d740218042039458741d18a921dcc372875d0eaa0f9c0008dae804300846b48af081cb00845788b3d00122d5c06e8b4d003a2d1423f80df0a3a15240128daf0e9e1d4c3af87711af20f9c0598049165e2cac2e880b9057a0d2c59a8663048215aa010cb3d00122d5c06e8b4d003a2d1423f80df0a92008401180b11b5e1d3c3ac875f0ee21bdc58c83e7016610d406880d515d2012459785bd0b7e04f40a38b2b16c22cd4125834b05820e4c15c8b0f065a0b5c59940dd80122d5c06f8b3d09a2133c6ce8b2f01ba2bc401180af1b5e1d6437b80d101aa05140a382cf05962ba459a8b61161e094416040dd89a2133c6ce8b2f00122d5c06f8b3d0a3a00745a2854900420374228844b16c216f4281865d07961d543a987a91af217a42b582cd043e38cc587400980122d3422781d915e1002600e8b4501ca002410a874f01be2cf428e8549078e0744578845316c216fc14241d181ca001c00082150eb21bdc06880d5027a00745a28049165601145748021004e36ac01e84ff02ae13bc1258b0f05ba2cd2072c2150e9e1d7c06f801d168a15241f380e515e207640e88b4c83b32cf401182150eb21bdc26884cf1b3a1134597824316c1039600e8b4501be152459e82150e9e1d7c1f3851d00420e0434e86a901ca113c2298b4d16a618c45b0842d03b10a1627e852f1b55085606f8b3d0a3a0f2a0e8c0df167a14741c0842b03a21d3c1e541d181be2cf428e801d168a15241e384d109a6380c5918dab037e14bc27e40e382ba2cd206fcb3d01be2ba45ae84d1099e038c578802303a2367459780af0e9a1d6437b80d5059610720e8c3fd08ad038e07180df15d22d7400e8b450042064426886a909a6114c2288b57005e2d34587847f004a0f34701874f0ee202cc5978ccb02360c0a071c0df15d22d7410a849916c2037c5748b5d167a1484142802f161e00941e9874f0eb21d546d287190f52038c1668b2f111e1152071cb5d01be2ba4010802f161e038c00e8b45099a133c0e8821f054e2cbc4478b4d0b7e11fc2f4896b094229ba153c5c10bce17a432b8661166a0e6c1a082a7062a046c5994285967a2d8426884cf15e2116c0118d6d1b3a1d6459786f7048702bc16780d4842b0ff45ab40df96ba085459e801f04862d5c26884cf050a2d346ce8451165e2bc405780de850b0084121805b031a36cc59e801f003a2d145ab83810322134435484d308fe32a45a98e03079a1d3c3b880b3165e332c2e883030662372416881491669090e59e845315e2006c33c8527003a) (ReplayFast.packedGroup 6 0x10c65c7823d1a25040e23184ff020610c4225c2691b15040e28084ff0d461a6c2258d9908c2040c341852b0806312c60b8d710b52114460444618d460d5c1ac82690433015410c41038a021a6c230844b06da040c134821686db2a047098129053206dc421885106da2182081c1030b5227e44e4836513a9040e6698cbb0686040c4e4444b986600ac225407184da01c4231847b04763704619446384da118a23dcdc11895118e0f98c9317ee31e42d4852b13f2197c64a426d8d461a6c184407189fe362c27f86a304d201c46cc835680e3009c134843100e2112c09485a91ab2312a094c9511bc627e2081c5a9052e2c5c669407188c209b435786ad00f601c4081812888c313fc6cc41298d5e1ab401f8019023a03dc05f8129018d11461a189c8889735646194431886208ec1118cba8863344c1138cae882f366c20b442f88e62c52216c5d90b1910ae0d28dc4883b072c722440f8026339a043c51b010d10361708b1a87c3144c4b243df89361a4a1e7c41b081d0f266828cce878f067c6cb4391830212421c4c1e719b909560cf8254829f12740a74187859e061a1c3c01f07a50e0628e8d4e862b144c36f430f897e3862184c4bd19b5010e118804285e3067c71741c183821ee20dec1bd0f290b6e362878285b3093c54642d782fe062c05542d584fe09e44004205839607241ca839d025a0d72008c0111be5010e021854b04090b4e2ff82f085a3013c0258d50858f138c4198410858704bc24942c18c9a04bc22284b309250afe2ac83f485530aa45e482c517590aa616e82c718310a9e15382cb05c63352153cbe3059a2f1a148c29119b20b8c5e54291859a0b2c5f442878baa0af2142c4d3012e065213bc1c70a76191a12ac49d09c1094e3f7850e838711bc0e14243871a36d2120c5990a1d08fe2548a508437013c10d422b8d361a8c34042158d8e18c20f1c4cf1091076e3698d6683b306e4055414f824a053a0e9c8950832227a0a7c19f029d07460ce8e3083871afc5c941938b9e112a0c8c6bf18ed0636082803e830f02bc2e08d570e4d05ae26984d11c0607dc57d8dab09fe13ba0a2c1c10446098c3dc4109809e0862083c46f08ea23ba072c1c10a26153a071c10d01bf2bf41d940b3851622b2047c0a10751021e32e85e480cb046c0744047817203a2019c557043500be3778290804302e415e4009806600bc5748065043e00245788e3504a500260438047005e002426684d1030e063426780c9011e059c0108980811f021c59e80e50a22149406f408780ca00bc574808704a501960238b3d005e2ba400f8033001204140718b0f0a4a019409e808f15e211445a683d30e9e1dc40598b2f01720c3a047c065167a038c5878525005e2ba400f8009019e163a032cb3d01c62c3c292806515e2023c072c047167a00bc574801f0066002426684cf089a2d345a980b107a61d3c3b8843108e212fc4c540e39c9a00ca047c04709a2133c017818700ca06340b3898100121334010c021131501960238b3d005e2ba400f8033001211442298b4d16ae2d4c1e6874f0eb21d543b886ef0f0e0194251800708e210c2043c047167a00bc574801f00660024082813d010e2bc42288dd7169a02e459783cd03a602ca043c0470012133426884cf019e2d4c533847114dd011e59e802f15d2007c0198009079a1d6437b8719010e2d5c229844d15e22d345a980b1008e033c72c80050bee023c06e80df89de2c3a06ec5251649023e019808716ae2d4c004845315e200bc5748047019e2cf400f844d169a02c41e687590dee396400285f709de094a023c033010e2d5c2298af1089a2d340588b3d005e2ba400f8047079a1d6437786f7008a035c032821f011e0374587852b03ad0376019844d169a114c57880b1167a00bc574801f0a4a08fc165822b166a2cbc59585d11651023e10f8033005e2ba400781db04a5021e59e802f15d2007c02383cd0eb21bbc37b804500661344267847f169a367422885cf165e2bc422580af028a003c06b80650596087c0ed8b0e808f2cf40178ae9003e00cc26884cf09a62d1413b8b2b0086011c5a684510b9e1134578844b16ae051400983cd07ea1d642aa86ef16ba08c40324047805e2ba45a282771656010c0e08b3d003e0f14019800915ca130c0238b5708a62bc45a98109020e02c41fb8b5d1b5e1d3c3ac86dd0dde010c00f823117ae019403081270c8a15b40438d64808f00bc57482771656010c59e801f079a1d64377804715e2023c5ae851d0462152c032849f1a7d023e0178ae904ee2cac0218b3d003e002408284cf09a615540b583f500ca0034009813d01d1011e0178ae9167a007c01981450d56087c118822b16ba2c3c29381d6805f2d4c0178b57097e00bc5ab84bd006600240178b5708a62bc459e808f0e9e0ff45ae851d089a2d341e286ad0d3a133426884cf09a60fe45a28b4b0b62152402384711b5614bc7018b23037e13f4215898b019e29ba023c4cd167a023c3a787710066114c578844d169a02c4011800915ca134421880df01ba011c4c180cf14d1037626884d312fe033c530404781621dc421984fb08621344261804708322b62047cb3d0066114c3a68af0805f00cc0048105099e134c017874f0ee2038c0478451005a2d3445080e8811f038c00480dd08e211cc01787590dee))) (q (ReplayFast.packedGroup 6 0xa241468aae8e071c0c388475d817e11622a7c50109fe36dc2a780aa8dcf068c7074135825604d41cd447f88fe0f22151c28d0dcd03be038850109fe1e0c3ae83b505f2168c6c580970156009c01e80ef067601b415142f9876a1abc35680951b6e009c01e878506761e240ca82f90f0e208a3c4cdb7004e02542d084ff0d5e1ab40268019017e31441ed47859b6e009c04a85a1076a13fc35786a30d5a1a6c1978389069e12040ca804f1a8e0f6a3aec78300e2032c36f8095007a1e1405581ad067e1a6c353875d0c611e1601e80950b421e1419f4787809e12023c2c0a9007213fc357869b0d4e18c42f9839d07b601a46c9478380e2032c41284a50f9a1b9c3c183c908fe129437385a109fe1a9c332852d080a0f6c226846c8f070ed435786ad0d4e009c3c0834f0dc6045c0ca8e0109fe366c21e80fa8f031a8c356869b07120cb401f447f88fe08f40f98b668eeb312c11e8b6c8ee710f400c46df851a1b7a387c70f18b11d762f9839c8eb711d441e473f98aa089c6054711981e08945b9470f844e3032382c6a30d36178c18488ac8e0708f41138b688deb312c1138c088de729d423a88f4869f062c1a7826e8ddb04e4097839a8dcf0a2c13c887084f721fc13d8a0a8dcb1b940c788808dcb1abc35686a7032a20fc1824661834a11d42ff80f10d7e198236fc28904f22892350c4af08721152330c4e50f1e17e637e825d0f7a0b4c08682cf0c49080e2d48d1e81cb080c072458d85420b4a2b8cd2d0b5234ba101c5ad0b562f9a072cbe10b522f7a065c66101961a6c10184fb10ba03944fb85710b19080e34d89d5052a217407289f70ae200f446982c91b42080a072c69b0d4e17dc31940cd8d42279a065c661104a033401e8071104a198406680ef13ee032c1da850109fe1abc469803901ca168c6c58097015626dc19d855905460134034828512a2040406789e708e62eb2151c6af0d4e208c00c830501820a12072c8250cc2234c066809f01de27dc06583af0d36098414e833b0e4603946d086bb040711d44f840e58f3a26dc13089f7101a1a6c22582f51b4227c423a8c5318aa302c60c853d0a96080c15180e4819b03bc4fb80cb0d461ab434d86a710ba0a044d285a113be0334196811707121aec29686df083611bc4f38a0d0bf203ec4f689f9089a126c62340cd90ba0a0407789f70196234c06686bb08ea1b7a371c027007d03362c489f7134a16844ef885d11a60c1c404880d0896033436fcda913e1033620d8475187a033460546bb98a607cc5fd40ef8d361a9c2fb86308197275414a885d0d76032a076c2a1183d033635f847515be0f3c21580ed01de0704024802301991aee2fb852c8d570a5c4d746a991a211bc46646a58532216a349c47508e62792345c8d513e611c44f4468785060a6442544d1805a134233cc283118119ae14189968cd30a6442b466585f23622330c825094b19842528c588cc316a42d68c4a8c8f0404466463b91ce0ea230ac4751b42274a1a7c34f00aa385a2f5c2991069170e14b88c8869b0a5c4de40bd8d5e1ab415d82b9069a02f40ca45bf9bda13922d9c385057916c62f18309090916be14c885e8b1f0a5c141899a829705d40a5458d8d360a544ea87e11b0627c40d988d308ea0b2225bc6a30d361ad435f84b68ae30c9c19589d519be234a2b5c6a30d36178c18489f88ab31abc356815d1ab603a22a7c0970b45148e6f08cff05b512de4fc89f1096e1a0227dc1b71b0505b60b689fa89a3057407480130105133e25e8680898701ec1ce4461853214fc42f44518d360ec6353863080e301c41d88460886317e434143b18d3610c42958c370476130c22889d51c2625441d885f913f111462958c370d461a6c22889f90d0e26dc1b784c112a1130e2618430899b0a6442144c38a5612962d58c4888631a8c34d8683104a10c426140678bfe18a2031c0670002018a218c23b0d3610c411d869b094a197c62d44c3904a30da252c485052e36c44ec44a38836277a248c299052e214a242c29910c1120604a826e88c301c44128c5888a30dc44db43b186fa26da094c7910f5616ba038c12900e20ec40fd82270476329c22581f318d50ec62d4869b077a27541d8852b03f630844db837104da27e21d8c5a90d360ef44ea86a30d4e1a0c31989f913ee11441d8865f08c230ba228c5a9136e178c18e8ce4825304a40388451044607ec242844b195904a6038812903f630b2094c6a70d3614ac31986a30d060ef42288129090212160f981fb18e51206351844b06b604d4098802b003104a6094853f08f70a5c4eb445183f6338a081c9b713920d9c1b0810312a10db60798cc8868718c44fb407180e20d0c412836d047616b4228436d86da089c603844b08f50db627f81f317e2112c6c58c0704c2152c38b87a10f4a1e746e887751b5e30c21a1c82518720d0c1118c0f089611fa1a1cc390d461a6c0f98c0106da0d0c2f9868288a31a8c34d830908a11186351869b0a561a0c218444b89fe112a1a1c50109fe362c6cc826908c230746078343139214fc4e5436d8a0213fc34d8d8b1b3209a42308c1d181e04a41b68343052e271223fc1f3180111ee0f98bf088c70a544ea44518d3610c64fc8129136e0dc41be89d511fe2542094c9f9139204a41b281039c262752038c071020610c411d82391739) (q (ReplayFast.packedGroup 6 0x43a060c0fd060203040ca4113800a1f7c4d9407588ea1afc0888d5f0c4901c627985668043008403a8071036e153a066c6930d1501c603a807103da044c03881f500ea0084351869b019a275413f89a5012a07644f881a90d8a02ac2018405035a0f7424c8951061212bc4fc89ed06ee19041d9856d0efe1d12066c6a30d360a5c2c785a1012a27340ec89d30d8610640558403080a065c0d683dd0932251c271878b0efa0c2425789d91602274203bc4af07e901d6010807100ea08dc110807703da05d428084ff0212362c631407780ea01c41468289039e296a03ac14f1b5209b40dd807103da053c34d802113e206dc54081f513f21ae403a89510942066c1cd83410a0213fc2d18097080e042434d81b7150213ec357806d00ee362c0668117006e04c414240cd936e234c2ac80cf177a2ecc1fc86e9177101d634d81b71502140427f86af0b1223fc034807502a627244db81510c86168c14280fd1a8e03344e041bb89fe01c40f681f70336362c64885ab1941066e010814f02eb1a6c0db8a8105f213ea0b8c6ed092905460db869b09f6025425b8de6829f00840b6807100421a8c34d814f13e20c244ea81ed03ea130c0b8414f852e274c0a7826d0985053e14b858f0b42273420c81ed02a2276403d814f128d05c613f89a50d8a06a44fc805b0d4601ec4a8837709420ecc3a3874904ba1c1c0e883c7139205d4090835906b601dc14f844b05da270405486e4829f053c1be86aa829f0bc43c6864900b60f1c0a7812313a22714329844b18f105b634d8da082a31a8c34d8430822b1abc35680fd1b210086038811503da0084089c237170608d42258b7a804305c40f681f703ea12442d084630a061a6c353885d13be132c0458113077a1f846c1835f13e206040d981af0836234c4a882bb019e05b40cd89f913820e14180802117a9044e0b881ed03ee07d408989510576118c42e84910b42277c0dd89f10d3607ac1da869b02a106ee34d81eb0116132c2c4841b0376234c0ed832d13ee270435f85ff0ad627e41c289c91c8e1ccc3b2841083d7022c2658dbb150227c40d9841b11a606ee067819b13820cbc4fb86bf08ea10aa0cdc19b074603c408586f90dfe1bf439686eb0de21e3c17980a50d1205042714113892216844ef84cb03da07dc0fa84630d36162447f8cc5139227e415d83a10c8606ec46981db065a27dc4e086b5022506ee2d089df10ba1a6c0d084b913e2331c20d86b90bbe17dc0f589f682e307d424885a108c61a6c353838302e21f846c181b30f120bbc31a4171899a0a3414c885503da07dc0fa85030d36213466385df0376076c19681b30b5e213c2688a810d7a17fc1c2835f0c4612143e081710f26216c20c82f08377177c14c828d109a13340f681f50bd6033c0cc82ef1b760e3c427832f0b5e1af421788570376113462842ef8bee1e220b8c7c10f761c1c39682ef05e60b2c0b88175029a12640dd456b8bc60bc46f88622871f0d7c0cc80cf01e2042c37c86fb0e5a1ed41768df905e60b3415088570d1e21441c284851baa126424f8859087238321c1c28d0922168414c8855099607b40fb81f508c61a6c2c488ff198a06bc42884851b06213432186b7070617ac663838f0972216a268c84d10a21a8c356869b109e0ae4150838918d10e3e2ef86b7034a10642fb81eb0b5d0e0e1d081db065a16bc42781138bfe0fc4723410f822605c408741eb88ea38a4272416d83361284178878f0f1a1bf432488a8829705d40a6411588c61a6c387807100b61244231830703d60d7c1da811503ee07b40b685df071e0aec0e7838312a21b8c0ed832d13ee27042ff814b0c461ad435f89f913e219f40dd4383876a140c27f838302a612dc5df82cb0dc631a419682b8871f177c0f681f706be0c1c02d828d0532213426884cd0dc6076c19685af109e1af41c744d1909a0ed408a850109fe0e0c0a98163043612dc1378bbf01320b2c013801918d2031422b44b78d461ab434d86a70cca358a0b6c1ed03ee07ac231835f060e016c2d882bb039e05b44a884d113ee12dc2b586e3065a27041c7c5ff0296188a0b6c3b506be0ebc1c784d102da15ac34345b183da07dc0f5835f060e016c23186a30d360a3414c884d0e3e133426885af0d7a1b8c196884f0bfe052c2d8862282971f043dd87070e5a0bbc17982cb02e2052a38fc84d08c60e3c24284d10b5e178c343c0270f02328a268c3330dc5045635786ad09a2057438f8115013201340ca41eb860e12442d084630d3636ec5408e13036607ac19787890576073c42e88d313ee277c4f88951019e11d435f86868f13133414682990bd616bc426885b10aa033c35e8475083210aa343c41b08550aee4db828b10fd07ae34d8a81030605fc28184ff0d4607ac006800f1b120aec1ac8e16899b0a34266449185461a1c42e8281134907ae357869b1502384c0c1815703d609ba231c7cd0922118c42e40ef95c224e42388ad681970164201407181de032c0388825079207ec3c4479580b20fd2387c0271b0613ec0d9803e80e301c406580ef03aa1e5438781fb03e22ffa387c44b03f61c3a3cacc2d1856089c602844b03e62fba3c8c72d1bf11e2667c8c2c8f0f1e1c0028a4b062e23d23c3c78706460c3447e478795120c2c49c4785999a33cc2d48cf08f070a24195890e8e23) (ReplayFast.packedGroup 6 0x314c3dd81ed0f21050621d80fa811736a404540a58c561a24313408b8b2e0fc43e085a10d361a9c35284c50c2a069418585ef0c6a0c1c19787c50f92279c4df885d13be2704238808b0746044437486f90dfe1bf44fc86eb0de21e3c66280a509be05044a847c98d860a6442780f110ae11c466447c58d461a6c353843b08da17746e18181031e03fc1378a8106960ada185c59706161a923e0c5970b36167c01087bf0532202c6ec47bf8fc6143a185c59707e2166c2cf85a100420c2a3dbc4bd04550c2e0d286150b5e17ac3c787bd08ea1afc195830b0f6e1ee614c846110ae18a62fe8628861716bc23a81a50c2a17ac3c7832b07621ee414c830a8f731f8c39f884e8f6f2c1c4f3430b90160c2c39fc50f0d5710ec62846158c2a1aaa1f8c3f111a51a9635289f08b5f16bc4fb46f58e7e1bd226ec5e30d7e13723d5c28b04f221ca26ec4dd0d1f1e3c3c687bd0f6a18943478ddc8f131e2413c828914511e264d4827f13b1042638f810916dd1cfe11b87888e3f1c7c39f47a78f462e623d2ca3f148a283c3308a188f271c240a647899976088462547818c8229cc3f4476584f2237a3a2c2790512288a1bac37506521f1239cc28904f22362399c28904f2289a38fc221046e32fa382c9d704fe269a381c9a304fe274a374c6b919910c763748329063a230a374c8c9064626ba343c1ad01262b1a1c7c641071d19e633c86868dc709fc4604687989207b4648467983ee07cc5fb465397061c0a319caf70c49188e1a582168bd711d435f84e48b6315dc2da458d8b1a16c4144827910d116c6429827f1095163614582950502266a2a7c1010609008601085b50aee0082275c28b04f2218a259c281083626721efc85b0502268a1adc835050223020b7c84d0502265a094c85f0502269a076c843050224fa05ec861050226a2010c129007a0d6c34d8d9f017a0d6c094866b00420aec248816f0a52149c2af850301da15fc05940ed8d3606cc6c182bb03b615ac2f18a8106be0cb41ef868711fe0ae414581cf111603b444243df8bc61ad418384a11c960a2c3e788850f7a073c2ff862303e6370c601416f8d36367c0ed89f70d3606cc42e85a1150227c435581a70afe1afc1af855f0a0a1a8c4fc85e307be05bc4f6895109660b0c097896f08820c3c00c44d184f22382094c0210a4e1a9c34d835b025213ec2d884d0825304a405e848591a6119e145883c88970a3433c43f1851a17aa07ac0f508cd05be25082f106fa13aa05ec28d02de00842bf869b06b606dc5408129004214a429385030b1a153c01e80a7017a230a0b7c28d02520d6c01085290a4e1a6c2f581b31b060cb4319857f07e2032422c816f05210fc61ad81290bd6076c30184850bc6008434d81b31b06149c08d853f17d104a61ad8da902510ec60788d7e861727043558d3113ed04a61d88491076204a415d812907620c2c33543438bfe0e8c34d858911fe331454c8ae30542190c35a83f105a50c2e01085270d361a9c318802106b60ec422585a102520c2c082869b0676360c329856a8617149c34d86a713821aac1858661068504a62d081288dbf033c21546b787461ce230ac41f0c291a4e146863385322132094c0210a4e1a6c35386310251112e1d884910042149c1ad863307621684225812905761a4c329c3b106b606bc343831f0cd60084294852708ea194c355828b039e0de461383b50e0a30ea329c66b08ea1afc34380cf063e10aa094c3b10042157c09446338d361a9c197863288970ec41ad80210abe1a6c6c18d870ca60ec4335844b0d2715ac4fb444b87620aec2d0810506b6008429485270a061a4c355828b039e15fc45685e318b607cc601844b0dc630441128b748d57128c42e46938d7e11d415d8307020a1a6c01f842b001e00a406782a7057a23fc343c9510516211a335c8a7051627c2329cd870b4204a62c48603051a0a64094885b0c2b106442a4129851a0a6429f885b08ea04a2301c28d0b5d1346318833a87631a6c30180210a4e0ec205ec0bd0d3606dc540854f02ea0a4615385ad04db0a4413684d118b50a9e1538c4d17560b3c60b46038d360d6c27d810500420cec2d8c57f0b19163e146866a86db27cc4f486c306d9163634d81b71502141435786ad0a9e00e4053806d00f603f400c8e3f073515b6442888b01e216322b5c28b115515662ac8b6b04422dfa2acc235044a3012268c2cf05c6306a266c9b50bc627d21c7c3a30c060fc46fc435b871e118c1ad803d11a60a24487435b8376118c04a80210d360d6c01085270d361a9c31884d1071e0a2408289f113ee0c9423a84cc89a3118c0dd8095071e008434d89d506b6149c34d86a70c622aac08287110f0611d408284cd867e0b22261c4a909cd11ee0bf849288d31e8c088443193f225441e3c4a106ee148a1c7c29708c606ec04a85a100420a34293869b0d4e273401e85c3071e18c423d438f8d36185429f855f0d3616241c7841902510e3e1ad89d2825306940944383896a139a1adc1d907fa13b21a3c19f06d630a2184c0f105f3033c0f542f38bfa11a2177c6c309c909b61488bae83d70664446810c83a326ac1b7894283771b7c2c789d504fe2692010c5050041066e1a7819482eb00b42ac41298d8604a427241538f762e4a0a8c3d50b45053e1a3810c81bf068c067836f01be))))) (q (q (q (ReplayFast.packedGroup 6 0x3ae23783af1199022603488d30b2a232c20d8067118202242c985910d36360c0d788af077a0d7c0c0817f032e1afc26280210d46162435383cf09ca043c1ee878b11ae0e14463812302a2231418080eb05de191413040ed8d360ef41af8d83035e05fc35f8475064603b2087c35f0d7e1a8c2c4865701ce252420d83cf09ba0f7424c8171129903b60338021092203b42c885950b26033c26f85c30f7e126424e8460817b043c0b7806706b61a6c709835f11fe331418380bd0bc611d40d28067004212442c88593038621443df8643097e06c424d8859025e35d20e1c06709221654010850b1be612cc2f18475034a17ac26e878f09361ef40e1828113420b044cf410f89fa043c0b7c06702dd142e14087f889fb019c1ad410f80ce03b423a81a5060e1afc2d780bd019e0c1c03380210d461a6c24885910b2a164c087835f0b86126426f87bf09db17c42bc868089bf12cc36f410f819e069426f84e10f1e1bf408744df8d4612641a2c5791b7902f603380bc85e3106c33041758af216d2073c6b501cd0546150878f0f16097439b815080d3019c26f8069007a112a0a8ce4704c60d12073c19f0b5d01a603385a50376137c34d8da100ce137c0db817500d2189c276406980ce137c27e86c302ea069428a81b70b121a9c20c815108e2176c03480850316063c236843d01260b1c07384991a9101a635780391b2601a4055415180ce054426f84fd08321a6c27d8307065e18ac07886c3199105d603384fd0a7a05d417884710a15145614187f882eb054403384df0d861a6c27d83070a7a14542fa82f1012e163c06781b715020d7c08285c3093202ac0ba845c8a2b137c033853d05e21a6c27d83070b1e033c28a84a1003a142e1ea85da831306241ae42f180ce054434d85a509da0bc428a85f50c0a168c2a887b685e3106403381510d36137c27d858f019e0694197862b01e20c1c17889b90f1d13b6141899c82a3169403381bb02a2019c276415189be019c29c85090b4a142c2d181b702a2189e04b807b0155054631385390be2054232cc43f07d2123a0a8c06702a214f2313c4df0d36368403384df0d361af427d830709fa14f428a858f034a11d42d745398a72189a31ac1250f261fa2315c283133114e634d84df09f614e4082833a805b00b407446298aa2161a29cc5390c4d0bfe0e381cb05fd189e03385a5037516fe351869b097a1a122d7c37d0b5d14e626f80670d3606dc2df853d11fe019c26f807b097e14e430ac18f015514e635786a30d5a1a6c353807b0e6a0af418285391b1516fe033869b09be13b435e84fb0b1e00840db8a81060e1a9c0cc80cf02a2177c2fd842f070a176c08085351b160c1403c8c5082a3019c34d84df09f6163c27681b715020d7c18381511b4213f20a8c0cf03321af403384750b5e14542e18499045605442ed80f30b7e16b43ef45db8506267a2e1c19909c21e3c3c686fd0c92052e0a5810c8b5f12842f1854d8d1e138229ec283127d05462d2855107b2054228ac283135113f614189a289db0a0c4d344df8b4a12ee033849088c335d442c42418b3a0902215c4bb09d90b0e21f82c281c7068c07143f18d360e0a1d8c7fb0a1d038e067836f01c50ebe21d846c869b17bc28742ef8396176c2874261892e233a096c7eb0a1d040e401850e81bf201c28740678b2e019c231803d0b2e019c231816d0b2e019c23182e30b42008434d86a704c2234c4ef89f113aa376426580df1382040c1b689f682071b14192839f034a1a8c34d858908ea17fc1d887470f1e1e6457c8de106be126432c89f90be21a1206fc0670b2e275436288d3064a008423182e31bb21a8c34d86ab13ce11c407989b70dce037c1af810312a204b4158835884c3165c033846305c61684010869b0d4e170c130834d06260a5c4e989cd1bb210645c2836d13ad0a761d8878e84c3019c2e1859708c60b8c2d080210d361a9c14b89d3139a37640d286c308321aac4e7847101e60bbc3c787bd04c2275c2f78635060e3322130c32b0a7e18a2052cd6f19f5019e033803d00ce1a6c6d0806705c6008434d85970d4e02944f88dd906da008417185971bb216f41d78261013e0a7439188d3034a16844ef84cb101a202434d81b7150213ec18381d7012a162419d89f708ea1afc215808b13ce09a42fe80f30fbe01d45cc85150a7a07dc37c84fd160a302c2a68714814b019c171869b036e2a0427d80210d4e02944688dd906da00842d088cb0832025419d88d5085614fc466846f1a590296171869b00421a9c0528dd906db17bc318430b8042075c08942e38392071c24041138d461ab434d83890117022c35d40a58d3606dc54084fb060e00840eb80950b2e167c19d842b019a00e4052880713e6279429f86bd0fbe314c0cc81ed15fe32646628115026a12da052c0cd0d3613ec18385a10d86069418583f106da139429f878f0226314c3de82e3014910ae35786ad020231440ca843b069e071c6ec43f18d861a6c0db8a8109f60c1c04a842b0b5a36dc0ba8be48617069436185ad083227843ef89da811707dc0f68c9880cf165c04580671b521a92033c0210d3606cc6c181d7065a0c1c2cb81db0b5e1f042d086a70c2a1afc0a0830b10ba27044f381a708de13943c7825d0f7a37e40f9806686171afc183829908c219a4427846f0f72) (q (ReplayFast.packedGroup 6 0x33c380410381e217fc2fc40df8bba11b407f82b680d30cec2cb80670166119c0338597060e02cc044807f0122069423a86ab0516227c2fe80f300ea2e642ef85e30df201a43bb84bd1ad600fc214802908b50246010809105c63762059c28d00cd024601080911bb2165c231869b0392071c13781830676360a048c6a71bb207240e381cb12f5022614682ba80ff180c2b54069851a02ca033c07f00ce01a40ed81ea80d3024404480690b26164403f80210d36368408580de8123131404480690b2616542c8807f00ce0084351869b0d4e16d42af84510c72177c2f785f5060e04b40d38103076204a408781d7034a390c0db832f01220e941af8d8b14ee09840788df30396044c33c81df09ae392c3e787d104ba05f4176812105420d740b741298ff237ca044c069011201fc085c5ef08a101a603f806700d2076c0dd406980fe01a440580210d361a9c085859d0b320db4287410b80ce01a44d2807f03761a6c25d84fb065e27040ef88d301e226dc18381b71b4227c40d284c5074a202c351858913be02440b38951019e042c37c87210e5a1bac13282ed0242048c0ff829f06ba272203fc14d00fe019c01e8128829b053403f806703d700f42c6414d9b5201fc10281eb007a01fc03386a707be022423781410299081603f8067007a12420f5c69b00fe06cc6c1832d061507460ce836f0765069e28782d50ff106260d3841b09c901fe1f8807e8297033c1b7819907661d1c3a486fd0e0e052a0b7c7ff1be5053642b8281133d03ae0a687091bb9038e07885ff0c6502262c9859100ce00843df850b1be501fe033807f01121b8c464408980fe019c3828069004203ac04489f1100e03b2044c08900fe03ac071816f00f613042bc840482df019c0dd40e388ea1afc0d280eb00fe01a401086a30d360c740c4820502de07ac1af81d101c617c43428499053a13820f5c4750d7e008416d87470f7a053c2ef85f10c4a17fc13040e38b2616441d882611be603c407187f482df25444db816f1381062603f831d08ea1afc075806900ce0084102821906b6062419c894106c626b20c4c35f0b221a8c0f5818886b711d4351869b0a4612641ad83931c750d6e16d87470ef211d4291835b03131abc35186ad0d4e37cc67681c9039606221adc6a30d4e17c415885dd085210fc21d8d6b13c612744a5433986de0d844a2421992a226dc1b780e30a4603cc24c849d13ce05444f6420593aa2004076c1531be503ae03f80670e0601fc18e808901da03ac03f8339004208141ca8357038a072c28687fb0bf6304a102c069043216440d680670d4629dc560820506ad03b6075807f08ea1afc07689c3137627644aa816f81e2038a076c4750d7e06940b783c7128625042ff80ec86af06b40b340eb811203ac0d686a70457059c0d681c7045508660d6880b02cd03ae23a807f00d2008407585930b2211d435f8219137627644aa810f01c603cc35589ea843311d435f81a502de0f1c3fa89411be603b42fe86ab129507ae158835704320d620b7c6bf135e16bc4a340eb8862275203fc069004201fc46987eb1be603ac0a9c5f1029f1a8c34d81ea81d702240b7807f11ae01a446980210fd637cc46888d50d3602240db84fb060e1a9c46180eb01ce059c45740eb88de191c075407f8d36022427d833b00ce01fc4d3806913ee16544f0809113e606942628021101e37cc2c98591074a1a6c04481b7150213ec18386a7000a0d6c662838512a6272c067812302a6362c0b8814f13d10d6e03f869b011213ec002806913ee00844078df313e606dc540835f060e27ec0a9830d02ce254a186c6b9019e12842e141538d56033203fc08902de019c03f89a300d227c42ca89dd0122132c01088071be60e942c985910d36022427d8307036e1a9c4da8a771b16070c4e38153198a253c0cc80cf024605c406689e5029f03cc0a741538d36022427d807f00d227c42ca89dd099600844038df300ce268c1d285930b2206dc54083070b121a9c4fa84cd0d6a0c3447f89c70c86362c0b889e50bfa1c540668152861b27d435a84cd136a253c1cd8199019e0ac421789e5058304046c5830480ff022403f816e84c31ff46f9416f8d360cec27d407f8d3602240db8a8109f60c1c034806700421a9c03f85910b2629dc6c5817102de08ac0b3c07b097e02ac16b873502ce00a4049422b83960c1403d861482df164c2c886a30d3609840b7822b07610986351869b0fea37cc115c1c3073617c40f5c579099d070e35186a7056206260c4830482df164c2c884750d7e06941af86a30d3616bc06785c3093212740b781c309da37ca0e1c6bf034a20142bc842f0bbe08aa0b8c101060a0bbc236416f821e27bc3768d7480ff06dc405816f12a23314314807b097e01fc0558735012505be34d84fb060e06dc540835f134a0e944db84750d7e069426285af019e27e42e18385093212744e489ed024605444f3808581e604340f586f900b61bac04280aa82a31a8c21c848f0a6a0fa46c6410f9022143a044c06701121632076c3290636178c3e140bd856237ca044c0670252019c1ef80bd02de1a6c1de835f1b0606040bf81970d7e01a401086a30b121a9c07688d3106a1fac2c885950b2637cc465841b01d60f3c272808907ba1e2c1868737118a0c0414f82ef0562125c4638cfd119d) (ReplayFast.packedGroup 6 0x288440c8df3002e12bc1cc8091143632c41a382311c7901d603a806901be019c145883681bf01a4033858d00ba1eaa05ec8fb1c790226010881d01d901761f8805c810b190424f812501d5020e2f186bf0a9901d613c806680bb019c13c8010802f04e4087401589421afc0c8823d0fd100460348011016628ec03a80210b26164440d8082802301d46628069002202cc4b080210b2616443fb8082802301d4059806900220054191831713f9005600b85930b2201a405980750022019c01080151b6a0d7c1c2805d1026020e0a9850e80bb11d40a98df3102e205409182a101bd005e03480b300ea004423a86bf034a282c3c38a17019e03c4071810d0bbe1be42df872d070a0b4c1508a1e8023331403380210d3601740db84fb1b6a0c1c1af838503ae02440418011102603b2008c0cf02a600446f9801701d2073c5d38579044e2ec2041c4750d7e06942628a0b143e033c1d081230b86126424e8a3702a20214518405d88ea1afc03380210d461a6c2c486a7092216442ca8593002a0c1c1918d83077a218c501817f03020d7c02e83cf060206441ee82ef092e281a00ac06708ea1afc662802103ae13ac1bc80cf0b8612640448385012215e40a786530be2004404180151be50226351834480eb01d434d84fb067601a40598075011202f4010869b036e2a04353822b0b2616443fb839b0a1e29dc6c581c2817b1a6c0db8a8106be019c0108a3b12c218a452181a508ea23fc0488a1f1416190c2f181b1093601ec51b8653025e0c3c6a540898d3601d40db8a8106be13ec0598069017a0cec2c98199027a1a6c0db8a8109f60c1c01086a70736022440d8a3f141237cc35a80cf0bc60ac421782c1145d022609e839b06be008435f84750112207c5078df3019e170c24c849d025228e2044c19908ea1afc2c9813d00421a9c07384a110261384044878f0dfa0b0470a8a04817b0c1c51d8a4308ea0c345054075816601a403a830706460c5c34d83bd1b0606bc0c08067004209ec4fe86a705fe0c04044c0bd073501d6059806900ce0084351869b0b12042c096816f0b2a01d440d8a3f12be28ac50a8df30d6a23fc70984cb0bfe022450e8a0906be1adc51a40758b2a01d408a887480eb11d435f81a50d461a6c03a87e510c621144328df306f6040c47f80890e76219c386886c80eb11d435f84c50b2a1a6c2c4818511fe384c1af81a70bfe01d450189ff031239243c5407581e217fc0d285e300e9069e2ca86a3102a28444fe8df30836022426e849b142506164ac895d05e2255a0b7ca3b12c2290c50b84c5034a1afc23a88ff074617fc50f864304f6040c3cc412d80ce04b40cc847502dd0456516841b0f49042e03381150922042c096c28b10dd042e0d2847500ce008434d810b11fe384c1af84eb025a1a8c2f1828b0fca219c6f98643011206c424d886c8217042c03341158042066408a8185103628fc5048df30d6a178c067842f0d5628ba0c2c19908ea019c0b7c6bf09d616bc096c28b10e904560338a3b148611d4073827a82170a2c42240918ab6085a034c3f101660244034859700ce0a245554091812201a42cb869b025a02cc6d089328123165c04880b300ce01fc2cb806902da2b8206fc0cf01e2066408683090df608d439482e4812301a405980df01221a6c70981af1b0633142cb85a100ce00844188ac314ea37642658115150e19ac0eb81cf0072042a08ac69b14ea06bc6c1830701e20d0a06fc69b025a368434d812d036e2a0417180b300d2165c01086a30d4e263c53a8dd902de0e1454c8123022a2b4471b86ab0876037a08ac69b036e2a041af84fb060e04520b7c069025a165c0598a75131e033c0cc802105c6376434d84fb060e2b8c35a85e3085e2b440a6c6ab067504b605980690b2e36a43354129887e383208ac0f308e60be402d8db6821f12bc6ba40918d3612e2034c59700ce043c388810f016601a4048859700ce008435186ad0d3600e42778783067e04a41c48481012a14342cd86af0d461ab43538115025a02a4036821b00320ad405f85f10bb904b604a850d00ce1a8c35380ab022606b4096857b07260d2c33d82110bba110c00c412d846608e45b54115812a14342cb806700421a8c31481150226385c00c807b056a04c41ce8358825314343538d6100da0254055855904d2061208ac59700ce0084314806d022733e45c5410b812a14342cb859b0b3e019c0108629021612dc24086e5043611fa087c69b00d206dc54084fb012a0244286859f0b421abc35186ad0d4e043c1c280391b6e01b44118e17003236640f180bf057e177433e867b07fd043e34d84fb036e2a0404a850d0b36167c01c833b021612dc24086e5043636da085c50d069e04d413481150032193c1cd40f5895e124a044c4b1058501a62cb8067016615ac05980690122165c2d080670d461a6c2c486a70d7e0224085883d11fa246c14785ff121e360c1de817f030206bc1af88bb00ba043c0c483cf03221e3c1ee892d0ef2125c214844501ea2492087c46f075e2492085c59700ce1f3423a81a501121afc05980690b2e019c34d8d83035e0a2c423887f110a0c5c067810b01c5022605980690b2e019c233859700ce1f342cb806700421a6c6c1818504d2075c04483230e1e1562085c88501e2177c2f188ad198a16fc1c288470ada))) (q (ReplayFast.packedGroup 6 0x131c567817302f637f453389810636033c4dc87468537090426384c9098a0a4e1ea8ac8848300042e781cf0d361a5c1f482931a99073e1ea829b07061314264882f098e2b2400083d7039e0fa41ff852704821cf414e42a183a6143a14ec2790a1e0fcc24a429b8706132426284c7095e2b22124c4c709922a8c1948920847f16b45ad40318a4e0922000c0310002130c11f800100621a642538a0d030213a211fc0011b5200c426584c9047e2a7425384e709d21b540dc8ab70536225211fc001047e00c2000c001053a00c2000c2a10062000426484c507aa0f5c4178279087e090428783f31a9a062c44342a382660062150c4cb098a132455a86a100610a7625784548527062c20a84968063132414984c700620e0c36a8acb1b522a8c25a84e903720a6c44d4293899600c41ea84c7113206e444b8da9153e0e0c36a828f85362afa13ec4cb098e13241ec83d7156509ee1f5850e84f31934328850e84df132c26484c515722ad436884e68493155428740318996131c26484c515920f5455e4001806200042948b0303ee2cea000c031167e000426584c51676169c210876d0ef62cdc26484c508ed00c601885110996131412483ca831b09bc21040038b5a000a018c0010a2200c426584c507961d443b485ab084100c613c827b0062000c13d8b210eb21c6413e8aef00522d4459087550ef61324262818d08f109f614981bc84f72d6c2948b0c84f3027c28884cb098a108c137c1d707950996054828480a3014400c4261809e0062000cb4100022bcc26584c9098a2d543a687550ea21dec3b484790846041404f803f004e028457542498ea21da4124400180022d02124c5ad0841076e05d80188063132c2628b2103ae108a000c0011626132c2628b2100061d443b482990845000e26584c503b5000626584c7099213140e2803104922bac5af85170b5a10843b387690ebe1dc43a883d30002000c1f18b4700a2006405d80b9169e2cc42e48436849300c4050801f09961314211876f0ed21bbc3a88daf16c62ea410f824907522cb212ec6cd0779094e033827514f508ce36184e28463197c28d8564845b0e342d980110ba908ae2f685f3048108661d586090d61081671684e883df06d427441eb887a38020f1c12304fa38920efc5d70ba61ac20edcb210842075e3b5875283a717342e586b0839f193432c410f8ae6043a0e1c0f308e60bca095c5ed042903862aa83f481b7038406d83ad1c0206540958e1e8363176400c41af83da07d4638419388ba064c22b41a7867e30d20cdc5f5042903660b5800881a7036400180d2833307ec0f98c6c828309a40a041918a3610320a7c525029d063e30583ae83131b446d041858a76362a066c68b019a1aa20baccf118de07bc61241718ac635ec1e5416f9a3207cc63d41518a42008c0a8416d88e22a9a0b3c04907c9054e70880dc82a330541e9412d8d5e1a8c35686a7003204b46ec414f8a3a145c62c414d8a32147c2928d22828314dc6c541398eea08dc5ce82350ee904b605f85dc80d7082c035825a825302845c640bd817a389208ac36706d225f2042c1250109043e2c0850e80e701cc00c410d8d821af4448410b90fe0d844454109912221fc0e88846820706e404b80aa81e329b43a140ef845a01e422c40ed8d820eca075c0ef01da03ac49940ed88ea11cc56840eb88de2492073c53507b5038e68985a91a2101a60348a5b15160d9c4bc40df887a11b2059c5710b5a16ac69c409195620df44bc408986c20dbc1b88976810b06741b7863f03a101a6034896d06c6293a034c36f06c225d200ac36f06e22652008c69b0d4e00840338011002a02142d085970b3e166c3e6807f03662a046c1832d104a045c08d8d8900d209bc04c8089149a331425c86290e3e1bd4146828b0cd61f9c237850f0282074a044c69b00ce165c3e68a81104a008432986290cfe371a026c6af0d5a012e026804b0329021600a80670546004401086a7010a09e414587e5028237ca042c01500ce0a8c03ac5930b2a0f6a034c6af0d5a09a4135819a802b00f4008c06700d2004400a844b09a10056008807500d2019c010869b0b26164439c81b709f600546c58a77067602146f981c31c16390c711839a810b09e43f6401580ce01a4008876500ea019c00880690e7206dc2c88a770b26362c042869b09f6390c01086a703ae0cec0b88015011215e40a9825308de042200ac1b70d361a9c47f807b002a12fc0558735031e0af4182408980ce00841cd81c304f21fb4287408584f2238a008c06704f2004202ec45708ba173c2fd4015835a14340b3401180ea005403480b300ba2584520869b0856004202ec015016601a402e8a43148201d43eb8011802206ea02ec05d02da01d202ec0b300d2005452080111476289423a8329078d0056034805d0112017403a801500d20084522881d036e02140b38962810b20746f9869b09f636a451e84a1060e0014067801d029a28ca02ec05d002b05d40348067002a1cca00bc1810c29005600a807500d2019c144881906ae256a00ac07500d21a6c00a8da10332019c5118a3f06520dcc1ba87470e861cac39b8021103637cc0cc80671412033c2f1808505d228d411080171c4a287200ac0690f1211d435f8199027a019c010837f094213843c687970c921ed43a5801506ea) (q (ReplayFast.packedGroup 6 0x1d3c3af81ed03ee00946a982f305ff0b940b38c6105b229ec5bc821f05f302845a142f396421d443b481ed03ee0fec5bc80a10846135c1fb8c9e85e3009c08d8d5b015200fa176c2ed17e607cc61f42ed83ee07b464342e585ca07dc0f68c8c85cb310c0f98bf485c734d45ef8cd10a42386a16dc61903e62df216ac3f708a90b4e1ec873e858f1f2c163828104fe2242163c871052a2892161c75b114d0afe1ec80ff057d0b062e082aa857f11b4224850e8577117c21942b7835e2fbc0f98c2a85631b242dc41af83ee06ba151cd0103e631ca150cc2b0c3230ba14ec5cf006100be28b80a1005d0a6e019821700a609d20b4c3fd02d109f627983e082a72c8414681528457216c6d4885283cb06146e18273186a380a0d8c1fb03ea314a0cdcdc3030a079412a819b036214fc1468d2d109a11bc23a85bb10f620e4628832d00f230d20d8c53b1b56370c0c281c7074e00e40db8db7012a06c4701822b036906c604a8db707aa168413982d10361066e29d8dab1b8606140e38419051a09f41ea85a104e602746aa80590362213443d819b08de20e4059832d049a38720d8c3a7007a00e40db8db7020e03f40d88195016604c40cf427d90f2363c4d842558a7636ac6e18185038e0e9c43f803d007206dc6db809511ea066c5358c510457040405f804b0031079629d8dc3030a071c0f2841f0836298c1ea82731aaa29ac02c819b11ea03e40d9832d14ba047a0f2cdc3030a0a6404f8da9051626dc2dd81e514d61844628810100f20c041968de50de607e662281f71a5907960cd846f11ea34b419681fb19dd070e23980f308d2070a0cdc46f065603cc3d381c282f3381401bc5b514b60a641418877006e28020bbc0970b2a35320bac60708d900de0cd81fb0456296c0cd853f000a062452c807b007a23ac01b833502ee05d4529841902f105d604a8d52806f08ac52d819b0a7e00140c48a5900f60eb4410817519de106452984d30b4235541f5803707ae1b1c31b82c9054105d60c48a59007a23ac238863714aa17dc27783d502ea1064529419b80f602540cd8d5314a5066e03d803d11d600e41158a5b1042095452c8419033607941838313149218246be830300da005a0f2c03d11d633c419a817702f1066e01e88eb000a0cfc195847519dd01ee01e88eb0456296c03d8005067e14fc1958cfb08ea09f203dcdc303ca00f4475822b14b60eb441081890c1229640bb807b0456296c01e88eb1b86062452c817705360c1c31b8e4d1a5a07e46224177834a1b0c304847114aa0404236860107aa10a452b8a53033610642c58a5f1c0e126c320878b058e1df40bb8482853708ac52d818914b2370c30481e5007a23ac1d6882100f605e60d286c309ca33243c5817901e61d8452a83d514a6162c208407b8832294c2698d55006e01ec10a427d94b209560dc889884570594002859704fa296401e88eb08ea0cac19f85b51c0a02920cfc557049e086a0b2c6cf0aa503de322819e80f708ac2f98dac806f297c41083dd07d20fb452b849b006e1e2c3be8b011bea259c09081ad00f62a5a01bca5f07d2295c1f680970d7200dc12a8ddb12cd00de52f849b012e134c35c882104aa13844b38197034a01ec475803702ca03dc563839481f303e46c440d38e4a034a119c6110a9d06d60da8e02833f067c24e82330e62120a149c14301131a7c044811512e5010e1318042851f03640e9427d812a076436a8e3907fa16da13dc297122109e661b8161175d09be557841f1559076e01481da8493004c15e82b700f214246288d5507b5090619786090c7100be0178062847f024c05541b598a2370a0bfc5c50f3505ee10081f3167105ce087868282e313dc27a879f0a8217840b84137891a122c22b41338bee0d32001cdf30b7100060018001096a132c0bd84c7000636a454f84e909ce06e436a828f112d00060018001047e14142938241026605fc0da826f09ce04dc34b849502e6111c124426f8952000a099c133000509060018133000605fc12084c9000609e40bd84cb12fe111c2548001047e000c293850509ce1a5c24a824980a2101211fc00304f205ec26584c9049204cc0da823f07b225fa11fc3d902e7000c13d8da902f600042ef8691099605cc34684c9153a2aec48a8377094e139c13786d5065208fc55b42498006000412485cd0b9e129c23d84e884f312b46fd4249800605ec26584c9049209e421c882884f3000c099817f04f2143c25383ee84f71b2c25584e6849304cc0bf8241894e04de249869709cd04ce25384e881eb04dc151400389921314265817b156a131c55e84391056000c09b8133003200a4120400389921314265817b156a131c55e8439000620ac1ec827901e901460138050848312bc22b4003800214ac293824116b62cfc0018b10848316ac0bd80010a4e132c26285b51585073e385866682f705ec0e784af0f5908fe2d583bf01d908160db83ba82f7131c26484c5052613240e786d5098e0f5456585ab000205ec293823e82f71324263882d039e05ec34d84b504fa09ec102417b839e0a6c36c86cb0da2090400085d10d32177c34884c702e61a3426483d5159e2a8c566817b03de126414e8249060e0c446f58a82853b131c264835f06ee0d944c08d45152109263338e2101d905ee26484c7159a2a8c49082490992) (ReplayFast.packedGroup 6 0x6402f82bd18ce1c9c3d887b30dc235e413e854080bf010410f8341041e31742a582070f3a1e841f0405d976e07ec64285ab043e11640568429018a319c39381870b820b3c3d787b31b4a35e421e844105560c545358a711bf2049c32284870efe1cba005c4ef09fe2094015811b007e012405d80b7016a02e40058053067608cc075405382ea0f6c14281b7066a18241824049838a375c0498dda808b14ac69281f31915000e7028002806b07cc16d8b76801736a40c48da1067a1a641824003811619e404b800303e207cc15b800b004e00d460682630092095c022828d0516014c02e803f01520ff462b84e909ae206c3a28a3b076e01b42d8856f0b72006435382bf00e9017601e83fd18ae07bc26b886e80a712043ab82710b2e004419984628093000c04b81f3011619e40f882b7001600d46068263004e0bb461b8223008a01243ab811b07f62ebc172874d0e3a0512024c3fd004e15f403e85850b060b1c01f8e090da6046c02e404580ce09c41fe8c5709ae268c6d484e70daa06ea01ac02703920b64027824f033e00640988035013604c406a82751ba6008415a8dd8806b009c0e4804f0032067c12782d9161600240ad834b081e00d406a82750cf60084096403585b209ac1fe80e108b9002e00181f3012e0bb433c808b16e2007c05083cd0eb21d443778769009230dc01a8c0d049a002c62b84d7084e0a5c14680610456010453d809504a5002e00181f3012e19e41768b71003e0f343a787590dde012461b8035181a09340e48da503e20adc33f800b001a00a40198a7b175e0d041a580d5183609ac05780e118b609b41604035844a0562005c00303e6025c33c82ed16e2007c1e6874f0eb21bbc0248c370cfe1d443b480a103e20adc1e280010116002c00c804100c2017c10f828d044a04f42128427181a136426d855700b2014c172840b0812035401a8065175d00d63118c1b1b4a2c240df813f015e1b7401a81e102fa011206ac2750ad2008431440459612188c10b8c1b06820ab42e3817e8017000c0f980970cf20bb45b8801f079a1d3c3ac86ef009230dc6d280a103e20adc1e280ad0026052406a81f1056e07cc0df821f044a30340198a7b06820d2c60d816103c201140054161854a0ab413685bd0a4e37640704149802619fc5b886790236058401f8149043e08941ce8c0d1b6e29ea0a4c0a1003e03560308045808a05a2024c0a1003e08e40308063008a052417283f718ad000e04b82ed17fe145c1e5874f0eb21d443ce86ef0ed2000c5f8867917fe16b40458049051608e406a404997e22ffc0fd82b70cf20bb40248beb02ce2d9c00f80a1005e01840a4804517fa05a61fb82e482cf009c16c804f049e094c0c5809b83060254687816902ad01261768679011605645b38049050207041fd82e480932ffc2d6809b084d000e176809717fe145c1e587510ed21d64377874f0f3a19e42d6808b00062fac02481cb02ce19ec5ff85ad04ae0fec17281c11b720a041a084270736135c0b18bfc83970a2c11280d5884e2d9c04dc4d707fa2ff2024c09700062fac1af82ed17fe145c1e587510ed21b843aa87a90e9e1d7c33c85ad15ea0004045855f180618642a0853101aa0a2c112842716ce136426b83fb05ca012404d40d5812e000c06a8bea82cf2d9c0acc01f011d03561768bff0a2e300c1e587550f52022c30c87510dc219e42d685410a5e1da43ac86ef0e9e1dc43ce81fb056e03545f681670236011e05c80290396011c01f815902ba08fa0b3c1cb05da19e45d28459004601e4062808f06822d9c6dc805105c9035639381671749000e176809717fe145c1e587510ed21b843aa87a90e9e1dc40fd82b70cf216b4045824d0006019c06a834b17da038460186190e4e15045d2852f02cf00a408d803f013e1094213840709ae0f6c5fe845f0c36113c5fc40e1849a03541a585570392149c33d85870b721a6436783b7073a0cdc19f83910609000e126855703920d7c5ff851707961d443b486e10eaa1ea43ac86ef0e9e1d7c33c85ad15ea00042af828b084a109c26c84d717fa19fc1fe83f716ce0b9400f80450812017c09e809b1806149c1ce85870dae16e400185ef0021026e30c854109e613d429983e70f02179204bc2ed0cf2022c0fb81ed035e2c843a88769012e026c63080e1051a0a2c11a842716f2135c1fe8c9e81c307244b8822118fa09340b38d7100b20d2c1fb80e118d2383416581db177d088600482dd05be0b145df8ca318d200a408d822f199602e401f804705ee1a1a0b3c557049a019c06a834b18d20b2c1668bbf194600a408d8527007e114c33d85871bee0b6420040d58aae0a6a04dcb210ea21da43ac87190dde1d3c3ce81ed03ee00941108971011e2de41fd82e5038236e414182810682109c26b8c9f013631f412b867f02c60e6a04dc2dd04522efc2298ca2812f0bb459087590dde1d3c3af81ed03ee009433c8407012e026c6a980d505ca059c6308221011e0fec5bc416783920b6402c8b7914f6006411a824d005225c463e82dd177d03560b38c6105b22de411a82f88137101c04e841501360bfa04bc40705da2c843ac86f70e9e1d7c0f681f7035e009433c808b001e02b400982f3013a025c20a803f1a1e0b940828bbf02ce035416e8c6118fa093453d42f38026101c59087590dde)))) (q (q (ReplayFast.packedGroup 6 0x28458e8b7107f20b92022c013019216ac062826d089a10f42208c5709ae10841ff840707b6141c1fa4035801e001c176801b0cf2000c00f814f0116000401781ed03e20adc1e587510ed206fc2d585b5007e027c213842509ae101c62b82ed0192053c1e587531af21d543d4874f0ee2374426a82ed078a053c0458035089a313c02280ff18a205d419d40459616002400f80eb07b6039c316862f0a0e1ac402284f70ace087c113823b0792303461b8351043501162978507002602b421a871308fa15241fa82e4806b316c22c80c5087a306c13681071c9d006e00382ed0cf2000c00f814f0116000401781ed03e20adc1e587531af21d443b4874f0ee216ac2da8baf0052046c01f809f084e109426a84d7080e315c2278c4f003602d405c8c1b0c36117c07583db08a6183c30286d30669006e5d7845318b6006c13c80e8805f00040038bff035e0bb4001801f046e19e459087590e3203742d5814f0ea635e458f8c610392088463e85670a920b9402c854309ee1d443b4874f0ee208040178bbf0052046c0ed8019008e00fc64b80ad016e02d421a804108fa209a017c059037a0b2c6518c690ba20d2c15e80791ae202b464b824b086a2de423e80a117a60fd2000c1f3000e07dc045867905da000c0a7801f005e300c57a85ab000200d45f8823b07961d3c3ac87510ea61dc437b86e11af2159c278831509e613dc2a385450cb6198c2a08bfd0c2e1f5422684530efe2fe45d280b1086610d401184731602034201ac35f000e022c33c82ed0006053c00f802f03ee07cc57a81fb0b5600042da83cb0ea21d4c3708d79006a159c2788b1f008613cc2a3854517d626dc2a0824b0c3e185c20287d509320f0201ac00705da19e4001801f029e0f2c3a98d790ea21da437081f303ee022c0178c03040207ec15b816b0b56087c145823d044e00d42138b6717d613dc27a84d7004e013c0e485630a822ff400c86570c26058c207882307361134098834b018d010e3a98d790ea21da4370874f078a00042b384f1062a13cc27c85470a8a150430f86170d2a1f543b187290f6a0ba41738667004602bc26b8421011a104a01ac00705da19e4001801f029e0f2c3a98d790ea21da43a787711b4a07cc0fb808b005e300c100816b03f616ac000821f051608f41138427084a2d9c5f584d909ae009c02781c917fa00640ad867d02c602b40ab83f90736029c1728341069602fc2a4840917da2fe42b182ad08660e3c21a402f83e608040b581f70b5618640b883cb0eaa1d443a987a90dc21da46bc80870bca150400d8bfd0cae13cc2978bf10e2e087c145823d044e10945b38beb080e009c0b1804f03920f6c0ab839b0032056c07f80a71c7d007e00f81f303ee300200fcc5903da328200dc23b1b09002e6bc84f0800f000c2da882509de087c288852b0036001c0fd81f30402007c6498c9518de323c2d4800b0c322eec01183d30ea21d4c3708d7900e2150200fc00703e608040fd801b09de14ac2888825043e000c2da85ad003e31cc6528c9b001618645e0802307a61d643aa87510dde1ea4370854109ea179c1708c7f03aa09145bd808f18c5007e00385ad03e608040fd801b09de14ac2888825043e000c2da83cb0ea21d4c3708d790e2e2c7c27884f30a8201141238245006a010c00f802f0cbe2f0c63a800b19390116632861918bd010e0f98c810c3205ba003c01b09de14ac2888825043e000c0038ca3194232442d583cb0ea635e458f84f118c2197c1228c7c800f006c277852b0a22209410f81c5000607c40038d331a6a33c4022810502362f7c01183d30e9e1d543a9879d0f5235e40218d110cbe064417083811a560b8c0698d27018a050c0288b9a808b001c5a481f119e213bc2958d35000634cc00d85030a2213fc412821f005600fc0228bdf00460f4c3a787550ea61e743d48d790086344432f819105c2054469585e90c2613dc2e0833f046233441218db10506031415e8e2b141d010e0ea82451736010c65c400783e2006c277852b0a02144427f8825043e00ac00380530b560f2c3a787510ea61dc43b48d7909e2159c58f84f7043a152402f811b007e017405d804880bf16ac6558d03048a197c02f405d89de13fc412802b007e027c0248425015a02dc05a80b9080e01041ed82bb19ed014e27784ff104a00ac00182a316b2046c01f8045809202ec05b80b501720106029833b067e08cc0db828507b5001e27785110036000c015882509fe1404295800717ce008c1e987590dde1bdc3a7879d1a7a087c0e280411a360b840228ba1048e330413181c11a52014405680d7028e0fe469d4041843e07541228ba1011e3302003c21f038a16ac1e5874f0eb21d443a987710dde1da46bc8b1f09e2159c27b854900ba017c0ea8245170232dc050801f00c210940038041080e00641ed83f508be111c2198cbc80bf07146598d0b048e01645ca8019014202b4212840707b60fd422f84470866345202ec21f0cbe2fa4661824717460116050814300c5006e277852b104a000c2da817b008a01740f881f319d234746908d230b56002c5ee801b1a12197c1708a7d097a117200dcd231a3a087c0ea8245172e32d4050801b0c76010a02ec4ef008a05ec29585030a22209410f802b038a000c2da8c83190a321c64485ab0c3206640058bb700ba) (q (ReplayFast.packedGroup 6 0x17c01e802306420c9c01b405f800612946248c3f009616d407584d5031900ae31b80010a76001c03280030b6a061401580270072118c12d820d0265015e41e8295121d00ae000818500ae01b401f8d730c6e077406c8dc30c1214ec032805f0032358407e85f70056377c20b406d8c6e000402b8dc3030a14ec00385b5007a00ec07c8da308c6174421680b9018a047c0da81831a9a09cc2fb8dde80cb071c000405f801a004c000853b030a1f7416880cb1aa1015e353869b0c71012e0a6814f1882144c61f40438bda17cc2874015802a16b410140159a3a16ac69140078002370c00386d30481001e6e18da9000616d400386990c22360c0d9804300bd001e29d8dab1b86001c6d483a7000616d400a83bd1b0606040d98301007e003c013804300ae05041a58286802b14ec6d58185000e0e9c34d86cd002a00340098099007e10b470e81b301f204d40ca40159b86001c6d480030b6a005401d80430096040402fc0eb00bb06c4052404b8b6a000c6d48007002a00ec013804300ae00a40078dc30602012c1dc825f090a19ac02e81b1063e019202ec0a5022611d44fb405784b6194c4f889f711a60cac23a80a480970eec1a580ee8087000c25281f50f09005629d8dab1b8606140e3803f003203f40d9806f023d001e1d38039036e13ec34c869b0d3a00040e381851b8602546db8d7305a2030400d40038006005402b804b002a00f400185b500ba243c144827f000e234c47081e9117606740ee839f039a13bc47a8e4d0a220c641b78637059224e45cf80ed0e8e057c39581fd0c3233ac67a82e900861d3202ec04b002a000c02f800109de14ac31b82c9104a00f42da81851b86025402e81e5186a091c0ec80ea80bb20940c281e9012a370c277852b0c6e087c1648501007a16d417e8e5300ba02ac0dc80eb080a100c257845907aa0fd403c820b06822d9403280cf132611d44c740658de6001202fc007064a0c7c03d81848097005401e80030f0a393431b804b000a015c18f827a80af08140ea8db70069014e07f80de805710f40ba4015800600ac01f84ef104a13fc00a8e1d036609146c1869b0002061407c81e5085a02e408f4015800613bc29586370b6a008c02580150001012e05987850c422e7c30e85ab1a6900560e2802b007e13bc27f8dab030a03e4031852b0c6e008c41281cd0096005414a8178802b14ac28184ff038a0054190852b00a60b22025c4ff01f2370c0c281dd009500561af806900be38ac02b801480c706ac06d811e80bf0d7c03480911c56015e325817280a7014c30c8ce519ea0754094405399c233c40ea80a11711012e27f8dab10fe224408683210592012c064811901b6211c084836f0e8e057c39581fd0c320ba2025c87f06420434448811f1bd206ac4538847021211bc1b78747113e057c3958c3503fa0a7c30c82e68047008c14c82971125008e4558295155d000e412802b000600fc08b811d006a0eb40e28023048e09cc000853b1c0606d46d5804b0ee5011614a810a804700ac001803f023a046c01a8e4d038a008c106820b0412006402284030ac200ac0e28019022e046c1fa8405091213bc27f850300a6062c6cd80c718a20ae2029c2751aa61a9c07d80e6808b0eb429d82671b561d72017c32d1b860002011c03504e613bc27f83db1b5614040158003007e045c08e81c5000209cc0da84030046006422383f480470eb404c80570329000e01a8e4d007a01146e182fb00a6000c6b9869b0c620cfa001c003104900761ea8c51080a100c2448794800701140a080350a76199402e802b041a082c21680031c0600bc0da4003805600d40228141085a373429d866500ba0b5c011835503fe025405581b9035a065c6e1805305d60bec01e8e4d07aa007421480bb000501265c88d0d1a0e3464212851703ae0e1a001c3070b6a0cfc10a863100061acc034805f009223d449d8907121e03c40e8404980c629d457180cf00922f6432e8bda80c701845358ad9019e1284024406181e611c408887a308c9017e4c788bb12f2261407984710dcd007601181ff1c9a0c1c2da80c701920cfc10a863108aa1acc24c805f00d201844ca898f117600744c24061809229f45588ad915c624ec238814a8093078c5278a9515320124483405f852e013c01b811501120df4547405d8a7636ac04a83ad00560714054804b032a00640618131036a1f4c123827280a736dc41282511b62091c34d8d7280a302fc00d80aa809f3504071404988e20c32001c0b301ca012400182931a823442024c5ad0b5234dc0c38cd2808f10f46284045806a025401e8e4d090209d401186a70d3618c46d8833e806b0614000402f888e2f12011c2451049007e065801b8392009c1304003974216ac5cd40018006001c33c82ed029e007c2d58001005e07b41e587590ea21d4c37787691af2006c0118035008a00340138b71079202845a187db0ace10941728c570a86101c03b4045803e053c02282270792303402781c90031011658e8b1f05ca30340e48059003100d600382ed0036008c06486790006007c0a7808b000200bc0f683cb0ea21da43ac86ef0dee16d40568035020a00f46f780d1008a16ac176808b08ae116424c85df008e109c26c84db095e12f445188ad024a19041be8667039e1f4411e8b430e822c02023c5ab0516) (ReplayFast.packedGroup 6 0x16420b8db7000d002634d85970022008431480430c61001e6e18c51030a00e40e3801900ba0bec29d86650006025401e8dab03ce35cc0ff821100a206e40d68007002a0024144828d12f22a2c2af836b00362ac400ec57f05a5006e35c84a101790026144828d1555001e628842907aa00240038165067d00562bb82d280130a5c4a389d3139a271420c8123141a03dc4e8400791a627244a889d513e20d8c0918af90e86283439b871b13d9000e0018065006a006c00f8039003a008c00f8035000e00a429d8dcd0cca002406381b505ae04c403e87d2801300a4003853b1b120bec6d58009006a007c04a803d00360eb41838065000616d421480bf032e06dc0dc80a9035a0cfc0168d73002a234c4f88061087a279a00acbcd04be083400a8396805b09a412d8066805300d400f80950ac209d4353805301cd008e01a801f012a00f41d6800700ca000c01180bb017202d405b802904ea14d40204029807a0eb429d8d89036a0bec6aa827304ca15746db833f026618c429686970bba377a011c035003e025401c803d075a001c032800101d214ec3328e41035a36ac0ca401d8002006429d8d8900d601746d580671ae60b4402c801d082d005602182148013000c252801502a6008c0018007006a007c01e84a5012a0eb400081f71b9a002401685ab19ae0b3416280291a7900b600184a503ee002400f8007000237340118035012a00f41d68cd1059a0b1469a8029809e114c202815d05e200b2011c0150006129400d800701ca00040fb8dcd12e20b2c66b8cd0803f008c00a8003094a007c00d8007005200fc08d80e50002373401789708053007c0118015000612940038029000203946e68153005f0b2c66b4023800e343c011402590ba128c4f84023803e006c01a8007060e000c2da80010a7619946c48dab05f600dc0118da9065a0cbc01f800d001e009c012802f13e229fc469841b0386277c1ea89e6805f0eb42dd825f04b60e2c1da83b704ce050435881950276122c2024025807e009c6d485b510ba229c41e88ab04aa097c202847506be0e3424c80831159008e2da8007003e000429d8d89006e36ac3328035075a0c1c032800308c6012c0268891114e009401d811d0662008c01780451146369c07a8e03036a06542238e00808b1b14022825b00b60204423849d010901161d681ff04ce08240ca888b008a0484322834901d900962da889108c6000429d80071b120c1c001803f004a0034013889f0806101412d83d518a2157424483f4809b001c01a80010a7636242da801f006e012c2318665075a0c1c032829501422aac20d8aa107aa168404e8d5504e6369c1f583ed154e2f340ff8aa9009a015c0e1806104de10a40998458809b2a2c01d811d1a8625e4034863c8097012c01f8027096a1012025c11d113100de00580a3107a0cb444881a9033a229c6fe8846804b1b1401f8057004e03cc238802504bd007e00080070096003c01f8117023a046c01b8035075a019400185b50a7637346c48dab05f60cb4231825f04b6007c1338141032a39041cb84050ce219dc358404b806e00d400380650006000429d8dcd1b1236ac175804b007e0f44006805f04be096c026820d076a018c0fc806d189234746688bdf0596054c017406d83ee2eac60b818702663132031c25f076a0cfa02fc037009600041e880070a7636246e6801b000616d42318da9065e07e40668c51080a11341538005033626d2026c3d11b120bec33281dd075a097c12d820d0412099c0a08195009a0e2c1db813b026e1ac2026c25f067e013410a839702aa1012026c62f008608641478397025e1952025c0010a76001c6c4803500ca000c2da803b065a0064231820b04b500de01a800700ca009c01f811d022e00dc00c804d05a100de0328035004e001c01f811b023a045c000853b1b9a36ac1d68037017e06d42d08d4d07f2115a01bc53b0316366c0f580c6805f16d401b802b852a21fa00fc3ad0262031c0ca81eb1b35006e00380030b6a007c09c8027003600bc3e6401b8006007c37a81390036087c01a83ad000e025405480010a7619946d58195017e04c43e981b4803f087c01a83ad000e019400185b5005600f401c8095000214ec332801f07aa16843e98d4d04e6016400c813104ca36dc0818b6f079216b4144890f02da2aaa00fc0350056000429d80070cca00e403280030096006400f8d730ca602a4026405d8426166c6b9404b806a00ac04a8001036a380c29d8dab1b120eb400180bf0152194c00e855d080500ae00385b50f9a00ac013802f805e00fa015c5b50f9a36a410f800700062dbc1e485ad000214ec6c4832d065e01fc14582c2804b0d7c373400b834606940d088a71b522242003c00b07aa00040da8dc3186a03140c2802b000e019400185b500f2009401c801900d608440088d72804b118c104825b004e01ca005c00b01ce168401a400b8002380c0058d550309002e001805d1c0606141398415080e00ac001804b0b6a017c3c2800b01d613540128c23031a3092012c78503ee33a46788d01004a10840eb8dae80171e140c2853b1b5600ac0038065000616d401e80f900c61f342318023179a01a403681f719d233846808025072e36bc32b800b0ea501b63c285b5054201a46108397049619f4202405f8056001c2da81fb03ea))) (q (ReplayFast.packedGroup 5 0x2fc0da801d1aa90086010800d038e00ec00c853b030a000c13981b51c0611242c185750a1d00860068007030a000c0f3853b1b5603e40e3803b0032004c08e802104e606d47018dc3065a118c0f583c28043099c71f8032802714ec07c8dc3000e071c001801303ca0c042ab81410d32183428785b90b06337c2314013838e14ec0c280f9001a00ec00c8dc3000602e415980c5055e047c0da81830fa6160c010400d8a76001c006803f01f2061404c80131b56370c0f380291aa2084402c805500460af420b8195023a30d2014c003038e061429d86a70aa2002401485831bb100a60c285a11c0614ec0068007007e03e40c740238c1a0264108805900aa09240ca811d1bd500866ec850f0aae354200fc023053a00761fb84568037160c2ba82d2802f2e1c0508cee802b0bbc0d34007838e000c01c81851b86007c0038015085a1684701858305a500560c2800700fa005c6db81c703ce14ec6d58dc3000600f400d8015036a355416a80310c1a17440e983010c5e0cfa00ac003030a004c0e3853b03b600540148d54802b071c0018007030a370c00f8e030c22005200dc185000e071c001801f0d4e168470180158b060afa003c1e70a7636ac0c280950006001c00a81b709f636dc34d83fb1ae6355402881b4802b061404a8003002a06e427483fd0155005601a80071b86061401c81c70006005401080111ae6006c02c8d7107f6076c20e864b05ae0d6433d867f08a9006e0c28dc3000e005401080110006007c29d8dab038e007420b4015806a001c0018185003e370c01c853b1b56079c0e3801b0c6e00446b980150b72161c28180411aaa105c0da8c3508d618443588a0d006d010602c83f703b6115200ac185000e000c01c801b0c6e00446b98dc3038e1a6400a80591ae203f420e8300802b001c0018039003618dc36d81850022007c6e1853b1b56071c00a8416806b001c0018185003e02546e180390a7636ac0f381c7006a006c31b845908ba00446b980510302010434c8301018a00641088059049101060ef84af07ee105c61a86110d6200de1a98654806b007c0108011005a00bc358860d0c22143c20b8527004500be336866f08b900b6339867508b9008630487c68037061400f80951b8614ec0e385270a1e161c30685cf078635840da805902ed001e0018185003e02546e1803d0a7636ac0f381c71b9a199417d8007002600246b98033026206540db801b082e00840638029853a008e1fb845c804306140e3853b003e02ec19f813305a9006e00d8006803f15442ab8d728037011c6e140079b860bec0c280390a7636ac0e38003003201740048d7305a2) (q (ReplayFast.packedGroup 4 0x168401686b0801300546284005800a06140058013000e003401f8027001e0f440018e050a7636ac6e181e7038e36a4366824100320044148802f0012117400b8e0301d619fc20382a900910046366867b0cda097417d86b104d2096400840198d9a0bd411683bc802f370c00586cd048236a40c28013000e003401f802707a2000c702853b1b56079c0e38299005e002470180eb0b421ac417d81b1002d0026628861108d6063c358810f0aa20022002c1850016004c6e18007003236a43668241000a007401040138b2e0ac2005c007001a0f44001853b1b5606140e3800b0b2e007c6aa8417036a11ac0c7856f0aee143a005c007001a00fc01383d10006381429d81c70026118c6d480230016234c4db831f1b86061429d81c7003e355420081b5004a113400d82a680170a2c2318da90abe20f443f885d115a229c005837b0d72007c2008499097e12bc42388a3019e18d2011c4631b521a4c14c828d106a216c18f8dc3030a14ec0e3801f1aaa10040da8855089a1064148801b85ea2f42009c0031b86071c009801b1c05006600c802b14b500866d4819b14e900760cd829910f9006614b829910ed004e00181851aaa0f54003800d007e003c1e88da707ee064a006c003001a14ec6d5818503ce071c01d80190026046c08e802104ce) (ReplayFast.packedGroup 1 0x8003038e079c29d8007030a370c6d5800d07a2002c009800508c616042b9810f04ee183409580091c06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24835 : (runProg 6 (evenMask 217) (s24835,get4 s24835 0) p24835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h88 h90 h100 h102 h104 h106 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u98 := (R u106 (R u102 (R u100 Z1749 100) 102) 106)
  have u36 := (R u100 Z1818 100)
  have u99 := (R (R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108) u116 116)
  have u68 := (R (R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108) u116 116)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u67 := (R u99 (R u68 (R u65 Z118 65) 68) 99)
  have u4 := (R u68 Z141 68)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have u35 := (R u99 Z1765 99)
  have good : Claims4 f s24835 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4270,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1025,(R Z5420 u90 90),Z1025,Z1025⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z7186,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,(R u63 Z3036 63)⟩,⟨⟨(R u102 Z293 102),(R Z4824 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 (R u20 Z1188 20) 24),Z5606,(R u24 (R u20 Z1188 20) 24),(R u24 (R u20 Z1188 20) 24)⟩,⟨Z2313,Z7352,Z2313,Z2313⟩,Z3224⟩,⟨⟨(R u79 Z557 79),Z4991,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1390,Z6192,Z1390,Z1390⟩,⟨(R u113 Z2526 113),(R Z7685 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3437⟩,⟨⟨(R u79 Z743 79),Z5178,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1528,(R Z6943 u116 116),Z1528,Z1528⟩,Z2797,Z3737⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4378 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1077 24),Z5459,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R (R Z2051 u36 36) u38 38),Z7227,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z3091⟩,⟨⟨(R u24 Z369 24),Z4892,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1236,Z5729,Z1236,Z1236⟩,⟨Z2364,(R Z7395 u116 116),Z2364,Z2364⟩,(R u127 Z3253 127)⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨(R u20 Z1409 20),(R Z6282 u116 116),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2549 49),(R (R (R Z7760 u98 98) u108 108) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3536⟩,⟨⟨(R u15 Z763 15),Z5322,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7034 u116 116),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2852 127),Z3810⟩⟩,⟨⟨⟨Z194,Z4750,Z194,Z194⟩,⟨Z1094,Z5506,Z1094,Z1094⟩,⟨(R u106 Z2116 106),(R Z7255 u98 98),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z449 65),Z4937,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1290,Z5830,Z1290,Z1290⟩,⟨(R u102 Z2394 102),(R Z7486 u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z680,(R Z5074 u90 90),Z680,Z680⟩,⟨Z1447,(R Z6567 u98 98),Z1447,Z1447⟩,(R Z2668 u36 36),Z3613⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5349,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1656 u88 88),Z7066,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u49 Z2921 49),Z3863⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4798,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1129,(R Z5560 u90 90),Z1129,Z1129⟩,⟨Z2192,(R Z7304 u116 116),Z2192,Z2192⟩,Z3196⟩,⟨⟨Z496,Z4963,Z496,Z496⟩,⟨Z1307,Z5869,Z1307,Z1307⟩,⟨Z2477,(R Z7640 u116 116),Z2477,Z2477⟩,Z3320⟩,⟨⟨Z716,Z5099,Z716,Z716⟩,⟨Z1501,(R Z6708 u116 116),Z1501,Z1501⟩,Z2768,Z3680⟩,⟨⟨(R u20 Z925 20),Z5395,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1886,(R Z7156 u104 104),Z1886,Z1886⟩,Z2966,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4301,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1051,(R Z5427 u90 90),Z1051,Z1051⟩,⟨Z1980,(R Z7195 u104 104),Z1980,Z1980⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z308 15),Z4843,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 (R u20 Z1193 20) 24),Z5650,(R u24 (R u20 Z1193 20) 24),(R u24 (R u20 Z1193 20) 24)⟩,⟨Z2326,(R Z7360 u98 98),Z2326,Z2326⟩,(R u63 Z3233 63)⟩,⟨⟨Z578,Z5006,Z578,Z578⟩,⟨Z1395,(R Z6221 u116 116),Z1395,Z1395⟩,⟨(R u113 Z2531 113),(R (R Z7694 u98 98) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u79 Z747 79),Z5182,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1536,(R Z6979 u116 116),Z1536,Z1536⟩,Z2806,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4626,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1081,Z5463,Z1081,Z1081⟩,⟨Z2083,Z7234,Z2083,Z2083⟩,Z3096⟩,⟨⟨(R u68 Z390 68),Z4899,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1259,Z5744,Z1259,Z1259⟩,⟨(R u102 Z2376 102),(R Z7429 u108 108),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z645 79),Z5046,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1413,(R Z6338 u116 116),Z1413,Z1413⟩,⟨(R u113 Z2574 113),(R Z7815 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3564⟩,⟨⟨(R u15 Z768 15),Z5326,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z7042,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u24 Z2872 24),Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4766,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1109,(R Z5510 u90 90),Z1109,Z1109⟩,⟨Z2125,(R (R Z7275 u104 104) u116 116),Z2125,Z2125⟩,(R u127 Z3152 127)⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨Z1295,Z5853,Z1295,Z1295⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7574,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z691,Z5080,Z691,Z691⟩,⟨Z1471,(R (R Z6642 u104 104) u116 116),Z1471,Z1471⟩,(R u49 Z2706 49),Z3618⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5360,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7102 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2932 49),Z3873⟩⟩,⟨⟨⟨Z275,Z4802,Z275,Z275⟩,⟨Z1168,(R Z5573 u90 90),Z1168,Z1168⟩,⟨(R Z2214 u35 35),(R Z7329 u116 116),(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z3201⟩,⟨⟨(R Z506 u90 90),(R Z4967 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1314,(R Z6092 u116 116),Z1314,Z1314⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7649 u98 98) u116 116),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3326⟩,⟨⟨Z720,(R Z5109 u90 90),Z720,Z720⟩,⟨Z1507,Z6902,Z1507,Z1507⟩,(R Z2777 u38 38),Z3690⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z5406,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u102 Z1899 102),(R Z7171 u116 116),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R Z2990 u42 42),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,Z5435,Z1063,Z1063⟩,⟨(R Z2002 u35 35),Z7201,(R Z2002 u35 35),(R Z2002 u35 35)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u15 Z320 15),Z4856,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1197 24),Z5693,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2343,(R (R Z7380 u104 104) u116 116),Z2343,Z2343⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z590 u4 4),Z5010,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1401,Z6227,Z1401,Z1401⟩,⟨Z2541,(R (R Z7715 u104 104) u116 116),Z2541,Z2541⟩,Z3464⟩,⟨⟨(R u79 Z753 79),Z5188,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1546,(R Z6987 u108 108),Z1546,Z1546⟩,(R u127 Z2834 127),Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1086,Z5496,Z1086,Z1086⟩,⟨(R Z2105 u42 42),(R Z7238 u98 98),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u1 Z415 1),(R Z4907 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,Z5751,Z1274,Z1274⟩,⟨(R u106 Z2381 106),Z7440,(R u106 Z2381 106),(R u106 Z2381 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z656 79),Z5050,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1430,Z6447,Z1430,Z1430⟩,⟨(R u49 Z2595 49),(R Z7828 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3575⟩,⟨⟨(R u79 Z788 79),(R Z5332 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u24 Z1617 24),Z7051,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R (R Z2906 u104 104) u116 116),Z3843⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4787,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1119,(R Z5530 u90 90),Z1119,Z1119⟩,⟨(R u106 Z2172 106),(R Z7283 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z481 u42 42),Z4948,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1299,Z5857,Z1299,Z1299⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7615 u104 104) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,Z5085,Z702,Z702⟩,⟨Z1482,(R (R Z6679 u108 108) u116 116),Z1482,Z1482⟩,(R u113 Z2727 113),Z3633⟩,⟨⟨Z889,Z5368,Z889,Z889⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z7111 u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u113 Z2947 113),Z3878⟩⟩,⟨⟨⟨(R u102 Z282 102),Z4810,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1177 u88 88),(R Z5578 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2249,(R Z7340 u116 116),Z2249,Z2249⟩,Z3213⟩,⟨⟨(R u15 Z518 15),(R Z4974 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R Z6160 u116 116),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3395⟩,⟨⟨(R u15 Z727 15),(R Z5114 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1513,(R Z6914 u116 116),Z1513,Z1513⟩,(R u102 Z2787 102),Z3697⟩,⟨⟨(R u24 (R u20 Z975 20) 24),Z5412,(R u24 (R u20 Z975 20) 24),(R u24 (R u20 Z975 20) 24)⟩,⟨(R u102 Z1906 102),Z7177,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u106 Z2997 106),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z4326,(R (R (R u65 Z34 65) u67 67) u97 97),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z1072,Z5442,Z1072,Z1072⟩,⟨Z2038,(R Z7222 u108 108),Z2038,Z2038⟩,Z3085⟩,⟨⟨(R u79 Z340 79),Z4881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R u20 Z1201 20) 24),Z5702,(R u24 (R u20 Z1201 20) 24),(R u24 (R u20 Z1201 20) 24)⟩,⟨Z2348,(R (R Z7389 u108 108) u116 116),Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨(R u68 Z602 68),Z5032,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u20 Z1405 20),Z6246,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2545 49),(R (R Z7724 u108 108) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u15 Z759 15),Z5314,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1550,(R Z7018 u104 104),Z1550,Z1550⟩,(R u127 Z2846 127),Z3765⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R Z4737 u90 90),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u24 Z1090 24),Z5502,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u106 Z2110 106),Z7246,(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R u65 Z440 65),Z4917,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1283 u90 90),Z5826,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u106 Z2387 106),(R (R Z7471 u104 104) u116 116),(R u106 Z2387 106),(R u106 Z2387 106)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),Z5054,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1443 u90 90),(R (R Z6558 u98 98) u116 116),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7846 u108 108) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3591⟩,⟨⟨(R u79 Z793 79),(R Z5338 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1648,Z7060,Z1648,Z1648⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1123 u88 88),(R Z5538 u90 90),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z7290 u116 116),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,Z3187⟩,⟨⟨(R Z485 u42 42),Z4955,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1303,Z5861,Z1303,Z1303⟩,⟨Z2471,(R Z7631 u116 116),Z2471,Z2471⟩,(R u127 Z3300 127)⟩,⟨⟨Z709,Z5089,Z709,Z709⟩,⟨Z1496,(R Z6702 u116 116),Z1496,Z1496⟩,(R u113 Z2738 113),Z3641⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5372,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z7126,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R u113 Z2956 113),Z3882⟩⟩,⟨⟨⟨Z287,(R Z4818 u90 90),Z287,Z287⟩,⟨(R u24 (R u20 Z1183 20) 24),(R Z5583 u90 90),(R u24 (R u20 Z1183 20) 24),(R u24 (R u20 Z1183 20) 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z7346 u104 104),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3220⟩,⟨⟨(R u79 Z544 79),(R Z4978 u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1375,Z6171,Z1375,Z1375⟩,⟨(R u49 Z2520 49),(R Z7678 u108 108),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3432⟩,⟨⟨(R u15 Z735 15),Z5145,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1517,(R Z6929 u116 116),Z1517,Z1517⟩,(R u102 Z2793 102),Z3719⟩,⟨⟨(R u20 Z985 20),Z5416,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u102 Z1959 102),Z7182,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u106 Z3008 106),Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4282,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1045,(R Z5423 u90 90),Z1045,Z1045⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z7187,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,(R u63 Z3037 63)⟩,⟨⟨Z294,Z4832,Z294,Z294⟩,⟨(R u24 (R u20 Z1189 20) 24),Z5638,(R u24 (R u20 Z1189 20) 24),(R u24 (R u20 Z1189 20) 24)⟩,⟨Z2318,(R (R Z7355 u98 98) u104 104),Z2318,Z2318⟩,Z3225⟩,⟨⟨(R Z562 u67 67),Z4996,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1392,(R Z6195 u98 98),Z1392,Z1392⟩,⟨(R u113 Z2527 113),(R Z7686 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3451⟩,⟨⟨(R u79 Z744 79),Z5179,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1529,Z6944,Z1529,Z1529⟩,(R u102 Z2798 102),Z3739⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4413 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1078 24),Z5460,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7228 u98 98),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z3093⟩,⟨⟨(R u24 Z373 24),Z4895,(R u24 Z373 24),(R u24 Z373 24)⟩,⟨Z1242,Z5738,Z1242,Z1242⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7396 u116 116),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z621 15),Z5043,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1410,(R Z6284 u116 116),Z1410,Z1410⟩,⟨(R u49 Z2550 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3545⟩,⟨⟨(R u15 Z764 15),Z5323,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7035 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2855,Z3813⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4752,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1095,Z5507,Z1095,Z1095⟩,⟨(R u106 Z2119 106),(R Z7269 u116 116),(R u106 Z2119 106),(R u106 Z2119 106)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z450 65),(R Z4938 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1292,Z5832,Z1292,Z1292⟩,⟨Z2401,(R Z7487 u116 116),Z2401,Z2401⟩,(R u63 Z3272 63)⟩,⟨⟨Z688,Z5075,Z688,Z688⟩,⟨Z1452,(R Z6618 u116 116),Z1452,Z1452⟩,Z2700,Z3614⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5351,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1657 u88 88),Z7067,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u49 Z2926 49),Z3864⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z4799 u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1130 24),(R Z5563 u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2193,Z7305,Z2193,Z2193⟩,Z3197⟩,⟨⟨(R u106 Z498 106),Z4964,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1308,Z5870,Z1308,Z1308⟩,⟨Z2478,Z7641,Z2478,Z2478⟩,Z3322⟩,⟨⟨Z717,Z5100,Z717,Z717⟩,⟨Z1503,Z6711,Z1503,Z1503⟩,(R Z2774 u38 38),Z3684⟩,⟨⟨Z934,Z5403,Z934,Z934⟩,⟨(R Z1893 u38 38),(R Z7157 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2978,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4302,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1052,(R Z5428 u90 90),Z1052,Z1052⟩,⟨Z1981,(R Z7197 u108 108),Z1981,Z1981⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z309 15),Z4846,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 (R u20 Z1194 20) 24),Z5660,(R u24 (R u20 Z1194 20) 24),(R u24 (R u20 Z1194 20) 24)⟩,⟨Z2331,(R Z7361 u98 98),Z2331,Z2331⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z586 u4 4),Z5007,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1397,(R Z6222 u116 116),Z1397,Z1397⟩,⟨(R u113 Z2534 113),(R Z7709 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u79 Z748 79),Z5183,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1540,Z6980,Z1540,Z1540⟩,(R u63 Z2814 63),Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4634,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1082,Z5484,Z1082,Z1082⟩,⟨Z2095,(R Z7235 u116 116),Z2095,Z2095⟩,Z3097⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4901,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1260,Z5747,Z1260,Z1260⟩,⟨Z2377,(R Z7431 u116 116),Z2377,Z2377⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z646 79),Z5047,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u20 Z1414 20),(R Z6340 u116 116),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2576 113),(R (R Z7820 u104 104) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3566⟩,⟨⟨(R u79 Z785 79),(R Z5327 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z7046 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u24 Z2875 24),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4784,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,(R Z5518 u90 90),Z1110,Z1110⟩,⟨(R Z2135 u97 97),(R Z7276 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u127 Z3154 127)⟩,⟨⟨Z460,Z4944,Z460,Z460⟩,⟨Z1296,Z5854,Z1296,Z1296⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7577,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨Z692,Z5082,Z692,Z692⟩,⟨Z1478,(R (R Z6644 u104 104) u116 116),Z1478,Z1478⟩,(R u49 Z2707 49),Z3619⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5361,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z7104 u116 116),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u113 Z2940 113),Z3874⟩⟩,⟨⟨⟨Z276,Z4807,Z276,Z276⟩,⟨Z1171,(R Z5574 u90 90),Z1171,Z1171⟩,⟨(R u99 Z2230 99),Z7332,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3203⟩,⟨⟨Z512,(R Z4968 u90 90),Z512,Z512⟩,⟨Z1341,Z6099,Z1341,Z1341⟩,⟨(R Z2503 u108 108),(R Z7651 u98 98),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3327⟩,⟨⟨Z721,(R Z5110 u90 90),Z721,Z721⟩,⟨Z1508,Z6905,Z1508,Z1508⟩,(R Z2778 u38 38),Z3691⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5407,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u102 Z1900 102),Z7173,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R Z2991 u42 42),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4314 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1065,Z5438,Z1065,Z1065⟩,⟨(R Z2003 u35 35),Z7215,(R Z2003 u35 35),(R Z2003 u35 35)⟩,Z3071⟩,⟨⟨(R u79 Z328 79),Z4857,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1198 24),Z5694,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2344,(R Z7381 u104 104),Z2344,Z2344⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z591 u4 4),Z5011,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u20 Z1402 20),Z6231,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2542 49),(R Z7716 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3465⟩,⟨⟨(R u79 Z755 79),Z5190,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1547 u90 90),Z6988,(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u127 Z2837 127),Z3762⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1087 24),Z5497,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R Z2107 u42 42),(R Z7241 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u1 Z426 1),Z4910,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1277,Z5823,Z1277,Z1277⟩,⟨(R u102 Z2383 102),(R Z7441 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3264⟩,⟨⟨(R u79 Z657 79),Z5051,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1439,(R Z6484 u116 116),Z1439,Z1439⟩,⟨(R u49 Z2596 49),(R (R Z7830 u104 104) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3578⟩,⟨⟨(R u79 Z790 79),(R Z5334 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1629,Z7053,Z1629,Z1629⟩,(R (R Z2907 u88 88) u116 116),Z3845⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4788,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1120,(R Z5534 u90 90),Z1120,Z1120⟩,⟨(R u106 Z2181 106),(R (R Z7284 u108 108) u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z482 u42 42),Z4949,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1300,Z5858,Z1300,Z1300⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7616 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨Z705,Z5086,Z705,Z705⟩,⟨Z1491,(R (R Z6680 u108 108) u116 116),Z1491,Z1491⟩,(R u113 Z2731 113),Z3635⟩,⟨⟨Z909,Z5369,Z909,Z909⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z7113 u108 108),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2952 113),Z3879⟩⟩,⟨⟨⟨(R u102 Z283 102),Z4811,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1179 u88 88),(R Z5579 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2252,Z7341,Z2252,Z2252⟩,Z3214⟩,⟨⟨(R u15 Z519 15),(R Z4975 u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z6167,Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z7671 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3417⟩,⟨⟨(R u15 Z730 15),Z5127,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1514,Z6915,Z1514,Z1514⟩,Z2788,Z3701⟩,⟨⟨(R u24 (R u20 Z977 20) 24),Z5413,(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨Z1911,(R Z7178 u98 98),Z1911,Z1911⟩,Z3002,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4354,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5443,Z1074,Z1074⟩,⟨Z2039,(R Z7224 u116 116),Z2039,Z2039⟩,Z3086⟩,⟨⟨(R u79 Z341 79),Z4889,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),Z5705,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2351,(R Z7390 u108 108),Z2351,Z2351⟩,(R u127 Z3250 127)⟩,⟨⟨(R u68 Z605 68),Z5033,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1406,Z6250,Z1406,Z1406⟩,⟨(R u49 Z2546 49),(R Z7730 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3510⟩,⟨⟨(R u15 Z760 15),Z5316,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1551 u90 90),(R (R Z7019 u104 104) u116 116),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u127 Z2847 127),Z3773⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z4745,(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u24 Z1091 24),Z5503,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u106 Z2112 106),Z7247,(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z441 65),Z4918,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1285 u90 90),Z5827,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u102 Z2389 102),(R Z7472 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,(R u63 Z3268 63)⟩,⟨⟨Z669,Z5055,Z669,Z669⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z6559 u98 98) u116 116),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z7849 u116 116),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,Z3593⟩,⟨⟨(R u79 Z794 79),(R Z5339 u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1653 u88 88),(R Z7061 u104 104),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3858⟩⟩,⟨⟨⟨Z247,Z4795,Z247,Z247⟩,⟨(R Z1125 u88 88),(R Z5539 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z7291 u116 116),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,Z3192⟩,⟨⟨Z486,Z4960,Z486,Z486⟩,⟨Z1304,Z5864,Z1304,Z1304⟩,⟨Z2472,(R Z7633 u98 98),Z2472,Z2472⟩,Z3316⟩,⟨⟨Z711,Z5091,Z711,Z711⟩,⟨Z1497,(R Z6703 u116 116),Z1497,Z1497⟩,(R u113 Z2739 113),Z3661⟩,⟨⟨(R Z915 u90 90),Z5391,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u99 (R (R Z1817 u67 67) u97 97) 99),Z7127,(R u99 (R (R Z1817 u67 67) u97 97) 99),(R u99 (R (R Z1817 u67 67) u97 97) 99)⟩,(R u113 Z2958 113),Z3883⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z4820 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 Z1185 24),(R Z5584 u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z7348 u108 108),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,Z3221⟩,⟨⟨(R u79 Z545 79),Z4980,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1376,Z6172,Z1376,Z1376⟩,⟨(R u49 Z2522 49),(R (R Z7679 u108 108) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3433⟩,⟨⟨(R u15 Z737 15),Z5146,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1518,Z6930,Z1518,Z1518⟩,Z2794,Z3729⟩,⟨⟨(R u24 (R u20 Z988 20) 24),Z5417,(R u24 (R u20 Z988 20) 24),(R u24 (R u20 Z988 20) 24)⟩,⟨(R u102 Z1960 102),(R Z7183 u108 108),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z3013 u90 90),(R Z4258 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5425 u90 90),Z1046,Z1046⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z7190,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,(R u127 Z3049 127)⟩,⟨⟨Z300,Z4835,Z300,Z300⟩,⟨(R u24 Z1191 24),Z5639,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2319,(R (R Z7357 u98 98) u108 108),Z2319,Z2319⟩,Z3226⟩,⟨⟨Z565,Z4997,Z565,Z565⟩,⟨Z1393,(R Z6213 u108 108),Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z7687,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3452⟩,⟨⟨(R u79 Z745 79),Z5180,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1530,Z6971,Z1530,Z1530⟩,(R u102 Z2799 102),Z3741⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4414 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1079 24),Z5461,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7231 u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3094⟩,⟨⟨(R Z375 u4 4),Z4896,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1256,Z5739,Z1256,Z1256⟩,⟨(R (R Z2374 u38 38) u42 42),Z7397,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z622 15),Z5044,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u20 Z1411 20),Z6286,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2551 49),(R (R Z7767 u98 98) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3553⟩,⟨⟨(R u15 Z765 15),Z5324,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z7037,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,Z2859,Z3816⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4753,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1107,Z5508,Z1107,Z1107⟩,⟨Z2121,(R (R Z7273 u104 104) u108 108),Z2121,Z2121⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z452 65),Z4939,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1293,Z5833,Z1293,Z1293⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7567,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨Z689,Z5076,Z689,Z689⟩,⟨Z1468,(R Z6620 u116 116),Z1468,Z1468⟩,(R u49 Z2701 49),Z3615⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5352,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7070,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2927 49),Z3866⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4800,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1155,(R Z5564 u90 90),Z1155,Z1155⟩,⟨(R Z2211 u35 35),Z7306,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z3199⟩,⟨⟨(R u106 Z500 106),Z4965,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1309,(R Z5942 u116 116),Z1309,Z1309⟩,⟨Z2479,Z7642,Z2479,Z2479⟩,Z3324⟩,⟨⟨Z718,(R Z5103 u90 90),Z718,Z718⟩,⟨Z1504,Z6889,Z1504,Z1504⟩,Z2775,Z3686⟩,⟨⟨Z961,Z5404,Z961,Z961⟩,⟨(R Z1894 u38 38),(R (R Z7164 u108 108) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R Z2986 u42 42),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4303,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1053,(R Z5429 u90 90),Z1053,Z1053⟩,⟨Z1993,(R Z7199 u116 116),Z1993,Z1993⟩,(R u127 Z3057 127)⟩,⟨⟨(R u15 Z315 15),Z4847,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u20 Z1195 20) 24),Z5661,(R u24 (R u20 Z1195 20) 24),(R u24 (R u20 Z1195 20) 24)⟩,⟨Z2340,(R Z7374 u116 116),Z2340,Z2340⟩,(R u63 Z3235 63)⟩,⟨⟨Z588,Z5008,Z588,Z588⟩,⟨Z1398,(R Z6223 u116 116),Z1398,Z1398⟩,⟨(R u113 Z2538 113),(R (R Z7713 u104 104) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3462⟩,⟨⟨(R u79 Z750 79),Z5185,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1541,Z6981,Z1541,Z1541⟩,(R u63 Z2815 63),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1083,Z5487,Z1083,Z1083⟩,⟨Z2096,Z7236,Z2096,Z2096⟩,Z3101⟩,⟨⟨Z406,Z4902,Z406,Z406⟩,⟨Z1261,Z5748,Z1261,Z1261⟩,⟨Z2378,Z7432,Z2378,Z2378⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z647 79),Z5048,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1426,Z6347,Z1426,Z1426⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z7824 u104 104) u108 108) u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3572⟩,⟨⟨(R u79 Z786 79),(R Z5328 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7048 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u24 Z2878 24),Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4785 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R Z5519 u90 90),Z1111,Z1111⟩,⟨(R u106 Z2168 106),(R Z7277 u104 104),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3162 127)⟩,⟨⟨Z470,Z4946,Z470,Z470⟩,⟨Z1297,Z5855,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7587,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨Z694,Z5083,Z694,Z694⟩,⟨Z1479,(R Z6664 u116 116),Z1479,Z1479⟩,(R u49 Z2718 49),Z3620⟩,⟨⟨Z864,Z5365,Z864,Z864⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z7107,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u113 Z2943 113),Z3875⟩⟩,⟨⟨⟨(R u102 Z277 102),Z4808,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1174,(R Z5575 u90 90),Z1174,Z1174⟩,⟨(R Z2238 u108 108),(R Z7333 u98 98),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3208⟩,⟨⟨(R u15 Z513 15),(R Z4971 u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1362,Z6106,Z1362,Z1362⟩,⟨(R Z2504 u104 104),(R Z7662 u108 108),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3372⟩,⟨⟨Z722,(R Z5112 u90 90),Z722,Z722⟩,⟨Z1510,(R Z6910 u104 104),Z1510,Z1510⟩,(R Z2779 u38 38),Z3692⟩,⟨⟨(R u24 (R u20 Z971 20) 24),Z5409,(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨(R u102 Z1901 102),Z7175,(R u102 Z1901 102),(R u102 Z1901 102)⟩,Z2992,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4318,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z5439,Z1070,Z1070⟩,⟨(R u99 Z2016 99),Z7216,(R u99 Z2016 99),(R u99 Z2016 99)⟩,Z3075⟩,⟨⟨(R u79 Z334 79),Z4877,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R u20 Z1199 20) 24),Z5695,(R u24 (R u20 Z1199 20) 24),(R u24 (R u20 Z1199 20) 24)⟩,⟨Z2345,(R Z7382 u104 104),Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨Z594,Z5030,Z594,Z594⟩,⟨(R u20 Z1403 20),Z6234,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2543 49),(R Z7720 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨(R u79 Z757 79),Z5191,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1548 u90 90),(R Z6989 u116 116),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R u127 Z2840 127),Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1088 24),Z5499,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2108 u42 42),(R Z7243 u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z434 65),Z4915,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1280,Z5824,Z1280,Z1280⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z7450 u98 98) u116 116),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z658 79),Z5052,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6524 u116 116),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 (R u99 Z2632 99) 113),(R (R Z7831 u104 104) u116 116),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,Z3579⟩,⟨⟨(R u79 Z791 79),(R Z5336 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1644,Z7057,Z1644,Z1644⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4791,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1121,(R Z5536 u90 90),Z1121,Z1121⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z7285 u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,Z3175⟩,⟨⟨(R Z483 u42 42),Z4950,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1301,Z5859,Z1301,Z1301⟩,⟨Z2454,(R Z7617 u104 104),Z2454,Z2454⟩,(R u127 Z3298 127)⟩,⟨⟨Z707,Z5087,Z707,Z707⟩,⟨Z1494,(R Z6687 u108 108),Z1494,Z1494⟩,(R u113 Z2732 113),Z3637⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5370,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 (R u99 Z1796 99) 100),(R Z7115 u116 116),(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R u113 Z2953 113),Z3880⟩⟩,⟨⟨⟨Z284,Z4812,Z284,Z284⟩,⟨(R Z1180 u88 88),(R Z5581 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2261,Z7342,Z2261,Z2261⟩,Z3217⟩,⟨⟨(R u15 Z531 15),(R Z4976 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1369,Z6169,Z1369,Z1369⟩,⟨(R u49 Z2515 49),(R Z7672 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3418⟩,⟨⟨(R u15 Z731 15),Z5135,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1515,Z6916,Z1515,Z1515⟩,(R u102 Z2789 102),Z3703⟩,⟨⟨(R u24 (R u20 Z981 20) 24),Z5414,(R u24 (R u20 Z981 20) 24),(R u24 (R u20 Z981 20) 24)⟩,⟨(R Z1923 u97 97),Z7180,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u106 Z3003 106),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4362,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5450,Z1075,Z1075⟩,⟨Z2040,Z7225,Z2040,Z2040⟩,Z3087⟩,⟨⟨(R u79 Z346 79),Z4890,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u24 Z1206 24),Z5726,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2352,(R Z7391 u108 108),Z2352,Z2352⟩,(R u127 Z3251 127)⟩,⟨⟨(R u68 Z608 68),Z5034,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1407,(R Z6254 u98 98),Z1407,Z1407⟩,⟨(R u49 Z2547 49),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),Z5319,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1552 u90 90),(R Z7020 u104 104),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u127 Z2849 127),Z3794⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z4748,(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨(R u24 Z1092 24),Z5504,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u106 Z2113 106),(R (R Z7252 u98 98) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3124⟩,⟨⟨(R u65 Z446 65),Z4919,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1286 u90 90),Z5828,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R Z7476 u116 116),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,(R u63 Z3269 63)⟩,⟨⟨Z671,Z5056,Z671,Z671⟩,⟨(R Z1445 u84 84),(R (R Z6560 u98 98) u116 116),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u20 Z2656 20),(R Z7852 u116 116),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5341,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1654 u88 88),Z7064,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2912,Z3860⟩⟩,⟨⟨⟨Z261,Z4796,Z261,Z261⟩,⟨(R Z1126 u88 88),(R Z5540 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z7297 u98 98),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,Z3194⟩,⟨⟨(R u106 Z489 106),Z4961,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1305,Z5865,Z1305,Z1305⟩,⟨Z2475,(R Z7638 u108 108),Z2475,Z2475⟩,Z3317⟩,⟨⟨Z714,Z5094,Z714,Z714⟩,⟨Z1499,(R Z6704 u116 116),Z1499,Z1499⟩,(R u113 Z2745 113),Z3665⟩,⟨⟨Z917,Z5393,Z917,Z917⟩,⟨Z1871,(R (R Z7134 u98 98) u116 116),Z1871,Z1871⟩,Z2961,Z3884⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z4822 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1186 24),(R Z5585 u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2295,(R Z7350 u116 116),Z2295,Z2295⟩,Z3222⟩,⟨⟨(R u79 Z550 79),Z4988,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1381,Z6186,Z1381,Z1381⟩,⟨(R u49 Z2524 49),(R Z7680 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3434⟩,⟨⟨(R u15 Z741 15),Z5147,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1519,Z6931,Z1519,Z1519⟩,(R u102 Z2795 102),Z3733⟩,⟨⟨(R u20 (R Z994 u4 4) 20),(R Z5418 u90 90),(R u20 (R Z994 u4 4) 20),(R u20 (R Z994 u4 4) 20)⟩,⟨(R u102 Z1970 102),Z7184,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u63 Z3024 63),Z4262⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4298,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1048,(R Z5426 u90 90),Z1048,Z1048⟩,⟨Z1977,Z7191,Z1977,Z1977⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z305 15),Z4836,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u24 Z1192 24),Z5647,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2321,(R (R Z7359 u98 98) u116 116),Z2321,Z2321⟩,Z3227⟩,⟨⟨Z569,Z4999,Z569,Z569⟩,⟨Z1394,(R Z6216 u108 108),Z1394,Z1394⟩,⟨(R u113 Z2530 113),(R (R Z7692 u98 98) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u79 Z746 79),Z5181,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1534,(R Z6977 u108 108),Z1534,Z1534⟩,Z2801,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4415 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u24 Z1080 24),Z5462,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7233 u108 108),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3095⟩,⟨⟨(R u68 Z380 68),Z4898,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1257,Z5740,Z1257,Z1257⟩,⟨(R u106 Z2375 106),Z7423,(R u106 Z2375 106),(R u106 Z2375 106)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z634 15),Z5045,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u20 Z1412 20),Z6290,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2572 113),(R (R Z7800 u104 104) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3560⟩,⟨⟨(R u15 Z767 15),Z5325,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z7038,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2871,Z3817⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1108,(R Z5509 u90 90),Z1108,Z1108⟩,⟨Z2122,(R Z7274 u104 104),Z2122,Z2122⟩,(R u127 Z3151 127)⟩,⟨⟨Z455,Z4940,Z455,Z455⟩,⟨Z1294,Z5835,Z1294,Z1294⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7573 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z690,Z5077,Z690,Z690⟩,⟨Z1470,Z6627,Z1470,Z1470⟩,(R u49 Z2705 49),Z3616⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5359,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7100 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2930 49),Z3868⟩⟩,⟨⟨⟨(R Z273 u38 38),Z4801,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1167,(R Z5572 u90 90),Z1167,Z1167⟩,⟨Z2212,(R Z7322 u98 98),Z2212,Z2212⟩,Z3200⟩,⟨⟨(R u106 Z503 106),(R Z4966 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1310,Z6038,Z1310,Z1310⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7647 u98 98) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3325⟩,⟨⟨Z719,(R Z5104 u90 90),Z719,Z719⟩,⟨Z1506,Z6901,Z1506,Z1506⟩,(R Z2776 u38 38),Z3689⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z5405,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1896 u38 38),(R Z7170 u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2989 u42 42),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4306,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1057,(R Z5430 u90 90),Z1057,Z1057⟩,⟨Z2001,Z7200,Z2001,Z2001⟩,(R u127 Z3062 127)⟩,⟨⟨(R u15 Z318 15),Z4853,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1196 24),Z5662,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2342,(R (R Z7378 u104 104) u108 108),Z2342,Z2342⟩,(R u63 Z3237 63)⟩,⟨⟨(R Z589 u4 4),Z5009,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1400,(R Z6224 u116 116),Z1400,Z1400⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z7714 u104 104),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3463⟩,⟨⟨(R u79 Z751 79),Z5187,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1542,(R Z6985 u104 104),Z1542,Z1542⟩,(R u63 Z2824 63),Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4678,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1084,Z5495,Z1084,Z1084⟩,⟨(R Z2104 u42 42),Z7237,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3110⟩,⟨⟨(R u1 Z414 1),Z4905,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,Z5750,Z1273,Z1273⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z7437 u104 104),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z648 79),Z5049,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1427,(R Z6440 u116 116),Z1427,Z1427⟩,⟨Z2594,(R (R Z7825 u104 104) u108 108),Z2594,Z2594⟩,Z3574⟩,⟨⟨(R u79 Z787 79),(R Z5329 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1606,(R Z7050 u116 116),Z1606,Z1606⟩,Z2880,Z3842⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4786,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,(R Z5529 u90 90),Z1112,Z1112⟩,⟨(R u106 Z2169 106),(R Z7280 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3163 127)⟩,⟨⟨Z471,Z4947,Z471,Z471⟩,⟨Z1298,Z5856,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7614 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z695,Z5084,Z695,Z695⟩,⟨Z1481,Z6671,Z1481,Z1481⟩,(R u49 Z2719 49),Z3632⟩,⟨⟨(R u20 Z875 20),Z5367,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z7108 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u113 Z2946 113),Z3876⟩⟩,⟨⟨⟨Z281,Z4809,Z281,Z281⟩,⟨(R Z1176 u88 88),(R Z5577 u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,(R Z7336 u104 104),Z2248,Z2248⟩,Z3211⟩,⟨⟨(R u15 Z517 15),(R Z4973 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1363,(R Z6159 u116 116),Z1363,Z1363⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z7668 u104 104) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3380⟩,⟨⟨Z723,(R Z5113 u90 90),Z723,Z723⟩,⟨Z1512,(R Z6912 u108 108),Z1512,Z1512⟩,(R u102 Z2782 102),Z3696⟩,⟨⟨(R u20 Z974 20),Z5411,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u102 Z1905 102),Z7176,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u106 Z2994 106),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1071,Z5440,Z1071,Z1071⟩,⟨(R Z2027 u104 104),(R Z7220 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3079⟩,⟨⟨(R u79 Z335 79),Z4878,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R u20 Z1200 20) 24),Z5700,(R u24 (R u20 Z1200 20) 24),(R u24 (R u20 Z1200 20) 24)⟩,⟨Z2347,(R Z7385 u116 116),Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨(R u68 Z599 68),Z5031,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1404,Z6242,Z1404,Z1404⟩,⟨(R u49 Z2544 49),(R Z7723 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3493⟩,⟨⟨Z758,(R Z5313 u90 90),Z758,Z758⟩,⟨(R Z1549 u90 90),(R (R Z6998 u98 98) u116 116),(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u127 Z2841 127),Z3764⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4736,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u24 Z1089 24),Z5500,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2109,(R Z7245 u116 116),Z2109,Z2109⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u65 Z437 65),Z4916,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1282 u90 90),Z5825,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2386 106),(R Z7465 u116 116),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),Z5053,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6551 u98 98) u108 108),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2633 113),(R Z7832 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3589⟩,⟨⟨(R u79 Z792 79),(R Z5337 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1645,(R Z7058 u98 98),Z1645,Z1645⟩,(R (R Z2909 u88 88) u104 104),Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1122,(R Z5537 u90 90),Z1122,Z1122⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z7287 u116 116),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,Z3177⟩,⟨⟨(R Z484 u42 42),Z4951,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1302,Z5860,Z1302,Z1302⟩,⟨Z2465,(R Z7630 u116 116),Z2465,Z2465⟩,(R u127 Z3299 127)⟩,⟨⟨Z708,(R Z5088 u90 90),Z708,Z708⟩,⟨Z1495,(R Z6692 u116 116),Z1495,Z1495⟩,(R u113 Z2733 113),Z3639⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5371,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 (R u99 Z1797 99) 100),Z7116,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,(R u113 Z2955 113),Z3881⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4815 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1181,(R Z5582 u90 90),Z1181,Z1181⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7343 u98 98),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3219⟩,⟨⟨(R u79 Z539 79),(R Z4977 u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1370,Z6170,Z1370,Z1370⟩,⟨(R u49 Z2518 49),(R Z7675 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3420⟩,⟨⟨(R u15 Z732 15),Z5137,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1516,(R Z6927 u108 108),Z1516,Z1516⟩,(R u102 Z2791 102),Z3716⟩,⟨⟨(R u24 (R u20 Z983 20) 24),Z5415,(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R u102 Z1958 102),(R Z7181 u104 104),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u106 Z3005 106),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4366,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5451,Z1076,Z1076⟩,⟨Z2050,Z7226,Z2050,Z2050⟩,Z3088⟩,⟨⟨Z353,Z4891,Z353,Z353⟩,⟨Z1235,Z5727,Z1235,Z1235⟩,⟨Z2358,(R Z7392 u116 116),Z2358,Z2358⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z614 u108 108),Z5035,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u20 Z1408 20),Z6270,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2548 49),(R (R Z7752 u98 98) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3524⟩,⟨⟨(R u15 Z762 15),Z5321,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7029 u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2850 127),Z3799⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u67 67) 68) u84 84),Z4749,(R (R u68 (R Z188 u67 67) 68) u84 84),(R (R u68 (R Z188 u67 67) 68) u84 84)⟩,⟨Z1093,Z5505,Z1093,Z1093⟩,⟨(R u106 Z2115 106),(R (R Z7254 u98 98) u116 116),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z447 65),Z4920,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1289,Z5829,Z1289,Z1289⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7481 u108 108),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,(R u63 Z3270 63)⟩,⟨⟨Z676,Z5073,Z676,Z676⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6563 u98 98),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,(R u20 Z2665 20),Z3596⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5346,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1655,(R Z7065 u116 116),Z1655,Z1655⟩,(R u49 Z2920 49),Z3861⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4797,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1128 u88 88),(R Z5541 u90 90),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2189,(R Z7302 u108 108),Z2189,Z2189⟩,Z3195⟩,⟨⟨(R u106 Z492 106),Z4962,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1306,Z5866,Z1306,Z1306⟩,⟨Z2476,Z7639,Z2476,Z2476⟩,Z3318⟩,⟨⟨Z715,Z5098,Z715,Z715⟩,⟨Z1500,(R Z6707 u116 116),Z1500,Z1500⟩,Z2753,Z3668⟩,⟨⟨(R u20 Z922 20),Z5394,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1885,(R (R Z7155 u104 104) u116 116),Z1885,Z1885⟩,Z2965,Z3885⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z4823 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 (R u20 Z1187 20) 24),(R Z5586 u90 90),(R u24 (R u20 Z1187 20) 24),(R u24 (R u20 Z1187 20) 24)⟩,⟨Z2300,Z7351,Z2300,Z2300⟩,Z3223⟩,⟨⟨(R u79 Z551 79),Z4989,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,Z6188,Z1389,Z1389⟩,⟨(R u113 Z2525 113),(R Z7681 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3436⟩,⟨⟨(R u79 Z742 79),Z5166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1520,Z6934,Z1520,Z1520⟩,(R u102 Z2796 102),Z3735⟩,⟨⟨Z1023,(R Z5419 u90 90),Z1023,Z1023⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z7185 u116 116),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,(R u63 Z3025 63),Z4266⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24835 ok24835)
