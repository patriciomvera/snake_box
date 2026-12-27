import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35054 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3244331) (lf 846777889042399280) (lf 155655)) (node (lf 1826967) (lf 116553870278680) (lf 1826967) (lf 1826967)) (node (lf 1035945575865442498) (lf 8265105228598277226574) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 132506789404841) (lf 1004423676470984774) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92368171745412) (lf 3539287) (lf 8560280143281303289912) (lf 92368171745412)) (node (lf 1044936279962468488) (lf 819747494782468136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361361107) (lf 122604942131212) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880275) (lf 909801896485978120) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035244966473436872712) (lf 11543085091) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 92487031319405306755432466) (lf 102266258800686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133398278219) (lf 860290894061338662) (lf 51133398278219) (lf 51133398278219)) (node (lf 17249018041) (lf 1098955282677366796) (lf 17249018041) (lf 17249018041))) (node (node (lf 1946378251) (lf 1008885487811067920) (lf 1946378251) (lf 1946378251)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 1004411580500721714) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 7231970434992514236436) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 945863679390810160) (lf 1409359877)) (node (lf 352291) (lf 8264898035527627112476) (lf 352291) (lf 352291)) (node (lf 6107521035) (lf 9150593986731289870426) (lf 6107521035) (lf 6107521035)) (node (lf 16846250187) (lf 1044950569250971730) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624270987) (lf 3514795) (lf 9003056046445689634876) (lf 13624270987)) (node (lf 1053944578930204810) (lf 131952670539816) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 64327135158293) (lf 909832137485139980) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 7231970428395444469768) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 12482723892) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 860285396771553322) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 9002857861673805905932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069845) (lf 1008885487811231760) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860077) (lf 119860592590926) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 909828286174543928) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 8560280123490093989908) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 6936804531906789441586) (lf 1006706695)) (node (lf 127005338443943) (lf 102265050841116) (lf 127005338443943) (lf 127005338443943)) (node (lf 182525104832524) (lf 105012487651336) (lf 182525104832524) (lf 182525104832524)) (node (lf 16175194343) (lf 7305541231908302716936) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 3482023) (lf 8560280157574954451026) (lf 95117487743109)) (node (lf 12684992653) (lf 9298140890235679752232) (lf 12684992653) (lf 12684992653)) (node (lf 14832803989) (lf 860280997248581652) (lf 14832803989) (lf 14832803989)) (node (lf 16712130791) (lf 9002956938666584981512) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 85771570872336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 131948912115764) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767837) (lf 122607492284464) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050813) (lf 6789149498030877360148) (lf 17249050813) (lf 17249050813))) (node (node (lf 121508719730843) (lf 837761893560287256) (lf 121508719730843) (lf 121508719730843)) (node (lf 516151) (lf 123159932829786) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 891817742196850748) (lf 1892455) (lf 1892455)) (node (lf 3326221) (lf 7231952430489609371686) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 7305757431078695960632) (lf 7305658333200028598407)) (node (lf 31338833174537) (lf 8265096193911231774748) (lf 31338833174537) (lf 31338833174537)) (node (lf 15034073232) (lf 1004418174752014344) (lf 15034073232) (lf 15034073232)) (node (lf 16175194345) (lf 7231871349203642138632) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 26941189365777) (lf 136350985551916) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 945837291984273428) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 8560036924712169029644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 9150341744470226436112) (lf 14429642899) (lf 14429642899)) (node (lf 31339638497305) (lf 131953610063926) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709890928797) (lf 122609640030256) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 990873288056373268) (lf 2105583) (lf 2105583))) (node (node (lf 270351) (lf 4832264216) (lf 270351) (lf 270351)) (node (lf 14228693186) (lf 981901273039798344) (lf 14228693186) (lf 14228693186)) (node (lf 9076870068535266164902) (lf 1004413780731969604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 7231952432688632627242) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 945857082320945200) (lf 1138821)) (node (lf 1318945) (lf 954876376337989656) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9150593980134220103758) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 1099000917913403462) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1006739467) (lf 3473755) (lf 7453367414664683094076) (lf 1006739467)) (node (lf 90068884478223274941366282) (lf 981877083783725096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605092909203) (lf 860288693293219852) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 6789203534629336137736) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715085) (lf 1597492) (lf 10805715085) (lf 10805715085)) (node (lf 133603213598867) (lf 119858445107246) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033349713947) (lf 1004410480183771174) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 7231952416195958210572) (lf 8389615707) (lf 8389615707))) (node (node (lf 85232590957988797898440714) (lf 102264245534736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 138001260109995) (lf 8265105217603160948794) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585320401457348640) (lf 1098976173398417458) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050873) (lf 8560136008302017871892) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 990900775847247920) (lf 4630683653)) (node (lf 1409192) (lf 774704902646890524) (lf 1409192) (lf 1409192)) (node (lf 120410416439435) (lf 122606687084582) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980467885) (lf 1044956066809110620) (lf 16980467885) (lf 16980467885))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 8117477227315245695044) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 963862685005971496) (lf 26941055131661) (lf 26941055131661)) (node (lf 64327135043605) (lf 945832893937762316) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028053) (lf 8117414143935113560072) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 14227767348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956382669815962) (lf 882810541734133802) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619388) (lf 8117450174931155845132) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51129237020685) (lf 9298167898639304491024) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570810909) (lf 138552290541646) (lf 68723570810909) (lf 68723570810909)) (node (lf 942187) (lf 1004418177973239864) (lf 942187) (lf 942187)) (node (lf 3482023) (lf 801731996492890150) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 9002857882564526833714) (lf 2617368583)) (node (lf 100617059360903) (lf 117658213859356) (lf 100617059360903) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 1004400582565707784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791))) (node (node (lf 774698310208405636) (lf 3195253) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 95669054717996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 122605479002132) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 6272559594774731063308) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747794) (lf 9150287701274697891856) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 1008922871206674484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 105015977410608) (lf 8389369941) (lf 8389369941)) (node (lf 16980353213) (lf 8560036929110215540756) (lf 16980353213) (lf 16980353213))) (node (node (lf 121508719763613) (lf 1008898681950502936) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564847) (lf 131956428636256) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1004413780195098684) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 7748515307749944885286) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 7305793459875714990136) (lf 13745036271621)) (node (lf 57728186064937) (lf 9150593952646429409308) (lf 57728186064937) (lf 57728186064937)) (node (lf 16107962512) (lf 1098953083654496264) (lf 16107962512) (lf 16107962512)) (node (lf 2105585) (lf 9002758780282980319240) (lf 2105585) (lf 2105585))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 7896134299634698403884) (lf 62125695688721) (lf 62125695688721)) (node (lf 9076798001593970114710) (lf 1044940126843371540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 7231889365801174908940) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 6862963493724590800912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136901614297257) (lf 963870381587365942) (lf 136901614297257) (lf 136901614297257)) (node (lf 1008927827197329564) (lf 127550328922160) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 6936777493816350752788) (lf 2056431) (lf 2056431))) (node (node (lf 86441664369572614215221262) (lf 100060390408216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1135023662652096584) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 1004423676336767044) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522845) (lf 8117414162626811232298) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3162419) (lf 882808885621522480) (lf 1204359)) (node (lf 2214797329) (lf 1135026961187029016) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 9150566961834990714964) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1004423676739420234) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033287691) (lf 3277149) (lf 9002893916859104002108) (lf 5033287691)) (node (lf 129204361732267) (lf 102265856147496) (lf 129204361732267) (lf 129204361732267)) (node (lf 8929206032956583854226) (lf 846753702135431180) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727597867093) (lf 9002812823478508863496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 589859) (lf 1543675923) (lf 1543675923)) (node (lf 133053390676114) (lf 138550143057966) (lf 133053390676114) (lf 133053390676114)) (node (lf 121510733439179) (lf 990896932522786854) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8117396131735627300876) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698127515) (lf 119856431841296) (lf 14698127515) (lf 14698127515)) (node (lf 9224227824150620029082) (lf 14362001480) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843421) (lf 1004406083345154104) (lf 1843421) (lf 1843421)) (node (lf 17249018081) (lf 8117450179329202356244) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 1044946171204288560) (lf 13221568645)) (node (lf 1368103) (lf 6862972507520915324956) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 630578720997998600) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16108044460) (lf 1099005860212703327) (lf 16108044460) (lf 16108044460))) (node (node (lf 1140957189) (lf 3309929) (lf 9002956971651933814852) (lf 1140957189)) (node (lf 12684992683) (lf 7822347321140702724136) (lf 12684992683) (lf 12684992683)) (node (lf 14295916741) (lf 1044940126306500620) (lf 14295916741) (lf 14295916741)) (node (lf 138554908754132) (lf 8117450172732132589576) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 29139004465171) (lf 79168327057424) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772796967) (lf 16107044916) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1004411579963850794) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025498824769596) (lf 8560181039900245147660) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127537679366701088780) (lf 774704900767711256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139100906021037) (lf 131955623329876) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892547) (lf 1044940129259290680) (lf 1892547) (lf 1892547)) (node (lf 3260681) (lf 891803990382477350) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 8560172053591711318066) (lf 10134560903)) (node (lf 1035927981531660455) (lf 136349911810076) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16040714439) (lf 1004406080123928584) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 7305577260705321746440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 131403384971407) (lf 1008900880973856812) (lf 131403384971407) (lf 131403384971407)) (node (lf 9003002017000365523092) (lf 1004406080929234964) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9150697582724241866934) (lf 7231790286609372577804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 756683905725431824) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1080983764853276724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105181121531399715726983196) (lf 108864469516336) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1056879) (lf 9002776801278559600660) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 94562832187416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 138554572243056) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 990895278490615868) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 9002956955159259398182) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 8560172056890246201400) (lf 40134926082057)) (node (lf 11342766217) (lf 774711499716657192) (lf 11342766217) (lf 11342766217)) (node (lf 63228026216531) (lf 1004384090159480844) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679219) (lf 7305676339897124077576) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695639569) (lf 8265123224305089069100) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711950549) (lf 1099000914557960212) (lf 16711950549) (lf 16711950549)) (node (lf 141303956283625) (lf 828739301008605196) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 8264916043329066860560) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136351858475176) (lf 9150666024534118629430) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 860288695843356722) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023647) (lf 6936804515414115024916) (lf 2023647) (lf 2023647))) (node (node (lf 1564833) (lf 589848) (lf 1564833) (lf 1564833)) (node (lf 98530627489893313900199942) (lf 1117012562409111624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 1098986074036666436) (lf 66527500509225) (lf 66527500509225)) (node (lf 3522847) (lf 8117450191423830261802) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1044938474622779440) (lf 1597587)) (node (lf 15100813469) (lf 756690502795198492) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 2056427) (lf 1098989372571549770) (lf 2056427) (lf 2056427))) (node (node (lf 10403029131) (lf 3408225) (lf 9002920938456868274236) (lf 10403029131)) (node (lf 129205167055019) (lf 116559507521576) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045651) (lf 1004410478438940684) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 7453313342881852227592) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 14228676692) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864371) (lf 9150512897748741242926) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855819) (lf 1044957720237375526) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 7305757406889440149516) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 138548129792016) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 16643981384) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843361) (lf 891817741928415288) (lf 1843361) (lf 1843361)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 3260741) (lf 1098993765584617520) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 954848888547082268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5033730061) (lf 860278797419986952) (lf 5033730061) (lf 5033730061)) (node (lf 7584211023) (lf 630578717843881992) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020136461) (lf 3375473) (lf 8117477228414757322822) (lf 3020136461)) (node (lf 11611234445) (lf 9298113868637915480104) (lf 11611234445) (lf 11611234445)) (node (lf 121510330785941) (lf 1098955282677751820) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147479) (lf 9002902895471056437256) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 6198808649475800924176) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 116553870278708) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6241869853) (lf 1044940128319766570) (lf 6241869853) (lf 6241869853)) (node (lf 16980598973) (lf 9002956940865608237068) (lf 16980598973) (lf 16980598973))) (node (node (lf 85837127663781805736230924) (lf 1008892084880637976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 138551150198956) (lf 123159664394326) (lf 138551150198956) (lf 138551150198956)) (node (lf 133056612319426) (lf 1099000916973879352) (lf 133056612319426) (lf 133056612319426)) (node (lf 3195149) (lf 1044926379994775590) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3391821) (lf 9002920932959310135346) (lf 13355835527)) (node (lf 1384489) (lf 963856087936204828) (lf 1384489) (lf 1384489)) (node (lf 15101190289) (lf 891817738707189768) (lf 15101190289) (lf 15101190289)) (node (lf 1657386792662138928) (lf 9002677715489687502856) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 5301723147) (lf 3473785) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260750) (lf 116559775957036) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430134471) (lf 891817739512496148) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 9002677717688710758412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838675991) (lf 756683907067609104) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 113261912113206) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103053766869) (lf 111057050353712) (lf 139103053766869) (lf 139103053766869)) (node (lf 974959) (lf 882786895388868628) (lf 974959) (lf 974959))) (node (node (lf 8117414155484147122316) (lf 11677319192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 981897974504865864) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 891820491177246788) (lf 16040911015) (lf 16040911015)) (node (lf 3490073) (lf 882798990016774186) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 9002902921859335503928) (lf 92918464454791)) (node (lf 12416524425) (lf 9150359772062875484200) (lf 12416524425) (lf 12416524425)) (node (lf 102158438020455122562727954) (lf 860280996711710732) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 828737101985349640) (lf 16577896691) (lf 16577896691))) (node (node (lf 26939175837705) (lf 13087408144) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466419) (lf 1080959575597154350) (lf 1466419) (lf 1466419)) (node (lf 16644751572) (lf 860285396503117862) (lf 16644751572) (lf 16644751572)) (node (lf 136905641238713) (lf 909804095509233676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598984) (lf 9664102416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 33539064487979) (lf 117660227125306) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 882810542271004722) (lf 778327) (lf 778327)) (node (lf 1827007) (lf 7748461254658811691028) (lf 1827007) (lf 1827007))) (node (node (lf 1564827) (lf 15033171992) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1135043453861691464) (lf 127008023109831) (lf 127008023109831)) (node (lf 108807751456828358694338600) (lf 1004413780866187334) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309863) (lf 846774590507466800) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155659) (lf 3326251) (lf 882806686598234160) (lf 155659)) (node (lf 1564815) (lf 123151745351704) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 9150548944137946316878) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136904835915945) (lf 1044943978019749958) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92368641532038) (lf 3359067) (lf 9003002001051137835064) (lf 92368641532038)) (node (lf 1400875) (lf 837761893560385576) (lf 1400875) (lf 1400875)) (node (lf 120410819158163) (lf 860285394758287372) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 990866690986606600) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956877) (lf 11543273516) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 11677532206) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278171) (lf 1004406082137194534) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712016057) (lf 6936777489418304241676) (lf 16712016057) (lf 16712016057))) (node (node (lf 3959660571) (lf 100065222246416) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648923) (lf 954865381221662778) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 1004413779524010034) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 7305757411287486660628) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 990899676335603760) (lf 4630585349)) (node (lf 417827) (lf 9297915703657241051164) (lf 417827) (lf 417827)) (node (lf 58829979607051) (lf 9298167939321234718810) (lf 58829979607051) (lf 58829979607051)) (node (lf 15772246187) (lf 1098993765584724050) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3539297) (lf 7748524331441874059332) (lf 11476885643)) (node (lf 1053944579064422538) (lf 136350717116456) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327672045637) (lf 909804096918732812) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028083) (lf 7305757404690416893960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 102259413696564) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191345281055680184474) (lf 860288695306485802) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 7822347307946563190800) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 123159127523406) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1004413779926663224) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 9003001981259928535060) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3227975) (lf 7231952437086679138354) (lf 1543577607)) (node (lf 100616656707719) (lf 10469572636) (lf 100616656707719) (lf 100616656707719)) (node (lf 182525104783372) (lf 74773166424072) (lf 182525104783372) (lf 182525104783372)) (node (lf 16175194319) (lf 8117197971152999383048) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 3506545) (lf 9003002015344788996178) (lf 95118293082253)) (node (lf 1433647) (lf 9298167911833444024360) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 1004396185324437524) (lf 16443416773) (lf 16443416773)) (node (lf 16712130775) (lf 8560280116893024223240) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670547) (lf 702640711539064848) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 138546787188788) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 105015708942384) (lf 8389402717) (lf 8389402717)) (node (lf 16980549853) (lf 6936723450620822208532) (lf 16980549853) (lf 16980549853))) (node (node (lf 103914654638229) (lf 11274616856) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 131956025983066) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 891816086688284732) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3457359) (lf 8117414170323392626744) (lf 1122313)) (node (lf 57728185999399) (lf 9298113862040845713436) (lf 57728185999399) (lf 57728185999399)) (node (lf 16107815056) (lf 990866691188293640) (lf 16107815056) (lf 16107815056)) (node (lf 1974511) (lf 7453232278088559411208) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688749) (lf 138550008840236) (lf 62125695688749) (lf 62125695688749)) (node (lf 16577650839) (lf 1004418175557320724) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710125199416) (lf 765688905688498188) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159239) (lf 9297915697060171284496) (lf 12282159239) (lf 12282159239)) (node (lf 66524279119913) (lf 136351656640566) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103322218653) (lf 120959097602096) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 1044916484390125588) (lf 2105567) (lf 2105567))) (node (node (lf 221207) (lf 131948911951896) (lf 221207) (lf 221207)) (node (lf 13222035588) (lf 1008922871206674504) (lf 13222035588) (lf 13222035588)) (node (lf 1908841) (lf 945863680263340100) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 8560118005998136262698) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 990893079265738800) (lf 1204357)) (node (lf 2214830105) (lf 981901273039798296) (lf 2214830105) (lf 2214830105)) (node (lf 57729259987013) (lf 8265105231896812109908) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355080093864) (lf 945866978798223434) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 2885787659) (lf 3490139) (lf 7748515319844572790844) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 1008898681950601256) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056162730178) (lf 828739303625916428) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9224480056519836713138) (lf 7231925392399170682888) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10805715081) (lf 113254932578339) (lf 10805715081) (lf 10805715081)) (node (lf 102266796662930) (lf 123156980039726) (lf 102266796662930) (lf 102266796662930)) (node (lf 104575551798932480008470554) (lf 1004411579695415334) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 7305739392490930634764) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 9664266256) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 9150566947541339553850) (lf 138001260109979) (lf 138001260109979)) (node (lf 12987084341976450695200) (lf 1098983324385181746) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050865) (lf 9002857866071852417044) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 1044943972181000240) (lf 9463472261)) (node (lf 11544100996) (lf 7822194192156302082076) (lf 11544100996) (lf 11544100996)) (node (lf 129206509461643) (lf 14965792816) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980517037) (lf 1098999268176199772) (lf 16980517037) (lf 16980517037))) (node (node (lf 1155085) (lf 3178857) (lf 8560199085085080240196) (lf 1155085)) (node (lf 33538124898317) (lf 1008898681950765096) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544308438262509879316) (lf 1004418175020449804) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135043461982863572) (lf 8560136001704948105224) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 702640708586242064) (lf 14161436819) (lf 14161436819)) (node (lf 11363716797751741530132) (lf 14362001460) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1810525) (lf 882798991828877354) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 8560172032700990390284) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 9150666003643397701648) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570745373) (lf 117661971955796) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 828753594659766310) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3424585) (lf 7305793456577180106802) (lf 2617434119)) (node (lf 127005875364007) (lf 119857237147676) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 860288693024784392) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523466) (lf 3277173) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 91277957943849737030778894) (lf 783720897994670124) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330671253) (lf 1004400583371014164) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 666609713886167052) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 9297861653864642740240) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 1135023662652096564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 107764957872176) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345000124) (lf 9002758786880050085908) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121506572181645) (lf 1134999473395925016) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 136354475212896) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 945859282216828988) (lf 7986798631) (lf 7986798631)) (node (lf 3178773) (lf 8117450189224807006246) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3195219) (lf 7453367412465659838520) (lf 22541666230281)) (node (lf 57727649128457) (lf 9298167905236374257692) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 765686706665242632) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 26941055115281) (lf 8043708252224643252268) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101255893) (lf 1044916484390510612) (lf 15101255893) (lf 15101255893)) (node (lf 16712130793) (lf 7305676342096147333132) (lf 16712130793) (lf 16712130793))) (node (node (lf 13745439023113) (lf 94567664025616) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416630952) (lf 1008906378532159542) (lf 12416630952) (lf 12416630952)) (node (lf 9298167940976811344028) (lf 134153237332016) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056415) (lf 7231925398996240449556) (lf 2056415) (lf 2056415))) (node (node (lf 1319067) (lf 1080963973643681816) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 981902372551442504) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642313) (lf 1044942878508122180) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359007) (lf 8560136020396645777450) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3227955) (lf 891816085010481200) (lf 1597575)) (node (lf 6509830169) (lf 1117015860944044056) (lf 6509830169) (lf 6509830169)) (node (lf 1477220814650114056) (lf 9298140914424935563348) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 3342685) (lf 8117459208518689669180) (lf 5033385995)) (node (lf 102815948431499) (lf 837761894499958824) (lf 102815948431499) (lf 102815948431499)) (node (lf 8929206034056095482002) (lf 1004406080392364044) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 6936804508817045258248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1812111379) (lf 589891) (lf 1812111379) (lf 1812111379)) (node (lf 1089973376620322962) (lf 1008901980485648430) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 138003542139091) (lf 990883183862710310) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599003) (lf 8560117989505461846028) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627475) (lf 123154966773776) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 14630469704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17248821469) (lf 882810542673657912) (lf 17248821469) (lf 17248821469)) (node (lf 17248952545) (lf 8560172037099036901396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 1098989367538040880) (lf 10000375941)) (node (lf 30239724199943) (lf 95667980976156) (lf 30239724199943) (lf 30239724199943)) (node (lf 1053962173196812426) (lf 1004379691844468744) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913350828) (lf 5460866824533992112136) (lf 16913350828) (lf 16913350828))) (node (node (lf 1946296333) (lf 3342697) (lf 8560280149878373056580) (lf 1946296333)) (node (lf 11611234445) (lf 7896161319033439420456) (lf 11611234445) (lf 11611234445)) (node (lf 16443416787) (lf 1044912086343999500) (lf 16443416787) (lf 16443416787)) (node (lf 138555110105300) (lf 8560172030501967134728) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 29139004497941) (lf 9663873040) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508531) (lf 16643981364) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869909) (lf 909820589593149482) (lf 6241869909) (lf 6241869909)) (node (lf 16980599029) (lf 8117477196528920117260) (lf 16980599029) (lf 16980599029))) (node (node (lf 85837127663781805736280084) (lf 10469212184) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 136353669906516) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 1044936275599810616) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 909818389160394790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 9002893911361545863218) (lf 11208302727)) (node (lf 1035923583082487942) (lf 138548935098396) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13893165199) (lf 882810539452432392) (lf 13893165199) (lf 13893165199)) (node (lf 1974385) (lf 7748299118475156291592) (lf 1974385) (lf 1974385))) (node (node (lf 1140973579) (lf 3408249) (lf 1140973579) (lf 1140973579)) (node (lf 131403384938639) (lf 100067101294636) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 882810540257738772) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748299120674179547148) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 6715371526736136437776) (lf 1677910035) (lf 1677910035)) (node (lf 1515577) (lf 1135030259721961524) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 108858027065392) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 801722100888240148) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 954857684640038936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 138555109113976) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 1044940129527726140) (lf 15638257863) (lf 15638257863)) (node (lf 3375385) (lf 8560280133385698639910) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 9002893914660080746552) (lf 79791760605864921497911300)) (node (lf 15637749927) (lf 7600833269868454576168) (lf 15637749927) (lf 15637749927)) (node (lf 102158438020456222141603906) (lf 860278797688422412) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986896947) (lf 8117333079141820743688) (lf 7986896947) (lf 7986896947))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 9298167914032467279916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354475983060) (lf 860280998456541222) (lf 136354475983060) (lf 136354475983060)) (node (lf 17249018101) (lf 846753699786522636) (lf 17249018101) (lf 17249018101))) (node (node (lf 10330320810210796666888) (lf 9150359758868735950864) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136351858475176) (lf 12482838586) (lf 136351858475176) (lf 136351858475176)) (node (lf 1826911) (lf 1004403883919212594) (lf 1826911) (lf 1826911)) (node (lf 2023615) (lf 7231952420594004721684) (lf 2023615) (lf 2023615))) (node (node (lf 1826977) (lf 13825064984) (lf 1826977) (lf 1826977)) (node (lf 98531217785703672605851654) (lf 1135026961187029064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 1098986069003329604) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162407) (lf 8560172049193664806954) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 873778601320824964) (lf 3424565) (lf 1098981670956531760) (lf 873778601320824964)) (node (lf 15100813457) (lf 92369446043676) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 9298140915524447191126) (lf 6107553867) (lf 6107553867)) (node (lf 1925323) (lf 1098989367538212938) (lf 1925323) (lf 1925323))) (node (node (lf 11476770955) (lf 3440993) (lf 8560235109484052758588) (lf 11476770955)) (node (lf 837765199746654346) (lf 117659019165736) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51132995624981) (lf 891817738975625228) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582258228) (lf 8117396129536604045320) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410684874907) (lf 1098983323579875366) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 7748479264659274694668) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698373275) (lf 927820693310603280) (lf 14698373275) (lf 14698373275)) (node (lf 33539064504349) (lf 16912449608) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 891813887665029176) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9002920916466635718676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 1044956066809086000) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 1008892084880834588) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 1004393985495842824) (lf 6241738765) (lf 6241738765)) (node (lf 7584210991) (lf 6789032397843495747592) (lf 7584210991) (lf 7584210991))) (node (node (lf 80999653353768227677749252) (lf 3408241) (lf 8560280150977884684358) (lf 80999653353768227677749252)) (node (lf 12684992653) (lf 8265123222106065813544) (lf 12684992653) (lf 12684992653)) (node (lf 134704470319253) (lf 1099000914021089292) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147447) (lf 8117477194329896861704) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 6346382602065745772560) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 117653516124212) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1098971775352168490) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050869) (lf 8560280119092047478796) (lf 17249050869) (lf 17249050869))) (node (node (lf 103914386186389) (lf 1134992876326060056) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 131955757547606) (lf 138551150198940) (lf 138551150198940)) (node (lf 7852597349) (lf 882810542942093372) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 1098969576328527910) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3457357) (lf 9003001997752602951730) (lf 11208417415)) (node (lf 31339370061863) (lf 981870486714122268) (lf 31339370061863) (lf 31339370061863)) (node (lf 16174932113) (lf 1004411577682149384) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200722992) (lf 747672308155727880) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664227982) (lf 117659287601196) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16577650899) (lf 1004411578487455764) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950943288) (lf 6272640659568023879692) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838659603) (lf 7822176171160722800656) (lf 5838659603) (lf 5838659603)) (node (lf 31339772715033) (lf 116560447045686) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510733455517) (lf 122609103093808) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138689183988937637950) (lf 891794094777827348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414157133615890572) (lf 1080959575597105176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 1008919572671742024) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 891820484734795844) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 1044928579018031146) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454789) (lf 3359063) (lf 8117477220718175928376) (lf 92918464454789)) (node (lf 15637881001) (lf 9297933724652820332584) (lf 15637881001) (lf 15637881001)) (node (lf 120410953392339) (lf 765688908842614796) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846332147) (lf 846751500763267080) (lf 16846332147) (lf 16846332147))) (node (node (lf 26940249612301) (lf 1597464) (lf 26940249612301) (lf 26940249612301)) (node (lf 32439284441139) (lf 6863008546213539004462) (lf 32439284441139) (lf 32439284441139)) (node (lf 16644833494) (lf 1004400584578973734) (lf 16644833494) (lf 16644833494)) (node (lf 16712114361) (lf 945832893065068556) (lf 16712114361) (lf 16712114361))) (node (node (lf 10330428900450345582600) (lf 927820693310439440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064422427) (lf 123157785346106) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 882803389875388466) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 8117396136133673811988) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826971) (lf 16107044888) (lf 1826971) (lf 1826971)) (node (lf 118211393151111) (lf 8043735292514105196622) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487591464) (lf 945864779774967878) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326247) (lf 882803388063301680) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 891813885987192880) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 136347495497752) (lf 1826959) (lf 1826959)) (node (lf 1035941177349128326) (lf 8265123242996786741326) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136905372803241) (lf 1098987173548294214) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92368641532036) (lf 3391835) (lf 9003056044246666379320) (lf 92368641532036)) (node (lf 58827831894059) (lf 11274715176) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361377491) (lf 801717705861644300) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 1044909887320358920) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956873) (lf 13087637548) (lf 9731956873) (lf 9731956873)) (node (lf 133603213631667) (lf 116559910174766) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978123) (lf 882810541465698342) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 9002812825677532119052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107144219) (lf 7896026197850478526480) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393267) (lf 1008908577555415098) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1004418177570586674) (lf 1843297) (lf 1843297)) (node (lf 8658034785) (lf 7453331363877431509012) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1044942872669356080) (lf 1409392645)) (node (lf 11611218053) (lf 774704901304713244) (lf 11611218053) (lf 11611218053)) (node (lf 99740291233317385788735498) (lf 9298276025712291807322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517099) (lf 1099000918718709842) (lf 16980517099) (lf 16980517099))) (node (node (lf 13624369291) (lf 3162467) (lf 8117459212916736180292) (lf 13624369291)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 1004413776973873164) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905641320661) (lf 7453331357280361742344) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (node (lf 64325255864341) (lf 589876) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 860290894329774122) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 7453367388276404027404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129505521685) (lf 8265069165716397735952) (lf 51129505521685) (lf 51129505521685)) (node (lf 33538661785629) (lf 131955220676686) (lf 33538661785629) (lf 33538661785629)) (node (lf 843843) (lf 945860937456959544) (lf 843843) (lf 843843)) (node (lf 3326211) (lf 9003056024455457079316) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3260743) (lf 8117396152626348228658) (lf 2617319431)) (node (lf 127005875314855) (lf 113260167282716) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 122604673695752) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 8559919828922833928200) (lf 16175194287) (lf 16175194287))) (node (node (lf 95118293049477) (lf 3539313) (lf 9003056058540317540434) (lf 95118293049477)) (node (lf 26941189349415) (lf 9298239969427482083368) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295802005) (lf 105013292957716) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 9003001974662858768392) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 7822122127965194256400) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1080977167783411764) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321693) (lf 101161445556272) (lf 6510321693) (lf 6510321693)) (node (lf 16980549821) (lf 7231871355800711905300) (lf 16980549821) (lf 16980549821))) (node (node (lf 121506840682645) (lf 92363808899096) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 136354072559706) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1004411581171810364) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8117414160427787976742) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 8560136028093227171896) (lf 13745036271623)) (node (lf 57727112241161) (lf 8265105201110486532124) (lf 57727112241161) (lf 57727112241161)) (node (lf 131956429406352) (lf 1004423672310235144) (lf 131956429406352) (lf 131956429406352)) (node (lf 17248952553) (lf 8117315064743311228936) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 26941189333009) (lf 1008900880974020652) (lf 26941189333009) (lf 26941189333009)) (node (lf 135804116164807) (lf 990873288258060308) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554793) (lf 6789167508031340363788) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642887) (lf 6420241635954756255760) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 138550679928886) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103053717661) (lf 120952655151152) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105535) (lf 1098959680723877908) (lf 2105535) (lf 2105535))) (node (node (lf 221199) (lf 136347495333912) (lf 221199) (lf 221199)) (node (lf 116561454579844) (lf 1080980466318344264) (lf 116561454579844) (lf 116561454579844)) (node (lf 66528037642343) (lf 1004418178778546244) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473693) (lf 7231970447087142141994) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 1044936275599491120) (lf 1597573)) (node (lf 2214830097) (lf 1008922871206674456) (lf 2214830097) (lf 2214830097)) (node (lf 40136939708425) (lf 9150548947436481200212) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549880488) (lf 1004418179181199434) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 5033271307) (lf 3539291) (lf 8117450201319434911804) (lf 5033271307)) (node (lf 102816082665643) (lf 1134999473396023336) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043744303020015894674) (lf 1004403881369075724) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007157) (lf 7305712368694143107080) (lf 2007157) (lf 2007157))) (node (node (lf 720655664502898824) (lf 13087719478) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133053390700723) (lf 131953073193006) (lf 133053390700723) (lf 133053390700723)) (node (lf 104576584825608357357961242) (lf 1004413778718703654) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 7453313345080875483148) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361547) (lf 116557896908816) (lf 10537361547) (lf 10537361547)) (node (lf 7010609527555859234970) (lf 13825065032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450695200) (lf 1099000916571226162) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050849) (lf 7305793440084505690132) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 1098987168514752560) (lf 10000343173)) (node (lf 1376388) (lf 8264916049926136627228) (lf 1376388) (lf 1376388)) (node (lf 1053962173398212802) (lf 122608834625599) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913400042) (lf 1098999263142862940) (lf 16913400042) (lf 16913400042))) (node (node (lf 1140957195) (lf 3211625) (lf 8117513256112264724548) (lf 1140957195)) (node (lf 33538393350157) (lf 1116985074618269736) (lf 33538393350157) (lf 33538393350157)) (node (lf 12544308438262509764628) (lf 990868890211549196) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 138555110105330) (lf 9002857859474782650376) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1220629) (lf 756683904919994384) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 14630469684) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6510321755) (lf 1004410480452206634) (lf 6510321755) (lf 6510321755)) (node (lf 14020102025499227422780) (lf 9002893890470824935436) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51131384569869) (lf 9298239956233342550032) (lf 51131384569869) (lf 51131384569869)) (node (lf 11658900734476825231388) (lf 119860995244116) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925351) (lf 990893079467360312) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 846767993437683750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 7453367409167124955186) (lf 4765048839)) (node (lf 127005875298439) (lf 123155772080156) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714443) (lf 1004403881100640264) (lf 16040714443) (lf 16040714443)) (node (lf 16040911023) (lf 6936642379230459625480) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 3309941) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 96218744414351) (lf 11543150636) (lf 96218744414351) (lf 96218744414351)) (node (lf 134705007206549) (lf 860288693830090772) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 6789068428839538032652) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 6346436645261274316816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1080981565829988404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 107758515421232) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 6789167512429386874900) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 94561490010136) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 138553498501216) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 1004418178241675324) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 8560172046994641551398) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3227987) (lf 7748515317645549535288) (lf 40133852274697)) (node (lf 57728185999369) (lf 6715389554328785485864) (lf 57728185999369) (lf 57728185999369)) (node (lf 50033618231379) (lf 860268902083624972) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986913395) (lf 6936741458422261956616) (lf 7986913395) (lf 7986913395))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 62125695672361) (lf 8265096202707324796972) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711868629) (lf 1098959680724000788) (lf 16711868629) (lf 16711868629)) (node (lf 136905775456441) (lf 8117333081340843999244) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 774698305577123856) (lf 18143619751945) (lf 18143619751945)) (node (lf 136351858475176) (lf 1135007169977581622) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232520860) (lf 134148203995184) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056383) (lf 8560090972305744085012) (lf 2056383) (lf 2056383))) (node (node (lf 1319063) (lf 12482723864) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 1008923970718318664) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642281) (lf 1044942872669577284) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 7305793452179133595690) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3277107) (lf 909830483788398640) (lf 1204363)) (node (lf 6509830161) (lf 1135030259721961496) (lf 6509830161) (lf 6509830161)) (node (lf 1477237857281687560) (lf 9298167936022699835476) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13355992209000575352874) (lf 1044946171204460618) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 5033517067) (lf 3318163) (lf 8560181066288524214332) (lf 5033517067)) (node (lf 129205167038635) (lf 11274879016) (lf 129205167038635) (lf 129205167038635)) (node (lf 1744981) (lf 882810539720867852) (lf 1744981) (lf 1744981)) (node (lf 66528305913909) (lf 7231952413996934955016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422724115) (lf 1597512) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286643) (lf 1116988373153153070) (lf 33538930286643) (lf 33538930286643)) (node (lf 138003542139083) (lf 1004423674323501094) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 9002839847275296391180) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111123) (lf 131951059927056) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 15033172040) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304993) (lf 882806688410271800) (lf 15101304993) (lf 15101304993)) (node (lf 1157563659344281824) (lf 9002893894868871446548) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 1155205) (lf 3178821) (lf 990907372917112880) (lf 1155205)) (node (lf 56628540203047) (lf 10469408796) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 860268901815189512) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16913399980) (lf 6124949611188743929864) (lf 16913399980) (lf 16913399980))) (node (node (lf 3020038157) (lf 3391851) (lf 9003002007648207601732) (lf 3020038157)) (node (lf 1417387) (lf 8855392010868080934952) (lf 1417387) (lf 1417387)) (node (lf 14295916693) (lf 1044957718492545036) (lf 14295916693) (lf 14295916693)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 954842291477086224) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258023) (lf 16912449588) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 1004413778987139114) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245789) (lf 8560199054298754662412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736280076) (lf 85766739034136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100905906333) (lf 138552693194836) (lf 139100905906333) (lf 139100905906333)) (node (lf 1925315) (lf 1098983324787834936) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 945847186716229670) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 8560181060790966075442) (lf 13355786375)) (node (lf 1035927981128999046) (lf 927827290380369948) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8781650092016033906830) (lf 882780300131205128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084153393) (lf 8117233999950018412552) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 3154255887) (lf 3424633) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 102266124582956) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12618104422856248672278) (lf 882786897200971796) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122665) (lf 8117234002149041668108) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1677910023) (lf 6862945479326081286160) (lf 1677910023) (lf 1677910023)) (node (lf 31339772813353) (lf 102266795671606) (lf 31339772813353) (lf 31339772813353)) (node (lf 139103322218715) (lf 122608834625584) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 828743699055116308) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 95661001654296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 954876376337989704) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 1044938474623066172) (lf 15638257831) (lf 15638257831)) (node (lf 3408153) (lf 9003056034351061729318) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869319544422404) (lf 3391829) (lf 8117459206319666413624) (lf 79791760605869319544422404)) (node (lf 101716168335497) (lf 7895981175048344272936) (lf 101716168335497) (lf 101716168335497)) (node (lf 102157552558725185994768402) (lf 747674510333100044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 8560054936911655288840) (lf 8255332403) (lf 8255332403))) (node (node (lf 26939175854093) (lf 9663963152) (lf 26939175854093) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 819750793317351470) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15034138836) (lf 1004396186532397094) (lf 15034138836) (lf 15034138836)) (node (lf 141303956283577) (lf 882782497342357516) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330428900450345598996) (lf 95667175669776) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16644513960) (lf 113262180548666) (lf 16644513960) (lf 16644513960)) (node (lf 794719) (lf 860290894866645042) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 7305739396888977145876) (lf 1958111) (lf 1958111))) (node (node (lf 1269911) (lf 14227767320) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 1117015860944044104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205487820840) (lf 1099000917779185732) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 8560181056392919564330) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 891820483057057840) (lf 1089541)) (node (lf 123156108116112) (lf 756690504137375772) (lf 123156108116112) (lf 123156108116112)) (node (lf 5302214667) (lf 9150593984532266614870) (lf 5302214667) (lf 5302214667)) (node (lf 1925291) (lf 1099000918181838922) (lf 1925291) (lf 1925291))) (node (node (lf 13624254603) (lf 3473761) (lf 8560280145480326545468) (lf 13624254603)) (node (lf 1053944579064430763) (lf 119858042454056) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 64327135158341) (lf 891789698409218060) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 8560117987306438590472) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 14631329882) (lf 10403094675) (lf 10403094675)) (node (lf 64325524299827) (lf 954863182198259764) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855771) (lf 1098969576328912934) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846250171) (lf 8117414146134136815628) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043618171440365453450) (lf 954842291477479440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 116562057658446) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1004411580903374904) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 8117513229723985657876) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3342661) (lf 1098999263142838320) (lf 1613957)) (node (lf 100617059377319) (lf 1080949679992504348) (lf 100617059377319) (lf 100617059377319)) (node (lf 6241689613) (lf 860280996443275272) (lf 6241689613) (lf 6241689613)) (node (lf 7449731119) (lf 6936606350433440595976) (lf 7449731119) (lf 7449731119))) (node (node (lf 95117487743115) (lf 3441009) (lf 9003056051943247773766) (lf 95117487743115)) (node (lf 1548461) (lf 8855419032465845207080) (lf 1548461) (lf 1548461)) (node (lf 14832804037) (lf 860278798225293332) (lf 14832804037) (lf 14832804037)) (node (lf 7986667575) (lf 8560199052099731406856) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980732527781374738436) (lf 702640710196887568) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107957927) (lf 119852807815220) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1099000916034355242) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719069) (lf 9003001976861882023948) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 774711497837576216) (lf 121506572230805) (lf 121506572230805)) (node (lf 138551150084252) (lf 136353804124246) (lf 138551150084252) (lf 138551150084252)) (node (lf 7047258181) (lf 882808887433527356) (lf 7047258181) (lf 7047258181)) (node (lf 3260685) (lf 9002812839971183280166) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 9003056040948131495986) (lf 13355901063)) (node (lf 26940786663433) (lf 1008892084880998428) (lf 26940786663433) (lf 26940786663433)) (node (lf 16175079569) (lf 909801897895477256) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323209264) (lf 6789149491433807593480) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 123156845821996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 909808494965243924) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 747674507178983436) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5838921751) (lf 8264898028930557345808) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 117659958689846) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766813) (lf 115461539381296) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 909808493555744788) (lf 2105595) (lf 2105595))) (node (node (lf 270363) (lf 1116988373152940056) (lf 270363) (lf 270363)) (node (lf 5704851525) (lf 1117005965339246664) (lf 5704851525) (lf 5704851525)) (node (lf 16577781927) (lf 1004411581708681284) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 9002812842170206535722) (lf 3244315) (lf 3244315)))) (node (node (node (lf 756683911430455428) (lf 3424599) (lf 8117513249515194957880) (lf 756683911430455428)) (node (lf 15637749897) (lf 95668786282536) (lf 15637749897) (lf 15637749897)) (node (lf 133605092925651) (lf 105012756086796) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662547) (lf 882780298319101960) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 13087506460) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225878437907) (lf 100067235512366) (lf 63225878437907) (lf 63225878437907)) (node (lf 16644833492) (lf 860288695038050342) (lf 16644833492) (lf 16644833492)) (node (lf 17249018089) (lf 990868890009862156) (lf 17249018089) (lf 17249018089))) (node (node (lf 1269787) (lf 954842291477315600) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 131953878499386) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 1004410480989077554) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 8560117993903508357140) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 16643981336) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 8265096221399022469198) (lf 127007486173319) (lf 127007486173319)) (node (lf 108807751488355205353373736) (lf 1004418178912763974) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162411) (lf 891810587452260400) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1106053) (lf 3359023) (lf 909828284765110320) (lf 1106053)) (node (lf 8191210140627507527822) (lf 138546787188760) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 9298140911126400680014) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880550) (lf 1098987168514957382) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1138699) (lf 3440987) (lf 7305793462074738245692) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 92363808997416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410953375891) (lf 1004400582834143244) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 1098953083654111240) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940489) (lf 13087653934) (lf 9731940489) (lf 9731940489)) (node (lf 133602945163411) (lf 117659421818926) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398212635) (lf 882796792805621798) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 6936804511016068513804) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 9150404794865009737744) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 1116994970222919738) (lf 103916399583387) (lf 103916399583387)) (node (lf 1585337444088922204) (lf 1044940128856637490) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8657969249) (lf 8117414150532183326740) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 1098986069003108400) (lf 4630618117)) (node (lf 11544100996) (lf 94568469331996) (lf 11544100996) (lf 11544100996)) (node (lf 129207314800843) (lf 9298276029010826690656) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175161517) (lf 1044956072647655516) (lf 16175161517) (lf 16175161517))) (node (node (lf 13624500363) (lf 3309923) (lf 9002902928456405270596) (lf 13624500363)) (node (lf 33538393350187) (lf 954855485617012776) (lf 33538393350187) (lf 33538393350187)) (node (lf 64327672045589) (lf 945860934504169484) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 7748479262460251439112) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 13825065012) (lf 64325524299797) (lf 64325524299797)) (node (lf 9224371956933029609626) (lf 1004406082405629994) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619420) (lf 7748515293456293724172) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 33537050976269) (lf 9150593946049359642640) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810925) (lf 136353267253326) (lf 68723570810925) (lf 68723570810925)) (node (lf 843811) (lf 945857083193573432) (lf 843811) (lf 843811)) (node (lf 3350935) (lf 6936741474914936373286) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 9002839868166017318962) (lf 4764803079)) (node (lf 127004935774343) (lf 116558702215196) (lf 127004935774343) (lf 127004935774343)) (node (lf 12322920488879339945998) (lf 860285394489851912) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943823) (lf 666607514862911496) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 3178869) (lf 9003056064037875679324) (lf 702640716170477700)) (node (lf 61026184060967) (lf 9298275998224501112872) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416725) (lf 81370236190740) (lf 16443416725) (lf 16443416725)) (node (lf 16577880279) (lf 9003056017858387312648) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771907383428) (lf 8264843985735028801552) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 981901273039798324) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057693) (lf 122607894986800) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 7748380189865518874644) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506840682637) (lf 954855485616750616) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564855) (lf 138553095848026) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 909830485197799484) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8560136018197622521894) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852209159) (lf 3539279) (lf 9002857885863061717048) (lf 40133852209159)) (node (lf 31339370061833) (lf 9298140883638609985564) (lf 31339370061833) (lf 31339370061833)) (node (lf 131956429406352) (lf 1044940126038065160) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974505) (lf 8560036922513145774088) (lf 1974505) (lf 1974505))) (node (node (lf 11745222795) (lf 3441021) (lf 11745222795) (lf 11745222795)) (node (lf 62125695688745) (lf 1080958476085690412) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804116164759) (lf 1004423673115541524) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130805) (lf 6936741460621285212172) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429905047) (lf 774698304234946576) (lf 14429905047) (lf 14429905047)) (node (lf 66524279021593) (lf 954863182198407222) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135030266232520916) (lf 127556167467056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056439) (lf 6789203541226405904404) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 12214255640) (lf 188431) (lf 188431)) (node (lf 116561454579844) (lf 1117009263874179144) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243913) (lf 990899676537126980) (lf 62129454243913) (lf 62129454243913)) (node (lf 3490077) (lf 7305757423382114566186) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1098979471933243440) (lf 1138823)) (node (lf 6509830173) (lf 1008926169741606936) (lf 6509830173) (lf 6509830173)) (node (lf 57729259986953) (lf 8265123246295321624660) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 990902975072010314) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3244381) (lf 8560172059089269456956) (lf 2885804043)) (node (lf 96218878664843) (lf 100066832859176) (lf 96218878664843) (lf 96218878664843)) (node (lf 8929188018558074372242) (lf 860290892316508172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 8560090965708674318344) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 13087752250) (lf 1204243) (lf 1204243)) (node (lf 133053122240658) (lf 136351119769646) (lf 133053122240658) (lf 133053122240658)) (node (lf 104576584825608357357895706) (lf 1004418176765280294) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7748461250260765179916) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550643867) (lf 117657408552976) (lf 12550643867) (lf 12550643867)) (node (lf 9224227824150620029098) (lf 14227767368) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585337444088922144) (lf 860290895269298232) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249018097) (lf 7748515297854340235284) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1122437) (lf 3326269) (lf 990902974870536240) (lf 1122437)) (node (lf 1409156) (lf 783712100559470620) (lf 1409156) (lf 1409156)) (node (lf 981897982089117834) (lf 860264503768612872) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573144236) (lf 1099005865245966440) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 1946263563) (lf 3260777) (lf 8560235113882099269700) (lf 1946263563)) (node (lf 1351112876781576204) (lf 1134999473396187176) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14832804051) (lf 1004423672578670604) (lf 14832804051) (lf 14832804051)) (node (lf 136355885498580) (lf 7748515291257270468616) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 29138736029715) (lf 774698303697911824) (lf 29138736029715) (lf 29138736029715)) (node (lf 1499191) (lf 15033172020) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 891817740988891178) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675216444) (lf 7453376395475658784780) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 85835946946058649289785356) (lf 756690501989793816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 123159530176596) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990887) (lf 1004423675531460664) (lf 1990887) (lf 1990887)) (node (lf 3227913) (lf 882796790993518630) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 8117450195821876772914) (lf 9597689991)) (node (lf 819750800968704134) (lf 131951865233436) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 13893197967) (lf 860290892048072712) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 7231790284410349322248) (lf 16040714415) (lf 16040714415))) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 131403384971431) (lf 954857684640104492) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 1004403881905946644) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 6936642381429482881036) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747780) (lf 6420223621556246741008) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653869361651826838) (lf 1008926169741606964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 122608700391472) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 6936741465019331723284) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 11543085080) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 136355548954736) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 990896933999181884) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 9002893904764476096550) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3277139) (lf 8117450199120411656248) (lf 40134926016521)) (node (lf 12416524455) (lf 94569274638376) (lf 12416524455) (lf 12416524455)) (node (lf 47834460741651) (lf 666609717040283660) (lf 47834460741651) (lf 47834460741651)) (node (lf 7852679251) (lf 7231889363602151653384) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 62125695672337) (lf 8265105209906579554348) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950551) (lf 1098983322371915796) (lf 16711950551) (lf 16711950551)) (node (lf 16712130745) (lf 8560054939110678544396) (lf 16712130745) (lf 16712130745))) (node (node (lf 31337759285257) (lf 7822194185559232315408) (lf 31337759285257) (lf 31337759285257)) (node (lf 16644513974) (lf 8265123229802647207990) (lf 16644513974) (lf 16644513974)) (node (lf 1135028616763703452) (lf 134155384815664) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2023663) (lf 9002812830075578630164) (lf 2023663) (lf 2023663))) (node (node (lf 1319055) (lf 102259413696536) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768226848834) (lf 1008926169741606984) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 1044957722250641476) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490079) (lf 7453367404769078444074) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 990895278289027120) (lf 1597579)) (node (lf 10805813393) (lf 1117024657037197336) (lf 10805813393) (lf 10805813393)) (node (lf 1477237857281671176) (lf 9150666041026793046100) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1958123) (lf 1044957722653294666) (lf 1958123) (lf 1958123))) (node (node (lf 9597722763) (lf 3375457) (lf 8117477222917199183932) (lf 9597722763)) (node (lf 102816082649227) (lf 113260972589096) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995625029) (lf 882782499154460684) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 7305739390291907379208) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570207763) (lf 13826023502) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579221) (lf 1135002771931070510) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 1044940128051331110) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550627467) (lf 136349106503696) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 16107044936) (lf 1548349) (lf 1548349)) (node (lf 2105569) (lf 1004410481391730744) (lf 2105569) (lf 2105569)) (node (lf 3162371) (lf 8560181044298291658772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1044950569250865200) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 85766739230748) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 6241738821) (lf 1004384089891045384) (lf 6241738821) (lf 6241738821)) (node (lf 1957999) (lf 6272523563778688778248) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 3285391) (lf 9003056050843736145988) (lf 1946263557)) (node (lf 12684992683) (lf 9150539916047970631720) (lf 12684992683) (lf 12684992683)) (node (lf 134705007206611) (lf 1098983321835044876) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147495) (lf 8117459179931387346952) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 1116971880478343184) (lf 29138736029701) (lf 29138736029701)) (node (lf 93696104730989123407855654) (lf 113254932742196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369947) (lf 945849386612178986) (lf 8389369947) (lf 8389369947)) (node (lf 16980599005) (lf 8117513225325939146764) (lf 16980599005) (lf 16980599005))) (node (node (lf 85837127663780156267462668) (lf 981870486713761816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916332482716) (lf 119861129461846) (lf 103916332482716) (lf 103916332482716)) (node (lf 1990851) (lf 1098979471933562936) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 990883183661023270) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208351879) (lf 3342667) (lf 9002902918560800620594) (lf 11208351879)) (node (lf 1035927981531652230) (lf 954848888547246108) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16175079631) (lf 1004410478170505224) (lf 16175079631) (lf 16175079631)) (node (lf 1657395039200723048) (lf 8559955857719852957704) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3449251) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 11543314476) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248573974) (lf 1004410478975811604) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 8559955859918876213260) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 92368640737296) (lf 3691192343) (lf 3691192343)) (node (lf 31339772813337) (lf 12214403126) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709890977949) (lf 111063492804656) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 846758097833033748) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 819750793317302296) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 963883575726948424) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 1099000917242314812) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 828755793683021866) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 8560181064089500958776) (lf 79791760605869320014209028)) (node (lf 128104447402121) (lf 8264916056523206393896) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 1004393985764278284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 801715503818473480) (lf 7718199347) (lf 7718199347))) (node (node (lf 26939175854089) (lf 9664225296) (lf 26939175854089) (lf 26939175854089)) (node (lf 11216124826914660876304) (lf 11677368366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 136354475983060) (lf 105014500917286) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114409) (lf 891789696731316236) (lf 16712114409) (lf 16712114409))) (node (node (lf 10330428896601853558792) (lf 819734300642934800) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 1004406082942500914) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 7453313349478921994260) (lf 1958079) (lf 1958079))) (node (node (lf 1269903) (lf 14362001432) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 1135030259721961544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807456308923179341512744) (lf 909835982755938374) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227943) (lf 828760191729549360) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 872488965) (lf 3359031) (lf 909834881834975280) (lf 872488965)) (node (lf 319523) (lf 8043537106642709839900) (lf 319523) (lf 319523)) (node (lf 7181393995) (lf 9298167937122211463254) (lf 7181393995) (lf 7181393995)) (node (lf 16040943819) (lf 990907373118521426) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3490145) (lf 9003002003250161090620) (lf 11476787339)) (node (lf 1053937981860438154) (lf 123156577386536) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 46734814781461) (lf 1004411577950584844) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 9002839845076273135624) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 15033983072) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 1080963973643681844) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407790235) (lf 1099000915765919782) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 8560136003903971360780) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286173) (lf 963849490866438160) (lf 1286173) (lf 1286173)) (node (lf 33539064438813) (lf 117661569302606) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 909832140437930040) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 9002956945263654748180) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1099005860212703280) (lf 1105927)) (node (lf 96218610196615) (lf 100066027552796) (lf 96218610196615) (lf 96218610196615)) (node (lf 182525104832580) (lf 1004396184519131144) (lf 182525104832580) (lf 182525104832580)) (node (lf 16175194347) (lf 7231754255613330292744) (lf 16175194347) (lf 16175194347))) (node (node (lf 86321394720901) (lf 3457393) (lf 8560280153176907939914) (lf 86321394720901)) (node (lf 1417357) (lf 9150566937645734903848) (lf 1417357) (lf 1417357)) (node (lf 16443482325) (lf 1004393986301149204) (lf 16443482325) (lf 16443482325)) (node (lf 16712130803) (lf 8117513223126915891208) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 6862891436130552741904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 123151745351732) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057749) (lf 105015306240048) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050845) (lf 747678905225494548) (lf 17249050845) (lf 17249050845))) (node (node (lf 103914386186381) (lf 92362466721816) (lf 103914386186381) (lf 103914386186381)) (node (lf 516155) (lf 138552827412566) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 1004410481660166204) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 6936804525309719674918) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3408207) (lf 7231970454783723536440) (lf 13356032135)) (node (lf 57727649128487) (lf 1134992876326420508) (lf 57727649128487) (lf 57727649128487)) (node (lf 16107962574) (lf 1004413776705437704) (lf 16107962574) (lf 16107962574)) (node (lf 1657395039200673840) (lf 6936723444023752441864) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 26941189365801) (lf 131952938975276) (lf 26941189365801) (lf 26941189365801)) (node (lf 16577650887) (lf 1004413777510744084) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 6936723446222775697420) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159251) (lf 8855193839290336739344) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136281) (lf 123157516910646) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103322218709) (lf 115455096930352) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 945837291111579668) (lf 2105591) (lf 2105591))) (node (node (lf 270359) (lf 426008) (lf 270359) (lf 270359)) (node (lf 97926681115941660810297348) (lf 963886874261880904) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 909834883244310596) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 6936804527508742930474) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79174032212100) (lf 3490135) (lf 9002956965054864048184) (lf 79174032212100)) (node (lf 128105521160329) (lf 7600842277067709333544) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211795902611) (lf 76972189679628) (lf 118211795902611) (lf 118211795902611)) (node (lf 16443662515) (lf 891787497708060680) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035244966473436872716) (lf 13087604776) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 92487031301390908245950482) (lf 9150404811357684154414) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1794139) (lf 1004403883113906214) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 1044912086343614476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378259) (lf 981863889644191760) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550600218) (lf 136351925076026) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 891817741525762098) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 16912449560) (lf 1564823) (lf 1564823)) (node (lf 127008023044231) (lf 9150539936938691559502) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803303) (lf 990900776048754758) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195179) (lf 1098976173398310960) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p35054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a248a1512d87ae44b2893c3bf224d44ce1eb913291bf0f3446f512b8afe44aa0a7c3c9029d43ee1e290faa1c3157487050f1807643c216bc3c905ad0b761e482dc88ab160c22a45218afe14821f0c3d307c110d61eb8434885f0f5c217442d87ae10b21a5c3c706950d3e1e3834e86a30f1c1a8448b87b2122a1cac3c507290e3e1e2838e871b0f141c6449387b2124a246c3d90919101e1ea840689d316042744349878e0d221a6c3c7069910161ea840488030f54200440387aa100a218c3d7086110ce1eb843289230f6424845298afe14a2292c57f0a49148e2bf85228a4f15fc29350d587ae4352204c3d50811467e1ec919ea2270f1c8894037806e0f8a8f6c03b099d47ae0ba91e991361f5e46b87d6a3cf04840a651e580520f7a8f1c5af0d5921fe41188a110fd208646b8820a3c3063c0e851df849e4776003822c9f9f1a741ef883b11993d167a28fcea3b7130404251d98f9e23328ebc5dd0baa1c128eac6250b71474e0cc81488813017c2ef8408a3a303ac073801aa39f44dc8da43df87960f7a8e6c00d0455472e7b09017034e3bf28e4c2eb05da26527e4c7130aba1d2a7a3c9f116ae0d6c54a448f87b2123a7a2cf451e8e12a47e44f45894212747a251c78792038c0a751c5805e08aa8e1c4a12159470625484a1215d46fe10788a303661fa641987e8a37b061c386846d0a1946ee38a838e8b1f15d42c743e580620f928dcc5d50c1518fe320863f0b7146de44d88d591ae23528dac575041e15042c551b3a366270c1af8a8ea3670d9c1ae89e6a363030c0ec4e559d5639140d38e569c8746c472181ab035a38ca721ce55034e390a8d8ce4d1c7a06a475450c39f4642d424f90c2a34f0f2c014813f22be0f7a247c689091d465e8d389fc9fa3465c5284fcf9e963f4424f8fcea35f33c4712849f1be946b68138f65093e40e2247c12b091d46ae1eb86230b71465e8cb8ae0a35300d415f822a87230f141c8407d805e014c03e48039062200a8d3caa306b62d8a8d2c1210921468e2c0857d09ed46860298254a33f15fc2c0848aa33b17742ec877aa3370a341c742ff84460bfa8ccc2e9161d465e1cf8b7ea32b0f64090848ea3271c541c8519187b2123a8c7c5c7008e17e403a918d91621ece44a87b28f4f00b4040467387aa174c20245cb8baa094219ac5cb0ce60cd42d5823b0f4e22a21c9c3c50725462e1e28715072546260c781d6a30f188c05382a0a30b158c23451838efa1a4c39542db87920b6a8c0c5bd0bf145fe110808b050d45f616b917b8c9a19242dc51798442022c1455177882216f41ef5175a1b245d458d835f166545d686c89dea2e700e40a34ee184d6097477051718efe1caa8b7cfaf04ca40928b6c221012a0a2a8b5c2bb22cd20ee44a883aa2d300f411647cf912a1f3a113c035044d459e01a822ea2cb1bec1ba51638e8a1ab28b0c747097e1aca8afc83d0fa320c43e8515d807a08aa75fcebf1d8a1274758515b8b5a16bc39050df8bbe437a8acc13b0365455e2ea80cea2ab18ec3d448bb91c6239445d51538aea1e1c2c6515190221f2a8a7c0cf0f121dea37fc3d50b06160420446ed8dda1bfc3bd514d812a0a228a5c28f052210ca408c8dd1021452601c822ca28f0b9c4ba51458b721a8c31651438256124a19cc3c1067145063d68836a27f006c8718307069944f604e842ea2771604872801b0316081a403c8ef100d44e62ba858d036244de44c913591ca1f82067c7110e1e16e2065c0cb0012033a899c09d086144c6310842d0e2e16e2897c1850a1d44b604e8432a2571c5c2408524a253186c318489f9142227a893c70d030e0df2892c3c50e3a18fc3bd51238afe0f1438f877aa2431aa43a5511f8d1204ac18741db8cf216e436086ae83b307640f581daa23b0c7c25481150281237e2e6804d07e91eb646f87aca2371c543bd511990f623bc3e951178f3220d288ac7490c691e863d088cb0d3d444e36781670699444633286610ef5443e343871f06214436250811702811f3610781e90b161fac47788968de322dc3e646e58dca1bc43bd510b82b21ae40bc86e122131f6445088daa20f131c042510583de07b416d876f069d053e32282da82931c4c2924085829e002c0a44083810a001c04151038c0e440637586fd0ef543f61eb90fca1ff43e40a350fd8c46029c21850fb8e3a0e3a87cc11d0236081a456c81111ba231a3f9c8ad0fe50b661e482d88ff7160c32784548f4f1e9c3fd484f8ff2211e44a8846907f237442747998f3220fa87bc83f115b2374455485b9182216a267c3d3099d1ff646e87fc90df1e84437479d8f3a22b240ac7a1102921063ce88408feb237c3fa50f5857a3bca267c4cf07c90b561e482d4a1e71fd446f87fea1e31314877c3d307c943b646e87f287c70f4c1f14813902620064678800a1d717242fc50e9824212d40a650e7913a1f1e46087c6a1cb05840b2801aa1c7058c0af801aa1c31c4c0c88524a1bf017c12a47a9913a1ea445f865aa1bb047c18750db80f201ec00d50d9a1b20d941ac89e6a1b32d8c1ab89fca1af19fc187507b83da07d40eb506ba0d641bc21c907aa0d710ec21e906aa1ab06340c88432a1a71d8c3b083d507ae1152868c1ef03ee075a867c33d06dd43362d7830504ad432e49288f905d2241a864c05700b6081a1f3c03707cd) (ReplayFast.packedGroup 6 0x4b5635c86dca59f055c96741258252049410352d388f613ea533c5430a8a14b453352d189ba1342531c5430a8a14f453152cf8f0a48d61099234a59b001c00780cca5970f140c78206a593063c1c9526380da498a930d0cd24c14a460ae9290a58f026c962c61d053d49761d9925ca587063c8c952c18cfe1aba95fc5630432462295ec1850a6a456295dd0e701fd499e0c79266916f193c8d980ef05b622dc11f82412573101c22a40f783060efc10680f7035e03d407c92b78fba1f5c0b840f78fc61f7c3eb87a501ee05c295ac04504754ace23192938c9e4a4a958d1b308c54abe0fe8350a55b01b40bc52ab8266082c0d948238fb2208a534c5430a9e29a2954c02d00fd4a9e0af8348a54b111c951c86311394a861d79188a53f0bec893529d823e0c2a94dd1f30e5745f43954b1981ae035458c5299892613428c7c781231d4a5e8e882daa52b0f641eb8522a52703bc16d52918d7a0ce2947c011028d4a3634b813b1f4548ee91d8860a5171f8443348eb83061c2c47581b4a5131f5c3ee458d8a8e1632943c28f05b14a0e11e82d705aa1dbc9415285847a0b6c941c1fd069d48a614691b381de46ca098c13124514a0603182310bc60a0293fd0f9029549f638e82950725492e1e2924aa4f745f48f9525980ba13842ed8406a36b083c09a9259236949e60c8855703ad49de08f814aa4eb16cc357526d852649b2939c02f045d49c64428898a4df1da490d526d8606006a935c27105a949a60c5818d21b5499e146918aa4cb062c0c6801aa4c7055c0bc5261868a0c3a92fc88510bd49760c7918aa4b7163c92cd1e902f5495e263814aa4ab048425a814aa4a73bf477a84371df14946363877aa49f106c926c63d088d492e38c839124931a0c3bd5241807208ba817c18f2481407e817843d0876407a817d023087240ba923c71d072545563c391550b1d4916146875d0ec20e4c0fb921aa487052488f9192a4830a3490d923f8ed20e4a1bfc1830e160dfa91ec61d053948ee43e84d6820301b408052398e5a23a444f8586a46f085403692358b1e47a40bc5233869e45d2918c70d0836143a917d0e3069d48b606e8448a4571c7c294522982fe06ca913c0c1017a006a912c6bd2447057426b522180160c3a90fc71903260c241ca521d81c6486e14682d8a40f1dfc2a781850e12106c39692070a1d486644187dea42f066c29348eb8e5a1fa63f488eaa42b1c2c39652138f02150c8c752118baa094a907c1910a4d483631c8446a417177c20352098e12143a903c84d11d147de8fb865a8ea3066c38f85268cbf0dfc14182d88cb3197c3a88658a40b038c16c520383523d8a900c0e3237947fe3898526a3fb18e41f58448a3f71e5c41a42af81720aba8fcc02f045947de8fa858e882b0fac20a51f5913e230a3e4c7c9020146f632282d8a367193c16c42278576089a8cdc86f1071465e384850ca31f47cc396917d914e22628bbc00b2321453641d87eaa297200c3f65147809e0144103513f83d21d6a3e4c7c9118944e62df8fcea2631c2445a512f81ae0402890c7810a8e47ca88ec49d1eb120ae41587810a8e227c8f951058c8a0b5a479c12b0d120c42478c00700220532477c3c7227d1f362ba87cc866b087c19a48ed879245f2472c40f231d238e10791388b171e142c548dd8aee46f246bc02322ed233e1e4919a919746cc8cb48c185e2451a45fc613229922de1eb914a916b15dc89748a183e2441244ac3d72261222e014911c90671e24890428b84420a2a144c221051110961e7842487df0f341f743f5879a0fd219dc3c1067508ee10f823a846f087c11b4239843e08e2164c3c305910cde1e0833685970f0c165428784420a1a180c223060111de1e8847687e30f341f843f3879a0fca1fbc3cd07ed11ce1e8847288eb0f4423a450b8aee142a287c5770a1d111e2bd84468fc320cc3f0482d906620b2412c83310491f6e41987da8f9320cc3e441e9914207a243cc8a110f11f9e45087e690cb2284432484d9142222a418c8a110991f6645087d8800b20c4002482f906220ba407c831101d1f0641887c08f6b20c43da48179062205a3d1c8950f451efe44a87be9153230445f48639182218a402c8c1100921de46b88769037235c40d487d91ae21f2425c8d7109518564728614914f2394471488591ca221243ac8e510e9216647288588fdf23bc3f747a591de1e92441c8ef110521ee477887a90bb23bc42e482791de209a40fc8ef103d229645b88ca912322dc4484189919e0622447c8cf111d214e46788529017233c40547bb919e1eea2d5c8dd0b551e5e46e879690d32374434475b91e61d6a3f8c8f10eb51fbe476875a8c2b22d430a45ab914a16aa3f6c8a90b551fae45385aa83d31fbc0f447e18fe207a23eec7ed03d11e963f581e883131f740c440058f4a00123d1c7a300091e7e3cf80048f371e6c00247978f2e00122c6c20f0aea163444c88e50fc2060c0d988e30e161cac44b88ef104e0c7c1bec3bf06f90dfe1df837e8a1b15dc28644d58af2135226bc57909ad11262bd844888f30f4423c51f38aea162a2c3c5750b0d16262ba8588a3a715fc8e951f184e247128ddc3c523750f961e983e4829315fc0a4407d84e201f21f3c3d307cd464e1e29192a34b0f648d251ef842a454a8b6c61322d944f61eb913ca287)) (q (ReplayFast.packedGroup 6 0x96471785f90dae4ce214dc7fd05150a16991930311660a146c3826f12d20a6c11747bf86be2b4a14dc02326464c0c4598d8704de096414d83c70792001c01c803504ae170461a8e050da6460445887bf18b2326c05980b501f2330499f8d50993731b499f8c9a98b301cc03b804702de336261acd991a863224023934a92d34c0c625822f2606310414d8c3d007200d461a8c2f267a0aa46238317159922ce205841118b10a16142801d045d0a163da88b305364c0c9918d8704b209bc14289691b32171c2fb86530c6a18c43a1861b1b5610dc6cf49698f6a22cc4b44e05878e45d24b4c3c712d233a6369917492d3361c12c83c7079246042e0896584ae1a3e003822e850b1ed441e83df0eca1dcc382916711660f2c1e2820303e20f240868ce91b6a312c6cc8d231a8632242e3930b04420aa407c868f12d2259414287ec99d3080c0f8810d19d210e470c8e0518b234bc6a886d7055203e44b94e198b8e4c2c2fb86d70ca644a470c4ce9993632dc36b930a927f24fc9b38d39260633a2701c5ad0c6533a66c39325045e359c633820303e200e401a8ce9196204340b782a901f224ba6c3c3c70792093c003822a927f38bc6f593671a7208849918e032606319c206804700460f2c10181f1054a0af415f8dd31962359c086808b01f224fc03987ab0f5e1ed43cb87bb107a043c05d83df033e069c24a8ce90072053249fccb12606319c07c8dd3078a07c40fc825904ce4cac6d88d87265e0de467481d1034e24fa14dc3c5078e0f2414e9309053538be9b193651c5e34e49b3c2b50b394d961e383c904de477a717d3631bd616fc71793231c064c0c633840d078a36c499e8d872692374c15e9310a6c74c0c99183c7079216f42dd8dd918a6103c8ef9339a60609bc6c98d4b26c64d942ce8d291a96080c0f88cf3045e4ce464a810d00720aa44b3831719a54d9615e82b51b7634a499c9349862a4d229b1d30318a64d8c07c82bf19294c0e1389302a6c7352c8f88c5301f24d866798c94a6bf16b4316535d8d564d6e2d9862ca6b3056496a9357a21205d29aac2e916094d4e32985f6a6a3186c899530da61a2a029a7c04700e94d3636b8b32a69703e40395349878a0de459153478b661ab23dbc0f90f2e1edc05d53458cfa4d0e09084bb232133066368cc1198a03e404580baa683001c008814aa6570f141e383c9049e0944008932aa67f011c0b78074a67b0f141e383c926770c3418585af0022095a99cc3c5078e37c498c8d78a66f041c99ac59108d14cce31180a705454cc600383e2a65f09bc8a4532d8b5a10c2995c5af06254ca601e83e2a64b09bc6d85323878e0f2498ac5df00be095a984c5ad001e095a896c61b225948f600780c6899700ec26590ee87df171c1f7517980aa101a68dc59109e9345e26483e09a0b19f43554d0189920f9a67ec3c5078e33e60958689062532f630d862c98e7130461cc59109f916761e283c92479133e1e283c7261216746808cf318e6007c01380251872341465e8279253a33f467c8319099e346a680c3c5078e2c846808d17253a33e268bc59d003a08bc15a82bd262916762ce8d01878a345c68082bd077134066798c73197a07c40fc8d0103a2069c51a83c5078e4c8a68bccbd078a0f1c68b8d0122f24c8e193831b1a3633e498cc67f061945e66798c73197a345c68081a703e207e40e88a349a2f33cc1e281f103f20af43a4931899e70afc8b3459d807208bc2ce8d1b078e0f1494e8cf9056a33cc15e8d011a230c7467bc379164116762ce8039045e0a941e383c5253a33e498482b5057a0afc6798d0119ee31cc1bc808b2646344426687430f72067c05d80f9187209e467e831516411ee62c885708b3b00e411782a5078e0f1494e8cf90f6e1ee43fe879d264a340415a82bf19e631cc1bc91790b3a16843078039045e0afc639930904b24c8c68884cd0e861acc31686d30ca618142fa8d16a64f00540a55325878a45ac639932707761d1c9925327a2d631cc0e693259a224c8e21e91ed1a094c8637d836ea63f1d0c359531d8cfa4c6e3a186b0a633074c1db53178da60dba989c40f0b8e011c1fa530b8816171c8c044cf805a133a984d30b078e4c2498953159a020de46795313a6160f1c68d9149197a2c6c983831f19f14c269848b1a806300c41f153118e8a0ee2985c3c706d64c2a43fc87f09ad4c2e985930d19f94c3e33e91a4a61b2a141ad89dea6174c1c67c83c72612346c18c836b19f94c269838cf9078e452465e831719fa1bec1b65307878a0f1c1859305801608b2981c3c70792014c1275301877e1c2c3f752ff964a0e745b952fd8b5e1014244c48909d149263439248a5f7164423052878036474494352f985b20b6c14882410b711b6635c86d8a5ef1874316524d81ba493297ac6b902b2135a952c21501ae4a942c752f383361c7c292529b8f024a6a978c21300da496a977c0df01c2006a976c0af030206d2975c1830e160df2974c3b123154b9e3668350a5cb08542c7433b8d7a057419d52e382b21ae426a4829904220a2815d02b081a40928bed17d0e6123ae1d188ea9147226c44e88d51152228c37052e18e16463a451c7590cad20962c792df104a228a967c35f259d4b7e1af81570d760cea96ec5eb158d4b6e0b384e8937714bc4dd52d98e12463a96bc21302f1) (q (ReplayFast.packedGroup 6 0xdba50ac57d0b0213ea508d1d90d3d26de4db8a15141e151c5084a158a6214ec50a5399840a07cc0188037021947d68fa865ca72b4cc42015163858a08e2457c8a5115d31de65a93990b7a458c64993af276231c401493b707be20d441e883721da1f443ce93950da6468c9dc93bd197612fc65781ab02820c6c1908c87191a0dd41b790cf18ed4ef636986d7191a0dd41b7826f18ef09e41978c7726ca30ca9dcc5810afe043c08b81151956321c3448492a76332d49de93b122c615f40f981fb0afe02140eb87430acd4ec69de93b1195632d49d793990b7a15f42c08cbb277212741ef88370f3a4e549dfc6d309ed4ec62c0857f27614ef665a916319264e642de81f303f6125426084c7096a32bc0eb8cbb19561c9433793b907be20e4452869f063a321c9ddc11f22e54ee610087630ee2008c61991f904f209c4646870524654ede24a84a9093e32ec65593b58cfa467a9d9c1d10ad14ec6090848ca75f0964640826b23f230ca9d2c3d92285458e8b193a184b24e4e15e8228a2c74e949cc85bd27424e7c41a883d106e4e4c87688110fa21ed43ce8caf272a4e9c6389163191a0af4114827904de32046198c770b9201148a0c5f7228201ca8b1c6d30dae32ec3a291630d6619ac33e867f092a32ac6438117062e0bfc1af813ea75b15f42c093ab8da613ea9d4cc9f081231da9d3c4c127354e960148c7127470af492053a1a73e4e4c657939b092a13041ef802918e14e7e2bf8583273b186c216539b8afa15fc3a48566a73316042c18411081630cc64f939780aa100a9cac5bd0b02160c9858c9f081231dc2e485f90822100c02a8c32a72710dc21e8ca4a7231e04398538f8e3e066c1c9538d874627b2929c2c10195407e80f92529ebb3b2c7ae84391eb119d633a870b0601482e2a186dd236e47ca4ddc05f2415162e2ba853f0d22162c4dcd1b70db926de4db89bb1371446e3c5911aa2a34544180538b809a08e29c4c6670c594e1e3a49380a70b0c9c0d3910ca7071c4c29053818c3a0adc319537f8c3a18c29bec5af04a94dee30d8430a6f3188c21953778b22117a9bac341061d4dce2b381910ae14dc62b3857126df0644294536d89fa1b0c27a536b8b8e103c02383f2a6d30cf412a53658b924ad29b1c45908094d863fa879aa6970cf418753498d9e4b6a9a1c00f08614afe1d992bea6730a4c0cb838ca65708e417a880b0fed4c96180888b07461a7a991c6670c694c461e29310a633005406453098df64582981c1190cee11e2001c00306014bee30d8632a2830ba411c4fd18df61aba717c21f011e01240024e058a0211e26c3c44b25f532de3cb87ca994f096c6c34c6d82de3812617cd9f196e4d841e58d9919fa0a149b38cf3194e31e424e8c6d19124c1c12c827904f630bc6588c7d008a235c2e482c5106a43b411c4c6d98da0c949b38c79050a0f2463e82c515ed386636b8fd09c0b10448d34dd9850a0f246ec4cb799e632da6ecc2a71afd370600780c89b57002c00a80c69b4b1d243194373878e1c0c1b94d9f878a0f1c98c4d99878a0f1c94e4d87858a0bca6bfc2c51591354636b869c99d3102c6a84cc180e646342fb4ca185c22c3264dc5c70bed316617489d8899f19f48c84285899e0f1c1e4828504e6172a625c6672251311e5ab835f173130d68a083de927f13040a548b380460f7c8a08072883b1644333846885fb199c3034285a652133c99183c707924c0c717893f050a0a9420e8c9b04b209bc6c98c4b1b324cf41e588b30b8e011c6b88223186a1e641fa84d305fa183c2d685b30b56095c3388677002236d46d284b323210bf69918d991896011c3cc83f509a6088c6c9802307960f1c1e48c591b6a0bf4043800f0f2e095c08c85af1b4a4d0c08a8ccc85fb36643cc83f3088a1ff411183c507920a8c62384311a4616ac6cf809522da0bf43cb4c59a646366462580470f320fd41118d9300460f2c3388c59199a16ac62384d30446312c9918d99008e364c01183cb078e0f24043800f002a095c2d787970232369425a9190986b008c3d582bf1869316633882230796045425483df106a1e642d58797010e311e1e283c90546366469183f30c2611142188d9e92d3211c3f5441d878e0f2420e91de91eb09b4011883d106e1ed43ce807506be460220ed323260624fc4b488b3050a4cf420e8c47056a0af461e9349189d1076142933d26464c0c49f8969116610746bf82b5057a34bc9a48dc0883b0a1499e8259260624fc4b48c591c5e080c0f88ca11a7e0afc0868c83083a03e447a4ca192d238bc981893f04b20a1462c8223057e10760119323116632841ef8cc1083932862e383c7106e1e746c3441d878e125467480470b8e008c1e583c707924c2c47288ab02de1e6463683f302961114087801500221e5c12b841d0b5a10c46504cc18b8e4c8c45983c71982361e67491809983011c01183cb115622c43d9883b269e01cc1ef816f01f202b424a8cc50f2e043c0a54969850a24fc98193231bb2314c023840f04da326c4b48d4b267a22c46bc87b31982325466cc01f2695330615d82b31b764d246944c9b878e0f248ef4c59878e0f240038225049d0a1649f8e2f26064c8c6c3825904de0a146c98dd918a6011c207896911621ecc117801d007201d40b78cd292d34c8c6ec930318a6103c2e3826f1b26) (ReplayFast.packedGroup 6 0x20e443487d10f6a229404493b11bfa010408b8477027a11e40cf8185008617a434c87230a7615b49f440418b92171c03b93ed066e0c7c04493b11bfa1f3c9f884110046166c25483df106a21a42d1812f08f205b42e385c90f9e4fc403b93ed066e0c9c254812f008230a40b585730b8a168c20880230b360f7c41a8869063e02249d88dfd08ee135c44087e10a124e7c9fb40898b02160c41640418822008c2cd83df106a171c2e485a50b4e01043cb808f01a6024404488b327ee4ea412c93c1044e349a03bc0d90b8e17243e793f10822008c61485c50b36168c2d285a70b0215cc2c1940727e601dc24a84bf09660f7c9f48dfd106a045c434847708f2140428193f7278228240b6816b09ae22043f080410f2e023c67a4a098b92171c03b84b31bfa12fc9f485a3092a0364a0393f3022e1f3c9f884110046166c1ef883510d211e42818477107a1ed43e886fb185217142be8573027a14c402185e9142501de9e980d8808701dc03a820d008601049ed84d681b3178ca0285c70b92367454493ed0f9e4fc420880230b36168c0b780d9092a12fc25983df27d237f441a883d022e21a43e884790a7204f206cc16f0b8e172454493ed04da1f3c9f88411004630a42cd85a50b4e15f42bf8583276a468c6fe86d3093e045c1ef8a0d1412282c41a883d106e03643e887b50f3a04f403a85fd030a14c402187870f991f3e2e385c90f9e367454493ed185b130c1f04a89866e178c19294048f9f1704a0985c70b922a0219bc5c90b8e1f3c19b93f10b82504c540cd0b04de45a219bc5c70b92504419b84950952127c9f693b51bf90cde3e785c70b920cdc9f687f18df6285219bc5c70b921f3c2e085810b060cdc20884011876342c13c85c3805e4fba19bd4110052171c2e487cf0b8a170c2cd85a30b8216042c18fcf0daa17a419b84011a150cde01483df1072229434f8fcf06a630a42c085730b0610241378a890fe220846168d81066e0cf45404c2d80520f7c41a8811022a0bfc96f91a6951309bc2bf8709151130a62c08583185a102461448cd9b8a1024681482d9b02102467d47cf8b92171c6ce857d0b0223349d8882d187650440108dfd022e1f3a6fec5810b06343c2048dfca823178ca02482d8ec615f42c087710bc620b4466941127e64ec42e393d11bfa505ca0a81170b92171c9e8857d0b0213ec27a86a9097e4fa4a0c8141035606a46e2941ba2d64ea2a0cc5a30f9621a423c852d0a6e2d4aa0bc495093e0f949f854158b92171c2f19405004a00a49d4803727e123362e485c70b8208043b8834d28224fcca0a8d0b119a0084a0b8c5a919b17242e394151a1608043b8834d0b822334a0bc27123412336a0893f30b8e17246ce94151b0204542be858118761f3e27a816f0b8e17242cd85a3092a31b409f93f10f9e130c4668d5127d950562e094138b02160c2004c3b8b02160c62d8409187550462be85812822131c27a54118bc61d8c2be85810ee220b26cec5810b0636742048cfea75316042c193a8a81f09d48d0540da1da1eaaa05c5b30c65501e37d9406a8131ed442454078afa160426384f298ef31dc64c540599e6501a457c69d115e17d20e5d405280e072c2be857f0ad21304a025407a80a339c6388c7709963262a02cce7280a33cc6385405a80a33cc6575405a80a10dc67990f1193150169cf8cf3194930962968c24a80712cc9da4d31896e4ed267acd31081233d2a00c2c526554ffe00a814c99cf4e7c673539b823e051a673cce72736130444353fd8e9215b29fdcb7d05d22c029f3d3e7106d4fe62e4804504ca08e247ac41111e94fae30e82a09a0315f42bf84c91c2e34029cac5810b064e529cdcce719be02ac0f981fb27d607449fc84bd27354fae9f593f98872335a9f5c57d0afe12f42b44ce7a7d6339a9f9c5810b0617242e38cbf0812336a9f5d3eb098a221a9f5d3eb087a4fca9fbc5810b0617242e38d0d081237e29fac26b1ac14a2e9458446a7e710ec6f053f18b02160c2e485c70a0f34242048ddc8a0b141c282913ea7df014c04053ed8b02160c68f84091c114fae7088887098a10e46f4403b807643ba9f4c5810b0617242e38d1508123802673cce70876337a981c50126054f9e3ce85f2a7cb19fc08f8310a7c70ad492053b384f247e289ec57f0b0644f2680cd010afa07cc0fd857f23da4eca70bc7470acd37be02685cd07e528463378a11221932d69ef8def273e385c21c8cf319694f860838460a7bf15f42c19399a7321182717c49509e9223624a88878afa160427a482d8e0a13ea33ac2130f0a47cc286d1b70dc1036e2bf910d0d3e067c06d437f8ce21f442df83cb063e222c08a869f0d3a082c0c2867506020bfc29d850d0746055c443888d104220b43f092df1c5e0dfa9eec57d0b0215cc2bf8583183230140ae92e301b24f6e43e87dca7b30564109878123d647ca9ebc36722154f5602a86fea79712c42bf858127954f4e37d91a2a7a316042c193968f431e8441c53cf8e864f0e25f93c2a79b15f40f981fb0afe15a49cd81d0a79743bc005848ca79312f41f053c78b66124a9e2c39507754f0e2be857f0acd4f062bf8583014e188c21a53bd8cfe0c4206dc7230ad9036606c80db0f2d4ee69d193b799e6074a9d8c5810afe4e929d7c5810afe160c20084030b5a003c21a51d986a2)))) (q (q (ReplayFast.packedGroup 6 0xd3a466c14b03a521fe10b80e1040d20b61778ad68f9f128c2548fa08f9709e404147b18b9208e234cc27d23f1197e0fd81f90bd3492418845c58b06039410345a787aa177c06745a589664b6a2d1c53123e515ae2b585a3165204cc4fa45a3827604d44ef456b936628d409c8a468a2f188c053855d0865142632385b88a0f0ba406a92bb23dd11c60528517086510260be81f70cbd0dfe0c2837e87eb083c0d9437f841e06d219dc78525a90aee70e93c11a79069633882fe827f102c8f2413d8cfe1ab206cc2230bc6501444681a501b2500c06d80771bca045c0218c57081e008415d8d9702de4cfc3d886f1027a04fc1908dbf22d632640d493cf1bd10aeea02822704de00d49c98c99025a07cc0fd8dbf03a2069c50e41a581b2036c0d2804318ae09ac6a741a584b245a206cccf305760cec06c81a504da01dc20585bd01b6178ca02888d0052045c1bf41a581b20cec15d8cf300ee102c2de80db0bc650144468029022e06941bfc3df107a1f440218c5118660c841bf41a5804601dc20585bd111a30d499f40d9834a0cec1a982bb19e601dc20585bd01b601042f1940500862234014811707be20f441b87d10f6a1e7499f85f918661b4c8b080d9035204f41b28140834b0cec06d826904da06921b8c2b105b10cee1b886fb067609641ba43718676036c0218c4d04d6351a19dccf300ee102c2de80db0bc60dc46469405008609bc446802918660f7c41a883d106e1e643da879d06750dfe0d3814086e301dc20580410b7a339c012888d07be20dc3ce93ad0bf10cee02085f90bee1e0c369812d0d1a15f40f981fb008e4d3c1fa816d25aa468c46d84bf113e074c2c78a2102662a2a15dccf300ee102c2de94030d1a036c0208cab19ce009444683df106a20f441b87990f6a1e7415d833b0bf217dc3c1804318c2011c9a783f525c64b5443d88d08677500c02193f518c10aee673802500ee102c2de888d07be20f43da80db067609b415d433b804a4cfc15dc04318c1089e137822c834b010c62240db8bc6501406d833b1a3e0dc433581a50da61aba0d2c22727be34242de888d00ee102c1bf91a706e20cec68f80db0bc606941ef88370f3a0aec68785810afe4c2c2048c0d08e23042204c2010ee21bec67f834f06aa2d9a1bfc33b1a3e036c446807727be342420585e3034a16f41ef88370f3a08043b8837f23461b4c37d930b19fe0d3c1ad8b1c86e3036c4468b29111a01dc9ef8d090816178c0d285bd07be20d443482270576343c23c80db107a1f442be857f06fe04f40cf853906e215ac68a437f8676347c06d888d00ee4f7c684840b0bc606942de83df106e1e748d186d30df64c2c1b08cfe86e3223403b93df1a12102c2f181a50b7a0f7c41a8869044e0aec68784790676347c29c87431a290cee06d888d00ee4f7c684840b0bc606942de83df1072229415d8d0f0afa1604337833b0e464efc34c433ba7be342406d857d0afe159c19d8d1481b7223403b93df1a12102c2f181a50b7a0f7c41b879d1072229441e87d10576343c02083711a2a12fc68f80db064e340c9c982bd0e9209649a9863481b719bc2be80da86e34f7c684833b886e4e7c68642bb911a01dc2f193cb1a1216f40d2840b279634242c0857f07b2450c67d857d057612cc68f831f0ce24eac7e742bba79634242c0857f07b2450c67d857d09e64ed48cf86d31a3e19ac18f8fce844f16042bf8117022a343c9d28cfa834b00a4a02412f851a4ba206ccdaf18ca0226010933e80ef01dc2de833b007a43bc03b85bb27da16f4283407780ee30ec2f19405011203640b78d9d272a2a0206cc887011212c46fe84bd07a6089c9f680d9092a01dc61d85e3280a00843b1877122d204bc1378d9d0e0a1b5c19289e4825f00f40978d0b1a2a06949d787cb1a1a21a470242278112088e2618886834b04bc09e81ab035208bc11382bb2751068600a8434811302242c1858108120cec679939f275210e4686408986760f2c443849500ee30ec46b8839114a20f441a84110bc6501409780211a1614249f681a11c0212bc6fe81a50112088c8d38325064e3674113833784de4e4a111cd0b0796221c24a80771876235c41b879d0822178ca02804102de3674137833d0b460dc20d2c3cb11ae20d4434881108220c7c63691a702d60cda0d0d3ed0fa2204419d83cb092a04bc0968c290b0215cc2bf852b09a20f64235914301b20224111831f11163f3c8d3869f05fe06840d2837f0a8e4f72284cd0b06760f2c443849500ee30ec46b88370f3a20f43e888350bc650140108041096637f425f85091c0216940b78d9d04de08b400485a706e20cf404445a790d215fc2c182230cee4c0c2d58df90c1e10d22d2c12f027a06ac0d4941b044d168e369918104d63552284c0771876104402086d30df646041368d9c8a0f130c19d450387661d2a19dc5810b06141a19bc67705fe11dc19d86bd10fd04be08b8115025e37f43448088844f16042c188cc80ef4f4403b412f8b0215fc0878117092637f206cc5810afe19bc3388dfd22860222069c3252699024621c939f1bf1023e2be858327c101062e085c90b8e010461d93d50b92171c0208c3b00ef342c021c27123f101062f194050b8e172403b93ed0f9e4fc42088023066e30a42e2859b0b4615f42b9857f09520c7c1ef8835107a) (ReplayFast.packedGroup 6 0x1fa63f481b2a8d31a5c599546782ae2a3aa2cc69328b121e62a483dd02721a5c39784ad10f223a2a32c5490d2e1cc219ac68d0e090b2e19a82caa84702e4a11523b87d61af491d5463895e14a2a2dc4fb28b613f2a30c15728bf1e0491a545d914e1c9a4dcc9b90b0d482e3be854304264a6c3aa920aa8b711ec9a454598efa150c109927aa8af0f742215455827215241ee8177095a21d43ea54538aba483aa28c7550e4d513e9ab86dca877190c230539182664e428f5c7850b1d28a60598a28a36b005400880f0a26f47ac2c443f5826608441d4913701f20fd2175c54104220d943c282eb01f246d2175c13306ca1e14a1d938485bf0baca27896b05be25d2a27c95705d7513c17582e51591513e53782e114f934560b3835087eb04cc1d48d150a8e226c44c87d7226a05cc0f183f4a89b12bc2b85391875244da93dd27b272145f63c2869322f9512e0ae84d4a2fb151c68a83a922f92b3e0ac80f694572b3c5158a24959f04cc09a8ace835f084c2c78899226a04cc9c2911b03c603e40d751bfa37e47caa24c213042225728c0c78723014c4e0239313288f502403954458416511296dc5eb25b54b5e32b92d70dc551160998174a7534ea49c548db8fb2236c981523ba4761122a21c74f26c951069678b60a233085c2e24831a23205e220ac7830bd6195c4188414a87f084ca0c543d88363cca466c015031a2332a18c159286150ee0f188e2a873055c19c47ad80e61eb43cd54378a4e14840ca9190a86b0d9454254338f0a2092a18c3eb0d72135aa17c8a711a520961098824a85b1e1c2c7542b8a662f02a14c7870b0d4b663c192d8a84f0f742a581351f214d3e1058a4295bf32849a78adea5470bb49518adea84b0e945275423826606daa10c5eb2831507e023918d1935507687c8168a8372f2c96d8b5ea8331e1c95d858ea5134a240ba5417824e081a884d10902f150563c39234a5a74b4c27e54118b9a0fdaa06c19b03261242a03c17922121b72a01c8ab21da4e2a9fbc167069d4fd671b8eeb081e3bba9f9c7d702ed4fc6208896ca7df004403f48319062230a9f6c2150b1e439e87380fca71717349c553cb847a0dba1c1c127070507761ba907083734f2c08641b7836e07740dc41df8d261dfc3f388e90e6105ee37188db0fb205de0bd81df02ed4fa60f181b2a7c3208419c51378a8e345489b81b8a5d7257c9758ade8b1b1e042c653dd83d2017c3278a0aa5f3134c27d4b7189fa13ec25784e8963f0bbc4c649eb8326436a4bbc9eb12660d7c1b2897693d7261c5998357126d278e4f58b33163e0d7c4f149eb96e20d941ac89ea96e32dc41ab8a169943328417782e312e947261b389fa9cbb472474e825f1cb94726135825d1f8547165cb82ef13153b1e04e80c89d732a1c4e281331439257e4af91c905de255a3f9c27923891e7e5cb82e316050bb63cf82e305da29f23cfd2f9154107a602f8252831317249fc87f30bed04de34989b90b1d024e75c8ec708163ad2032c6930efa035c2bd82110dba236c46887d910ca07a498087ef02ea05e4223811301261c24099813700ca06243cf53db80ba1384203438387060c429eac21327a932866508994a7ab1aec0ab878527a94be616f8b0c92bf4be48e4895ea7ab163c44d87d71042235419c8175063e1b729e7cf930f9e3e92196c1390d2a0cb29e5c21b08bd4efe3be86930db94ed63c293ad8426163a9d5c157246943ce8798238a7531fe442388dea4b713ac2004a758012496a539ca7314e20fac53a450d8f0a14329cac133270b47ac2c7536587d6135a951ca6f05ce2b2246cd2a311b14d4e0fe810ca31b463403944658c9e11929a7cac905d225aa9a6c12509251436286858ea67f2b845668365139d28ae09c8a2aa61f12fc27e53038d761b8297ec0550ce54be61758aa0a5d725ac1788a6ea5c746dc2c74fd59faa097476352df86ce273a96dc7830d764b6632b86e125af235445e52c781c60b5295dc89d254722a432b528d8e06183293ccbcf16620d944fd5267966617ac5925263959a498656a839d15c532de65b8140a4b7003c03f524f83d607dc086523182460c3a8f7c023082201149fc940d00e54796083802b0191467e10b81d0a2671134899518182b248d28b0c0550809450e10b810c834b04540d25141808a20d441e883721da1ed43ce9140942312845085121a2f64be288dc21324b523be2db88ee9aa316ec6a8458b8efa162a870c52f25b140be02d92609f9f0844931454d8a9a4a322c6c39d0b1938162e78a0c8cbf049c32f45a3841e168a283c2150a0d0dfe298837e827f16f409f4e01878a446a6fec0252709371606e924e9b5f0ebc8174d9d830e48c24f2c16313c9169636785a49b0309949b244898d8e12226aac3a325d5351e1d892669a33086493c4d15841e448246bc3cb11ad22fe11088be985300bc6144d0f85724b1a0e5c12d039512ee25d930e9a1b15fc87040db81b63462685c3b91a130ef40c7839499ff14442194cf5807207340a64c6da1f20532632c02d029531362e785d10ef530d62ad8c3486731aec19c409b8136025c16c4c3ba3e64a8c2244c3588f63042614c27d045530460c88524981b01c41ad92d6963b16c43034a8980ba100a540c1f503da074a509c01102c24bf2506c6170b71282e2eb84049413016410349e58486)) (q (ReplayFast.packedGroup 6 0x231410d89b101861164a4d9269171718b42b183b503ad2dfe13c86170ed21dbc5bf49b19362231404c861729421da43b7827916ff1164a4e86510bb20af415a8c25069607d40af8393062128f61cd8b7e9363231422c89b113c702644f186170ca2170403c8a0b297203cc12c94a1054a1da41b782bd056a2e2ca6e8fbf1fbe4184162804d265526c651e88c529420264a42807929720afc03d836f22ea0af415a89b124cd4ade1cd8b72a4cf41947df8fdf0bd60b1458149b1843618dc08294c729a626c45e2c1331d9a06b4a434a3d918a528404c807908b2282c03d80630ed245d452894e1057a0ad45c58031256d26c652192db147d23164d88099118a018c3b7927917922f1496b8a3c978b018ca204b8b87260e3c4f58127298526c65e788c5813252843b48637118a499c5c58bc5283613ec22f845102ce26c2a0ac6170c592f163c1809900c618dc3b7821328424b3c5e28c2516ad2e2e061806316662f2c3c38b8b22360ed4096813903b215945d95267a942231406180990c6e1dbca5b8c2522e9231631b88c524ce0264462917500c61dbc5288bcb29c2082c3c3858f11361f5c0b992d782a23092613c69325ad2f160a8923497171e1c109821700c650540ac911b025a04e45d9892717a62ef49348c3503a22f141cb90e0918b0264031863717161e0c6138b95165e29342f581330cae05dc3ed88c4984f535ca1091eb1486309c5924b8b979653845c554c18eee1dd409194168db31ae4349930111a21b62a5bc063296e499e1b29267287e2cbaa5bcb3317961e1c109858f11361f5c0a88173025a0c8409c8a81176615942ad94dea7e70a4c05449eb832e27aa95bc20b17322c3c5d38b7f078615ec06e8183256e055c0ac8b63177a4d2427590e9284e2eca613c13327e6226a612c27904e20d3a5c5c787223528f6a6d923517910ca61948a3c94d329345bd83a3179928f65348c26865329a461240998c2e52843b486370ede538c9278b4d0cc65214a66821b08b2164408686510c5a034406f85d70bb252dc15e82b5298252fc51e835306de0e4c0eb868d2582149c17c85a501322e2ca67878314862c944f8820b02664d645c84099a9ba0ca404c89faa99f2e2c2f5878325ad5336a718663290a2d34927861729421da43b784fb057a0ad4a668393293a1944a6785d909d223cc51e54e3857e5282a6fcbcb29be27f2a70cb3313fa04cc52854df84262f4c8708bc4a0cf15148334b8b93fa29445bf8bbd178a2e9c1058b8b077e15e40ac841b25154fa69f48b30a9bb2cc45be839b149d536e3c28bc8a9b3016ca5c548d86ca5232a6bc20f042626caa6acb43167e14bc59e54d38eee1dd487f544587522f4a9f4cbd10752293a9a9ca4307522e6a8eccbaf0a6a2f02893c21701860432833c78727d12d462eb8400969b07b49a94b4581c2058c0304b41801e001c12190e300c128f68ec8280903b0c6c823481997a2293c1d18b7c8fb3419c7b8831f20810ca65a28b4d16822d4451e83eb083614e485c40998652207440c87d910ca209c04c912702b25112a68c9df13660ea44ff51279482449c52549b18ede26c2a67c76f1416017c008828106225322a66c76f01ca114408681ed136313a44d883d90a112da60ac815716d123be4f288eea99727e41058a4ca9930dbc1378350a98f2c9459892db1635506e5e48b950bd6506a5c5c18503062e2aa62c13b1f21530e2db830e8a9b2ebc5e68b2f0a9a2932a4dc5b1293553063b4876126ee1d2aa5cc7770ed21dd43b094b8a97f187c21850bb8bd63b0c5dbd0bb081a42ca5cfc0e508bd02665838b9f1b8a2eda04bc099012e081aa5ec059080952ee33e8520a973467412b54b78b9e17641404b098a5e2c22a5ac31106a152ce34a8f8a87570eac59a54b18266082c3be8693292d51ee349878528f52bd61af8af4a95f0d9451553578d7205649ab86e0a95b0d7c96d51b7841646da4d8c9b109d152ae3c389cc91c71514471482586be2092a54c5651065529e3a286b0a94b185c32854a38b9e1822a50c6632729527e9398280a93b16bc2d98650a3071d544539182a92f055c35d944ea7c31e0409994968fbb4f843ee528982b24a228dbc13326ad209610991eb236e1e14412548d8efa523246cc7830d26236436d548d841e5232a13c591284d526e2da8650a933060c1cd9158904704cc17d817510460ce246dc8db02e9525e2a393e8a92b00cc0a354938c2e18baa48d1b70dbd523e2a293e8a91b0ea4a4653e9841647cc44d88990fae44d49f48174a91b151c349947ba8f647caa45c405269152262c89082a90f16447bd54858b9e181a36ec7870d2214fca2886dca72b185c31845098c96142236ec77d0d221b728f4d1e902e5274e0b389d326914c0e1d48a26a50304ec0598ed8945704e434a944e93a71a241a849cd82ae084c1ab93948f7f1efc5704825904a4b3c940930288270f7420949b188fa13f2371ca2b139a274c09d89b08dbf1b8c3a786dea9071d1c359548196060b844c5547f8f0251fa67ac11f098233d24dcc7850d2a14f44dc547f8a86161aa3ec7850d26161ca3dc89b1132235445386dd28f31d548c15477971a37145c95475813e0a7aa39cbf917d21a545a154719b3a51be92f8dc4a8db14a40fa84e8981b055c606546b827248ee1098157226d057606e815d2475) (q (ReplayFast.packedGroup 6 0xcac0ec812d065b4bc45c5432b813206bc62c81b3134e2eec50b82cb265649e43498785042214ac8f9889b113223544539451277d0bae26084fc85971e14108876905d24cac8f5889b1132235445389a706ca1a4c9df86dd25aa1d549aa8b070e4e30d458441b38ec252840d794e301321da461383b503662eec10c856303ae07643a584c70316077e112814a836702643b094a1035e538c50b9441184e077c4c48c59233225e49ea9267076a09643b486370ede25d447b81b303b21d2c83d93e529920d320d9c21323d6225c44188071136235443b852b0aca15740d9898d13221a5409c84ad1372061c38686df270a0cb42de850f03ce05541bc841f0595077e62c8979076a1da40c792c907220be40d993e303b106ce10991eb1136206c2b2898d0d2a04e419541afa9c6026450b8c590366269c43a81af010a2ec4a0881df026628aa0efc2eb177506be0d994a129c61f4c04c90cb1046269c62c9411026621d450b8365035e168c3a988d303be2df427580f702b23f0a0efc55f0762077c5e180b30a723c72469c55f0ed21d841cb898f0e96185c5e186a70a7214240598ba5085a50f22d1c9a7013231640998a1706ca432ca508a0d09d60e5c1d88fc311a62df20d7c9a7282204cc1b290cb1776536c2d18bc3035e263e1cb81df29b9168e1088531030a168c44d88990fae44d40bb80f9036121d604c8c59142e06cca7187d31046269c3c182e9282204cc43a898f010a4d54515c0b30a96164476a498f934e026462c8133142e0d9486594a1141a0e5c1d884eb16023f0c469c579159d21d60998a170f060d945dd911b01f24b5a411c09918b206cc1088a1729c6269c1b2887526564fa43be8693282204cc411935917762c1c27580850d664a045d8487598b2285c4d3836504221e0c99594110d260ea4099935910462c1c5dd84eb010a1acc9409354836702644ca80990fa606cc4bc944118b2533c50b894110ea234c4c48183131e263419687e30a964562196c81b0659263e04c87d318b206cca20894112f204cc43a898f142e13aca558fe2931f419c5dd48d3928231644bc81332882533c50b94a1076228ac4c78085131a1a542a58f8b0e863e1a43ac94118b225e40999441299e285c1cb8a2b131e02144c6869510ea234ca5586de90eb26342a58875095a0f6ca724a2b942e2eeca6786372841077e3b48559271e066c90b912b0a1243f20d9c09918b2285c4cc944112f2265434994cf2332250409983a929c2077c0d981e302ea513c8c187d4926f25041d1898890470d949f047d3926e0264a508a1718b2499c41189a714560ec4108815706be504409981750fa6207ca1c82fb27f528ae41189a70132316450b949724cd208e04c8c5924ce285c49b94a112f228ac1d894cf02ae0d7c4a08823131128ae933897913320d7ca588940926f538c04c8937142e3164933836f145653b44d38c5906be53bc042856b1ee22f14a0854efa1961da43b0855f0e961a9c2848462a9db24dc04c8a1718b2499c51589a7292f4cac1af94b1282128ae04c8a1724ce25e4a67835f0d76055c8cc8a2b0ed21d844a0898d026652c4a4b89990d1a53ae2af874a926f45d404c8bbb01323164a7589370132499c9ea89a6a9d7026450b493781322eec04c8977126e316493393d512f124de04c8936a4cf499c4c154e987360e7452954e78aae483aa72c98d1316509c4a054e18a9e25024c2c159130942d62c890b4a8f351e49df54df89d213e2613c0992882265450b899912f2466431b94ab184d283610887690ec2157c3a5868d0d4e4d6450694df160d263e8cc90cb0ed21d842af874b0d1a1a9c9ac8a0d131e537e2eb85a4a9a74d545d854cf84162502a66c8d1277d531e10a91eaa9872c4457b839d160152e633f94b7897e1abaa55c5eb1315526e1ce8b7ca84350844c5549582721a5c25550e7a1ce47caa42cdab29292dfe5cc8b7f13e151b609584909d3f3a7c2069072a88325e44cb83651265499e9338b60a83752f42745411949e4fb61748a32a6572f441748b10a5b70134a0852d9805601fa96bc9871715499e1748afca47b085428651b78cc252128ccc783132926ae1fd8060934f2cc41748af68db315e436c49878f0a01b491b81e727d924de49b89ab1292269c4c394ab16652e2e5c58b969fc7263c35c8159132a1e0c4a08979236e1b827e1cb07131d2eee7e18992960f2c1c1748bba9f873f0c5e44a17932e46645e74937942e2774174893698b327ec62c89329f870ba45854b8b85d22c0a5bfc3651649278e003923c9363075c26081d0918b1da43b7946c9187102c64d40998cc6026220ac77d1799026604c807900c6528431b8617118a278c10b80c313622dfc505949b24d22e2c4fd89fd13f21e144f885eb0cae27cc4618415113e27dc2c393490a5613f425a81d296ff026446294a113c6030ca4280630c6e11642268b7f24f227f44fc878513e217ac32b88bd1186212c44f84170b0e3efe21b843d1e692dfe46289fb13c6026446289b113fa085c3bb863713e217ac96c88fb0d7249a44fb81670b8926c6462863722ea26c44fd49e3813252847df8b7f1f7e11644f194a1013245d403c94b9118a52144fe89f106de17ac7e182b51fc60b144ec4fbf918a18dc4fc89fd29ae27eca1089f0936327c44fe92db13cd231630b80992942) (ReplayFast.packedGroup 6 0x52c2a83c4bf181d541638b85b9084e149a608c67b0cfa3042a81c57125e554060cd871f072153fe8998b6ea9fb125427e54f387ae53caa7dc195003553e60fe84e8a457066c91547178e2e1c6c2dc519b8b7e466aa7bc61b29eb02942194bfb8af615dc2ba8c0509d62fea9ffc00927fd53ce30d85b8a9e31e343a54c1f8af615dc04a861308492e262bc857517122bbc1d08c1ea9df16b431854ed864a3542a72c4d91c15469625c91a4a33712741ef919b08e715dc2bc866f08e5027604e801a87df15ec2bc83ee810300bc04054e38aee15e408b8474a9c3011c1f854db856a4b128bfc2ad06f20b148bf507f803e01ca47ac5c9008a20d447a90ed25691f7601e822e8227088483f41118226044408a87dca9a71a8c28454cf878e1b143bd54cb8c4e16e29ebc21100d64f5aa64c61d0c654de60539378a957017ca5553198bfe16e2864c6c30e093fce00593189fdb432412b4e6f806e43c40e94a259fda3fcc2078e6e82e301b41088133016606dc3f187e50fae1f1c0b881e701f9259e5128967017224f2512c0b3016a2892514c0b5145152ae2ef8404a8ab19140a7945505ad51ce924830ca8db51cca348b390d262f9aa34c69128d1301e87e946d08612fce5f983eb180d528e34286810ef5526e363877b0d0a13a2a4bd37b21fa51b607382d8a8ab039c15054538562514613d8228a89f19ec33c877aa87b1c541ca472b8f0214fc34b870b0e56161aa1cc6c10d7e16e2a17c6290b7150a63c791d50d7e1a8c3825421856a4a0a956c211255950462148454a7f7085c8cf93f78e92074a9aad35515414fa6a69898c956f2adc5534b5188022d449f2c5db0ef54f766268606a6b34bfc5cd50799716262a74fce9f20f1269e4d38978a6ab29f41748956a38326ec16d864f16a1431624b84a32189426e00d91d100a60b6a583cb0723824f3a845c39d16ed19763c1865c9d4f50bc3944ae7a116426c2088ea6905b47144b6882d15cd1b862f586e0963f2b6458f8bb0960f2c1c85b52f1964a0e9c5cd511d8b5e52f27b0d11d204640f42548f60a5c7129481052d78b5a18ba96ad02308223a0a55bcab70bd62ad2674cd4b19d2359a961d023206a127c7b052bb8c4210b23f4c7830fd14a6e2ff80cea517036465a52818ba618220f2c1e5088d48b60d481ad1ead480e9018efe96eb29145ba83a31751485e50d8aa507462a42905c7870f022f42515ca2b153d40a681d90290816408a818d0251dfe10e4818502f824640ba20ac785082947de10894ce93a71b3c4e951f58c7a48b2509c6c7142547be3899452a2671b3c9fb41e98bbe07a2244c61f226505860b08488a3d70ecc96145058aee14128f4c57b25154766806900308164012469c8d32859474e2ec93dca35b114450551998cc2528a8c1c3d722f5456610991e8a297187c2165137952a2e5c1738b029e4f12847934b07a18a127c7d246dd960e1b748d6511da23a3d942518f58a23b129c25290268f531e1c3d49428a213038c08650bd8bb2094283fc613229622fa815c787257647ca7f1ce79201a09947d54a7994da29dc4de92cf14f119462eb84510ca13e7610991369ef338ec2088f089e63403480184111cf13b0671f8e419c82102c7224e7f8822103485e4c178be217bc60b4e53a3a64dea61ac4a3092e3b02613c43d20752f261628ba4978b3dcc7bf849d1ef12f0e1ae8ad2974b09948f74b5996b212a424f907e96b341cc250906c96132c247278e53093a3962584cb090952127c7604b099d6a12847574b07a35a128425490208d3f19bc34f4acf85ce2762515cbc905ce2c2a47fc8ff124a0b9c4834a0da69213ea4dcc9b91d0a39fc2058e7c937340ac20784112039263e01484a9227124de344946c9247083c35b4921a00640142068e7891ef290c56b839f16e51efe3df89ce91a71e1c8fa487586be2d62411d4d72995206e092848c8fd350b42f591f48cbb17ac32e47d3949a2ebc4fc91d9218604d43a9cf9d093a3e4236fc4e909f51b7688e8f5e8db3103479846b78f0e47da2d1c1a902e912b6293849288ff13f423f84fa89570a340c783af0725120638581830fd21cb2210c1210d150df642c8898867712042b843398d760d6409bc785026d0cb63c292e306750cae49b89988597187c226842c83bf4cac1d4941083670ce40f1837c835f1a4429f929a82f726641d4897880cb0d9435c815900c90266479934880d3198ca71809929421ddc3b487750ec206bc50b8c59036605ec1da8069177608642b1874b03b2434487c84c703bd01a61da821104b21e148f5889b112e21dc46a8883134e0d94165832b124624845d88695027226e429e86df25e24e1488d87550d6e12b425581e302a6055403485bd08d617dc68688ab17861e5c210850e86570d943c2935502720cb2165c7690ec215943a584c703b105ee0d98099035e316450b94e30596269c195817b26561a4c3be83650b462ec45c5806d28a9168e10884eb17163f0c036841f82b2442496a417b934e285c174932b1602107c9aa8139134e4cac349878306ca2e2c03685eb02f5107e3c1863709d62e2c7e185eb0db10cae10c94a10ed2063c1d79189072207442b0811f03bd0b2e04c81af18b206cc50b8bbb05964cac4d392790d260caca4d920a86570264a5081af18b206cc5dd8a1729c60b2c93c8785075e))))) (q (q (q (ReplayFast.packedGroup 6 0x2464a4c8908882f084c8a9433588120cd479a83b5042e030c88480e30026105c48f856323621e9c15a926a882f55ec48b8f35066a18ac49286390f0e351a19ac929192a102479a80e31b5e243c385821701864424031957b122e16c41ea83d707b2471c22e891f122a150c3c0947f1136225c44c884b1106229c6ce891d2ae24dbc2ad87670eba24641ee8413082e0fac2f1891b2692503c27e83350e4d3cd62da86310812038c79a864527f2473279ac5b50c661024ab480170b6a480415085b700320c3c8f54f338ede0b5a792c3d707b24e0a762c70b2aa13b0679e8ec501f240f2204c4090c8a5602413d20d24be22d2204d57b122e5604ac2891f0812243c2c883d907ae48ac48e841b11f2209c7928ec112293c9600b800d018e5594ac88928904f02ac05980b511fa241410c92a08813561448f88f92af6245cac084091252245441388fd2afe247420d95651d8218ac05a89049d830f4c1ea83d71e5e3c94333840b1e69209e48a88f90026005c1e9800d07aa067c05980c70cce23ec03f806d1d811026ac59585123e23e4abd8917002e00341eb870b2b2223f4063820d0166153c1d181b51e661f7c20d882708124a5448e559187a60f541eb957f123a245420d8537215242e4ac7c3dd2b1b0fac48c84eb1235562eac28591123d562647c801707a600341eb85630aaa157c47e80c7123a246448a80b308360f7479241b5816606d2ac3c3d507b21aec35c890d2692246aac2c5852af611821bfc91d12120ea41bf4d47aaf6245c1ec8d0d1a8e2474487852d030d560e2068914ab0355ec231557f8aae55c290ac3a3242955ee327957aaafb243c384922b123955ee1ea83d701de1152abcc1f503da0752abbd08108223a6aabac3d507ae190c22a55738dee1abaab8c191252955be20790a4aadb23e448282e1120d55ae1e983d7203d55a62da8630aacf030c3185565802e003422e95638c56032284bc0ef0ff53c7678e908d0872425aab0d3bd11e6049c0a443e78d0a122a01dc3e70076074a95ed2bd05b1557e1b389feaabb4a4c50582daaab71dec28c9554aab31cfc39b877aaaaf112c9bd5555a94612428f0c3af23c145e62ed86cf22f1554e39c8e02a7e7065c9f94a93943a163454955518a8e083c8c7554f89de4e5aaa6c5db0d8645e2aa5c5130e41020602a8080aa93150c29e8ab8aa8f29f48fa8a96aa8b084c61d554386ae2a3aaa0c6170c321dea61dc0dd0c7a30eaa9fd4a114e143ce34b90f2aa7354e4598553d93860bc4499553b8cfa1ac2a9cc97905e22a12a9bd17b0b72187416c50f38a7e43ca9ecd3d9149154d630b861d2409488e94994bf2a6920c635e81591062488aa9ad0fd05ad2d865b089fb06ae2cc2a99c6a30b7154c64ff839d13d92bfe1ab8afe932f2a8c5e782f1132d54be94990fcaa5b0bc454c552b8792039c0528206aa530ea45c055278ed20b5aa66d4cd18b1549658282e717614a7e58282e51319027e30e809e961b0adc96249958b664a7a460c8c1161a0b944ca552381ca037c218429d8cfa53ca145c64500d1000e1bc80030515027e9f5829d013e0b6aa0bc7430c594bd60ac883125e929c607182da93a300bc03f40018ce20c64000492f93a229c44a68071125d29c6037806d13792746538896d00d6274268ac6cf1a294a7e14888ec90530e7417d929f10524a42514ca2912d912de25b9416aa43112c544551f8c421454219551d889652aaa8dc5af0c0d546628a92baaa2f0b1411c541d88961012a0bc67d0a2212429fcc23d05b5427e84f84a921191b8635c86e0836b060c1d181b48133026488953f78b661ac29b0caa505e22662938c55f08d149460d3917f946a53a45205041878a07c40fc82bd076e4fdc1dc488985f64102431c58124a10c4e9248312888f12540428f6083c3152ca4c418788361c340c38d9d0a1e22240f08863088d120e0b386cf22260d4411e8374832b065424185228fc30f040ab87e08a1f47cc938850e9be30b8406a80fe9bd716f420888b2978b16bc35841b3873a06ca5accb59178936ee49b93489b270dd41a74d798c3610ca6a5c6030b7134a6a0e820699a71d9c2744c958b6a18b2629c5ad0c0d2bee1e3815f282e28c6362834c902349940e84239a6c208e23ffc1a7143516766a583c91b761ffc2ce8d2910220a9c56447ff9b760e5c6a581f103f20f2415a82bf1a52204464a87ff1af2367c6cc8df119a6074419381a7145d1ffe64a8397050a0f140f881f9078e0f241bc917f15f61ffc19887f51b26314c8a48cd303a2069c5184c53850a09e413d8c5327f237aaa8ac0150012051aa89c1a7146948b61988b1a9b7736ec15e8dbb078a07c40fc93a307720edc67993f6a1f3112c708ca7526f5204614282c51a51197e87c8c6485ff0e2c32f415d8c7a057211dd22d1d9606ac77940018b920cc413185f9115643b4408823b00020bfa6f4c22101161e5a657d3291bd24e7c7088cf3087232baa66c35724cd49ee2c0858329f543ce3c0927a903f045c25087fd8cde11e2144d0f3051116862d087fd051106ce1ac82fb0d761c2ca66881f104e06ca95ec1e901de52aa90cc1910432155c0ea45358a6a4af490c88dcaa2304e41098174aa1f1a942dc550d879219343bd550b842e030c0eb54fb8ba610020ccc19929f50276015809caa13030c31954b186ca) (ReplayFast.packedGroup 6 0x106c0f2920881fb1f0c07e43d58b7628421e9d45d1131006633b801886ff117c234833581ca1152180c4392131078620d9130836b07ec3bd41878d8a0d2a068c2c50225006608c83790602204c8b64017831e0e32009c6670c6100360da891f002e23f41078915030e241c00c83d3001a15142c4889710ba078448e8dc5122e242400980d1123215a40a683dd2989004e1ea801301ca0f5c22a863708b624940da891f002e23f41078915030e249c3f4806911fd0346068892900260f540da891f002e23f410785450b12225c42e8187120e078448e8dc5122e03941eb84551212116c49287870c6e1dbc869889d11521aa43d4865711fe178c382836911f6273448641e1836a247c00b88fd041e15142c48899226a034449483d707b248ac79285590b62243a00bc1b5123e004c0688929030e241c1eb91ef123a0cd448b845b124a18ec29680170812241200bc187120e0f0c1ea8013066a245c22d89250c7606d448f878707ae034449491ef123a14b42c388970aea039422a8017121e1c343f79587124e1da41da94a901a224a41da80130186061c19a891701ca0f541eb8455002e243c8f7891d036a247c296845b124a1e1c2c3889711061dbc00c800d07b2246446e891b09d207d40a5919e802f085c00c80170b6a003492e81e1053e1594061814b23c10cd60688929036a061c00b85b5088a0cd4487925d08be18ac14f4335830e241c1eb80d1125247bc48e81b5123e14b4a3841e1802e16d492e83b3031e542c14f41b5922a03444948d9d123a004c0c3890707aa0f5c22e8459124a245c31d80dd0836371442f885d10b222e40da81e111fa14e4413874d087e195c1ee840b1232157c85c41e183c203444948d9d123a061c48380170b6a4afc151890f0c6251c41da85b6836b03444948d9d123a106c0f083d507ae06d479785332b19078600985b50156078422e956683c303444948d9d123a23f429c81b581a224a46ce891d0026061c483845911d5004e48a8013123214041bf8187036a432c1e983dd2045004e28081e1123e0dfc19a81b5124a004c1e983d509e24b644938b1d21762452280c0d11252078448f837f1e4a247419a8187120e06d4492863b11f203541e1801307ae14cc48c84f109d6249c58e891511f64b6448d95870f0617ac036821102b2141475e437f866a02ac0da892511f2061c483852b06fe141c48f433591f2034449481e1123e140435b856306691ade0c381b5219655aa2dbc90f0b6e00641e983d7087610f47f7908906f20c44826450181a224a40f0891f1b3a24740c381b521960f5c1ec86b71df2140477d46b783c2247c1bf8187036a432c77e437f81a224a46ce891d030e06d4865890711f2035429585630abe23f448c820d030a03fc3e29135036204ec4844335816623f20f0c8f9042a061c48381b5124a18ec86586b6836b03444948187120e23e406a81e10a560cd448f8215122a162444e87c706fe24642b288fd016606d21bfc91f0a5608542c4889910b20344494862b120a02d4a2b433583c2034449484572b12245a0f0c1e101a224a40c383d307ae18acab6901e83c303444948017001a558a0dac8b501f9034619a891f0a860dfc4928781036a23f40f08187120e216cab8891d1e6a225c44c885d114e37143968917072e116caba88f9122a03448688215015622d487348eb922e371420d885f10b2110242dc723066a216c27f856711d6325479ac33528fe247a64ac335123e150c1bf89250f0206d447e81e1030e241c44b889910ba229c6e2872d122e0e5caba81f703de26c2475c723036a23f42da80ab11d6542447c48eb866a247c2a18781030e241c06a821521ce245445ac06d11f5216e48e8335123e150c3c081e10b0e2264453872d07b20f5c915890f073a2422204c2e30f510dfe329837e866b164419a437f8e46325219ac1b511fa1c8c64a959108ae245a0f0c3d707b21c2cabe41b58e46325419a81b508ba23e20dac3d907ae0cd43918c9508ae245c0f0922b121e061c48380dd0a9e083405981b50fbe1f9442e87c710b647d407e958308850cd63918c950a9e0f5c1ec891f066a1e04107845b11f202cc47591f3121e2264915913506fd0cd648f820f0f02153c0c3890707ae0f6448b91f3112e226442e88a71b8a24749159215121d078648e854f030e241c20d946f2261061e4848335030e23f41ec83d703c248ac48e81851252102448f87810752083c29d91bf026623ea204c40908ba0cd40c383d907ae0784915891d11fa24a41d4957b122e481c49241e183c2061c204845d1929078619a8187121e24a447e858d123d061e20480170b6a0f5c1ec8187123a48ac0f08925240218ac15041e1830e247479283d707b2156448c852b2456243c19a88fd1e6a247c1079153113244d40f08908830f0cd447e8f35123e083cabd89170a62162444c8859116a061c49248b58c56241420d80b90881061eabd89171e6a22d43a48737066a23f448f85310812038c2db80190b6a003432986390f0e18c40c3890f051a233c16a830f047a08b245ac33511fa3cd448f957b122e245420d8531041e162444b888307a60f541eb90a9217222d42058757217e506433389249e6b0cd447e957b122e0f4c1ea83d71b3a247420d85390b2242a485c958f122936762aa8f249a8f13d49b684e88b63)) (q (ReplayFast.packedGroup 6 0x13d424a84bd19f62e2c6358df52536382420689f0971701dc34c832519ae30dc66d85bf081a01145c588b299f733241928d6e997f0d4c3b88201011208c41a780770d3208140f9822922ce043486c88a92529022603b8089045249041398d1f064a32fa044c07700e632bc044832506320c8c44692a119f633d4681488d8eea081465f8cd104e61754158822d05b2001c129408980ee1dd41028d1f254209cc2ea8cf1045a0c840038dd706e2094a03bccb50396501419283211c2e4a2c06d888d00ee375c15e87dd1bea102c09f883d0f6a47c41a9929b011231aa70bce170ee20d4c3b18705040208c41a790d89c2f501418b832104620d4c0398caf0afa15fc25f92d925de385c6bb52ef80e632bc25f877104020d3c3ba876b03f619fc358830f061a1d1c0058393045e08b414a919705024f4448e52d980e632bca4186af0cfe35da5f9c07317e632ba966c4c118c94afe03993a7195d2fce25f8ce6811309b4010807501122fca94dcdb9253633c2950c27322914a6e0b78c6aa52f4a5c0148023186d4a5e66b802118ad4a562be858308cd4a1e1ab8b5ea4db2a541b089f0a4d300b40a352658baa182292fd1b10395490e9e384349bf3103c2058c569b8337849e08d2c9a6b15f42c1860508cd339e37b91a2994b1c0c1ba4c1ba73a37225f9c04500ed1ece0ac85b08b5716cc318407380e603662be858308bd01ce2d585830afe0364216857d00e64e646f040738b56160c2bf80d9085a356c3338cb50082194c2be843d0b7a329423080f3020e317c208802304d617dc45887b300e62d4e022804700ed16ae21b843b27be33cc64c453b8a762d4a06cc61b0b5a16cc83b80d9282637e42d585810afe160c2a1852d17e6306a589c0071b8116ae33385ad0b6641dc86d861b01b2187469a8d5b0b5632d42be857f006e37842058bef0a6e2fda2d5c52b0afa07cc0fd857f194a339c154812d0352074c5338a2c81b3199c2be8583087603649cc8c7681b300dc21b8667196a081430e91bd0b5a16cc83b860f0ca634b46a78221086e0f3c020857d0b02160c20084611bba041c62b840f04d62c4c16280d91bea16ec64d88ab0b5648f63378671162f37949d88d7c96272c4c2a18b16a4731b0435f90daa46f124433e870f0e9548be1e2857d0f1a1c542eb40fd842203f2913c781246d48569c689b2a41b1af4a254b4f822e127c23b453b947614ec5a7520989e2052a903d3170bf10786a3781e0a3d7080410280609413017450451d583361c7c979848f072147462a191528c47066c921429fa28a074a053c0a70c460a7a8e6c231233a175494551cb81da006a0d7c215035d02fe05f919ea37f4b34086450f830a083c28751b184f645224b4c96907e511e608b8478964f2bdc5928b27163605745954a4597462c2c5af815d1771213e5198a3f148a057452447c9813252ac899465d8ede1d8438240fd81ae0564036844901f917f6108806d0f9219722fdc3b503b1166e2fe859b0bf5175e2eb93e487ef173402682c507ee213c9c5400d801a54da8cbc00d2a6545ee0069296932b00344ca4d4b801a352a8abc00d2a1d0276006809ca29f0034a17514d801a541238bc00d0e2d0666006819890230034408509b801a426a8a2c00d24c944ee006929aa2630034a145121801a50e2873c00d245d439600694d2a1c7003498c50db801a532a869c00d24d927ae00689eaa19700349344b41801a2d02284c00d0a1138160068e04a177003494350b9801a4bba855c00d22414266006917aa0fb00349135077801a475231fc00d0c7d23b600688eca09b00348ab5041801a453a7fac00d22893fbe006913a83b700340ed40cf801a033a79ec00d21c53cde00690e49e6b003486d401b801a006a2dcc00d0b71079629b86390efe1c240f288e90e4d3cbe0a483ba836b07e40da4541841e15020f0c53703c10d7635d835c9e4b33cc82046e18f061b8247ac26111e9367623e8d9c96cf064c5b34ef9801a47423e9c4d10fa512061d184809d6f083c8df48ef8d9223ba6f8c3a927c136762d7948a9aab082c9c84ca7881e4c4a64ac2a7194d2fa61b293d497c31e0491c455d8aba542a5efc7810b1d2e0ea1e83b68e9b1c4c3a5473189be101a397c7310e9a1cba415c20b10563552224c3eb10ba21ec224875926c92d9e1818394963b13644dd4a118dce1bcc3bd4929808e173412e94008993132487749278cc619a4a27492597ee297429d8bee923f129424f907c923b1b042f0491b97c22e0c5f48bdf10522d9a48cc00d0e321c7498c423b8476472a48bc3a3166923064609354922b14a429187130ae1243e0b386cf16e124365d8952d13192426a9e89fa920f241c750840f211d241e206840b1d5524162df83de91ff103c83448fd842e26c247dcf1308163c2a47cce9708163a72475c40d082241da46ec667137122d62c8901e8a831504a4c48a98f1e1814382485b8d8a3092426d0c909e9209e3b4874a902710447fa47c58d8a0d3a26ac4d503c6465a386d06b1e211ade3b3874a8cef42cc795843b2155171e10a94c7016a22743e38df08b6f3ca479b849d1e7916d67588eb708163b0a1aec5f106ba48f22d8c2132709161e2de813f0b8e4532283c56509a1141610b80c3221114062af84fa8813102c7ac43d9874a508a1ebc36106ce2cca0f2c865109a) (q (ReplayFast.packedGroup 6 0x1c243fe4089a7be022204ac3cf043e0254a8b408999e6353c62b8205004207cc2bf8583021a326407c939d12fe25ec20d8de080ef3294a028cb524be01cc657857f0b064e749c991a927924a5c63b80770112125425780d111ae20f43e88bf30b0615fc9ce8021034e050408b84391c19034621c8c5e8113497c8d48073279a32ba03bc1f303f6074465a929718ee36fc0d3802100e632bc2be857f279a15b425f84af0e4637d41ea8de480430aec0108077057a514465a80890b7a1324020939304b2108c20888d7106e1e74903408980ee008419b82050eea0b6c15e822f0012536ca288cb5008201cc657832f039e1f7463b80db0b0615fc9ce81cb011237d46a78b171bc234b42dd866f07a20aa406844c9804201dc9c9857d0b0211e61b484fa8577008415e87dd045e001c0398caf0e92380c37f84350c66183c03b9451066e036c10f8cb50fe6108c1cb925f111a072c0448c6b18b60aec62b866f0b0d10d61e583cd1bb9108e24a83e100ee497c0e580890b0215fc2118d8d274a46ba211c07700420e5c92f888d011212842548b16865f1de401042c384be1e6a15dc5810afe31249d28c608447013410f811700820f342bf8583027e161c41a91410c1e21a43cb8479010e108c21a8c5e8397008461b8076807b01cc25f8cae804302240398caf0396008469893b11b1900860e58077011201cc657803d1b1a36149d98c49044632d494580211a0235f2010c265008201dc92f8089199600842de849f0822235c8a08d40844701dc044827b22d208b46be8035190e15fc2c1939d0872360a01ec1cb00ee1dac0fd857f0b06088c1c9803d04f645a41168009001600d418893bd0b6632ec6fa84350872387201ec76b03f6088c1c982c3039601cc657857f0b0632d4a02832f197e0aec01e939d099238743db8c6a857750140128cbf196a01dc92f82bb1c4a34f46358df5235e0f4408b822101162d4c8fd88d6865f1dac0fd82230726072c15d8cf319750aee03b8073195e19fc3f542238586072c03b925f03e607ec64681d10f4632d4a02804105764ecc94586f904b20cbc6408c33195600841118c990b7a127c3cdc4112282235a197c20500ee07cc9d98c8d021a09649e0832f18be01cc65784391a02315a197d28b196a0104a0293c116a61e6c1978d5a8f3750140d382ad01f20ad449d432f811a0f3c0128231040a1dd416d821f0cfe358408b879b0fea0cba15dcc8d050601dc15d8cbb0f6e4ecc63547b7834e00940468e25022e0f4403b8b530fda09bc68f8d6f043e0ab43db47eda2d210e46fa47a380ee09ec37cc2b504510b0e0e5807724be01cc6578dcd19a2375c1e881170cfe0b0c37c94b685871fb46468c9327823724046807724be33440e58dd727663144010867f196a4a2c0208b5304ca087c11c87a305861fe4197d2b5065e0c3c00a94da8fdb072c6eb867f00ee01cc657876b03f60e4c3f5d3bd061a002c11683692971072e0e59405064e1fac6498c8d1a4e08843f64c8d806a306e159822e8fdb15fc2c0807724be32349d281cb280a0c9c3f58c931b9a045c33783d1196a16ec0208c1b0fda32fc628802116a6001404a913d1b9132fe9d980768fd715fc2c0807724be32349d281cb280a0c9c6e681170cde0f4465a85bb0082009465f8d270442022c60d87eb0f462d4c9d98c50983715fc2c18613183532fe0e59405064e32fc6df82b50fb932fe0e59405064e4f045f94c8d811235dc1938cca839701dc13d822d006a45a40e583271b7e324c2bf8583273a2fce21c8dc8839701dc13d822d006a497c8b4857f0b06335c638939d0872337a03bc08900ee1dac10081fb0ee235cc0e58db917e636441938ccf280a4a841a7929d27c60e4a5f9c0770afe160c8b58c8d273a0af46d187dd0872365a4bbc4bf0d61072e03b80891ae619fc3b8820117e64a2c118834f061e002c186822f19b61dac0fd82b507250226044831b00ee0c740e58cbf280a333c0398caf099a339a0e5ccf112ee072a65fc073195e501437c84bf2345022603b8089063e32fc6c887f11bad32fe0448cbf00ee0c7c6dc8cdb80e632bc3a393c2999312fc2b34cbfa76602240398caf261232fa661cc5902724fa265fccbf196a0c7c635939304de347c6b7916b1976330c6fa82bd0fb9330e07c8bc908720aea65fc27b272530de0399309195d022603b8089257e333c446d4050eea08140f9869904f65144a298c3722d6223416c8cc318e2332408682c504ba03e44a74b8b800e4a3a4bbd1b11b711de60398caf0afa15fc9fe408980ee364466891b1280901de1a9808900ee08043b88779069a25da3bcc08900ee1de43ba876b040a1d8c5c591cd04e608a411680070016094c90d93bc9717022403b820106a61dc41a789778dee4362044c0770d320d4c102820103e61dc40448231069e32fc5c5914919f60c641918cdb22d6043467a8c871a8225dc6244cf580e633d4657497781f234d44bb4cdb86a600e43b88201069e1a643b581fb19b635da67dc35300ee2e2c01c8cbf0ee208040448231069e1a643b581fb057a375c18a8d8d19b7047c94e83930526006c93d91ea97170d4c04480770d322e2c66d8c6b253609844e14cdb997e0c9419182bd19a12e2e10080770d320d4c3b8808904620d3c0398caf0eea08142be858104b20b6c86c88a924f6) (ReplayFast.packedGroup 6 0x4fac0e5847122ea1fec7668f1516b21184193855f16711ff6902924f23264faa177cce7054a08bc0178281048233cc4c787fd05de25041d2897899e30a944c7882c99cf0a9413783c9045e002c67382e38c8a44140a7861d013e07dc319878b05c607ea673c2a5045e001c13c826f04f60ab41538cf319ce33c49498a0b27ea0b445a74cf1854a09bc9bf82d699cf0a94137953f1059338e88984fa99bf0d7c4fc4c579d26417c2069060911b223462b4cdb9c763c242068f0a99af44cc27d4cd18bd218ca667cc8f05523492665cf35217202a265fd4ab195d32ee78b82a91fc932d678f82a91fd532be78c82a91fcd32ae2ce8c4f0822374a64fcc4f193334945e48dd2992727ac1c94a25804616f4a0f4813944a324c4098e709927102c2068e748dbf18cc38785b888ff11fc36f4c47988e27c257dd1210e09250e05c80b51285166e7838f1f1e423c5c78d849d0b35241e4838afb210d32367bc8f1280031b5c2dd8000990f17840674c818bd2160c3194c77a49e467a59dd221045d25fe15382ad1db63bbc71b82e11dd10b8e4bf919285c32cec17182e098e302949bd4c6d9f4e0aa476f4c6b9cda0aa471e4c619e3e3b7c71e8ee717923c5a62fc6c50e091ff615287fd0b5600323fec1f703de49040e842ef85de50943fe4c5b8946428262bca090c5d312662482a7055a3b92628cb6118a20bbc4c1835712f1314649982ef13f53136118828503e60d1c2f485b8807b00f40b78ece98933c1c1548fde988b15b42b8871728c5245648a8568987f0c845924c378022426a619c4ed137530ae9ca82d697e707dc0f781d4974b137c0444b538ece1d743824b5183f6448c2b34b4fa72a0b6a59ec0552956557259dc2e105de2e9259bc16900e92c5e43f863295f742542088ea290ff1e2c36a873310fd2bd62088e3c942b0c242dc4a118c0e2826890816a93ab1cec19b498faa6a18c24bfc3410fd925f60fd863292f71384201493b94ea4792170c0450b9209ac01185bd05c124c6333879e924f174c17e490b80161fb2464c4e1272d0b860c485f705c24632459c0450b923302300c6610c0122b63338ade911b1864048488b8302095a444c0970191221e3c787152242022406d8641226121fe0c085b88c03180433281cb0b71213e08f801a907320e44278931027624aa427c135027224f241cc93512fa04cc4a2481b96662bd44ea4525833214923fec2ef16611fd64278a428fe71f141a785d10c0d1fc61728af68fdb07cc187451d8a3a06d23f5d17f14d2151c59a47b78e2e149a3d8c8f30ea24e920cbc1970326006a2cdc6d71aa209a4464879d0b351e8e684838e8f3703a406f84668ef7174c9ed477986ae222214bc297032e48fc16c477580b6015c03a47718b7643aa3b5d2e702be124a3b1c4a91116457c4824753a3a64af40f446ff805a023a37cc6f90dfe3e7c2518f8e8dff125c24c8f948df31d4c7d146eda09a18b2372c075228a023a010c0211411175e01085d68dab0084493469f8042284232fc02128e517ce010952a8bd30084aa045c38042556a2c3c0212aa9160e01095588b030084694457f804249fa2bec02122010c4e01083128ae70084a8644c98042197a23bc02115f510d6010881a88470084a4d43ed804217a21eac02127b9025e010809687a30084a5143378042513a197c02116a10aee0108fec84470084a674207804231b2102c02110fd08060108c4c83f7008470041f3804249220e7c0212595049601081248397008492541a58042451a0c0c021233905b601086ec82d70084820411180421b9206dc02122210346010912481230084881408f804243fa044c0210ef501d6010820680e70084a51934c808300845048404807b3b7c1388e3c804302240688021196a023c2c1858100ea4e5c2058091193d008650a803d0da603440108073195e1d8c2be85810ee2010438284f5092a130425780db0222338c678808f0cde31c401391388223034403a802104021dc40b5898f0cde04446d4416b80ea08043b88db902233d1c2e1834e81b709f403a404186a61b4c068857d0b0213d43818495196a501402085bd00520f7c41b879d0be601d403180210afa160459d8b3f23022782068d3df01b603440108583166e15fc20d8b3c81b74e7c6f040d180ea4f446ee8435007a37d491e802100e632bc2be85810b0613ec27a86d3092a13042578cd71bca045c0448cb50b761a74463808f10d2326423b80d1004a0fac1f6890b0f2d03662d78608811f023c03a40d1811a022c6e04075807a01d43b1877101121c1450a40898cce036203bc6710662069445694ec807b15f42c0803d09e901d60398caf00ea12fc9e98075910e01dc12c827b280a09bc06d808900ea32d42de8029008212541618c6b011201dc13d8cb50b7a09bc06d8259280a01d40148041092a0b0c1ed82050eea0b6c1a98073195e16042c184af18c2045c0688df918b6100c9d7803f001e317ca6d8095187d034633781170b7a00a402082c300420f7c11191a7131e20d441e88690fa22d3c886820b25e901d665a85bd00520f2c10f804106a600840398caf0ae631146158b5308221fc46b784a9120a22cc41a883d107220dc87688690fa21ed4452879d0f62360403a85f90bee18ec06a86bb02da05ac36986d50222468c3cb8141095e06046b0913f0d3e)))) (q (q (ReplayFast.packedGroup 6 0x2e143c5873929020aa42eb8db920ee101c321886297eb0f448c84b85807a0074152822f00122c34005800727463c943ee8cf313de0bb41dc94810552380c3198c37080e16cc3d1830f0d9e19a42f44b6b965e1a4c5e54b3b962227fcaa28ba896472e6c502cb250d262e624f7c2ed167600f400e82a519e6493c3318ca1228619a406f8b0d1ac234f4114822f0c6632040058619068e0e541dc49e993d22e145b58bf5167d27a65918cb513de27a40d98a04996b516410992e1170d2c8e5918cb513c10d1e1a387ec9b7331acaa98404994307c4101810c96770bb4679924f054a007401e866327463c94117800900162c341de83b7187e18944bf81fa92cb259414042ed807a0bb46798ca1167600741528dc1045e00249628db8967700f46508cf3249e00741528dc9274608bc9fd8009076e4b1459d943c9b9300f46798ca1003a0a946e0d24f222a4e8c1de8dbf842e074a6dcc3c7249e1ce43a093a3272a4fec04483b7287a0d1e1a38341050136a60c082ba967716ac59d4915807243a426089148207042408180748553204c154898e9b4718943c587391b2f25fc0444d918ece0e141a64d3187920b5c16c80571a61363602b825497ef003c5fb498f931e1b6672084110db136162b8856d095e48aa6c1c78d09f50b363c48222807b0b3401e4d818d9e13ea6bec669011135de2a28a1a9ae708549704d6f8ea251349154d31830209524c7cf231e56103c71f42cd9a62263c16691bd003a0a941dc83b71ac31d2469e4d5b975a14b45d74d4f894a1be26a0c6f90952430a69ec1ef03ee4ee2698c98f059a441412091bd03ee19141e48d310f1650f40f990769a6b2cbc94389f89a630b348d9898f220a52ac11e8241237a07f40f781f70c8a0f2400e82a5077a4e8c679822f186e074c0058395061e1fb4341878f0f262dc261bc61917f31c642dc4bf7800e30da503cbf7140e2fe25a1c8630d9616e2503cb43140e2fa45b642cd859a34b615292729a5326644c890e11325213642684fc9a4f084c879458ba6da134426d84fa859b263c00e82a5059a349a1c3c411081e428c853849921490b363c5861d0c8a0f2439c8089224225fc117836f000e0024005828127d60904166800d070e218c2cc84fa835f08540d787550b15349e9c0801c99bf2d7c66f8bca97eb06cc5fa4d1f8c8a0f245044d09842624ca681c3d109a134068cb865c99f7487c1ca871d0b7133d676b8e3308223b42678c4b31fa1339e24f84a91e71333e1e88cbf824a464265dced11db212747694cb58e1632be109921298f331e425284a720e531e683784a9210531b62518f7a931f0a9400e93a3079245ac117800b131e31b4a50928305b207dc0f78c3f222a074a636c98f054a09bc6154c6b8bae1012628cc511f26395c2068f9698a33144208840b1ca13146727840f1f19312691d8b56987f0edc1de87410fda50f24c7c2a526fd25fe36686c90b711886310808892fb45649d6438787920a641c385b902d301d4431816892631ba437a808891cb1864170488d8e720b823fdc09f05ad1e7e30e85b88ce700540b4460189c613ea2cdc4e30111028e1c380a327d50bbe39c874101110b8e1b782e18dde1c0404442ad8d0e1c82153d5350c65007600e803d854a08a200ec01d19e60a943ee822f000e002401794db007a0a9c6678cbb18d60ab420682e1195d0ab601e801d12610a9e679801d054a08bc00494db007a09ec624802f000e49043ee82a7055a31e471b8ee91d920c84592840d1dd60b8633385d3235a2234303403d803a0a94117800929b600bc67987dd04b200f465d8c6b196a10441708c6d05c6194ca4080f308b6289465f42e3807a33cc00e82a5045e0024a6d87dd197632d40178c6b08221e7a01ec01d054a08bc00494db005e490467987dd054e0ab471b8ee91dde3b24208897f04de30fc624401d854a08bc004801d04e6180400e82a5045e001c13992930ce60b8c01782ef0fba263c41687fb18ad007617182a5045e00bc004800705de1f74140824118a2191400e8907080a26ec8d984df0c3a25f49f5401d854a33cc117802f05c60a046288653047a08c400e924105de1f7412c859b2366312465d8cb518d652ac2de8caf188e507c36980f9007a23922cdc2a519e608bc004802f05c60a041208c510c8a194c11e924105de0f243ee82590c3a4fac2dc87190b3619a40448863224226ec623906120ca3a4c82f80f91449166e33586450ca60f247678f070cd21b541e8859b064a3c82628c2e3054a08bc01782810482001c17787dd19e2241c202937f23650b8e152822f00160f2413782e318a12bd678f8af51e2d3146137929304f60a94117802f000e0bbc3ee898f238a241c505840508ce0b5c04f922f25ad2d3e5928b5706ae27c2177c2a5045e00241778273169e1806882814f0c3a4fac0fb8600969f0bbc152822f000e09cc949867319ce00bc1568cf30fba263c4168cdb0ff72d3c0fe87f318a10bbe152822f005e339c15682a719e60a0417787fb19ea46cca5593f499eb0a943ee822f005e32343228281047a090400483c90c3a4fac2dc87190cd202243fed12122e91fee177864519ce0a94117802f050208f4120800b0012490415683c919e61f7497886250f1621fc89880cf20ee1fb43a5886313761ff43fd8c4718911fee1e483d1059a) (ReplayFast.packedGroup 6 0x3aa47e289291fd135068618d4123861be2789c13318a1246e48d8b389dcb04942c34b0d8a86151452943d38f020f4a4b2ce3311910f4e1e991f2911b150c29e8bb490ff08f48e342a78cce0a9c446887f1e26116c1e3878b0c4a198c586897f18520a0489993970bc121fe43f8f1308ba223405f8ee5139d218e3c59077019e218a43fc2a7111a3b9c05f8a6f0b971814a4f8231050a1e2c312887f15f50a9e15386670b963c6c22e888d0cd2198c7018965189a338a4b2c88d1e36380c4b282509dcb2b74569882515c1257e20590808b973c644af86051dca172a79cc10b020a01d24afcf131e3208c4142878f111a380c4b282430d8a257c4eb496584ae014c4b24f199e323c6e446949f1e253c663028f1298531e2c118828518512d0e5a18088911b3c4c137888c9cf747bc578488d8cce2232472c3c70f162c32446cf19111a23943c583c70cc618946798b0d045e25fc5a685af001607eca5a48e5911a0d4c05f8e7b1e260da422e8acd15ba3cac4724e7b911a3c641a980bf1e260da422e8add11ca0e5c79c48e59dd239ea446c36f017e239478c888d2652116c3c5866319e61894650822f22422824003891d080613642768f1b15b122364728f1906de223479cccf3248231da446c66324823c9444648e59e3223941b74f2ba6062b8a472c66319e618cc65088e487470e8c7624f23a9820c2a78dc0850df6320437186f89e3309e4789cee7017e29ba777c38506193bae3ba8252941b23cc5064ee98a862b8a773c259045133463628cd09b9306446e44ee58d8a1e3c668c3c719a13b6e7b086dd1daf144c2b34b5196a246226e4c1f9036a063c6e44b8397060ef25e1cbc315c13b4e4bf85e09d934b7c5704ea3846209440c0c285030139c65448e709cf72b84566947d15c539c60f492e7080102fe15280bf045134b669689f09cdb3f642088e6a8c1728243054e5188724052727c1d703b200b48a24e4183ea02a479e4e3f97ba28d271dc015014a2cda50fc52d0a8a287a1cfc39f146938de1c981930fda0e3a719c56d09e215ba5d4c19929e92c4600a937a943b28744e28aaf150e37c4555415d97362ea45b28bbf02ba2c4270ed3111c3938be1878d0a9c3b281c4984b37834a2cda1ebc3370d550d8e1eb8e1d06c627f270ece1d1665389636585e09c3b0d9c4ef4de5878a01d2487c90f09f522ce13288b29a5b0d9c5cc497b804225ec03a4cc196a643241974ac7951a272c1b28ac69937406473d8411202123de80c8e7b04ca3eb246fd03b20161b5c81e40bf854a459c05f458b8b3a31042088d66817f34b422d80bf0cd24ca400e82a5194208bc0038009080a31ac9bd8e030e6e407a05fc6671a5a4ca400e82a51372459c05f406180c2451205fc6630cd234b42c588df054a493c64d822f24824bc405f918b11ed326e92788df0b160a94920822f18ee002447b94db0396038c8e38c2b84820032614c24516192fc600e8eff05563f6a4f4ceff1dea102c77b48df8b1600744f48605203203cc3298259054a116c22e9329202216f446f901329563eb49398e7b0822008c45948df803a40642de86d301e60964205930b144a22ac4588e7b0f3220ec13881071f5a3bcc46f802709a638bc1ef49e98b1603cc3298259003a116c22e93292022199c80c85bd0cc619a4614901329563eb42e48bf1265200746a482a500f2041c8b08c6b0bb627a2614c5bd01e609642058a25193639ec45582710f323eb497c88de97e339ec0118411008a33025eec3a5074e294a586c625019e365a4f4ce030e2632049ce901e8b1734b42c5878f054a27a41b4826f238e4e8c3318f25140e08bc004800b111a2c343f68d0a93d31e3c302828104620a143318a070112088c890953513d1281e39c86190c6527a630282810f1e222c0078247161a44c45f8495f8bd22c5a204cf6308123d6a2c5ccf30b15249653389248b17257c1cb801d054a34b492786631942199c22e866927464ca45ee86330c3217a427d84df0d9e26e41178cb5140e002c2c583470a560e544f44bf19c0648044b24bdd994230a2445c231050a095caa9888a970f00e49dd8143162b42e48a1495f854a459c00e845b265243f49c3901e807b2e1c58a8bf128e22f7200ec01d1bca257c70e803d04e60a946f28c2b054a379400e8ade9c3b0a946f2937e9c2f25fc1a64e0da2b64b4c2744d03a55e053a57fc4a71d6127764bf835091930cdc681481b903623241b28afe919323244ee4df989ca022219dc33b0ad9370661b839498531d143a487391b81007601e82a5185200725d1ca4d17462cbc5dc813307d63dd200ecdf9194200f46f2801d054a380437586fd1c1317a43184e018c0e4b5c3a0873907a937e68b5801c97f30f1404480d181a22fe26fac4fb226645d26f2c6670079032653a80c89bc32e2c9544ddd8f160bb40444dd794ce2f342a78a4c807b34b401e4dcd8bd218ba4ebd1d70e0a1b1412b48c986b2275a38cc9eb0e3201d409187ec8e3b27ac79b80748e330f144f58075072a1d9c38e87190b7223242f04dc98bd21c826e0c58b011136e636a86b09ac34d1c31740cd812e033269ec19300ea048c1ca4cb5866e1ab2339c00f0ce52e1626f84fa93df148c39042ed8bae101c36390768553444c4dd403d93de0bb401e801d054a33cc3ee93a31e4a08bc0038009161a)) (q (ReplayFast.packedGroup 6 0x49b459247ff98a2263c38cc3212a251b1e7bc8925136e299c5d1453b920e3a4c522926d29a90e265098719120e31443ff898e870719fc153862b070a0e0c5a883ba86531b1c06d82a702ba189c4bf862b017e0f1c09e87f50cd2198c0f980890e0e1e148fc8b4d069e52ac48b8389271e15b48b48a1d06c63de44928a6706523a7c29d8693179928762b6882314262b1c54f8a1f231e0f4c1918a8494273c6450e47f5854e0574313897f0c5602fc1e386690cc607cc6e49149233d1b1e15380db02ba189c4bf862b078e1b1c1dd8305070a18fc6be4719a4da2a1a363c3af0e31036e153815d0c4e25fc1e386c70fea438c34380da8feb1fd40ae86c70f1e0cf4153862712fe18ac05f83c710fe493c33181f30446436c2f0891707124e3c8b49149045a467c0038e331426100a51dcb2f07522932509c4d90e0e1bec2768a1314762cec7a28edb04be2c1a59dcb29176a0ea45234a3b948a249453189b70e3a28ea522cea9202e09ac84e4a1395322a7caa48d40922f4c14188487f817e47e23fac0bf27251b1e05f837488eb245c8bf40bf854e0afc05f82790d8d02fe153862b02ba1b1c1b4887f04b20f1c05f86530cc6116c3348667196a1fd4867834103e6022486d82bd08ea17823c2d37b273a0054887447587d21c1c994924f01e613ec27e84d909a612545c384d1233e14ac411856d09fe1c7c887810f08ea29a48bf94c316ea245c20a8c3a88eb1e145ca8c9b15ce11d4438880f05ed1e165f08b3b0f0a2f4a3fac15d0d8e0da4153845b09f6345412282430fea436a44acb6b17991fd627d8d9d09f91b1e0ae82a70c4e1b1c06080bd11de436c4bf87eb848a439a38cc7c909f51b1e0ae82a70d8e091486d862712fe0f1c33486630daa07cc4548ce28d8f0a9c31386c712fe01ec1e3834f0696439c15a81f503fa057c054845b0cd2198c9ce80890e3e0fb2363c2a70c4e2d34331897f0cd2385c1a7854d848a313223ec36517650576153862b02b907fe8379075081a3a6a0aec66702b905a615893c482bb0a9c7ed82a7057e0a9c2a6815d0fea05a4140924f19422d343319315057a0ad4334862709f62d0c211876721b613a4706911f071905a62a682a702ba1fd403c807b148a116c33186690216041427d82bd056a09c438c8e2521b6284c23e86c709d207d40ff8169112a332a38cc4fb22ea01ec03c84df22c216bc35687eb0eda3e3438c915a8fd706d40448c93185626c46448d8f14d21fac9288fa6985702246498db51b1e2d5418e8d70948b13f43fac54d02ba0a9c91c88a90c561fd41e480e3238e1b5461547f5854e0afc3fa4879858a3f823fac54d02ba0a9c91c88a908b61e3c43c924f1942198c5a880891b721c1c2768a450fea3c6a43cc2a70c4e15340ae8605247222a422d866310f213b48ab939704e2178243cc87903fe36e22a6c2a70c5615321c8c39107253f7e5d4807493df049c03a454d8cce15344f74fad8cfe1ac24f7d1f9249e0a9c4f783c50cc619a415e82b512160e327bcce9b201609ac840490b921608b278cd06b191939763c7870493df057415389ef1e32030c7bc88cb07760acc8b492011cb93a4e832900104d63a4a7bcc1071e3347e40ae89ef11960a9c15e82b522d245249008c771cbb477c60a9217152a4194749841120bd383627d8b430ece383260ace5d1fc527be15382bf054e189c3c7815d08b6198c8fc822d22422bec9278ca1001202246dc8337086212fc25989ee96a336e425f84c71b7d21e6358953b09ea16bc8b084e882bb0a9c315815c8fa72934597839b16f51c762a5854f182905760ae854d857e0a9a0aec45d0cc60a9c2a6836b16da0dbc37786fb0f1e21e40ae91230ada1c7492782b526520e3488f93bb0fa51c7622d860504ea042c082871c8a9b0dac5b6836f08b61bec302887902ba29a478c826f2652471c2a68085171613b42018907172915362a684ed148915362b8854c90f32db41b5836f0dde1e3c10b815d04f23284927866313622d441708707165e27e45ca8bcd16f62ebc1ce887896db0af41534b558616284c1864a3b94d6298443c8a3a948b29145ca471d854e48e43c7912317f24e7448e871d272d1b6e3be86930db528f65458ac30752288250ac7170d15245e51e8b3282bb0a9c315815c8feb3eb43fa4391852a28541c8415d854e0afc0ae488d922e2c8238ec07b078a4fcc38e415d86de0a9c7bc83530f1e1bec377845b0cc63c649278b5516da4874891888d14ce3f7c096808509da53447d693d902b93f7e53385850ada0ad4994838d223e3504268856b29a248ec5ad4b6d854e2db47edc2b524013f66a74952896db0dac5aa94d71e32116c3028353111a45fc5ba94c31f5a13b41f080850ad6298c2c4889710ba47d41f48c5116d93eb60ae83a9164d2d563318f19249e1bbc3c782a71ef216141a98505042e31dc0eb89b116a22234096852b1f4e54c491d8b65073a2d527d3c9df24762c6a5b6c9f125fe48ec5b6430985260e441848f349f2f48544ff4f93842e156c0eb4f799ef20b041534f8f80f63cd479b812509d13de67bc836e9f1b1d9c0cc871712f617827bcc2a71ef20adc9004f799e320e5c446c35308b6328433182e10e0e3c6c276888d17c227fc5b28b3528d62ed278dc15d0a862f8278cc27906d506562958a67032a298a494d0172126) (q (ReplayFast.packedGroup 6 0x253c15a86bb259e50cc2a18675082221e24a8c0bd015631e44a84aad8cce0a0460a8a9494f302f466b8a788b8f199c60a8281017a194c00e8f31200639e47d5900d12b22aac55685bd0b8e06224a8c961125a25744a889529d33007456b495581f23a5421c8e989273257449c8963074625527ebcef11fae0aac80051119e622a5263cc9c31546261c54f49ab81da26aa0bdc17b128131b69a98b2497d331e47b98c6d1efd25465f48950a21b28fc4d9835f14a1440e2a183d2a20341c447f8e94a0870c7c8214a79925e29e287fc34b069225fc0fe861b1c8143ce0fe8e40a1db028403a50eb93aa1ccc2eb9076925724ac55250e3965e27e41b28bcaa1b3289c059896aa19f13042b850c38bc22fe27b3c31d064e3d9a495c3a71509083e10a820f125542c635385b8812f025c06350a5830e0d5205fc0bf1529428e03689c2a1370f442455095852a16e21aac355137e4c325e1cbc314dd424e8d581cb230d251605c80b51289421e3c9908689cf139c65f50878f1a18d2819d4ab2065420e4f7830ea0d7496422a50658e8e15c2830c0bd08c13b967728074a09b08042dc504192fe0d3a819d13308022a242ed834ea02b02e405a893885bb193c07782dca013491c2dc50078112175c36846a192fe0d2a34dc0230052392a2cfc6a10b3e1a6a1adc5a701110d561aa89df06b62c6a3cbc79713f13fde09383929fdb27bc1884feb897e15c211bd0ed046d3e465cc85ed172d2f367f584068a5f2e6c5ca852f17252dee5bd839d17990a46148897e9da33e4479481ab1da13e460d681a71f213fae8ad85d68fff1cec3998d2c8a17061428541c983ea1ffa0e0c1c9038201d27f3c13305cd11c630d84709e1b06642944e9f817a54fc9514cfb832633ea6cec3c713de4a9a567cf5720360c7c7fc49fb93862b3c4fd49ef824627ba6a0ca1f0c691c767ab901120361c747fc46418c82178237cd2eb029e0b7a06dcd410df2129c06d4bcf8e6606047fa480b887a521a179c80b05e526fe7f289c2935f26bc4e447658ee61d9438249af937e26ba4e5c50908a90b9e1738a848e1b41ac3868e9f086e3c324e0cbcf1b3926fe4df89c10b1a272a7f2c3612a853f8e2f487330c5d3f6e125891c885b187c2164f5f9eb2125c7af4ee58a3a3b927c6c583203d3de686b867f1bcb049c0918de5061914d629a93b49e8b187c2194f2b9eaa403c18f8ff69e4b505c3a1934686ab0d841aa89e685cf2cc41738af6944b1e2438247cfa79e1f3c5124b3994022ce40998a568c43527419b461f8c3e1882183c30706a13c6ea50920525453c665ca8b25173627c46f88a4282ef04cc0bb448d8a221232789d3470c593c063a2862c9ddf455c32e4edba7ee18b21b1c363138650d45514ec986c227d237ac3c70d8a17a2374c6f50dd13a7e8358f089c671e4422f47858f0a2e52706c6090c592f3e2f885ef179d36762f78aa08f9f4f3c3e784a5218d365e3c48afa9afb112c99691609a9f1e243a54d2d878e365a51dca3b149d347ea8f808899c746cc8c3909697c32f845374c3b954247245e746098b5a1822615ca9b28622a5a5f0cad306b6273a5eed52515312f4e02a91ac97471dbc3b4868b0a11243e2c8890e970f403c7aa84a92005131626283e496db1b9c3798b6b8bd218b25a8d0031eaa127c8044b07a9de1822563d0f7261529ae84c82da94bf4184832840b20bd29166968a948bdf17bc2f58aa29477286c1738a32944b42dc25390b2943f1cec7044a1da2b60602509c1810b7125964bf90e6924b0cf40f984429247409c81984391e01228e2de93e707bd1ba637485e922ad21fe8038ef10872400a3ffc1ed03a11fd62058a2480ef0c9403b450f8a62143a157c01d055d09fe13f8ca48ec72f74795472b8c4a347a38ec0290ec51bb630c86ec8db3007449142f3803a0bca17bc01d05ed0bd600e82f4852f1a1c77740e781ce0a5a29dd3a31e49028e15b80a2830308c40c042398bba022210fc21f047114d63c188a2879f02f422f41b9817a06e2089c3cf022511761cd853488b70e74395418984ca0622221d0db0c7e1782211c71d0a9229aa1c8ca630e3a2982194c0f100e90a9e7648a6e840b064c1c8415da53e2a6205fc98b05ca2c0a05ec45d054e18ac05f91a916da21fc05e80bf229231da05ec15d0a761b1405e887f169a0d4422d94ab0cce02fc1028328871328ec5e64329a6524524194420596da14ec05e815d10fe2d3451886c506a20814125845b29560d4c927878f0cc6088c38382a70cce02fc1c484232672536c1c644239046485c58694d126b21624038889b11321f5c42c817724a21b642214389a652241c1c4420588b6057429d86c5017a21fc5a683512956493c3c7866304460a9c05f83c721b61c5c21184f50fea094c0038011040a0f8c0a389648feb3f6c153479786c22cba3c2c5450a86297a363cf3d069914ee05e80bf02ba0dd46714389961a2f845cd437d887e0df48f943838f2e20d41ef4329965e29344fc8f1317290bfe4f881331485040ea228a5081b7126c6a790b0817b0a9c06d815d017a030479e862712fe0f1c334866302060bfc04440db88b60a9c0ae80db0cce189c194897f1cba19fc616878f0c7e088c86d862b017e0f1c3c28db909da131c25984bf070647e43fa924f169a148c1a785df071214ec36387ff122f) (ReplayFast.packedGroup 6 0x13444798351164a0dbc1718a09123a1c4c2e0844b1c7a1f4c2d8868b85fe31222d8c52d0a8a296a210c2bd08d2493c8c588fd092a2d340798353025a130425a932f277645cc21086b702920d44345801506de17046bc84ed104638f43e994dd0f0e27c45b485b09c7b38f46738ea89c7b3c8471e8f1f1e2e3b7c2dd8023058531265ca8c4913e1208e41190ad172944e68d980e3037144965c78b9517362c9469389f0a23b3d845c751018eea0d0c19442f185e22e5a86ed1b3295623b488e82d4884300e49978420a18f00e493b50c5967622341c780daa183128c7c04f5d9eba0c9c491468ba29e033c3454fd992fe3f62857d32b133117ee2b285faa13b290c95b8b249fb34eec8b9811b06a13cb615e8039010a052ca8581211e5a159a64fd35f26b642ba4a9cfd9050a16746a48953193d3fa60068fc583ee3cce0f781d0860f0dd41b7822504de3ccc1834b158286051458a4253a6be094a754cfc51d5242347f48bc92139108616b88ed05aa1dbc3b48ef9023e108285fcef905b142de050937aa1673da40a58f3d023e0d42183c8ed05aa07f41838ef89ce34e3c99c843295130f1c2008e71065e2a2420185af00b20e2a19fc33f06820e2c0da8074a15f1ba43564fd9878a22364468fd922fd42b65cb91551605429e1c58350a13f07a412790bd00ae1152446c88d22fd274e1e38d1513a611440f9475b8c761d6a84ac0e923950186030814503b1423e2f486510111209e2848b108ec31d84413508b9cfe339c57a50898ca2160a189c9ef062541660ec907b21a20514973824d0dc91ade3af86b69ca7394c9ce4b1187f23892245c48b23222c44a1b4a7f8c7618e453f50098302453a7efcd15269219f4682914f0c5217643ff4faba0b210e4782430186023c820e2c4ef06e906f60e281bd00e93e86523839b16ed3da600493268d0b1cdc342954a9e8f17442c14df9a34a144c6fc8e969e7702a479b4f2da6be32f42944f2781663b52768c0cf0e953ad694e90dd1d631a1c9644eaf8a7a50aa1c5c07507163fb2750cf3d06a13a7626c909a990f1d2c3b48c869c8329ec1b783c712fe0d4468a81ed03fa390427b84350a3253c2721ce431cfe3b442088fa1034e3cea50eca1d04a533d60d581ad19e93a5e1e891949cff3aa4846841121392b1696e8ac49beb43146fa4019a09e3fc48568019215137d68578499216d316e62d908e9bcb431c859849d218130d661a8eaf09323ad2673c43b087a422266bd08b176928065bd8b2e933b2804553806b13392ab63af8aac99773f2491b438fa71e24dc1c7838d0d0a503263cd09f1f0d2c3e8598f3b087242fa556c7670ede2d0a53dc937271e23ca53ccecf08723e1253bca77061a527432f4a77872638dc0fb949d210529b621c8f9a94cf1a9c39985d7229d28b63b3876f0ee62d0a514cde5061d26f630d844f1fbd26de2eb85b893572bdc587836513b1024e0498e7f214e103c85b45298e2e14a24b1c96319750d665948b5b06b22eca4b1cce71e4e3cb24b0ca1b0166255a4aac971016628b24a9cc4f1a9203e4647495192a20c9418c8f6892a33e2c18b90488397072c84a86f8929f3a8407c8f1691ff0c5491648cba44a2a6a37cc1cb2011171e08f83ec82bb05743c986670b8e232c31382810df22bec89084570cc60d541e39033066e110a465c5c70cce057446584570cc60a0447f9131123a250e819835491ff199c140815d0cc6115c3c988cb09de171c701840111fe1c143628be11e8e00744dc48ff9c0602f4373863317f21bd42f487fb1e8e0b7c67448cb8cce0a0446548f989be401a465c5c70cce057446582a7148a007422b88f88df3199c14086f891f340cc4dc48eb8802100c2d69342910f13bc20146f986c6171e333815d08ae1be44438c8d0b221664386937b014a02842e388a3887a55da443c6f902ba198c22b8667050202f42c8870d292e02fc43cd0030f2f3bc421e900a8df3199c14091a88d4b440447588f88b8f16748388e9512f623fa1c2c94314510a6626d85c282df03e47584061a0f626c4868806082bb171c3c7866702de0a0414c862b0c4e2bec346815d06aa0f1c0c387c50cfe07b40fe863f0d623fb411184c7097e1c1c1c2957910461be43cb826704d22c34761415d8b8e199c0b782990c4e02f43c78afb182a18ac14082b519e6452411691050012270c54286a51b72057409c8ccc8d4b189c890878f15f61a9425f84432aae1c3237cca9f22062a9214cc66702de0a0400e85c7017a528416f86f9079244143fd81fd0532221c3e28be1182a21e20b7c6670b8e1e3c14088a3078e061c3e286c5226607b40fe815f0e0a19fc4a8862b21b6110c2eb84f5098e12fc7f6910f070a55e44a7891702de326c1c48a671d06104481d4951830e1e3c36287050cfe1bd431f85b90ffe380a451c6670502171c3c786d30ca62544315862715f60d546a1900d200639e47d58f310046172445184951b71254633382810451253e1408c15222124ae4958a6e925b0fe427a487994da24bc4de8a7728c229ea0b2c165135519d677f84111c71171e6fa85c682df408c4db8e7d02de3d622e3c0bd0cce0a0460a8aad1e62118427d913312a232342e380f91d2a3a74205895508963a5a2e3c667155a13ec8998281182a171c53c80bd08c24a4c798862b12a6258c4b0892d12ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c44d887d084211d41cd85b1026627b223aca3f244a2922210c7d3146a1514721812d1f4d072e15e81ca860f437498a41cb857e0dd4030924f060e108401e835300d2141448382b508ea165c2cc859126be075c0e5888c8a0b0c1c03085050b321164086935f29791416650879509f6137c5b544758f2a493c9af845f0df203948a183e688430afc0308505007a0d4c9278f1f08420f9c48382b521b9108690e828d247d0f9e23a88191f2e29a42f58534860f0af41ba83e700c20c1c03482b506de0afc314897f169a493c8c5826f193e0d443c68a0c87cf0af41ba82bf0c520814328836f078e25fc2c187ff007a018415a80f3169a493c8c5950b04de3f641a888f309a2036c5238e4319ea2bd40d48420840b018407190dd05723c7c0dc9293279631220efc40b1d19018615e8061251a09ec030c8b708d200f403088c1137207a42cc859703be07141ba86ef06d60f1c544908f08a64d7c9ad93db214d077e234803d116e018446085970b2216644dc81e91936118c229837509e21bec1b58ed1078e16bc91781df1fda4b9c0af957920f603140a541df810a111c7d0868a80c322dc234803d07ce077c4dc89a700c213c49f486fb01261a5c8574061807a11a445b81df1372269c1f38eed142e16447898469043200f44dc88b701261a5415f826f00c24fa20efc3e7007a11a445b81df057e0ad411285990b221bec27882050b473b7c0ec4205810a1a2c8628c9b1cfe4fa46618c5b1f02104472641df87d20f9c01e8469116e0d4c2cc85910b2e077c15f822503b2075c0c5814b26b632f4a0a84eb1b921ad480f89a7142e31647e1815909ae220443d87db11a24ab437093bf1359077e1f483e7056a00f423488b7057e254c2cb859106a6077c1028c9a83bf077c0348a1718b22bd473f8cb523ee3aa42758fc30d72056497a84d701f222044a087db0b450f9e23483e71e4a09bc3c686292242164437d8c869e4b00f423488b707ce26e43c6826f00d20dbc64fc629078e25fc3ff892887cf11a43c68225057e118c31483e70432158c0ec81d7031645141fe8c9f02950f9e231844b08a622dc314865108d21e3411282b5057e3c941b785990b221bec27884ef1da21d2c04285af245e1db438983e70d16420c06d93e91f422b3a792c26f0f1a0f1c4bf90f31a5a0d443878599071522de958803d08d222dc7928fd31e5a0ae468c8463252639040e289ba9fa70a349584f2d911a241c0e280eba38203ac07784029e4b0f2431484632526193c1ba8a091e47092c1b548b788d222dc9ad846301de42aa45bc3c90c521e3423192930c9e03bc12090ab019e27543a58b430aaa22da77cd2d520753b0e761825d1fa53bb648381df13713b163818ea584f61832739ca430a722e4a734c4eb253138f6696836e9bf303e4752403d9bf24a3401e4df984f600f21eac7330e760f52549c1f708a92a36a6e902b0fa50b4e99d865f05a63c8a541caaf15262aaa50cca1915162a347628a8285ab3be416a4c6184be09ac7344b099ce603e477649639eba3942494c583190d17ce2c880da812b172404a45e587a237e201ec2bd0079171e58480f912c50b8e9bd86730be500f601e85c705c64d6c35884f10d5900f615f8f250b8e4bdc171935b0c5a32f44768619007a086496485e5021a164486845e5a0f24d64728403d8b8e3c94316861925ee4d6c4769415197a4d7c17182a512a63cb4079821b021a116492780e1080a0e4c63683011ca20b842c8946d0a4e125471e803d19ce318201ec929161e179401e430186024242796cf250b8e4bdc9ad88ed197a41e46368e519de639448084ea9810a269c0ef8cc327d252cc50b42058c5a186465e935b26be223480f90fb040a4dd475441df934e077c0bd4f2584620a142e382e31e321e443778b6a9e3f086c8844f1984de0dd2754c59316d53a7681090270932408a2e3c2bd0b8e0b8c1ba86fb09e21e342c88ed10ec23aa474e8f17a52629c42314ea986d6092c74ed13722924472178ca9505e2262a720d1b326f2425a2e3c2bd0b8d1dae3b592c28b8f0afc2e3476b89364b8a2e3c2e30f1a18a475485c70df63c94399836f1a5a01a4314897f078e1e343998d2d211e1dac85884b30c96394c80f476b8df613e49608fde8b8f09bc11282b505c61e3431485910b323b443a586b70ec21db438a8713190e3a741b48e4109d61dac26885c720b23f623b5c5af274a1daa720c6b71c8242cc06d8b8e9d3b0dbc2788b8f1d3a036c0428edf829604740eb4ea9856a09bc8d992c708c5327e8588ed0860f0ad41834c49851e0ae4650837508be4a4c32782e10e26169c6bc9096962b493c58a919e85c70ad41714b798a9614f452e4b69837a23c2411d35b26be53cca0a84548d17269c7b08b2885c70afc234924f057a0b8c3458f2d18ee31b4892468b85c60af42348b4d249e328407983532316117c8d985c5042e021427e8823226e09bc1b48b25171e2da43e9853d0d152da617f84208b632de43d989ec88433d3c7c08f891c9a2f247a142e388d232842108c9f084211a465086290d4e1ccc22f85090ffe0b8a210c2bd08d2493c47e83531e320af4234924f11fa2d3465080f306a618a4210845f2366208c89b826f0b6214ac39b8b690b0601a41b4868b16492da63b7897f05c516c61a9918b1046117c24a86b70ec2) (ReplayFast.packedGroup 6 0x493c05e84f909fa086c2cb8591021a442406f803d0c6a53bc962822f0c624e54067800b0bd21d2c3678c3e8bf346342fc4f638dee2db2304c60d0c12466470691210b0527067c889c11529390e2eb840696db546c3574019a0de4234827831500312c3e37986e70bd23fd45b6864b0e661a7a33bcb0f1f7e19da28fc455014a147c0da4c178e86390a494cf631252391a55bc0e5079d067655b8c1703393c6e05e8f1a9b7736ec88950398c423f4281ac7330e76401a39ec73d0e6a06d2811c39b15a94086837891f1ef5147e28f8432a013033c6a74ff7920e204c155898e9fc728b42744e9b93de3a6a7efc0eb1c8122de7b184111c8d1d8e45b889a87571d8c1d54fdb95ae0e9452143ab87562b3274dd083293a1082543cad50736289a3d0c5bf0f412a0e5418a86825304a474d4b9f817a2e7a797c7670eba3f8a1ccc399073d3a6e052851b248528ae9798f2e8e37420474d840f20e9148651d854514550a86979918705421c6c2904f9184b23e427ecc631272a53bc1f1861b000e4ae27ebc63529de3b425cfcb9f02193e464e08f909fa741f45a64fc7a0fa04327c6cf8d0422264a107c20f289227223f8c7f112f13e9e2ad81d89f4301cc8da84929f2f3cf488083509f27099481f4f8d8fda27e2217c51b085d3b0e761826b04be3992444c01d15c1071e06581c711113b4e3128ed311c93cfea5093f915bd38fe11e929287570eac71f4d09a9422b7c1e4808894c7150c53147ed842a3422210c4210fd93cee00e8ad8936f17a44db4f2d8946125c81c4f298b561aba792d40b0d5923e630c88f90bd13c7e1328fb49ddb38e41328edc9803126c836494b8aea15e42bd8c008903153c2404947928e150c4a54eab8302095a5c0d0d1170137e63be8726858716f41614bc790622ee2531c52d178d0946755825d1f8d08e612890bd22b608e2211c2e5161a2c2a1c8c39114c6108a2fbc5c10bed253e4a784391bf10df610a837c942b02242f087168fe31fc4542433b8ada0cec50a4ee58ada06646224edfa06a127481e4ec5a24239726fac3c5271e0e340fb80729bcb37d46f24ebf8c522822757c7431db505269ff91e7029235e2754d1750e193a9687987c494f329e47c04b6d96da4d72746c6a70e661cec8044c138a5a150c6094c238a7a14cc2a48c229c8718a439f8afa90eb21d45d342c380460b0a3b8c2630ee101864f180608abb06442ae4dc98c9a3f6a6d5c78d29d5172e31585ca9b0b06447c943a7874e4982588c64b16211a1630c86848c17466430543478ebe0d1a176c75f05d90c261848392999701ec66548af8b7622ba4b4c3cd12d1242e983890a99831d9466042c38b920b0a6adceaf1ab52c5658a8e8299eb07d40fe8f3a99871d84a494c9f803a3f5a643cc49035a06ac766416f82de3ca2520d14503ad0e661d2839914812e065068142831b3da40c689b0874f0e641d38b80828705140a1801a98b70c3c7fb830c98933dc483181a91e0d30d6879834c92df02cc4b74be597ca19cc6bc439f96420e7c566474d8f1a15543a64bf3803a2b325f3d52f014d2f96a7b90ed1af12f4611e91328ee31b5c3b84b2785d22622516c75f14592c56136903a95134e3ca7b92e894d330dc1c94a4b94d2292a4a8cc351d7d1f6659985e592a21f6225cc4b90bc929a65348f650642406a534c323064a3d5a533ca1706ca3162525d001201e0c9c7aa4a4993de0c2a45bc8212521083ea24820e8207040c5994819916e206452945fba1e217ea506c18d015127b6063830c935b18641e290fb1c6e031e1e383410bd1026e04d82d917e6031a4a9c4f107c124a61328f3e922b19d41f048d1a1be425c84f48b78a72153c5e34881a65200f240cc53714951ffe3c680cf29d51f6e9b08bd08f2b43c401e46f98ec25052370c00b269616bc9b4468b88b213bc593467589e211a22f6c1c3037606922d8c5970f2914d601692088a0b129c86044c980164fba23ac4dd09b63b92210c3c5061508160cc852883970a3c16a419d97ca17b45f3409d89920742030cdab013900f601e91f904f200f2020c73b14cd00f676281cb00c200f44dc80410e02162c102821b08b213bc4438401065e003c00880e100424d7c9178713224e0672102c2bf057a08121f3c6751de9081603081cb007a326c10289b908be03942259143203e3614446420580c232840e5803d00821bbc4dc845f089611447c64041857e00f40e589b900c2081422c85910b2e086c650924f00420104635935f0e264aec80f4205857e072c01e89b909f6137c030820507ce26e4210937701ca112c8a18d8507750f9e0e5803d137213ec26f820500c20d4c4dc8c9b09fa2c541f3842188be112c80f43e789f613649bb856d089648ac1f3420580c232840e5803d137218a4102845f0ca2112c7c641cb83961c0c75281cb857a0afc210806103963284377870116d5108603081cb007a108410d845909e20434070888708ea158c8684475810a15ac6284421839618a4890803d00c20ad489c8ca108be03948a1842122920b9c5158a3b13f615140998e4321123142210c03d00c2072c65082b5227218a4890845f01ca450c9278b4d0b8a08248c5878906a609bc1b486fb0842241c4c789290126321c226891518a2069c1938a348843117c89083e90ca2112c0b585831622422c3e994dd285a)) (q (ReplayFast.packedGroup 6 0xa1c1bd91e88f57437458147198816361c82b46e5829a3a4434c905d12da411c37282691ffd1b960a68e910d324174372871904e23ffc7de85c905e60ad47ee4719829a47e474846e5807e0534748802f015641244b690471b161eac08581050dca3dbc40887188dcb1b9404781f511fa02723d5d04912da411c9548f6f064225e20a6c2a5209225b482382b51ffe3f7407c826701163d9c11285a11f7a09cc82e8fcb029a011c82b84cb9376444c183414d8116007c83f87ab0f5e1ed43dd883d0176067c0d681a720b63dbc26590530796235c6f48495021e05322d0c267008a325416282f30b4220227b3c96d208e45247b7832115092b2e13991dd242125b69948fff15963a447ea905d04d633cc782801f01f200746c59053082216f47eb8f2d04de3ef44b68f6711653f5e114803d017a25627eac27b19493f2e208932920a52b2e3e5869920ba3ffc8fc82751f7a01e405e8107006242ac82994a114e22b2c20590571f5653bca0e4acb803a2b2c7d582c5014e3f727b3c65300793cb613c87949d3f3a7c16f43a994360ea45424edf9686390a630cc611fa939be3c592ea96ab23cc9a48b54986f30dc3cf8c4d072939a601480271db139967a280150b0d330e044869f24ea076a5e7c05513a12c7e2f2881d9ece20747bf4731a26607a404c447d93ea11f459441bf837e0fec1da80c50c5600f43988b1f08d2030c865950b233e305c1754b1fa3f21cc631580c50e6211a24e5c789179e365a398c0c5042e030c5cf46f9818a13f22fdd4912769158e3518d4a87f703141fd821701861a645cf41bf837e0f821fdc62b03ab031423441bf806e17ea0c6c27b20d9062e1b78b4106e9051673284111f95031606283b5031616ac06281450ac633cc1da822f001606343a28edf23de39a4248901f018a0ed40c68745028a158c661418d8316031402085990ac639bc01881bf249e118a0c5c0c5076a1f74062853b018a1ce4331878d0c4a1d1476f91ef028a16642b182ef168644840c681d303ee01cc0c5418d818a1ce43c686250cc602f45a182ef22421d141da8edf23de05147f9903f0317141c27c40c58ac6051467981d880833b7c8f781450b321e342b18457163e0764abc81d5006e07dc0fc818b0e622c4c31480c5228a06341fd80410d4e272a1fdd237161e0fec22a876f29bd0fee02f845107f6410419b9034831b1be40c64731828a16642b18b1f03aa07e40fb81d908b2115c76f878d0e623f5a58fc45908ae3b7c8f781450ac60ed43a285ab1e5a07dc0df818b163e13ac7ec8e68963f16ac1f0849101b62c7c80f4ba5a12e0b743278ba513753cb62cc93b69dbf05142cc85630c3643549db4145828a186c86a85990ac63b7c9a893a303ad3b7e0a2861b21aa16642b18edf076a0afc0eb4edf828a3a7622b912899771bbc03a435b9d3a3cb476f418d9da20ff422a4145a4820afc92083b50c5243c42b1907b225e44940a290411d51051692083b50c5247bc2b1859903ae062c65d81f920f644bc3c6818d000e051427c8a2d09d246b41ad418da48243c41da85630b32075c0c581f921a241ec89791250296131c6d586b70e1e0e2c0c6512f8b3213c42b1934124820ed415f8039148144968788b12a23b32843ca418d831a1c343639174a20340cc9a44cbb8f1a158c25a84bb197543ce37d92c0a1db0f1400e83991a9141ae0fe906a89cf139c03a50c1a49e28a686591f8867f0cfc514504d8f161ccc312866113aa4132830c231050a05aa22fd06108bd42f61e4878b011207ec067824128a942ce0ab83572a2117f606a863b05d217f206bc0d7225e11243e143eb87d63d6a856c4f108bd42ae018803ca14f1164aa750a5869619fc2dc50a1a14a0d8a84fcb61283234d2848d0e722e9423673994708b9b187415b8ed10c590a262e68288a11302f4a1d5083a99a269a840c0890682197a836c27304fa0572831d1e30c0d416630e86431686413c9629475001e377422a504f81d6425a81fc3d11686124a738c59120c24dda712d1a9249d36a62aa939c962718ac01e40f1809e03c250fc4d91c491cc658984630c6a53bc50f93950e621152549ce7115260e32669d09708aa07dc0f781fd19a636a281ecb1110c53e46701940b0f3e44121e0c3c116ad37960ac922691e32c4438b4405880a23c4200438792a20e1c6f248f189d623c2465c8cb151d397e07091be84a30944135825f1cbd3ab675690910822428261fcf91165d236e0ab820b0f06236a3cacc3f248230fc05e8794a013464ca80856c9f7f007456e42f3a2c60b1417987f68a1b1d642864f918426277a704c33d145124de27589368b37165c2cd4cc38be6134479d4cbf808e37aa61fccf309592e162c88f608f63134426c87b0950f3cf491847ff87322a1c1cf46ef89ba32fa256d329017a00f431a80bd007a1bbc2568b8509a202f466194ef0c621ffc804861b173e117c27d81ef09b211525c2c0bd007a1bbc39b873f0abe18c49ca861b011202f45cf845f03de115445bc2e117091eb645b8f588e0300744e744ad8dde493c05e82bd0fba445411784d100164e5431a85ab0c62281c177861b09b612b21e6c3cd008e1eb2144c2c5009a0a2210fc3cd058a013410f416982d20ef2377c6ef249e36fc5a682170b8a02f49bb46ef87c202f461f86ef0e0200f47044c3f87c2) (q (ReplayFast.packedGroup 6 0x2e3c2a481391c565224024836f1ed24d040b38328865b262c52180b30a9e1c8c592935317322dfc17f81b70fc61f9c46a88e928f10a2e2ab83af23a906be74c862b20f104de83c8669078e1c8c5cc9079017e0a2c592898b172a2c8c10a8b7f026e4d641968b910d9e448c044852f0e0e0f4a09bc98b172a08543918b99035e2e3c09b852f28f504de4c58b95042a2e643be81910ab60cb45c8847b28b6148c09b841908961d649528b8c94db30942dc83fd1681253680a8a270166253249bc937274929ae105820d1265276e43e88ca91e30ad49394809938240323e6d0171de610f480843a987522a923dfd0cd0b72091418747ab990e312478881a71ef519565168de88c174d3c0b945a1856a4dfa256c0e314d51236616803c88df274414042f5889639c2067c0cf0121068e0838040829b112c8b040418c6a118c234804101950126679814d2652068c01e80491cb23d9400e8f9519de3b6407c82f504f612b49f88fa485eb053499481a3007a08a20d1c1a305ea3dfc0248e5926523e540a68cef087210f47cd8fa3197a44a430d87370e7e1684100860a85eb012472c8f651efe099c9948f9500463e9420882f5057e0ad476c8f5101f208840458bc91e9610e421e8f9b1f4654747cc8047194e0f346f584d3021e11bc24a848d1f3d0bd69948f95029a33cc76c86310c3629b211bc63508c611a40208384843f02e43df414d829a068e6798ed8829b012472c8f6501f2199c7d280bd009239649948f950822262a060c5bd04d64dac87b88c28097112ca8c8ede80931a647d2821f009202f40188f9508162f3c7cc4049a3f209e410f82710d323d9493987ab1f3201544e880f31f4a3d2c2e48f7f04b200bc6768bd3020e042c08282db1db2053432a82b5057a3d447c58811058a26ac51982f316a6429c0d181ad009601243e680c0829b47e41388279043e1a647b287ab1f3201544e8810517a60b6c0798fa51e9617247bf8259029a3d441628af905ea276c1ab8237101105368fc8279043e09c493987ab1f3201544e8810b020e3dfc01782b11f1620445b094dd21a605323d5c6991f4a102c478421fa4e63d948fc825904e23d2c15a8f51058a0afc76c808b0d323e942e4802f26523e543d58e691f32087c08782d5160523c60188f94918b00ac76347bb88964d422d0c2a5057e0ad413982bd1eca3b647a88f4b1f1603e404585a08b0f2c44277845e8a23186c2888cff059600542c3873f0cd232f21cfc8c526de11543b394f88407080c3bb84548733032c779437b91e22d0a18fd1b70c0e3d1c9af40a7aa62277a039d32900e61d2405386251b1615942af87370e8618ac33184c10f1634b48ba84fb145a2d0c0fd8d8f1b6a3334193839e814f198c03985650abe1cdc3a4874319e618943c5862b0cce02f4696846109820fcc18f83c51c6e029c82c431f86f61eec1cc8a27063e408c1cf431f9de63c847818ecf063e2fca1ccc01d07323bca3ddc0bd070a1eec00e83992766326a3ddc0bd21b10dee05e908121da436461740738f7633cc315866300e60dec509d24103b10dee3c586250e7234b41b791210a760222039c7bb0c5601cc1e383c50eda0dbc1db883280e7199c5098663017a3734230903d0f1618ac33180bd1b9a11843dd837b08a643ac0398739116e0bba039c74b0e2608740398e7ba48213421bdc6671426198c6e6862506f637a689084fa9b9b199c3158a130cc61eec3128457018a13ac6e68ed306f644841b7437b8c4a1e2c31581fb076e17841bd4dcd8d1e100a6d2c009045d284e13787bb8c4a18ac3318a130e26362c679822f24e600240ae843318521eea509c6250f1618ac3338a1321620604a4f4a138c4a1e2c331862b0cce1d2c9d18a13293d362e89086a911511eee80f801d0f75284e11882850e921ce44648a129abb331424f8d5c9b1307dc0f781d286f742c41bd4d87a226313489946ef8cfa1bba2fecb7d131217f45804d61911a0a344d34ba39e6e3f8a1a4cba308a9058e0b18348997f1bdc3594a4f949e4fb44a04c398ebe1d9c3b78cc297831d948ba4ac38e4a0c8c59a4aad84b24522515c285078e34fc1988a8e92db24742dc48cf818a39ea3e9cd0d018a2f021c4c40f04d60ba41e642cf851e0b3c3b7822521cd03061cb83890fa60e4c64981970182493a1ead04d07a91fe696b87f90c0d0e9e2578c3887430e9c59a872324c60e84590484796364a44595452d8a5a14dc5614801831e3ad41c647f98dfa1bac6e647f7978a475a3ddc7bf0e191ebe802900d1cf232fc801433f83e60cfa248c1990921065e0cb918a8a83473c2a04719939618b2372c75f0682108236fd26f119d18461a5869e87e70f243128663217a2ab4075866923664a4c7ef904f19c609040cd9093076641dc3a4868114550dee1a5874b0c650d2e30c86de851309cc93242878c1a46e40ae415b8e8a35820a6d179069503ee023840d20fd03d613b91f881631b14512404d809a0af405880ab0fba414c026843d1f56416c30d8da4809b3ffc026904912da411c00e8acd064249047b7404d809a02c66798f04809b0a948248d8901560534748869920ba1b9407991f904b209c47ff8fbd01f603d42e480b1015a00c482982b508723eac21e8fdd20b60b1438c87ab20ae4e2c02693a90512087c3fc87f702b61844423880107e6) (ReplayFast.packedGroup 6 0x75c78d40038ce2000a169c90701260c9c62842c98c760b22163c2c707f60ad414482bf265200f416e80b705a50b7616e846285a7400443f8a8921390b1e1fd869903ae0a2415f9329258e493c01e80b725d2427480042b38da60e9a151c5bd11850a661e28d3c851714f460941318eda04c211ac76f0dc908ce3b7906a840703a4a0841e58fda3e320f1c0a5085d07861da855c83af02f42d041b7872e43120dac341124906c63b78346835f1dcc17641858c2e26b20c1c29917e905fe99e82d282e716cc4f641318d0e0e2a05fc0bd0b4243ec8dd862e816f02fc05e9137003a2b5c5cb80af08b22e3459280b71726086c0988b031b8a217c89a817302fe290c09b81bf03ae2e6c2b081e50d2e2e3a0bfc0bf003a02f456b80b7226e2c945818b97172602bc22c8b8d1b8a217c89a8173110a219c20d80dd0aee18ec1e189f1033e082c0c2853903c2080c8f487e10a162e6c5b9815102b22d5c235878d078a2e44367910109d6309481c911c82e72e4c4f880ab0186290c17f8e73041606140d840b7817e02f489b801d15ae04c405780b717362c9405e8b970efe27c42d082bf271e34645b98a4305fe082c24040b7817a06fc2aa874d14864ca42d08629007a0afc883938f0f5655845bf8b4f0d42158c4e540af826202fc4f880bd172e007456b8b950f0e02bc5cd81bf148602dc389817316e62c9484e82ff0a822e3c2ac883316fe419a0bac2ff164905ce00e80bf017a2b5c05b8131271e540489b80af173606fc52189f1172a084c5cb87870a8a47cc44d87d702e60a4c1818f35060a0a5411282b312fe434c79e90b914da06e20b9cb2516ae188c8598559171d02de05f80bd003a2b5c0578b9b037e290c5c98185172a14c45cb8787016e2c9484e82ff1d6d02de05f80bd226e007456b80af173606fc59282ff14862e4c0c28b95172e1e1c09888e3015602dc0f585a125d102de1128715078a2e7c4f58c9306123ce48c98293150d02be05f80bd0262007456b91370e4605d45b980af018604dc93e862c815f2c9405f89f1017a2e54521948d1732151c17f872326a6084c5cb8787160618ec8e88d551d6e40ac8c78d27113602dc05781e302fe1d540b98b8e82eb2e54391837726b22c9405f89f1042604c400e8ad70b1a116c5218b8f018636148708b928263007405f80bd15ae04c41da8b9b075e2dcc3858b970efe2c9489b80c3026e0e5c581863b13e205d46df818308b22e342bd81af0a922e3c2788b9916461ca447084eb26021ae45c841af8e161cb4a3888e711d22e4c43b8865249a1064291846b096a52545c74183803a2b5c09883b517360ebc5b9870b072e27c46578b9482eb02fc05e8b97003a2b5c09883b517360ebc5b9870b0efe0e5c4f88b030a561cb4474889f10ca05d420b8b9482eb11642ab947682630e5c05f89f1017a2e5c00e8ad71486082c0988b9b07622c945b982ff030605d495587df226a22648a98b95035e1d1c2af8555171e02145c9845d00922e4434a84ef173106be3c6885d1486060c05f89f104162c0c1e180bd226e11645c6857b01ba080c92687a50e2610640ac852727062e4426d84ef00d206d20baca43003a2b5c0988b9b07622dcc0c181750a8a2e520bac0bf164a0bfc4f88a4304162c0c1e184590a962e345c7857b01ba13c42758b7f25122e42098ca430a9e02fc05e8b970efe1c8c4f88a4304160e5c581863b164a0bfc09894650e5e1cb45c78b230eaa13c45ca91d11aaa3adc815889b016e02bc0f1817f02e71f5c43e891109da182c5c8838909ad04c659280bf13e2082c05e8b971606244489b825901e6239c47487d7113e1f9c432915325da4aac09881b7172a078c05b8459171a47d41e68172826f432c92740bf9d3241e458180bf173218ac5cd8137148606bc0ba8457172607845c641af972a45f45924137817e2e6483c8e990c562e6c4c58233172605d45ca8137042a06ba119d0791d3218ac5cd80bf17322c0c4c587090a6e08cc5c68457172a08541e980bf20f23a643158b22846714dc3848dc510be229c5028df8840742345c941af96ae0ce459240bf835e2e6c05f8b9509e213bc0ba89f1171e2e445c9854908da080c1199495164908ce384887310ee21ec44188e709aa1d3c39342038d2e2c9205fd0791d3206bc5cd80bf0c0a48e43c7898b042a150c1018b930e124384881868d0e0a0d4c1b489f116ae2c94193923a8407262c10a81af17362f7c44c88590a8616141198203148602cc1d1844116e610646b742338a861c1c38f9359231d080e4c590791d3208540d78b9b17be225c42e88990a861e042ba862724721e3c58183c31222080c20c924d06fa2e343218429224634b4044955705462dcc5ab82850e160b1416382350466440c3f786151a5e19b42df89688407262c83c8e99042a06bc5cd8bdf113621f42c2862724721e3c907936f0ab611ac1458d2d0112117c5ab820309b248345c8428b8c7e121427a4175964a0ca40ba84f11486153c4c580b30e464d4c17f81b70fce23a45c786970e5d05d64c59079017e3a6419489f1042248e459287230aae13c42778b8f17220a2c34b813902b24d64196817506a622a460886b0865b15243ea88a70e5d0ca658183c31316244c4888b250e4641e45cc8b23065a064410c855708ae2e3431e89f116fe01945c884eb0d66)))) (q (q (ReplayFast.packedGroup 6 0x964130826b04ba45a47e6426181360964130825f22d23982130c25922d23aca0e3c1c701360964130825f235238d2130c1c704b246a472241c7813609648d48ee08137026c0e38cf31dfd071e04d81c704b2098460a916901564e8447b8229074e0ad411680092062555c6bc89b9271e4d6204dc25901364524494409b838e099404d8cf31db9026e1b9809b038e09648b4916f04c6235c41e87d104ca10e421e8fb31f6e4e4c30d822d11ee00246fe8cff05950dce0e3825904c230548b4916f04c6235c41e87d104ca008c11491a91dda0dcc7da8117057a23dc0d3814106363ea421e83891f6d0dce0e38261182a09b633e8cf084c712540e38261182a2ab449484a9093e026c13182ca84c309b41308fb885973c7c81b42638cfa3f420e3c0011d0a096472d8263182a071c743822d006a3bb4114800922d239f41d3803d087210f47408e830cd2198ca8f89311969071e0008e85155a24a40e380351dda002c00482591cb6098c60a91691cfa12a41149393007a0ad447b8e6b064e045473b8235087210f47408e830cd2198c68f41c784b208b204dce871f263eea030d29301d613bc233404b8c361164a919351037100ae1b98e4d00623e04015804b1f0e10f421b8ecf1f0a041c8968061243211a2025c3c506e63934018804b0136071c06482bf14f1071e00083731c9a00c4025809b1626305c3a18f7100923e2436b87d90c521cfc39b802b1f023d5c2c18d2d168607cc80386d11f0617742058f17016d0326165844d0aaa117a04dc02b06e6393401881a3225229e2015c001009618aca5086250f160dcc72680311f0202f404d8f87190200ac53c865508ae36a2015c0010056071c06588c50466031422f409b887a10dc76788c51f09012e1b98e4d00623e047ab804b1f0e10f421b8ecf1f0a00ac60d861b0f761224083809b27123e0c7c4840b016d012e1b98e4d005e012c15f8635017a0322025c001078a3e241b98e4d00623e047ab8a790c3632f43198653017a198c33482b500fa3d3c7a1825f058a0f1c7c1805500950f1ea0182a2878b00041b98e4d04fa199c30443c38c364e221b9d32906e633cc7c08f571d9e29e421e861b1f0e004c31882f51ce23e243298f83088a03021bcd1b3016d0dce7c08f57056a0afc7678a79087a3e1c17a8e711f0646cc20680b6852b3f6c59240e7851a0b643b480e685270a5414989648663381432e4303928a25bc513428b87861d6a0c9c28d071a07dc36f40e7851a039c1c98193044a006c11f82d4850b00047968280840b191423241f9a11211a20f8c87513e5062653591f713650006994818909aa0cc4142818903e2350c13185e3046207e42c58281000235ac6cf8a2a83f306240f88d43078e07e45a740018b3a009c0c481f11a860cc42de828500021dc469f88b119fa366441d8d5d07bd07e60c481f9198a062419885e319d20154954802f03e2350c1e3822f24aa45d43b29107098e06fc5e29363029a081469a84170516358a0fcc3c7031207c46a181f91b3e34fc18b922d050907e60c481f11a860cc42f183031ad507c69d9837306f206240f881f922ce31f405a80b3248214ec0e88a2686f30624620837906620a142ce80230bc6162c1b985bd1166194c8b3823718f90de6198828504ca16741e380f3262e10ba1b9c1890662178c1e28b132766162c9ac853b1a910626679936703120cc42f18285078e0dcc8ba87651b3e14ec1bc82c51a4a23fc690437987922bdc1e383c915fa0d5c4ec43738312348c29d8285058a0f141e48d8f06e636646b8837916010dce6c78c8903e207e41e48ccd03a2069c51943038eca034a0c4c3310b3a0f249d98189187a104405b4189850a0b141b9853b0606167419885bd0bc60a1401e93b30ca632ac0c48c4e86070cc42f1859d050a08c41e4853b1d3e323c13c8c4f01f20c0a1b9c01d07922b241e283c91626530a198c59d050a0f141e4837308ba0cc46b38cf3196210f421c8e271c264ccc69c82c5083a00f49d980bd18ce03e44ba441d850a0b141e283c929861d0c220433199e60cc42ce8c7d08b610f420e8d6286630cc4679845b08ba14ec2ce83c503e207e41e480b70cce0f749f489a71362293c059839b13110cc66798c2f06611176679853b1ba6167422d8c8f087a10746e743738a7611ac6a48dd306e6116c24043739a9202ac6178d7506e611746c7446b850a08c41e28777013e11b42428c2f08d613566798c7c890b1674055843908b612046258d5689030f24456446d878a1ddc1428231013e0f246b38d39003a35fa235c3731bb2348422e8d228663116c1b98c8319120a141e383c904b60cc4933818d151d117600e8285078e0cc4569437384f60dca22dc699194111061e38bc11b6110be02280230b7a172420885f88837164442643cd8b2212fc27a8e7108a20bd42c884bf09b2137c1fc83cd261e105c34f87350a52159a20bc4bf0eda1d0c9b843cd8e7a4dca1dac63f0d3d0e9e8b48b1304510e8e07c8940871708b400593bc871312fc879438398ee3f14a9c814f0fe10df6206825d1bde03eea0480fa868f0f2c023840d07050ce607c80ba865b374417a8dc685ff00a425482fe861312a41844329958a2aba08ac1a7004a0454338837922a20502184c5bf022a19c4992430399320a1217fc7a112090bb605e863085bb) (ReplayFast.packedGroup 6 0x284326c3b508bd096e70393b31b6e161470d80431ada15ec2bc8d1d04b60fdc69d82b517cd16160188df3087215566798cb8885b15ec2bc8047081a0fc2098c76702620d3204bc035012d105e9a4872c87d70fac31286430112160c89084f287d71cdc1ecccf314250d7656b896b14de2b84569835d15b90f3e1aa8a3106c50b3e2e28a24855f073c305425f817a2d844698d3480330f7400c425d99ae2ca2105c1fb08020cbc0c7915a83cf079c59441fb8042100a0f3cbb517562eb45bb882916b5039e5ee80e7121905e60ac8416820301b4108889b113a1f5c3e3817903ce040204ec2172196041c04e419b83ae4812086c0890e2610b2019c46b005a00cc0864177960a039e0bb81fb148e02142b5819b15b202f45d88bb308fa2e3c07385eb16da0f8401e8f7c81cf097c4fa820b03362b6405e8bb117661e0c23e8b8f0bd64d5c46d8bab16b6120c0738a9906ea47e412e40e781c6039c71f8bd116aa2cf439e425f97662ca43598bb50d2601220fdc17703362b645d9847d01c602f45d88b29224e1a645c782cf037e17ac3598bb50d2642120cdcbb308fa02f45d889f5003a066c5d7821303f62e3a0cdc19b054a02f4132419b854a11f40718b2913ea291c042856b074a00ac1de83b704be066c5d6853907b21f9440282ae8337086c2aa819b09f24bcc26e807484bf27d452380bd17622ecc3c1948f175d05de594817715b2097c52380850ad60e9401583bd076e1c541e780bd17622ebc3c3871513ea0fac16689cd16b50fae05e8bb10c6e1b621e7c789003a11642778b9d171e2eac19783ea84bf05dc05e825f175e0996062863484bf16141e781d7236505de07180bd17622ca44fa825f175e1e1c5c793ad1132229c0bb8a470186449c10b8daf00c647e403c807b14522ddc0df846b053e01d45da8cd70a560544385945f22e20c944be417793ea02f45d88787275a226c3eb89cd16b605dc54c836904c905de038836102ed097e2c8821b017a0f840eb9535007a48143268ff50cba1a649c4825f221115fe9b58047288d0ed62cc857e841b289c106896a800300041da46ef80021bba3bbc00118711446000851086f700041bd477580024462103c001040d1dce0008e3a8ee300043fc40cf8002033a1eac00107a91db6000903c863f000418f45ed800217b2273c00109cd1d960008cc28eb7000476f4611800218423a7c0011cc91d1e0008ba48b3700042cd473d80021e5239ac00114211cbe0008e42867f000419f472d8002334a393c001161d1c760008e9a8dff000445b46e980022922372c001136d1b7e00088f88dab000477546d180023e821ebc00107ad1ae60008f968d3f00046d1468380022852338c0011d7d19b60008be48473000411c4475800211d204bc001012d0276000809c8cbf000474b465b80022da225cc001097118f60008a76837b00040de462f800226f2189c0010625060e00081828c47000484746218002426a30fc001179918560008b6a8c1700047f6460980023d12302c00113dd070600081c08bf3000479745e98002187a216c0010859175e00086208b8b00046a045c38002218a0dac00103690bbe00082ee8b430004374459d80023e3a2c6c0011e71162e0008db88b0700045a1458180022cda2bfc00112f515f600088c88ac7000465a41b1800206c2066c001019915860008e008abb00046ee4547800231aa2a0c00113a914f60008b168a770004504453180021dd2297c0011901149e00086fe80430004010450d8002175a285c0010da9135e000869e89ab000432f4489800217a2242c0010b851206000858288db00042c0446b800215fa21ac00108690fb600083ec87a300041e8433780020cda197c001065d0aee00082ba88cb00042e24201800208020f9c00103e504960008124834b00040d2416d800205b20b5c00102d511760008fee82230004088409180020242047c001011d0226000808880eb000403a445b8002333a220c5d3088111260008cba8883000430387170af910be0fe941a883b2af42f58abe882f18e48fe844910c222e443e94430cb504061088100879309cc11443c5a13248121d3c31d009a0c9c7b58e4908223db218ec31b063a01221c5c0af26b21c721c4cde515350e0e0368830853716a414d4373800215f2068c76701a107ee3f485eb0a19027e16b81fb013d0b8600086111cb9072e00481ca859f038c85591268597189c322828d243644140fb82410b722fe43418dc0851f000491c86050f1e1914382833721b6090414088f122090a1600082e081cf0ec407180e684cb4a0c11e82cf14e1098e11e9283051e439a130c2b52365072e00a81ca84bf19248cb82c10ec109760388e4a84a3000410081810501071e14086fb050902ae22588ea813709648fc8001013602ac1348c1504be098412e81c707b60964114803d045a189c00486690cc610e421e8e631d86555c6bc951f142a34b4890836c815709740e380ab04c20f6c04d82591cce096c60a93a104a24524114803d056a395c72a91051cea0b141328327063631841318e8e84cb0e0c5174263845a002411483db007a189c15a838b271e10cc21c8ebc84bb026c1338c1504ba318412c916484bb026c135825d04c2071c07c8267182a2ab47a480ab07b609649c98251034e0c9c114803d070602f449e42618136)) (q (ReplayFast.packedGroup 6 0x15ec2bb857515d6115c5784003a6520b0c002808101560af421c84850006368420b8dc6800712140558081000a000c15e8439087a009c07d82c308820cac6ea872d065a370a220cdb30e5a1102195c485000a000c04080ab0b7e03ec191832b0db23884239866f10e221a43e888c71bfa1a7467586d318e50cae2428005000602ac25c82690dae0cac17a84990db237ea24cc4730cde21a44638d50890b02ac04084b9000a000c21c843d01f60b0c7148dad1c1e09a436b861b065637fc22584851b2e3b1431644858af615e42ba8c0317fe13ac604444185ea366a055c2bd000a000c04082c31b2a36f40558de7082f0c8c2ba841681f702041618003000a15d407d8d95057a36f419180ab1bce105e2c88b2e815715dc2ba8725035a02ac449855081f712e4001808105860af407d43cb8e920a0e18f862d0dd61bf424440fb8cce15dc2bc857501f60c7c2c886eb0dfa18545d784ed0ab2306207dc439087a199c6d68e0f197a1a643b080cf18c6174c07d8dfe81571c940d682828103000c04086670156174c30384170cce174c30385770af215d422084ed18320f2c4a544418cce15ec2bb8575181e2ff41e5c451088102ae67984b9000602043338c970586327405583cb082f15e427884ef17550f2e2bd85790c1a181c12c85d518ea0fdc15a8c7a8157327464585790aea105c05583cb17d902ae33385770aea13b40558a0f0c0e30842ea835f29fd105e2ba8be30797103434c8c30815711ec276934919bd020667982c31916325c00184b9054a001465982690dae0cac64e80ab0c3618746518c7b183e215c41f8803106a22fc46b82c5186231d413880808157001467982c3191632cc1e586d70aea02ac15e862d0eba1cfc6a7878d179502ae1e58cf3192e32cc1618c8b0972001436b800315f632cc645826906563274316841703ae437432880aa882f118c50b899708a23c5c11f85a70eb50f2e6798c9719660b0c64584b904d2001436b832b193a000c31386630cd22bec055c3cb195a10dc0558ca2879715dc2bc85750b2239c461081e118390cae2058ac707dd02ae2bd844b0156117c2758bfe8587000c25c8cf3000a00f432986270656198c33386690796325c6568cb3086e328c16193b318610b0e2bd80c105863274a8e8c74879702f4329857b0aea0f2c6f68de70876377c20b93b318aa03e42078ddb089602ac4d284eb1345105e20b80f92766315220bc0bd0af615d44d0845713350f2e2df843d0872009c7148e0f075a466c4828e1f106e4ecc1e8879d18c616e413585f6875b102c2088dff21f2318a195c03d0c4e2c4c00180050aee15e42ba832b0cce19a433185910af215d422f8bb903c3160c1bd85150e2e144c0f0432b8b22303c60c84ed112907862ef841681eb02f422b85531345000e15e800519e612e407a8003007a02f458981e1192e12542ba8dbd056a4ecc62a80f90b22159c4c0938f16f5000e25c800519e603d40f08c97092a365415e8dbd0646000c0cf80b30af60ad41d685710ade4e3c195845916e90eb62bd8577075a1d345d0845913210eb62ba8b2e8007001467984b901ea365424a81e1057a15dc2ba80030b220eb43e98a4c875b164415a8dbd0aea159c9c78a0080070ad46958495057a36f419182a50a22377c60f861310ae200c40b800314f635ea0f0c00519e612e407a84951bce12646f184a719aa048464b843b1bbe0e3c2a58575056a0af401c8cbd0d6e1d8424290bf0f1a356c52681e117750a0e152882f057a36f419183ac81eb128c07a8cad0946127470f83cb0242125421c8e0f05060e3e331866903050a0e21c8e0f050637fc090803d1b5a03ec6328c6281f7099c07c80fb08590a0e26c80aa81eb127424a82a5050632a42c8851119460f741c78c7b183e215c4288803108222fc1628c75163a32741f7842d196603d4618438f8aee15e42ba81d70c3a0e3a141c49d092a0a0c21c82b51a6e1444699438f88d207e45f78bed0cd2144c2c14283893a12a424a8283071e1d2421c85930a22155467045938e9233742aac1cd0f710e3e6e585110872371a141c49d0952125414180bd007a10e41c78e0b1b4e155465e438f8aea14446d0859106462cba141c397050612542bb85790aea0f7421c838f0c36144467080390b2239c417a8bef17da10a45d1438f8af215d47058591071e11a40fc8bed0d0a189c3348582897333cc002859318fe4ca46a68795092a128c254849d1aca331c6af85911ce200e4090851108d207e484a8669097211523cac0270872356421e8d650b220bd42348d530cce35a4396c40b120a193688b83ee8b2733cc63f85931ab24ca421c8d4c8b2702f465e9329007a35346a28555087a35922aac61b0e7e032439b84811a5a1ff228bc5770aea233a1e5c4a30952339212dca9f05ca2c2a002c0050aa904660eb82b9008100163268e1b265237cc21e8e2d000a0bd470340bb88be54642c98546800b4ca46f9843d1c5a0f2c3268e1b04b631a400f8047081a10b442487c10a2e34ec110808b000a1cb415286d91ada388c07c8117023202ec024804d033e4eea396d3291be6186c12d8c690af6004c3188e310ca603046b645178c36075c15a83850a2e18ca36cc4af0a21193621c93291be51616aab844b01420294326425b84b6015401785851c36186caab844b1752) (q (ReplayFast.packedGroup 6 0x74c0fb819117b2115c4114081804e2a04001857b0aee15d45f78bdb182206440e981ef229a14242d684551fc612cc27e851909ad009e0148003004e47b49f190dd016e3532013c003004e47b46ed4027800602040b5802702da199c6ef803f8c3632f4a0b87330e76080414e94f31ca611342a040278af615e4010802707e2341c62a803f04ee1e9a0b5c0811bda0fbc422889110921ed40b68ddf02d63154023914904b233646a6416d9086214c60f93e31a5505ae001861b02d6142c6a680fb0c56010c3569239088505ae30d802d000615dc2bc85750c6232f4a0b87230e661d1439d8de71b7a06b42a884950282041408581bf040d05062348463018a11342c18a58810347b40014029800600a4637808123da325a09fc0030aee15d45f782eb0a2a135a040c003005231bc26380810257162c76d40818102000c0148c6f098e1d0c399873b195a10dc24b8ca31952186c14e93450242160c325838f272a10c40df93fe8103000c0148c6f098e15ec2ba8081268a19f426d812b0e861ccc39d8cad011210dc2848ca3216e2ff40f18599089104ae0148c6f00064d1426c8c9d098e15d465f8d05196613bc2058be28103000c0148c6f098e0204651861b01ea04ac399873b1ca611343b2412b800600a463784c70253162c65e40f5800615ec2bc85751d5e16443a186630cce19a42b38bfd03c2302a040c003005231bc263857b0af215d420c8437195a3abc2c8874326e2198c33386690ace2ff460580338c320782014c033092a000c2598ca929c621b444788710fa2045c07a8ca30c3604a46568081192e00a42bb857518fe03ec15e8c91035615440a0872306360c846428c8b0df604f2094c033097e000a07ac033000603d425f8cac81eb020421b8c96810300cc26180028067000c0198cb3197e1bdc1ea4033806632b40408c9d014a325c25280aa814b30b40014081806632b40018081093612946548c970cfa13648bb83e2810302946188033195a000c0408c2d192d02062088080814b00cc65683e5192e12941f28c970af615d421b8ca31afa112c05080a5076a2ff2040c57b17aa10dc2258ca28067000c0198d17192d00ce019849f19524c740014033800600cc64b8081193a1d0c65f8cb30157102c046c64d027d02061e680028067345c00140278af615e4a7040218af615e496d400589b2112c201894b025216640104003800633cc994808d004e02ac64b8cd5025600cc0408663000a13041e8865f234a136c289808881034ca40558003004e33cc64b808d19aa04ac2c885770aea445407a84691b7a2bc40eb82ab1a5500160019329015600140138cf3192e023466a812b0b2213042ba80bd1a9a0074040895515da34341618af2825710ec6f340ab804e10e405540f58066445431a8fc923b502ae013808d000633cc0028c6f01ea128c656816b19e600140018027011a31bc07a84a3195a164424e8ca9024215d465992cd186210440558ae481eb15d421b8cad0b22130457680ab803a31fa019c6690e7e18d2013c08d26520cac0018cf3000a328c6ef8cdd015637dc21e8e0f004e164473884c108a6024470a80f50822317402a92a9021600ca07ac5790aea466ca728bec81570cac0018cf319464ca46ef808d19ba10f470785750b2213042c98dc7012238542058ae5016a0aac4d081d71a650236994832b000633cc002816d015600940468ddf09521cb46fb80f5022b10f470740f58a5604b42c880f5065a069c08a801d1ab104562bb857515e22bb47d38a2681eb39c422985910aea44543a480bd1c0635649ed801d03822552046c00519e6000c1959329015615e42ba8439011a125425084a71bc6379c2c880f5222a1d2433186691dae3534044801d09b62bba07ac005265233cc001832b015610e46de8327011a129c6f385910aea0acc6a6408d815610e4046857b0aee03d442a84250c1e045207ac0ab02da10e4046857b0aee2294437881f1bc610ec6f380f510ae307c2128d2b0b5204ac9c38dbc85670074568412b8b760c9c159869c81eb10e407a861d022b03ec6a640f5900610e421d8de70af615d46958115222a02f46a6801d117e02041628d0700fa315407c80f512e10456695843b1bce15dc437881f1bc636f40d38327022a0aac5138d7b22da145c1bb86350c661a1467c866901021224a7386cf171102ae0b68c97194602ac42a8c1f18f6187407d8c7e815712a4014872d193a15dc2bc857510de207c654812b0cc619a463f801d010210dc65685130112143427280ab080104ae2bb886f103e32a440a86f1114a12a4014872d193a16ac21b8cad222a32441938309190a04ac25784d9232105b60b68091196505b620b816d1c2a0246333801329de4e5430c8090882f12a42538ded1bce05ae333831f0ee21baca77939502d505b621c808d1bda199c2bd85772646004c9ca87230c1e186462984250da605b442a8d95114a0c942cf432b800633cc002832b0c36004c318863318fe35a420b8c4308824ca46a64441803e02f430d80131ad215dc2bc857508220e148cd80c51abe2fbc5f6847b090e0e3a20bc0bd0cd2198c30d85790aea00c453a8d4d1af24dec6be871308ae354c2c1840b17d90cae001861b01f50b0e34b8ad081f7528400e857b0af215d431886330cd20204389858315d202ae22b8aee8103) (ReplayFast.packedGroup 6 0x2f44404127867a075c05e81f7024e182c0d5924f168a41f431841ab992647e2071c4ad01c638220d3c50901ca0cfa0b5c5990439052600488cc82530d8c40440bb837e02ec3a1874507b1000e001828a822b000c3f040f7800603da05dc1bf017603142348149022a172c09485650df104a63ee8129034e052408a80bb018a05ac3a08739045e49cc003825104ae0574234416b82d6459c0ec41a782d604a40a4811501761f740d581a715be528461486250d3e55e482041aba4ba0ecc68781d8834f05ac7b08129029233cc11781d91502001c0058741034e141c0e983110b6641041e489d708fa06aa0e9cf61146211f443c41a791e6444c1a68e170d92186c0d341ab829221e20d3d1ef0925063642786c682db0154140416b8176075408a80c50f1601cc9d183eb08bd04a609480bb018a0812094c16b029206fc094878b02da04542e580c500e61fec12085c309ed05b638a850282d702ec0b5862b230905ae08a80bb018a46141f9845e829304a408a814904de09ec05d80c500e6198c230876d09e5052608a80bb018a06fca28826f08d20454062862500e613d433185870a75050602892a8825302ec0ea4115837e08a2088c76b1ebe4b0a05dccf3042e03145cf80bb022207342b291f9020a0272088c1112286031455b4111a3f201e410b8e4f274602ee05d8217018a2e7c8fc807b00f21d2440840fb87c60572000c733000102ae25984ce811b1224319408ba6b2005c636403f81362a52014c35b171d009e30d82ed1d8d000e679800280435284a7785f90222181a002ca75057e4792001c0270b2200a4010843d000a022c0108ce5011a000c6ff80ab0d3238a2001c0270b2e00fc001844b00aa46b49cb88870a8e0cdc2758bfb0e261aaa046c08b19ca001401f80210006318c046826d1c3e538c4358841085a16146ff408d98c6022c6728005007e00846d680fb1c52104446b808d11ea37fca8e8d1281f7000c631802107b600a42bd86f7050e063413986071a2635942e980f906fa37fa002c03f004204a4252849f1c3e00146ff81151c52186c001840b0cfa359407d80b7056a460c09fd1b3292d04560108129094a127c70f8115000504a60458021005210f46724005800a00fa08ac67d092a55ca01fc03f022903d637b866707aa418a01fc591004f00842bb8575004e2fbc1ee85770aea009c60785770aea009c5f78021005210f401f85770aea15ec0138c050896008400184bf0aee15d42bc8c19000616945b78dff081610347148c6309da09fc6108a0f06be36b201fc02701ea0452013c03f004e000c3a18fea807f009c01080290aea00fc05e8141025204fc52e4141805202f40108575134204fe21e8115075a199c7144129816600a201fc03f054a44a408a403f804e008400185790aea117c0948a6514ba289c08a83dd084e113401f8a61027e18b4746837a8253117c09480210052000c21e81151ba2109c7804129811600a40d381ad19c9009e2ba808b004e000c0ec87450252142c2bc86b10d5a13b45dc412988d202ee8608dbe804f000c3a18cc90006117c010855b02823abc334850b0c86009c05d81e081eb008400185770aea2fbc1ee9506811704a422f808b025203d408a800300421d0c9b985710292050498e852907f20e7a0a4c0f5000605242668114829315dc2ba8129181e00841ee8bee822b00840148439022904a607a8021005210e421e85911c1d03d600184c70006186c09f80f5025219f48ca84bb0a32146c2c1844d0c7e52fc9ca9415001206fc0a441298006186c094813f8e7619a431641298042000c07a816b089a04fc0a0861b02521ccc2c141418af215d40a08bec825304a4001416b8c36394c2c5862c827f186c00184570c5a1e3439981db011103d62c88003099a39c422680210c3603d41ee813e828315e42ba83dd1815022e263800280fb186c67f8015096d009e3a184bf0cca198437b83d68043000c6168003004237b40138667007d009e014814102d6379a010c1411bce00a4013816d0f7a2034422843b1bbe186c6a680fb057a0ad46de8d2b035606b404581d318aa4ecc6ca81e301e601f468380210b0a376a0f1c0030c3603ec17b8c950ca6341c7468cbc83a7007400f8338835709ac1348c55276636520b6cde710de000c26384b319aa05b46f140278282379c0138029035631542078ddb0b0a05aa0d5c0030282379c01481ab1bb6074c76d8d4d0876377c8948b131b2a09a40f180431a0d078e2bd857907ee0ad469541d39a9a000c0a08de7005210ec6ef861b01f618ac2c541ab800601545e9812b0e761ccc39784df011105b624d94e28283000c3a1814126b6505ca0a80bb8c3202ea0a0c0030a161d0c4bb40bb8e8612fc26b86aa8103112c02a80ba804f009c014857b0aee15e42ba808117d62fb45eb8459133e02cc52c80a58aae064410c81d28103009c0528cd50052000c2bd85770af215d4040816d1bce06a452a8a5d14b6116422b843b1bbe109c65e873b0e2605020b6c5910102000c25f8575000602940138cd5005229740d390651b79020601380a519aa15dc2ba80810b222fbc2ad8be30aea280c09c8b3e81030294014857b0aea379c04081ab02da2f6a0d5c0a51bce009c014857b0aee08640e9819117b205b6225816b8876377a040c0270af615dc04080c50432))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0fc41c78e7e1d0c32e8a2501624324000936d0ab212f416f86a508d226ec79881c700490b7eaa6846906fe042c336409da196041408388fd01390b7631a86c50b8a02c2160c6b328d20122153c0bd0c590a563af87670ede4b241f6413786460c8402440c3818604dca85425593ea2ca41ab8b5a849b289c0d48040804f00d4013424ba042247c600420d8ad601020e5c6670baa181a0e1c66724c906ee0dd81c300e9068e1b9815f84020bf20aacf170a4105361b180b106a90466296824d158103061858eb1061d02065a2815f1fa5011e160924e8083010402393c91ee5011e023866719e63b340408e4b08723ddc8948119197a0af416340479efa3d540a680811c9633cc766804101f209ac21c8f770c36505c0aa8deb008e03020aac04107b612542888b58829b33cc76680811c9601043298f5501f209ac21c87f51eea0bd47bb411980821034060c2f51ee9010699480411d9a3dec21e8f72808300dc7b98f7b0102392c7aa84371eee1eec9a88f75088a10340208f7d0cce04641bc40418102392c2068f550d3609ac060857f0ca603cc15f804081031a647be8f5502aa009412c80311ee6053432982711e82068c7668439087a3ddc7bd8be701023d347ba82c5078d068e05e8155127505360aa80311ee653bc31a81a301763b3421c843d1eee3dec0a687491eea3dc4205829482b71cec044415580623dcc34c8f7d02aa04148fc810703ae3d54766843d08723dec7bb80811eea102c93580b682ab055401884691ee60afc4058ecc82ab00c47b9862714ea0afc766843d08723dec7bb86690cc64deca8f84570caa02220a9c1cb2445027e15e815a80d7021402440578d2e0122012c2dd25d6199c01292eb05be5284312805711ca092c4bf809e80af015c012836d003a2f0c97594a1037e02ec16f8e9900d6170c07581532342095499886a482a703ac00e92930136054a035ce6f294218940df801d0176289c0359293013e026c36585db02a729cc4a68f0a80d7437c0c087390e2a1cdc67187ab180e43c43864057804a4bac16f94a105d61894395800122423c8c04f4025a2ba00940358f3b1d320b7c27680eb23f213c4975878f2942007422f92931c82338c101871f00ae088c1428be10d4901ae012801d15c629bc4b5806b15ba1e0410a853f23e6226c3eb8e9902a62b4c60689ce82a700744b5821529424bac3c782230e0e14fc00e83d30d2e2b32035c01d12d62b8c24a8cf307c23a642a483dd23f216440b74025803a273c00e8ae1004a2b8c348896b14de0d9c03591f902a62b742fd85f11d31054e1708691092a0f8474c83dd0a9217c485a8cbf1d65009679d801d054e0094513820d15c6273c00e8a6f12d601ac570877d1d3217c48858adb09d62b741fa8acc804b0074537801d125e3a640cf82a71e7622242f882e10efa240c480896b139e4f5c56d84eb15ba48d488d85fb130e054c0aa8693004a02b465b42e1803a2b8a14ec635017a0e141cc413583ee147a078c29d026a26d2019c033065a0d4c07886690cc645d40ead133048a361a098c353044a09c484840f185c2199c22b879303aa00cc1968353057e189c33180f105020ad415e822522ea34644bf8d2d048a4aec6268c3481e3198c0ea862706a60cb405e82bf05c2115c10c8793006629d48ba942112fe279469680f1255204c42c88a8085c300cc27d41d58cce02ec01981d505c24cfc1dc83a1003a406c80c80d3248200aa170c18f05c20cb433380bb0cd2198c1a9949f048a502c61b42e1806645d20eac033065a02ec35981d50d5900ce01983530cce1e3c2d9850b15f500ce3c7866701760d4c33182e10b5a1b0457d8089067a12fc019433d86820cf4679833886830b8405d8e0285c30d4c3338663067a33cc19680bb21b60b843b386c524e60a04117879f000e002c7178fe904ad0cf61a980bb0cce0cb492080bd24720a3c72e84c70d6208947b48bc5268223bc12b846e865b0d8c3c783530cce02ec679832d0c4e2bec2c584c7097e0ce615e81d8865b0d8c3c780bb19a20d52195d55f15490c6e3e283548613090c0b140d782b2084403680d685db14643a74001a26218942d780011b2d0bae89d837285874484240425b84b6264a159c48f2266447a09dcda5258904d609a813b13c10a7609a8139146d097e02780510cb508262068f5a815f33cc2e780bd0c0e0a2c22f87030d322d349279329051618dc2f180bd0c8e1134327845108ca1dd410481d7272a18b4974825f015e0a74386852b07962a3462b429d85161c0c05e8699249e2d3423282090c6e1dbc2f1829d017a427a12fc0bd0d32493c2268b4d08ca08243819329051618dc3b785e310fe097c14ec289069d0a2e13f82bf043611642e78699017a4424a52427f817a4e5213bc5e908561e4422f424d8a862aea019c5911ce2346c01985668473298c50040578bfe1e3c1b986eb09da246438b8fdf0472484402b824d03a61152136c70516a61b1475141bf817a18ac0df420584de07a20f1c7670d861cba0eac073281505b633380bd02da11ba0e9c0890e2e18220dfc0bb019506ae1dc80d11a15069e4a385450a9e26a2093c4e908a610ba071c0e303d61d1405e867f0e66075c1c983110016220411740e38e8a02f433f80e30e761ccc0eb81a70c7a0d0406386e5024e0e4c188800b045e) (ReplayFast.packedGroup 6 0x1adc38684b31ca508063b3875f092a05dc0ce815f08b2086c3b7819b01e608041138031020e1c349ce8c712256453c939422784b24ca435280b70f5d080605d91f903ba00dc04d8e250da9077638d80b7201506763b7845f066a186c32a41778ece1d7c0bb84eb08b2057c19791750d9a1b245bf914f267e00749399329137105de0bb84fa82f3032435b41778d9e45d209bc227000e1b8207ec0350e9503765a38a3916922d2c38487810a1d011e09b85e4807700dc05d803b0a922a9201dca99154a150c54f8aa5007613c402384eb1546270c54d895704221df45428693083e01b454a404789e20d8a01dcaa50076150c54f403b817a011c01d80dd01fa15240ce40fd817a0ca201dc03b15460376552845909de011c05e854902ee037455a403b808e00ec2a48a988077011c295803715720cac2998ac103222abc3698217017a0f74306803b03b9011e552803709e214ac05e853713822a742788191008e02f45508aa306c608045424047872e542c4954037943600dc2a78aa4806f35dc54f8a1b0a72152c29580fd006e47e405e8179157a2ad4025804682f3116405e835109e213bc0bb80dd954e039c55889c7156603740bc4351a3f2116405e835101ce012c54e8047a70647fc25980470e990d4654a8aa30bd6196445e887d153213ac61589c2806f03f405e8a1b0a72152c54c84f10c1a02f4a77852b152a00948fc821b1cbe012c9b189b907c200dc87884b109e2480c9c1841c81fb286c2a58a991386286c2a580fd09e22a542758a9b12ae01b45508189154627043c18363221503f654c8957152a258427589c3153603f422b8a96867f189c1b5897f0cc619a469689c30cce18ac5528a9503b207247e28351067e06d4343859521b62a7c22f83f907110e9661291f886370c6c1b14029804a26e4014439f89060dba18ec31d159d08fe571896b15aa3ba46b9401b803608fc8bd439da04a3d648138faf00ee3fea1ccc085107200ac4bc896b074a250204fc2bd013d03463ae80d0826f04dc40e414189660502170c0bd05c1009e15f8026867716bc19d438f8d721b1a1bec5cd26fd0dee87d8a9286130f4436842d58ede1bfa0d7c767035d02860508772852b0d4c85041c788ea116a0c2c61d030905060fe86ee80a71a04273402da766131401691f924aa378405d92a9028229d402a8053038e4d0467985ed098e0dec14a862706f200cc7f184fb1a3235e43864295a3f24ecc6f080bb2552014c1bd85ed26820154264802d098a1a6415a82d5052a0c2400b867522ea0df405b935920010df68ec8a5f134e285c62c90af073a17f214ac0c1052a27921bdd323293d0de631386671d890db63a9809a81f703ec0b6d32902b903ee333861b01f610cc32180bd010605b422b86550cd21a0a07dc0bd001229d407d436789ae3b121afc33729e50d761ae869512cd0d7605a8973017225221adc3b901760eda1a7c0b70802241a1a6c34d0a9e152c5da434d94a6152452342a98552061a1a0c3370d610cf627a84f9065b1e4462f4127824e13ea190d26511d90c7e22681d285ff1b042ff864085eb021410b846a810302043e242eb8d8a439a170c6450c8646d216fc0bd007a032213fd04320e5027e2fc809f0e8a524c26b425f82024b92035c6e300d508ce9e481d884031dfc349823311b2195c3aa820084671a4c3ac87571d4e1b6a100c8bb0e51078e33f94a6838f130412f41a3857a08ba0b0c5d92949056e399815a816b02cc05a8a26829b00d40a691750b96032499a414d829a00d405d80c90e7e0584314861d0dea032c941831f15be4cfc5bf9441016a4ca493983e682c303240a692710e921cdc39f8d2d0c6e053401a80bb0e860f840b080b10bc602142b5802b026e277c5988b29164a28d4a1f9427165d058618f841a829b1cfc39b862b0c4a528469640c9806a1cfc39b874302be053439b873f006a1d24064827f090202f4318861b02be4f240eb8cf324e608bc003816105ba1b3c5bf933f0e5e3fda0b0d17503c60cd473840c98e6e1cfc0af80bd006a02ec3a487430a5618a460b80c9090218dc8ed9175284201a45258b310f521644871415f815e068a064c97f22e900d63a480c9006a18a40b087430a560b7c2af84c10caa120431b815f016e292c5cb87a9167d057e327845e8213021402080cd81e22ce201ac0bb038e05840af80c90e921cfc3a18723279239c42c88469109a156426084af008208049ca8109225a00d424082330199080678a8f071e123c3c193866f05fd071e3a180c902c21cfc0af81c7219202ec1c294ef0b5639c49ca86311b0e186c36f8334838f02ec0e3820105bf057c39f8743083508060af8743016205842d580c90e921cdc260838503ae316c58f8b24838f140427c41618c5602f406480bb01960e147788025016e0fcc738415f8e7e1cdc10082fd01921d241b98661058e4e52064c73f0e6e071c0af82e10c56071c73893c90b2211a416f81d70ede0324228850909f62dc4352816103ea4cdc66591f885c3164417086630e6e1d2439f86251a5a120451681bf017a117c0e384f30ab201cc7ef813b193e0d72170c45f0b56142416fc48108d2071c27e84fb0c02156425e84df0d4a0dfca7b858c838f0b7c60b8591038d0b7e1708661272a0b7c1fd820d810a0832170c73706e50b7e2af873706e6)) (q (ReplayFast.packedGroup 6 0x4ca4011802108be19a431586630ac601ac31380290cce195427d80e321b600f41b740e381121a1c19d857c816b00843318669004618ac33382b5057a0bdc6fa888c812f223417b406b804601ac04b80210c56162c331866907c200a433394fd0be60f4486d80b501ca13e426c8a1f04ea02fa05ac0f128da012204bc06b0042008c315858b0cc619a41f08cf3247202243dc80db05da0ad415e81b718f21414180406b8042008c05e8cf3131a008431587b90ad60d347938a4680470084014809700e602f40658625010a198c0638023003a289c03586e301c6152c08b835d016a0aa41cc41178042198c3338ed501cb164408b40e3804200a404b80731e76008e01080bd012e00a403980cb010a038c1818ecb00461b8a071c021012e1894014807307c2198c06380850cce2e1408b8446812f1f7401083ab077a199c07184571c06025c8089019075a0a7420591612025025e01080290cce038c1d583bd1d3209e404b40e386a6038c00e8a27139e2fcc7df8df115c5038e01080bd07560ef4065832f1de5031e0ed815a8043031c0108468819b326c1f38bf1055639b2063c0c7091a031c010845f01ca44a42fc85c5272a0b5422a40c78e7a42ac93940bf8f9e024c62884a9094e55bc0498aff18a100f62d78245104d0086014803d110218d42d594ef0c624e54062861b0042066c22c80c701ea038c3a180bf185a09e48b38fd10ffe13ac1a7901e818f22040638021910218c431a80c50f1a4dfc01e80cb08c606140b987ff23662b7c7798ff9070a259c010924106390086014802104f20a4a01ec2bd065200f4063d2730e7900f631a86310c361d24062937f24a6118c8d98adf007a0f8480f403d8c62186c31a8749065203141db875126fe1e3450385ab09e20edc244861b06de031c3678b671706124c0fb83490d1e1cba014c03d2726199c01481710c5647e409b81190f26071c33184570b220714a55837522ca13c41f08085019a0ae44dc8c6c805347e409b81190f26009433184570b220dd41b59165295613c467982850dea0f840148183203d04de09b8171823208642c8837509e233cc2d1803903b104de114862b23f2046404d83a906ea254c06641198232071c2344119845245a40e3822d0012117c15a91b322920af404181f9194a0dac08c8205026e0dec1034119838e05c4041862b194a026c08c9149057a0afc0e38353067e255a08cc119229232942b6838915290726334845f0c4e18ac390915b03c2274c20341718cd2071c31381f906d634b4383897f045a002c0049149057a0afc041862b194a0d4c891910f040e026c4ee81c9111a05c2103c6690c4e07e4696897f08be0ad48d982bd057e08141a1813503c2113ca8f807503b208720f0c62b08aa3f1444682f7016e39420b8c20f150626bc50c82910076463c49c8171144506860f084f48307060c28c81a0838f02f401ec22922d200f2043d1f91371008e15280cb003a02441f08023010e164480f8a751d3a4dea043c3e108d207e408b8efd203e021c2c289e8822f19a408b845e80470f841528091019600741f3802308d207e422f8669010e3bf408bc7b90ad2189413281e109e5021e5bc8be30a8a295a011c01d054a032c1f08e390122164480f91290b0a3bdc2cb85910b323bd40118eff0b7a198c22b90fd26f642dc7718009010e071c11082071df604447658117068d0b0639182c085871c443878d4b16a5099631282c280e30994234406f933a0d44038806f12690d464ad806d138d0bde313862b057e117c483844b0cc619a464d83510ca62bd46738e7f0ada07841e690cf095e13fc4dd8ead00562b9c04d881f10e2203c4a782f686a31ee41c88e7e819b025c15f866308ae0ad40669497016e3bcc808843d0b22405a066ce51016e44142c880cd16fe3c6438640cd89e20214066802a812f115c05e890706a216142cc859109c239fc673809715e90eb664d829c871345a415f82bd1cfe07641d442b9911a05ec0db8b3b23aa0ae431085c686a339c473f89070b0a100c67389e315e90cbe05a894101724362195c3a107160a4e9948c9a83c73eb40f1822f0eee435c9de89e50526065a0efc32b03be3a3a195c40d08224152194c7450c66185c3a28e1d1e490bce1a992328553189489082ee85232a2c5108a3d12ba272401d81708493001c007824921cd098e27887911db61c12113c76f00d2098c8ba42138c5219c438c891c84034a14148928282ab27ac14c8580824b01d40928490824702f44fd8fe71475019e05e8aa123f2075c86e81e907d202f44e18a7d0c76089c54f8787275a50fc44b89c110ba551c07280670f8a0aa40f6805d0245019e0eb90dd07d2089c54f878713864eb444b885d2a8e47e453e821322aa039489381e9017a11440aa889b10fa212c31d943f1382179c07988cb07f219c41008a9907c215c420983dd028a019c1798ff0844f270c22c822720662a3a091c1231f8d089e05e928108b229fca568aa309de1e442008cc1065e1ccc9af42018c760fa41008aa513862a3c54f94ad28fe2a8c44d84ed13b5080622c925a83bb311444687b71bae3c720ddc1bb171505de3b3875f02ee137c197845909f506762e882fc82ef05dc3b787670ebe02ec0cd815f0402177404d819d03ba0a0401b419d82ee067405e820129de11640188107057a) (q (ReplayFast.packedGroup 6 0x296386804301f501c6708844f089a41bc78484690b32165c53a80a500e2400c016801d0499029630d843323f23c24801802d008202940d48a4f02a60b64a10922904820adc189835f20be09fc3a68d60803f1c348378f091d2a007c05f80ad02ba198c801951d01f21a9405a9497016d02fe7848e95003e1c3430d80f32a4606e405ace9520e2111422590690d4a15fc1359002815b3a5430d846308961a9411b82bd0c5a417c80180bb035a0e8a02bc13900ad029e5948ec915310256974909c80db0b9c05e87f080d728d44d98357147d017651a89b306ca294202cc13d268e008a022c3bb0ab6050c6c4403d8072023a014c24b0081008e35091748043286c1728940803704cc0204017804602ec00b94c9004602ec00b940b1c0600849208cf3045e0d2c31f800b0cd2006c04481d9046a06aa00dc0210cd2005c117800b0fba008c05d940b1c0600f431f834b248200a413c852f046a39c422b8045004219a400d8017004602ec0cf866703561e8c1954045817602f400e87a31f7e0e8411f401b802e008c05d8021005209bc7c840178046006c22f82191ce201146798039002e0af4520404599e6008c00d8e710671006e15f805d057a005c0108643004600a4333932904de0ad4112801b228a26c40f7806b123a112c50681431f4e011401193290036005c0108029044a451415e89b103de0ad4321866700ba09bc035891d089628340a186fb00b2258c592406b804202f400b8023005208948a282bd2652006c4d881ef03da0174276826f25260ad413c866708ae079437d8643050a48e433480bb033e436c5fc8717080e07cc22a841900d601649ac838b037a1f32035c0b7120e024c40982391402162444c8859087e34440ef405d804219a4014866708ae09bc27d836f1622274c86d4059857e008c15e805921e208ca02cc02904f2006c01180210cce26e4225901f0ab600a40108667017a189c0118669003626e422584570caa0f9c15e8293092a005c15280bb0ca609641a9901f2062130425f8f5d124625e42dd80ad00b213ec30f84070da60ddc2e082b50bea22bc736829b1155016632184ed07f22ccc5fc84151402097c05340458052011405b826f252501160148279057a008401186270cd2199c22b8643002e02ec05e804500ba3f1402c84550e0e1d6a02ec023002e0af400d84c1056a2e0202cc0210c8600a422b866900460af402c8627002e02ec05e835303b23f14295845507d21d6c02e818f01a20fe423c82b5071a0be4035809500da2d945df838313fd01b60368b5f13ce37945ae406d80da27e44fb87810ec6163a036c06d28c22f1a04ac983126626644c9923b064e0f4a035cb2f166a1e042c7889b1042211a02ec0210cd2190c00b8627057a008c7e284550eb600a400d866708ae02ec30f82ad09da0e7c1b7826f0391016601080bd03c901160f280e480370af401080230c4e19a4014866708ae190c00b80bb017a09642c5801b03b2434483d8039255249540a58f69228a079427a86551fc6043caab892d0a462fe480f867704de0ad40a780b7008a09740724045984616dc4a883dd028a007c02290a9012a3fc200dc1a10acd005e347802100d6005c1b7878f2472017402c800707c6006c0078097a6f639c480f405d8cc6008200dc0210cc60084035801706de48e43c7801b00b303b402c401b800e0f8c01480210cce4ecc00b8023001e004400d80b700d60dbc99080bb06a6117c738821909de13c40a580a5017e47840f34059801e0084014866708aa35e418f82470d05005e035802300424ecc02f82bd01760dbc990878f01c602d401080bd004601ac1b792390f1e4ecc02f82b500220af40608059029e017400383e3054a003c05d866708be190c1fe808903a6436c38b866b002e02dc0458e50802f079400b80bb06a6025c64d80a70472280477c8589037a04047ae8978812f079400b80bb012e14ac0de80e5014e28041d3858911361f5c58d8fcf12f1039657a894f1a51025e05d81d90cee04b484580a70472280491d81451f3a025c4c240e389de059422f406b800e008401186272766003c014836904863cf44ee82bd00d6038c0b283ff21b6117c01087930cc607ca071c0bb08f21e4c05ac45704323464105406b8022001c0c590d1127e3f1201ec6ad0b421ac2011c02904de00f40108023017a00e4035821d011e02d40a382e108be114c5c5811b0c5e047491c878f290a43c431586670c82430c15e81dc816b01ac011803d0072008405e8627005208749cd9515028e0dbc047811b024225fc7508245024d025e2e48ec102de2c242dd8411058a044c75d406b805200840118627007a00e422b80bd010a13c42cc939b2a2a051c1b7811d12fe03941c7403d8042008c31380290cce01ac3348663007a13c427580e301d60dbc0da80e4807b00a413c80210cc600f41428707004618ac04b8c6d1736290caa88b94812f008c010866300d618ac01e86fb050a4ca404b871f0ada02d426840978042008c31586670776025a05ad329004202f4014803d043a01ac2768369223e02d2072c97f047a340a071c0210cc619a401186271c7a00f42cc806b09d6164401084570cd2008c31586630ac602f43b380e3265207ec268851d0611038e3b3803d0b220084331866900d6008c0148667265209bc2be8442807b) (ReplayFast.packedGroup 6 0x2f42cb815f033a1bb4179407b99e61164001804b0372038406f8017013a023c05e828126520894a5586a50b22165c85b82bd0182241c061807b24f245d42f5824511de453c081407b82c2275c27882130bae1ac2025c0d106aa02f4025860d0006116400b807b0f220a2c11186ed0101012e99480d1013a33cc22c8003017a028461d85ef00960302050c0d1002e023c22c8003017a13bc27880dd06aa1b1419e80a102b6058404040dd88b2005c4a140d1802e33cc22c932901a102fe994801e813b023c05b9329013902867068262813b33cc001804b1169023e679821b0006442203dc4ef29f501e6375861480d7255c8518a9480d3005ca4f40199e560c9418c8f528007005c8fc81050216000c29393a30139000e99491f9000649cc15e809c800701a400c869900d613b4001810503ae2d4c8fc810b00f202c4512817902aa1afc360914f06b501e600c869909da03745a991f900f201ec082810b017e181479a808f0142038c26880f111e5038e25780e30ad9023e085810523f2006434c8b53017e18140eb8107011e332c37481f510b5038e786842908bd01ae034800301ba006434c884d0f12038c2b884f526da075c8fc807900f6041c082810b219602740e0845d01521384035856681c701a400180dd00321a64426878909ea2d4c8fc807900f6041c082810b053e02fc07980db01c60392079c4dd0d12049205fd1f9003202fc02340e59e760ef452540e380060064034869916a6075c8fc810502160af40238c9301c61ba206ec10503ae006434c865d05b22d4c8fc807b021602f422c84f10f2249cc17a82230e3a0af4023400393be0374001927281bb039408281d700321a64034865d05b21a2a001c06900321a640018a25057a05e2001d1f900d230fc07280dd020a075c00c86990cba0b6403c807b020e042c03180bd020203cc0cc858d02a22cbc91a858f16c2227c59a8b2115ee2c6c38580030d6a1af41998b2b105613b42708cf51e6e28d40358148820302f49058b2e81e701a407280dd01e62cbc8fc809d072e30fc59a90e1165903ce61f888d165a2cbc8708b3481bb04140eb80190d3219745a991f900f6041c08589eb072a0a640aa808f0842447c27784ed08321e241f082f524e64784a81857101b60372078d1f90d32042c08284771e6a1b1400c8b530cba075c4f58395011e1634182834504ee059ca90896c81cb01a4071c0190d3219745a982cd23f2075c03d8107017a010c65e8ea4811f075c8fc8107020a042c4f58299199501a600b91f901c602ec034927300f6041c082810b2652023c15e80bb05be08ec02e807081c7010c071836f01c601a4083932901ca45d443f40e5817a32f2071d273057a47e408380bd03ae01ec082810b054e005c9ad86191b3a43fc649831080d349cc0eb91f900f201ec0838105021602f400b932901c601a40788043057a03cc9af935b054e32f4203861906fe324c072860b21fd03ce0858017057a47e499481d700f201ec083810505be065c03891751b3a43fc6c183ec81e3010c8fc8699002e4ca4939807900f6041c05e9133057a03948ba845f00e22c4404e8035197a3b92072c45922ea0342071c017033646cc11380d19ce201c2060ce710ced02fe1dd89eb02d101ae8fc8105021639c468d84290b39006603580bd00323c4a035c0bd0032008e31694150c32135a00cd1f900f201ec0838105021602ec29380230d521a8c877931b0e8a02fc00c823b0222291a00cc0230d460414085874523f201ec03c81d7032e182c34c80170f1202f400c81870dea1c6200cc0230d46075c1e291f9016e0074082810b0e8a01ec03c81970c161ccc34c80170d524c6c05f852521de1e2405d8107017a3aac939914f0d8214342f08727229601c403582550a96006205fc6a30d520504092402380461a9c082810b0e8a47e403d807903ae065c3058017029a0f8c083927300e23a3487f9174804747e403d810721de49d400b931f0d5e19fc021802300e102d65808b2716f902b69948013006a32f4a0a859106fd029600980350785007e3338013006a0a0a009c70d0c3600b403880a5003e004c333938907f6118c226844b0e6a336c0ff85d1087a0bbc74a8c57035a0e8c43c401f814a00b400f88a31919029605280710e1a186c43c80ad08d2118c3168631089a113c3c680b705b2054c120835f06f902b643c802d014a1c340ae86630cd2547405b861b0482525c72085b92366080c1e882b505410296038870d10f200941788663056a04fc05b407190f21c3430d952303ae02f401681b9009644e48a18445089a112c05b8cdb0d4a07fc9c4843d0a42033c8348fe104b217543018fc109f6134c1fb402d8e1a186c01680bd0216041434c91f900f201ec5d4858d00e2113422c862d0caa02ec0ad8a2509fa13ec01e92d080e300b4386861b23f201e434c807b175216340858585014a400c22f939d26f6186c8fc807900f62ea42c68105021602f403880ad016a1c4c65e40b58b2e166c6968672815b02f43b48069293a1494278844880e34e740eb8070814b4e740eb8797015a02dc038c19b25061da417184dd0a4900b63868e110e1a112c052869900e200b4056c8fb087a257c83a402d814a1c34038844f089a00b43cb882d06e202da016c70d0c3629d421980a508d2346401687ab1485)))) (q (q (ReplayFast.packedGroup 6 0xafc0168627002e057402f86670cc619a422f86a50056400c3cb859510fe11c460395190a6234b4755402d802e00c415f802d0cc619a40218081002e02f4313802f00ca45d2040c05f002e0bfc1bc833721b5019653a8964805b39c4016405f817a005c02f94ab26522f3c0ae405f80be010c02f91f90cce02f402a801708dd017e00b80650cce0a0403285df27b6190c02f82b5060e19a4036405f9376137c02f80718cd20232032c01700ca07a40b640658c86005c075929307f2437c3348d8680bf005c99480650c8601c40ae805f0b4e1572038c0650c86005c02a91f90cce01cc2ae80010b4e1db427c4065a65218ac3c580bd002e52ac0ae92fd00aa47e449d8001255201cc0d78547141640cc9cb87370e66043426c870d01b60d62015c003002e01940158071016e0094130845e80f733cc0094065805601c448b8591265246a4009402b802e00ac5ab808f17321aec5cb87830782262c41682f1016e27c4108815701262c94a578b8f00ca00ac04789f1164a311c41680b70176020403d8a4280cb244c488898b173606cc5b99229171a18e403284eb1721024e4128b94811f005c0498b7300562d5c4c589f102ae023c5218b25169e019a047c0bb173602545ca84f1171e00ac047809316e6152410c879113e22d5c5929359169e05fc17d81390ef241140e68040812b024c5b980bb17361c2c4c589f104224bfc9094093905a02dc14682f1011e09040158017057e2d3c0498175008200e40a3811f19f5024e14683af031e36bc4008f32811f4acc05b402b905a0bc405b802b06d25082015c0b7105a0bc411e802b01222dcc1df808f13e202ec5cd8b99172e38fc5c68639122624444c58b2500ca2e4468a84eb171e431c09c82c0805702dc41682f1047a38fc4c58a4301262dcc4f8909d02ea2dfc07b8159172234545aa93bb21ba0ac40154093905a02dc178828d002e4a0a048c28d2a4e12aa047c2f1016e38fc2334081802e04bc1d8871503d607dc0c992451ef203f203dc98b16e6019c0ab8b5680e3007456b80b7002e0a3c315942100e202dc33482ca80e32e6c5b98b2516ae06cc5cc4035806a004a036c0170c4e385c2a6904080cf04cc1cd80f6809731b40ba802a803f007c352400380ce024403380af00da066c00b8003017a33cc5658b4d0fe6012c31487350c06174c8ba80ac809702f49af80bd197a000c679808f249e0af40eb9329009629a40ee406d80ce005c9948003017a0a1c940926500e201b4040835480e3019c05e8b0680db019c05e926525024ca40018017050e02bc0cd80710dfa03d4490808100da45249c9890b008d01c603380af033602dc00b8b2522924e4c07a8a4a80cf33cc04980172652000c5a6807100ce245c1b18355079e0c6c052808f277601ec6288123033654d46e48eee80f7075c3a9406783ae000c033913900f5019e0388067002e026c8a4808f1d72010203dc07100ce005c02580bd011e01ec55089c515563ae43c380410f6600e45c5939b1552444c127407b80e2019c001924f013a075c00b93931d2602546364067813a075c00b932900061a941b6806680e3000c927809d03ae005c994804b017a0a040479139013201c4352951d00f64c52038c0990006075c89c809d002e0af40479329016e40040388c6c8133012c22f809d0006005c15e808f0502493c0eb9329017a027c1228a6900f6113465e844b0ce2026427d407b802e0af4140824514d2089403d88ef229e077204fc00303ae027400b82bd011e0a049279329009602f48ba87190b5a18a430d924703b90276679809d002e4ca405e863500e30324038409d802e000c04e828101264ca405e809f267e2b5c052870101422fca052cc331371028600b835705ba2b4a04fc003002e027492082810126075c99480bd013e2d3c16e8b7e813f00746798017137203342c284cb222a027c3d8409d802e02f4012809d02520b741aa409d8006005c0128ee726524442033c0172652000c03340938126012c05e936d013a1bf430a8093009613d404e80bd1ec602bc1b9819b002e4ca416187130e2a117c3989281066a0d5489680a4813b012c9b68093017a027431a8017017a0b3a04ec04b26da024c00b809d144a1a8c0ad850908bd02760498017014202743ae834116a5028605e9414813b02840cd809c80cf019c352409d809613d400b81d7000646a48a49393249e31dc1c9873106aa0272050c19b009613d400b81d72652000c05e8281197a33cc15e822519ea493c1c980a10f9209143ba81dc8143012c05e931506fd027600b820c8127012c27e408f842e012c0018b9e80f71e6c054404ba652005c03d808f09de012c04e8cf308b2000c05e8635272a03143c680c900e202e44c780930d9e0282049c0930c6902e605e863509d6032406294ef2066137c26c840506b2171406d408fa652023c03d804b013a005c6798459000602f431a94ef272a03143c680c9080202e427c817701271714086808905de024c33b87151c32241a05cccf30006027403d932908b202f402594ef0802263c00b8635019203149ca85ab09e218445a9848b070e291c05c8ad88143087c886408f8096116405e808f29de1002047c09d0006005c03d93290d4901ee048804b817a012c03d828b011e180c3c886eb019e1852047c00319e6005c03d80bf169a) (q (ReplayFast.packedGroup 6 0x61c3e2807183fa036430540038386000c8cc82d6800747e437e802503860244000804500f601c45488a8f05f6000c744407b8dd20b4426a407781b20c82039c02500860a3404d8071045a002c06c831080e3026c022802522920ac407a804680df00e485d8015031901ae8d990ac8007000c035406d800601ba032c00303110186001806080bf000c3ed405980063cfa02ac0031a1101460018ade809f000c4844045800654e2021c003118100ce00180ca8063000c4ab402f8006118a007c0010c6100160188005008a003c00187cb000200bc03f808314ea010c019846900aa09f48ec802f09e249cc8ba813100b223bc366914e8067000c041827d008a003c017807f00aa018c264800524ae1f2c8ec804303c6058c019811104a900ce00187cb008600bc03f80050992020c0078055008a09f40f1816323b202ac02584ef22e900160188003009600cc007808304fa164481d9025087a001477f4033808a003c00187cb000200bc03f8055010609f453a804300664014816804f05d624540319029203a128c02584f104a9013e001800108d200bc001807f00aa1f2c0078033200a45d4021802f000601fc02a87cb001e00cc8028051205a01745fb8599034a05f402f804f08aa186c032405f800600bc03f8055001e010c3e590050dae011402f913313fa2e9c06b8bbc80bf2c6440d81f123ea219c5b189fd04220452028c02f000601fc02a87cb001e00cc80280030f9600bc03f805100861dbc9194033808a003c00187cb000200bc03f808314ea010c02f82eb00c6245413e8b530816013c02a80512006409c81480332022353c561403399e606ec0198f61223e134412a40638006000499a405f808a102c00780030f9600bc03f8083006209f40288055009e400c81386d71666034c19184090376404202ec00328810116001800108d2017c00187cb005e29d4021804505d6003c03f804f00a213bc5a7805d09e208641f09341034a073c0c8891b086a2d4202ec04300061f2c0178a75008a0bac02e405f80061f2c0178a750086011417580bb009601765a784f10211012e001800108d10116001800108d2000c3e58b7f0062164403d403d81164002007c0030002010c95980030f960004017807f00a213240218c59134e003c05d9269149e04cc02090830f8a299a007c0030f96000404189a718b200bc03f84c914ea010c857803d0b2216640d280452106499c0258a1709e214d427783e1001e4fa2025c1b3296202d40c78a4e808b000c4d38c59009e014401780632266058c3e283a511de3f0c5338a170d6a0abc0ac877d0d260624a03403d80061f2c000802f00fe01440218bbb241600f489987c509f500f60018c5900c6420c9d5926680673d841ce89e9184e102c7d88f5b205a01dc7fe402983be4144825840f1d1500860018468801f2fa42678028801318d4000c00900424ca40df8667002e0004315862508ae19a4321865509fa14bc03991f9001e009452288788043002422b86690c86017c00b8021212e115407693290066380c01e8767008a095c1118d80808b02f44e8815c807b01c4019c0090c86017c010845503fa115c3348667002e189c32a803300724254090847f1a8e131c57d40338012190c33480bd08ae189c32a8cf32652005c02f802108aa07bc07681fd03ee199c019846f00da0af40e8803d15f63fac3868043044a34d45a79095032a020201ec45503fa2dc47544037a2ea004a019c0090c8619a422b86270caa02246799329002e017c010845503de03b407481fd03ee425c8fc815d0daa23440198d91143a516c02287f6806700840048017265247e40ae88d119e6190c02f845503de07dc84b84570cd2199c0e880331fd609b4487403399e60024321805f004211540f781f703a247e4994909708ae199c05e8033010e02040d38423006d00ce015901e804f02cc02e4021804e002422780bd25f60af4019816b007a012c05e8009002e4bec07d86690c86186c02f84570caa04d4013807d00420af4019816b0a62089431782b523664ca433389b9120e2234049902f201101f600b8009004209c407d40278c3618cc00493290042186c22b86690cce190c222805f017a194c00b80fb004e1a9453a82bf0caa004ca8f8088804f09640159003201a401415188ab0f324dac1388e78804347e4004866700be4ca403e8087002e1a940078457017a009c15e82b5131e00cc8d9825b161a2584040826704d2433c72a8021146501f6994861b0012115c3338643017a005c015808d06ce2d4c383868d011e452403e80331fd61e1458a408f92b22abc5558215220502369949149148a01f6004802b0cce111402f80171cf2400c80690050d3616f49b58799004e20d41ef8013170e01f45a8402da1fe18743504009805a49cc016805f002e00243338cf32652263c04786a5003a39c40198a27010206a49208c50810316d45db84112add003e0129329011d0026994802b1ce2002400b8cf302ba19a4331802d08be407c30d8c07273a4dec29e86330e9a003c614888a801300b4115800919e6009404b402d805a4ca4040808d011e00cc3338e7101270afc994805f131e0af448382b50c5602f4446938f103205ec07c85b4811f017c46e408d810200ac15e803326520afc04690f5202210f47389016811b18ac6364081a652) (ReplayFast.packedGroup 5 0x68c9c98031000f49cc003800b00d246cc1ad81b10f7e421c2444049809a0122036c04900c201360268317002e403a030c2b100c1018e031806b8452019e7ea82bd1495018e994827b149645ac49182bd001f186c0074027804e017201ac035001101861c0835a808746cc0184003802e000c02c87890586010c3a54003809613c41f0804b09e2000c02c806323f202ec2238017014e01b473c405f802e292a02cc6e7006243940ad40578002188a021c017029900f60008560805b0004163402b802e00b2014c0011e51008e02c8024801b012c0068023001200c400080170b6216442cc935f26524d6c17e803d19e64bdc00282bd197a18b4a0a828123661864021845500be07dc8688c4d186e2234014802b1ca100f699485910012005c01dc2bf00250036000935b26be00c401d80ef001900ee011804b0002183401e8aa3002e00842c88f130076237a01ec0230062000412c860d01364bdc11691b3000e094a011c04b00c21e4400480230002005c994935b00ae2d4c19692f7000a0af462d8281052a00f2030c4ef0f22008c000801723ae26ec9ad805706622d4c196859900bf00c40008cbd25ee1d1c22a81f70575008e0008022808f005c9208046808b391c1048f58805300a44098907062a33da01ec005002e00f43528f3121ba011201ec02b0079015e0008078808b000400b805100420ad40224015802e453c15e82b50d9a00541888715231609440c081f51b250056366800b002a1fac116404f800253ba022c4cb0071010e00b8039262a005c01c81d5137500e600282808043000402140038002000c0214011807243a2001c0170042004400186e70de6135c2b986491a02455c09540218022000c01287690cf600844ca896d000200840304031800200ba010c01100620004010867b0d61008627880208063000c3b487670022000405d90610d52169c883804f008a15ac6e48fe500810046001865d004a004415a82d68023000400180110162017c32e86c504920094037804522d247e4027805701ce30cc035802b05620b4a008d149000619745a9802500220a3490d81f71b1a0e542d79305061d00460008045000619745a980250022011c15891b31c6634c2008c30b061a00449be4003804a070c4ca800300621dbc2e78071214a455c1aa820c806300040278003008a070c01282d705b60a340fe87c5063601cc5488a1b0062519c03340718006070c949800100e242b404240718002011401280d9045a002c03b828d05620c440234003800200940e18091008a013c0018361137e0c6c14a88a100e1000e0e1800303de466416d4003800200940e180910006))) (q (ReplayFast.packedGroup 4 0xba406a80c500ca009c07f87c3100e008a00ec005002e006c2af803a803730b40094005818a006c00e8a27004a004c02c803117e61c04003933f026638fc1b780048037004c02c855f018a00cc004933f0035005616d8006802703140098033265213c400b8009267e00d2009c55f0f1a005c99484f1001e33cc0098039057a3b44122803680274ca40e591b7033a0bbc00c8699124e005c112801322ea007c0164013802a00aa007c55f057e0d8c1ba801280130a94004804b0b220a9400e9329017600cc007901e800b010405d9107000a0212011c2c9046200e200dd329002e21e2000c00124f10066000951a80230004011400b80020152003c00100a1001602580010016001c01884eb26523f7c02893a30009002e003804b008e157c49b87dd1cf5001e38980071b56012a003c0bb0016005c02584f1096a001c00e8701144e4cfc008801a80171564979835a800f1f74002c0050016005c02580311496006403082bd0346001c9c94005800a00bc7ea8a4b00d609cc022806700962e3c278803c808b125415986dc805f011400540058016001401780459faa0062017c0050d32002c7ea8a4b005e01141928920805f000414489270ef61fcc14b8373000211440174005801600143d68325002e3cc2005c05f00c601b4024804b057a) (q (ReplayFast.packedGroup 3 0x3e0038009000600041f0801722ea00ea005c0110002001c1f080170016000c3c685af0e1e00647688679066e19f402b84f91b7613a4a6c8017001d004600380310e261d34008844d29761422008c0070e9a00240008629018d003e01c8021010e00fa005c00904c200c2004c007000600043c6804f00523b42003c2bd001200041f087390e8a003c00380a30276006c009859900ea00043c6800b29420054008805309c6016c23685f2803703bc01840078026010c0034013801200041f08745001e4e8c5c2400f80022b62002c4f90003001401880170036004c07a8059001e0074353850922ea08044d5805d0002) (ReplayFast.packedGroup 1 0x9600342c88001000e0024018800b229e0fe400180048003001c0088017000600040078dbb09f1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35054 : (runProg 6 (evenMask 217) (s35054,get4 s35054 0) p35054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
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
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h88 h90 h96 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u82 Z2574 82) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35054 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7501 u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),(R (R Z5014 u76 76) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1812 u100 100),Z5824,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2680,Z6588,Z2680,Z2680⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3724,Z7682,(R (R Z191 u76 76) u100 100)⟩,⟨(R Z1021 u88 88),(R Z5222 u90 90),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2115,(R Z6048 u88 88),Z2115,Z2115⟩,⟨(R u113 Z2952 113),(R Z6798 u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z4269 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1260,(R (R Z5443 u32 32) u96 96),Z1260,Z1260⟩,⟨Z2300,Z6250,Z2300,Z2300⟩,⟨(R u108 Z3116 108),(R Z6958 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4822 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1478,(R (R Z5662 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6416,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),Z7118,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R Z7525 u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5069,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1880 38),Z5864,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2743 113),Z6663,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z7731,(R u65 Z233 65)⟩,⟨(R Z1074 u81 81),(R (R Z5265 u32 32) u96 96),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2146,Z6070,Z2146,Z2146⟩,⟨Z2991,Z6829,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4541 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1300,Z1300⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨Z3175,Z6991,Z3175,Z3175⟩⟩,⟨⟨Z678,(R Z4864 u100 100),Z678,Z678⟩,⟨Z1509,(R (R Z5727 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6463,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7167,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,Z7567,(R u1 Z89 1)⟩,⟨Z950,(R (R Z5127 u32 32) u96 96),Z950,Z950⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),(R Z5974 u88 88),(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u127 Z2837 127),Z6722,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z285,Z3830,Z7837,Z285⟩,⟨(R u118 Z1122 118),Z5306,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨(R u108 Z2175 108),Z6110,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3049 127),Z6873,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,(R (R Z4757 u32 32) u96 96),Z484,Z484⟩,⟨Z1371,(R (R Z5548 u90 90) u100 100),Z1371,Z1371⟩,⟨Z2361,(R Z6352 u88 88),Z2361,Z2361⟩,⟨(R u118 Z3218 118),Z7056,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z707,(R Z4925 u76 76),Z707,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5743 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z6498,Z2594,Z2594⟩,⟨Z3380,Z7333,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z7634,Z139⟩,⟨Z978,Z5174,Z978,Z978⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6008,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u118 Z2886 118),Z6769,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1185,(R (R Z5371 u32 32) u96 96),Z1185,Z1185⟩,⟨(R u108 Z2224 108),Z6147,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),Z6929,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4782,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1408,(R (R Z5605 u32 32) u96 96),Z1408,Z1408⟩,⟨Z2387,(R Z6380 u88 88),Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R Z7091 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5769 u100 100),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨Z2645,Z6540,Z2645,Z2645⟩,⟨Z3452,Z7424,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7506 u88 88),(R u65 Z20 65)⟩,⟨Z758,(R Z5029 u76 76),Z758,Z758⟩,⟨Z1817,Z5833,Z1817,Z1817⟩,⟨(R (R Z2696 u100 100) u114 114),Z6600,(R (R Z2696 u100 100) u114 114),(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,Z7689,(R u1 Z195 1)⟩,⟨Z1046,(R Z5230 u90 90),Z1046,Z1046⟩,⟨Z2125,Z6054,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6806,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z394 104),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1280,(R (R Z5459 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2313,Z6256,Z2313,Z2313⟩,⟨(R u63 Z3127 63),Z6972,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z643,(R (R Z4838 u32 32) u96 96),Z643,Z643⟩,⟨Z1491,Z5694,Z1491,Z1491⟩,⟨(R (R Z2476 u40 40) u44 44),Z6445,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3291 127),Z7125,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z7535 u88 88),(R u1 Z44 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R Z5078 u100 100),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z912 u81 81) 82) u90 90) u114 114)⟩,⟨Z1912,Z5890,Z1912,Z1912⟩,⟨(R u118 Z2788 118),Z6691,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z244,Z3774,Z7744,Z244⟩,⟨Z1079,(R Z5271 u100 100),Z1079,Z1079⟩,⟨Z2156,Z6079,Z2156,Z2156⟩,⟨Z3003,Z6835,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4552 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1310 u18 18),(R (R (R Z5535 u32 32) u90 90) u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2347,Z6310,Z2347,Z2347⟩,⟨(R Z3199 u54 54),Z6997,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z689,Z4900,Z689,Z689⟩,⟨Z1519,(R (R Z5731 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2518 49),Z6472,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3335,(R Z7307 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7587,(R u1 Z100 1)⟩,⟨Z960,(R (R Z5142 u32 32) u96 96),Z960,Z960⟩,⟨(R Z2002 u40 40),Z5980,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z296 u102 102),Z3843,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1154,(R (R Z5316 u32 32) u96 96),Z1154,Z1154⟩,⟨Z2179,(R Z6116 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z6886,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4766,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1388,(R Z5568 u90 90),Z1388,Z1388⟩,⟨(R u38 Z2365 38),(R Z6358 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3223 118),Z7065,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z713,(R Z4933 u76 76),Z713,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5747 u32 32) u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6504,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,Z7356,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z152,Z3697,Z7643,Z152⟩,⟨Z988,Z5188,Z988,Z988⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),Z6027,(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u118 (R u104 Z2899 104) 118),Z6778,(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,Z5391,Z1192,Z1192⟩,⟨Z2241,Z6158,Z2241,Z2241⟩,⟨Z3101,Z6936,Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4787,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1429,(R Z5611 u100 100),Z1429,Z1429⟩,⟨(R Z2396 u102 102),(R Z6391 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),Z7096,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4981 u76 76) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z5773 u100 100),Z1765,Z1765⟩,⟨Z2656,Z6556,Z2656,Z2656⟩,⟨Z3458,Z7440,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3553,(R Z7512 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),(R Z5050 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,Z5845,Z1834,Z1834⟩,⟨(R u49 Z2713 49),Z6616,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3746,Z7696,(R u1 Z207 1)⟩,⟨Z1053,(R (R Z5247 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2134,Z6059,Z2134,Z2134⟩,⟨Z2977,Z6817,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4513 u32 32) u96 96) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5463 u32 32) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2326,Z6278,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6978,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4854 u32 32) u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1496,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1496,Z1496⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6452,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u127 Z3296 127),Z7133,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R Z7543 u88 88),(R u65 Z65 65)⟩,⟨Z917,Z5090,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5955,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u118 (R (R Z2802 u102 102) u114 114) 118),Z6707,(R u118 (R (R Z2802 u102 102) u114 114) 118),(R u118 (R (R Z2802 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z260 38),Z3799,Z7758,(R u38 Z260 38)⟩,⟨(R u82 Z1107 82),Z5285,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u108 Z2164 108),Z6090,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3016 u90 90) u114 114),Z6844,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨Z465,(R (R Z4737 u76 76) u90 90),Z465,Z465⟩,⟨Z1343,(R (R (R Z5539 u32 32) u90 90) u96 96),Z1343,Z1343⟩,⟨Z2352,Z6316,Z2352,Z2352⟩,⟨(R Z3203 u54 54),Z7006,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z693,(R Z4905 u76 76),Z693,Z693⟩,⟨Z1535,(R (R Z5735 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u113 Z2532 113),Z6482,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3355,(R Z7311 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,Z7594,(R u65 Z116 65)⟩,⟨(R Z965 u81 81),(R (R Z5146 u32 32) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 Z2009 104),Z5988,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2855,Z6739,Z2855,Z2855⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1171,(R Z5336 u90 90),Z1171,Z1171⟩,⟨Z2187,Z6128,Z2187,Z2187⟩,⟨Z3068,Z6891,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4770 u90 90),Z512,Z512⟩,⟨Z1393,(R Z5578 u90 90),Z1393,Z1393⟩,⟨Z2371,(R Z6366 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3234 63),Z7081,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,(R (R Z4942 u76 76) u100 100),Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5751 u32 32) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),Z6519,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z7387,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z161,Z3706,Z7649,Z161⟩,⟨(R u82 Z999 82),(R Z5198 u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2095,Z6032,Z2095,Z2095⟩,⟨(R u49 Z2921 49),Z6784,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3883,Z349,Z349⟩,⟨Z1201,Z5408,Z1201,Z1201⟩,⟨(R u108 Z2280 108),Z6168,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3108,(R Z6947 u88 88),Z3108,Z3108⟩⟩,⟨⟨Z586,Z4795,Z586,Z586⟩,⟨(R (R Z1444 u76 76) u90 90),Z5650,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2400 u102 102),Z6402,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3258 127),Z7107,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1787,(R Z5781 u100 100),Z1787,Z1787⟩,⟨Z2667,Z6566,Z2667,Z2667⟩,⟨Z3467,Z7449,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7519 u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z788 79),(R Z5059 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6626,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3759,Z7711,(R u65 Z225 65)⟩,⟨Z1064,(R (R Z5261 u32 32) u96 96),Z1064,Z1064⟩,⟨Z2142,Z6064,Z2142,Z2142⟩,⟨Z2986,Z6821,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4528 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1292,Z5486,Z1292,Z1292⟩,⟨Z2338,Z6284,Z2338,Z2338⟩,⟨(R u127 Z3163 127),Z6983,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4858 u32 32) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1505,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1505,Z1505⟩,⟨(R u108 (R u104 Z2498 104) 108),Z6458,(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3637,(R Z7556 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨Z940,(R Z5108 u90 90),Z940,Z940⟩,⟨(R u38 Z1931 38),Z5966,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2814 63),(R Z6717 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3826,Z7772,(R u38 Z267 38)⟩,⟨(R u118 Z1112 118),Z5297,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2169,Z6099,Z2169,Z2169⟩,⟨(R u63 Z3024 63),Z6855,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4751,Z475,Z475⟩,⟨Z1364,(R (R Z5544 u90 90) u100 100),Z1364,Z1364⟩,⟨(R u38 Z2357 38),Z6338,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u118 Z3212 118),Z7026,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z697,(R Z4917 u76 76),Z697,Z697⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5739 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6492,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3373,(R Z7317 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3672,Z7611,(R u65 Z127 65)⟩,⟨Z970,(R Z5151 u100 100),Z970,Z970⟩,⟨(R u104 Z2065 104),Z5994,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6747,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z315 15),Z3862,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R (R Z5366 u32 32) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2217 108),Z6134,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),Z6900,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4774 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1398,(R (R Z5600 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2380,(R Z6371 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3241 63),(R Z7085 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z722,(R (R (R Z4955 u32 32) u76 76) u96 96),Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5763 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),Z6534,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3437,(R Z7401 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z173,Z3713,Z7659,Z173⟩,⟨(R u82 Z1010 82),Z5206,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2108,Z6042,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6794 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z365,(R (R Z4008 u32 32) u96 96),Z365,Z365⟩,⟨Z1235,(R Z5428 u90 90),Z1235,Z1235⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6242,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3112,(R Z6951 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1452,(R (R Z5657 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6410,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3262 127),Z7112,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5788 u100 100),Z1808,Z1808⟩,⟨Z2671,Z6572,Z2671,Z2671⟩,⟨Z3505,(R Z7490 u88 88),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R Z7502 u88 88),(R u1 Z12 1)⟩,⟨(R u79 Z754 79),(R (R Z5017 u76 76) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z5826,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2682,Z6590,Z2682,Z2682⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3733,Z7684,(R (R Z192 u76 76) u100 100)⟩,⟨Z1023,(R Z5223 u90 90),Z1023,Z1023⟩,⟨Z2116,Z6050,Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z6802 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4271 u32 32) u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1273,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1273,Z1273⟩,⟨Z2302,Z6252,Z2302,Z2302⟩,⟨(R u108 Z3117 108),Z6960,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4827 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1479,(R Z5665 u100 100),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6420,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),Z7119,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7527 u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5072,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1891,Z5865,Z1891,Z1891⟩,⟨(R u113 Z2745 113),Z6671,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,Z7735,(R u65 Z237 65)⟩,⟨(R Z1075 u81 81),(R (R Z5266 u32 32) u96 96),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2153,Z6071,Z2153,Z2153⟩,⟨Z2992,Z6830,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4543 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,(R (R Z5522 u90 90) u100 100),Z1301,Z1301⟩,⟨Z2343,Z6302,Z2343,Z2343⟩,⟨Z3177,Z6992,Z3177,Z3177⟩⟩,⟨⟨Z679,Z4876,Z679,Z679⟩,⟨Z1510,(R (R Z5728 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6464,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3645,Z7568,(R u1 Z90 1)⟩,⟨Z951,(R (R (R Z5138 u32 32) u96 96) u100 100),Z951,Z951⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),(R Z5975 u88 88),(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z2840 127),Z6727,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z287,Z3831,Z7839,Z287⟩,⟨Z1129,Z5309,Z1129,Z1129⟩,⟨(R u108 Z2176 108),Z6112,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3050 127),Z6878,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z492,(R Z4758 u100 100),Z492,Z492⟩,⟨Z1375,(R (R Z5550 u90 90) u100 100),Z1375,Z1375⟩,⟨(R u38 Z2362 38),(R Z6354 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u118 Z3220 118),Z7057,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z709,(R (R (R Z4926 u32 32) u76 76) u96 96),Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5744 u32 32) u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),Z6499,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z7340,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7639,Z141⟩,⟨Z979,Z5177,Z979,Z979⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6015,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u118 (R u104 Z2888 104) 118),Z6771,(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1186,(R (R Z5372 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u108 Z2225 108),Z6148,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3097 u44 44),(R Z6932 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4783,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1409,(R (R Z5606 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2390,(R Z6386 u88 88),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z7092 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4976 u76 76) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),(R Z5770 u100 100),(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2647,Z6547,Z2647,Z2647⟩,⟨Z3454,Z7431,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7508 u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z5037 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1821,Z5839,Z1821,Z1821⟩,⟨(R (R Z2697 u100 100) u114 114),Z6607,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,Z7691,(R u1 Z200 1)⟩,⟨Z1048,(R Z5231 u90 90),Z1048,Z1048⟩,⟨Z2130,Z6055,Z2130,Z2130⟩,⟨Z2961,Z6808,Z2961,Z2961⟩⟩,⟨⟨(R u104 Z397 104),(R Z4389 u90 90),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5460 u32 32) u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2317,Z6260,Z2317,Z2317⟩,⟨(R u63 Z3128 63),Z6973,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,Z5700,Z1492,Z1492⟩,⟨(R Z2477 u44 44),Z6446,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3292 127),Z7127,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7536 u88 88),(R u65 Z62 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u114 114),Z5081,(R (R u82 (R Z913 u81 81) 82) u114 114),(R (R u82 (R Z913 u81 81) 82) u114 114)⟩,⟨Z1913,(R Z5898 u88 88),Z1913,Z1913⟩,⟨(R u118 Z2794 118),Z6698,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z247,Z3793,Z7745,Z247⟩,⟨Z1084,(R Z5273 u100 100),Z1084,Z1084⟩,⟨(R Z2159 u44 44),Z6080,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3012 u114 114),Z6836,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4733 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1312 u18 18),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2348,Z6311,Z2348,Z2348⟩,⟨Z3200,Z6998,Z3200,Z3200⟩⟩,⟨⟨Z690,Z4901,Z690,Z690⟩,⟨Z1520,(R (R Z5732 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7308 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3654,Z7588,(R u1 Z102 1)⟩,⟨Z961,(R (R Z5143 u32 32) u96 96),Z961,Z961⟩,⟨(R u104 Z2004 104),Z5982,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z297 u102 102),Z3847,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1155,(R Z5317 u100 100),Z1155,Z1155⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨(R u127 Z3061 127),(R Z6887 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4767,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1389,(R Z5571 u90 90),Z1389,Z1389⟩,⟨(R u38 Z2366 38),(R Z6362 u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3226,Z7067,Z3226,Z3226⟩⟩,⟨⟨Z715,(R Z4936 u76 76),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5748 u32 32) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),Z6511,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3412,Z7358,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3699,Z7644,Z158⟩,⟨Z989,Z5189,Z989,Z989⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨Z2912,(R Z6779 u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1194,Z5392,Z1194,Z1194⟩,⟨(R u108 Z2269 108),Z6159,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3105 108),Z6937,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z567,(R (R Z4788 u32 32) u96 96),Z567,Z567⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5613 u100 100),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2397,(R Z6398 u88 88),Z2397,Z2397⟩,⟨(R u127 Z3255 127),Z7097,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4988 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R Z5774 u100 100),Z1770,Z1770⟩,⟨Z2664,Z6558,Z2664,Z2664⟩,⟨Z3460,Z7441,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3557,(R Z7513 u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z5052 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5846,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3749,Z7701,(R u1 Z212 1)⟩,⟨Z1057,(R Z5248 u100 100),Z1057,Z1057⟩,⟨Z2135,Z6060,Z2135,Z2135⟩,⟨Z2978,Z6818,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4515 u32 32) u96 96) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1287 u81 81),(R Z5469 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2327,Z6279,Z2327,Z2327⟩,⟨(R u127 Z3153 127),Z6979,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4855 u32 32) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1497,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1497,Z1497⟩,⟨(R u104 Z2494 104),Z6454,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3298 127),Z7134,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7545 u88 88),(R u65 Z66 65)⟩,⟨Z934,(R (R Z5091 u32 32) u96 96),Z934,Z934⟩,⟨(R Z1922 u102 102),Z5956,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u118 (R (R Z2804 u102 102) u114 114) 118),Z6713,(R u118 (R (R Z2804 u102 102) u114 114) 118),(R u118 (R (R Z2804 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z262 38),Z3800,Z7763,(R u38 Z262 38)⟩,⟨(R u82 Z1108 82),Z5292,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u108 Z2165 108),Z6091,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R (R Z3017 u90 90) u114 114),Z6845,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨Z471,(R (R (R Z4740 u32 32) u76 76) u96 96),Z471,Z471⟩,⟨Z1345,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1345,Z1345⟩,⟨(R u38 Z2353 38),Z6319,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u118 Z3208 118),Z7012,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z694,(R (R (R Z4910 u32 32) u76 76) u96 96),Z694,Z694⟩,⟨Z1536,(R (R Z5736 u32 32) u96 96),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6483,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7312 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z7596,(R u65 Z117 65)⟩,⟨(R Z966 u81 81),(R (R Z5147 u32 32) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 Z2010 104),Z5990,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2859,Z6742,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z302 15),Z3859,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1174,(R (R Z5341 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2189,Z6130,Z2189,Z2189⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),Z4771,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1394,(R Z5583 u90 90),Z1394,Z1394⟩,⟨Z2375,(R Z6367 u88 88),Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R Z7082 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,(R Z4945 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5752 u32 32) u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),Z6522,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3432,Z7392,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z7651,Z164⟩,⟨(R u82 Z1000 82),Z5200,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2104,Z6038,Z2104,Z2104⟩,⟨(R u49 Z2927 49),Z6789,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨(R Z1203 u32 32),Z5414,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6234,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6948 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4797,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R (R Z5653 u32 32) u96 96) u100 100),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2401,Z6404,Z2401,Z2401⟩,⟨(R u127 Z3259 127),Z7108,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1788,(R Z5782 u100 100),Z1788,Z1788⟩,⟨Z2668,Z6567,Z2668,Z2668⟩,⟨Z3498,Z7450,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3566,(R Z7521 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z793 79),(R (R Z5062 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1873 38),Z5856,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6627,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7720,(R u65 Z226 65)⟩,⟨(R Z1070 u81 81),(R (R Z5262 u32 32) u96 96),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2143,Z6066,Z2143,Z2143⟩,⟨Z2988,Z6825,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4532 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1294,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1294,Z1294⟩,⟨Z2339,Z6290,Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6986,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4860 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1506,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6459,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7151,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7561 u88 88),(R u65 Z70 65)⟩,⟨Z941,(R Z5111 u90 90),Z941,Z941⟩,⟨(R u38 Z1933 38),Z5968,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2815 63),Z6719,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z268,Z3827,Z7791,Z268⟩,⟨(R u82 Z1119 82),Z5303,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2172,Z6100,Z2172,Z2172⟩,⟨(R u63 Z3025 63),Z6859,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4752,Z478,Z478⟩,⟨Z1366,(R (R Z5545 u90 90) u100 100),Z1366,Z1366⟩,⟨Z2358,Z6347,Z2358,Z2358⟩,⟨(R u118 Z3214 118),Z7031,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z703,(R Z4920 u76 76),Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5740 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6494,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R Z7319 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3675,Z7629,(R u65 Z128 65)⟩,⟨Z975,(R Z5152 u100 100),Z975,Z975⟩,⟨(R u104 Z2066 104),Z5996,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2883 u40 40) u54 54),(R Z6765 u88 88),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),(R (R Z5367 u32 32) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2218 108),Z6136,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3093,Z6917,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z525 15),Z4777,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1402,(R (R Z5601 u32 32) u96 96),Z1402,Z1402⟩,⟨Z2381,(R Z6372 u88 88),Z2381,Z2381⟩,⟨(R u63 Z3247 63),(R Z7086 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z723,(R Z4963 u76 76),Z723,Z723⟩,⟨Z1712,(R Z5764 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2634 113),Z6535,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3439,(R Z7408 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z179,Z3716,Z7663,Z179⟩,⟨(R u82 Z1011 82),Z5207,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2110,Z6043,Z2110,Z2110⟩,⟨(R u113 Z2943 113),(R Z6795 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z367,(R (R (R Z4080 u32 32) u76 76) u96 96),Z367,Z367⟩,⟨Z1236,Z5431,Z1236,Z1236⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6244,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6953 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4818 u90 90),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1455,(R (R Z5659 u32 32) u96 96),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6411,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),Z7114,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1809,Z5818,Z1809,Z1809⟩,⟨Z2672,Z6579,Z2672,Z2672⟩,⟨Z3506,(R Z7491 u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R Z7503 u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R (R Z5019 u76 76) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1814 u100 100),Z5828,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2691,Z6598,Z2691,Z2691⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3735,Z7686,(R (R Z193 u76 76) u100 100)⟩,⟨Z1038,(R (R (R Z5224 u32 32) u90 90) u96 96),Z1038,Z1038⟩,⟨Z2121,Z6051,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6803 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4272 u32 32) u96 96),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1274,(R (R Z5457 u32 32) u96 96),Z1274,Z1274⟩,⟨Z2303,Z6254,Z2303,Z2303⟩,⟨Z3119,Z6970,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z622 15),Z4832,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1480,(R Z5668 u100 100),Z1480,Z1480⟩,⟨Z2454,Z6428,Z2454,Z2454⟩,⟨(R u63 Z3270 63),Z7120,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7528 u88 88),(R u1 Z40 1)⟩,⟨(R u82 Z902 82),(R Z5074 u90 90),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1897,Z5868,Z1897,Z1897⟩,⟨(R u118 Z2781 118),Z6672,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,Z7737,(R u65 Z238 65)⟩,⟨Z1076,(R (R Z5267 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2154,Z6072,Z2154,Z2154⟩,⟨Z2994,Z6831,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4544 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1304,Z1304⟩,⟨Z2344,Z6306,Z2344,Z2344⟩,⟨Z3196,Z6993,Z3196,Z3196⟩⟩,⟨⟨Z684,Z4879,Z684,Z684⟩,⟨Z1517,(R (R Z5729 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u49 Z2516 49),Z6470,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3327,Z7171,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3647,Z7574,(R u1 Z91 1)⟩,⟨Z952,(R (R Z5140 u32 32) u96 96),Z952,Z952⟩,⟨Z1977,(R Z5976 u88 88),Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6728,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z290,Z3832,Z7841,Z290⟩,⟨Z1130,Z5311,Z1130,Z1130⟩,⟨(R u108 Z2177 108),(R Z6114 u88 88),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3051 127),Z6880,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z503,Z4761,Z503,Z503⟩,⟨Z1381,(R Z5563 u90 90),Z1381,Z1381⟩,⟨(R u38 Z2363 38),(R Z6355 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u118 Z3221 118),Z7058,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z710,(R (R Z4927 u76 76) u100 100),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5745 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6500,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z7349,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z7640,Z146⟩,⟨Z980,Z5179,Z980,Z980⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6016,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u118 Z2896 118),Z6775,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1188,(R Z5378 u100 100),Z1188,Z1188⟩,⟨Z2229,Z6155,Z2229,Z2229⟩,⟨Z3099,Z6934,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z556 79),Z4784,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R (R Z5607 u32 32) u96 96),Z1410,Z1410⟩,⟨Z2393,(R Z6387 u88 88),Z2393,Z2393⟩,⟨(R u127 Z3252 127),(R Z7094 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4977 u76 76) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5771 u100 100),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2652,Z6548,Z2652,Z2652⟩,⟨Z3455,Z7434,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R Z7509 u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z5038 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R (R Z2699 u100 100) u114 114),Z6608,(R (R Z2699 u100 100) u114 114),(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z201 1),Z3741,Z7693,(R u1 Z201 1)⟩,⟨Z1051,(R Z5234 u90 90),Z1051,Z1051⟩,⟨Z2131,Z6056,Z2131,Z2131⟩,⟨Z2965,Z6809,Z2965,Z2965⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4428 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5461 u32 32) u96 96),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨(R u63 Z3140 63),Z6974,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4852 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1494,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1494,Z1494⟩,⟨(R Z2478 u40 40),Z6448,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3293 127),Z7128,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z7538 u88 88),(R u65 Z63 65)⟩,⟨(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),Z5084,(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z914 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1918 u102 102),Z5918,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u118 (R (R Z2800 u102 102) u114 114) 118),Z6699,(R u118 (R (R Z2800 u102 102) u114 114) 118),(R u118 (R (R Z2800 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z251 38),Z3794,Z7755,(R u38 Z251 38)⟩,⟨Z1090,(R Z5275 u100 100),Z1090,Z1090⟩,⟨(R Z2162 u44 44),Z6087,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3013 u90 90) u114 114),Z6838,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z459,(R Z4734 u76 76),Z459,Z459⟩,⟨(R Z1314 u18 18),(R (R (R Z5537 u32 32) u90 90) u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u38 Z2350 38),Z6312,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3201 u54 54),Z7000,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z691,Z4902,Z691,Z691⟩,⟨(R Z1526 u32 32),(R (R Z5733 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2530 113),Z6479,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7309 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,Z7589,(R u1 Z104 1)⟩,⟨Z963,(R (R Z5144 u32 32) u96 96),Z963,Z963⟩,⟨(R u104 Z2006 104),Z5984,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2850 127),Z6737,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3848,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1167,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1167,Z1167⟩,⟨Z2181,Z6122,Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z6889,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4768,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1390,(R Z5574 u90 90),Z1390,Z1390⟩,⟨Z2367,(R Z6363 u88 88),Z2367,Z2367⟩,⟨(R u63 Z3232 63),Z7070,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R (R Z4938 u76 76) u90 90),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5749 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),Z6512,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,Z7359,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3701,Z7646,Z159⟩,⟨Z990,Z5195,Z990,Z990⟩,⟨Z2084,Z6030,Z2084,Z2084⟩,⟨(R u49 Z2914 49),Z6782,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1195,Z5399,Z1195,Z1195⟩,⟨(R u108 Z2271 108),Z6165,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3106,Z6942,Z3106,Z3106⟩⟩,⟨⟨Z576,(R Z4789 u100 100),Z576,Z576⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5616 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R Z6399 u88 88),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3256 127),Z7104,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,(R Z5775 u100 100),Z1774,Z1774⟩,⟨Z2665,Z6559,Z2665,Z2665⟩,⟨Z3463,Z7444,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3559,(R Z7514 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z5053 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5849,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2724 u54 54),Z6619,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u1 Z213 1),Z3756,Z7702,(R u1 Z213 1)⟩,⟨Z1058,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1058,Z1058⟩,⟨Z2136,Z6062,Z2136,Z2136⟩,⟨Z2981,Z6819,Z2981,Z2981⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4516 u32 32) u96 96) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1289,(R Z5471 u100 100),Z1289,Z1289⟩,⟨Z2329,Z6280,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z6981,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4856 u32 32) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1499,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1499,Z1499⟩,⟨(R u104 Z2495 104),Z6455,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3316 u96 96),Z7136,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3632,(R Z7553 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨Z935,(R (R (R Z5104 u32 32) u90 90) u96 96),Z935,Z935⟩,⟨Z1923,Z5958,Z1923,Z1923⟩,⟨(R u118 (R (R Z2805 u102 102) u114 114) 118),Z6715,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R u118 (R (R Z2805 u102 102) u114 114) 118)⟩⟩,⟨⟨(R u38 Z263 38),Z3803,Z7765,(R u38 Z263 38)⟩,⟨(R u118 (R u82 Z1109 82) 118),Z5295,(R u118 (R u82 Z1109 82) 118),(R u118 (R u82 Z1109 82) 118)⟩,⟨(R u108 Z2166 108),Z6092,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3018,Z6847,Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4744 u76 76),Z472,Z472⟩,⟨Z1356,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1356,Z1356⟩,⟨Z2355,Z6320,Z2355,Z2355⟩,⟨Z3209,Z7013,Z3209,Z3209⟩⟩,⟨⟨Z695,(R (R Z4911 u76 76) u100 100),Z695,Z695⟩,⟨Z1546,(R (R Z5737 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u113 Z2535 113),Z6490,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R Z7314 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,Z7602,(R u65 Z118 65)⟩,⟨(R Z967 u81 81),(R Z5149 u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2029,Z5991,Z2029,Z2029⟩,⟨Z2877,Z6744,Z2877,Z2877⟩⟩,⟨⟨(R u15 Z308 15),Z3860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z5352 u32 32) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2212 u44 44),Z6131,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3082,Z6897,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z517 15),Z4772,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1396,(R (R Z5587 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2377,(R Z6368 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7083 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,(R (R Z4952 u76 76) u90 90),Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5761 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),Z6523,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3433,Z7396,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z165,Z3708,Z7656,Z165⟩,⟨Z1004,Z5202,Z1004,Z1004⟩,⟨Z2105,Z6039,Z2105,Z2105⟩,⟨(R u49 Z2930 49),Z6790,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z356,(R (R Z4005 u32 32) u96 96),Z356,Z356⟩,⟨Z1205,(R Z5418 u90 90),Z1205,Z1205⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6236,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3110,(R Z6949 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4802 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5655 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6406,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7109,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,(R Z5784 u100 100),Z1789,Z1789⟩,⟨Z2669,Z6568,Z2669,Z2669⟩,⟨Z3500,Z7458,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,(R Z7522 u88 88),Z35⟩,⟨(R (R Z810 u76 76) u96 96),(R Z5063 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u38 Z1875 38),Z5858,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6628,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u65 Z227 65),Z3761,Z7727,(R u65 Z227 65)⟩,⟨(R Z1071 u81 81),(R (R Z5263 u32 32) u96 96),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2144,Z6067,Z2144,Z2144⟩,⟨Z2989,Z6826,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4536 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1295,(R Z5514 u90 90),Z1295,Z1295⟩,⟨Z2340,Z6291,Z2340,Z2340⟩,⟨(R u127 Z3165 127),Z6988,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z669,(R Z4861 u100 100),Z669,Z669⟩,⟨Z1507,(R (R Z5725 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6460,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3641,(R Z7563 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z948,(R Z5112 u90 90),Z948,Z948⟩,⟨(R u38 Z1942 38),Z5970,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2826 63),Z6720,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z276,Z3828,Z7795,Z276⟩,⟨(R u118 (R u82 Z1120 82) 118),Z5304,(R u118 (R u82 Z1120 82) 118),(R u118 (R u82 Z1120 82) 118)⟩,⟨(R u108 Z2173 108),Z6106,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3037 63),Z6860,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z481,(R Z4754 u90 90),Z481,Z481⟩,⟨Z1369,(R (R Z5546 u90 90) u100 100),Z1369,Z1369⟩,⟨(R u38 Z2359 38),Z6348,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3215,Z7033,Z3215,Z3215⟩⟩,⟨⟨Z704,(R Z4921 u76 76),Z704,Z704⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5741 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6495,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3376,Z7331,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,Z7631,(R u65 Z129 65)⟩,⟨Z976,(R Z5153 u100 100),Z976,Z976⟩,⟨(R u104 Z2076 104),Z5999,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2884 u40 40),Z6767,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,(R (R Z5369 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u108 Z2219 108),Z6139,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),(R Z6918 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4780,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,(R (R Z5602 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2384,(R Z6378 u88 88),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R Z7087 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4964 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1723 38),(R Z5766 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2635 113),Z6536,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,Z7422,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3719,Z7674,(R Z188 u76 76)⟩,⟨(R u82 Z1012 82),(R (R Z5211 u32 32) u96 96),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2112,(R Z6046 u88 88),Z2112,Z2112⟩,⟨(R u113 Z2946 113),(R Z6796 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4148 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1254,(R (R Z5432 u32 32) u96 96),Z1254,Z1254⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6246,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3114 108),(R Z6955 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z618,(R Z4819 u90 90),Z618,Z618⟩,⟨Z1470,(R (R Z5660 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6412,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7115,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,Z5819,Z1810,Z1810⟩,⟨Z2673,Z6580,Z2673,Z2673⟩,⟨Z3517,(R Z7492 u88 88),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R Z7504 u88 88),(R u65 Z19 65)⟩,⟨(R u79 Z757 79),(R (R Z5020 u76 76) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1815 u100 100),Z5831,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6599,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩⟩,⟨⟨Z194,Z3737,Z7688,Z194⟩,⟨Z1044,(R (R Z5225 u90 90) u100 100),Z1044,Z1044⟩,⟨Z2122,Z6052,Z2122,Z2122⟩,⟨(R u113 Z2956 113),(R Z6805 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4328 u32 32) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1277,(R (R Z5458 u32 32) u96 96),Z1277,Z1277⟩,⟨Z2304,Z6255,Z2304,Z2304⟩,⟨Z3124,Z6971,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),Z4836,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,(R Z5670 u100 100),Z1481,Z1481⟩,⟨(R (R Z2475 u40 40) u44 44),Z6438,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3272 63),Z7124,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7530 u88 88),(R u1 Z42 1)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R Z5077 u32 32) u96 96),(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨Z1911,Z5871,Z1911,Z1911⟩,⟨(R u118 Z2783 118),Z6690,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7740,(R u65 Z239 65)⟩,⟨Z1078,(R Z5270 u100 100),Z1078,Z1078⟩,⟨Z2155,Z6078,Z2155,Z2155⟩,⟨Z2997,Z6833,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4548 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1307,Z1307⟩,⟨Z2345,Z6308,Z2345,Z2345⟩,⟨(R Z3198 u54 54),Z6995,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z688,Z4899,Z688,Z688⟩,⟨Z1518,(R (R Z5730 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u49 Z2517 49),Z6471,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3328,Z7296,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z7577,(R u1 Z92 1)⟩,⟨Z953,(R (R Z5141 u32 32) u96 96),Z953,Z953⟩,⟨(R Z2001 u40 40),Z5978,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2846 127),(R Z6734 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3842,Z7850,(R Z295 u102 102)⟩,⟨Z1136,Z5312,Z1136,Z1136⟩,⟨(R u108 Z2178 108),(R Z6115 u88 88),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3056 127),Z6882,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4764,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z5567 u90 90),Z1382,Z1382⟩,⟨Z2364,(R Z6356 u88 88),Z2364,Z2364⟩,⟨Z3222,Z7062,Z3222,Z3222⟩⟩,⟨⟨Z712,(R Z4930 u76 76),Z712,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5746 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6503,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7350,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z150,Z3688,Z7642,Z150⟩,⟨Z987,Z5186,Z987,Z987⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6018,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u118 (R u104 Z2897 104) 118),Z6776,(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3876,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1189,(R Z5379 u100 100),Z1189,Z1189⟩,⟨Z2231,Z6156,Z2231,Z2231⟩,⟨(R u108 Z3100 108),Z6935,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4785 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1414,(R Z5610 u100 100),Z1414,Z1414⟩,⟨(R Z2395 u102 102),(R Z6390 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3253 127),Z7095,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5772 u100 100),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2653,Z6555,Z2653,Z2653⟩,⟨Z3456,Z7435,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R Z7511 u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z5047 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1828,Z5843,Z1828,Z1828⟩,⟨Z2700,Z6615,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3745,Z7694,(R u1 Z206 1)⟩,⟨Z1052,(R (R Z5236 u32 32) u96 96),Z1052,Z1052⟩,⟨Z2133,Z6058,Z2133,Z2133⟩,⟨Z2968,Z6815,Z2968,Z2968⟩⟩,⟨⟨Z406,(R (R Z4472 u32 32) u96 96),Z406,Z406⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5462 u32 32) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2319,Z6272,Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z6976,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4853 u32 32) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1495,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1495,Z1495⟩,⟨(R (R Z2479 u40 40) u44 44),Z6450,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3295 127),Z7131,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3604,(R Z7542 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R Z5088 u90 90),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),Z5954,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R Z2801 u114 114) 118),Z6706,(R u118 (R Z2801 u114 114) 118),(R u118 (R Z2801 u114 114) 118)⟩⟩,⟨⟨(R u38 Z256 38),Z3797,Z7756,(R u38 Z256 38)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5276 u100 100),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R u108 Z2163 108),Z6088,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R (R Z3015 u90 90) u114 114),Z6842,(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨Z462,(R Z4735 u76 76),Z462,Z462⟩,⟨Z1341,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1341,Z1341⟩,⟨Z2351,Z6314,Z2351,Z2351⟩,⟨(R Z3202 u54 54),Z7001,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z692,(R Z4904 u76 76),Z692,Z692⟩,⟨Z1534,(R (R Z5734 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u113 Z2531 113),Z6480,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3353,(R Z7310 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,Z7593,(R u65 Z115 65)⟩,⟨(R Z964 u81 81),(R (R Z5145 u32 32) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u104 Z2007 104),Z5986,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2852 127),Z6738,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z299 u102 102),Z3854,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1168,(R Z5333 u90 90),Z1168,Z1168⟩,⟨Z2182,Z6124,Z2182,Z2182⟩,⟨(R u127 Z3063 127),Z6890,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4769,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1392,(R Z5577 u90 90),Z1392,Z1392⟩,⟨(R u38 Z2368 38),(R Z6364 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3233 63),Z7071,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,(R (R (R Z4941 u32 32) u76 76) u96 96),Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5750 u32 32) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),Z6518,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,Z7361,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3703,Z7648,Z160⟩,⟨(R u82 Z998 82),(R (R Z5197 u32 32) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2087,Z6031,Z2087,Z2087⟩,⟨(R u49 Z2920 49),Z6783,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1198,Z5404,Z1198,Z1198⟩,⟨(R u108 Z2274 108),Z6166,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3107 108),Z6943,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z579,Z4792,Z579,Z579⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5643,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R Z6400 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3257 127),Z7106,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4992 u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1786,(R Z5779 u100 100),Z1786,Z1786⟩,⟨Z2666,Z6560,Z2666,Z2666⟩,⟨Z3465,Z7445,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,(R Z7518 u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R Z5054 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5850,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6620,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,Z7708,(R u65 Z221 65)⟩,⟨Z1063,(R (R Z5260 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2141,Z6063,Z2141,Z2141⟩,⟨Z2984,Z6820,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4524 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1291,(R Z5472 u100 100),Z1291,Z1291⟩,⟨Z2330,Z6282,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4857 u32 32) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1500,(R (R (R Z5714 u32 32) u96 96) u100 100),Z1500,Z1500⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6456,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3317,Z7142,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7554 u88 88),(R u65 Z68 65)⟩,⟨Z939,(R (R Z5105 u90 90) u100 100),Z939,Z939⟩,⟨(R u38 Z1929 38),Z5960,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2806,Z6716,Z2806,Z2806⟩⟩,⟨⟨(R u38 Z265 38),Z3823,Z7767,(R u38 Z265 38)⟩,⟨(R u118 Z1111 118),Z5296,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2168,Z6098,Z2168,Z2168⟩,⟨(R u63 Z3023 63),Z6852,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z473,(R Z4749 u76 76),Z473,Z473⟩,⟨Z1363,(R (R Z5543 u90 90) u100 100),Z1363,Z1363⟩,⟨(R u38 Z2356 38),Z6327,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u118 Z3211 118),Z7023,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z696,(R Z4916 u76 76),Z696,Z696⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5738 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6491,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R Z7316 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,Z7604,(R u65 Z126 65)⟩,⟨(R Z969 u81 81),(R Z5150 u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2064 104),Z5992,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6745,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u15 Z309 15),Z3861,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5363 u32 32) u96 96) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2214 u44 44),Z6132,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,Z6898,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4773 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1397,(R (R (R Z5598 u32 32) u96 96) u100 100),Z1397,Z1397⟩,⟨Z2378,(R Z6370 u88 88),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7084 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,(R Z4953 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5762 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),Z6532,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7399 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z167,Z3710,Z7657,Z167⟩,⟨Z1006,Z5204,Z1006,Z1006⟩,⟨Z2107,Z6040,Z2107,Z2107⟩,⟨(R u49 Z2932 49),(R Z6793 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z359,(R (R Z4007 u32 32) u96 96),Z359,Z359⟩,⟨(R Z1208 u32 32),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6238 u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u108 Z3111 108),(R Z6950 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4813 u90 90),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1447,(R (R Z5656 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6408,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),Z7110,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R Z5785 u100 100),Z1791,Z1791⟩,⟨Z2670,Z6571,Z2670,Z2670⟩,⟨Z3501,(R Z7489 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7523 u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5068,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1879 38),Z5859,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2738 113),Z6659,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z7729,(R u65 Z232 65)⟩,⟨(R Z1072 u81 81),(R (R Z5264 u32 32) u96 96),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2145,Z6068,Z2145,Z2145⟩,⟨Z2990,Z6828,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4540 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1298,(R Z5518 u90 90),Z1298,Z1298⟩,⟨Z2341,Z6292,Z2341,Z2341⟩,⟨(R u127 Z3166 127),Z6989,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z671,(R Z4862 u100 100),Z671,Z671⟩,⟨Z1508,(R (R Z5726 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6462,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3321,Z7162,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7565 u88 88),Z88⟩,⟨Z949,(R (R Z5116 u32 32) u96 96),Z949,Z949⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z5972,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u127 Z2834 127),Z6721,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z284,Z3829,Z7812,Z284⟩,⟨(R u118 (R u82 Z1121 82) 118),Z5305,(R u118 (R u82 Z1121 82) 118),(R u118 (R u82 Z1121 82) 118)⟩,⟨(R u108 Z2174 108),Z6108,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3045 127),Z6870,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,Z4756,Z483,Z483⟩,⟨Z1370,(R (R Z5547 u90 90) u100 100),Z1370,Z1370⟩,⟨Z2360,(R Z6350 u88 88),Z2360,Z2360⟩,⟨(R u118 Z3217 118),(R Z7054 u88 88),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z705,(R (R Z4923 u76 76) u90 90),Z705,Z705⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5742 u32 32) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),Z6496,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,Z7332,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3682,Z7633,(R u65 Z130 65)⟩,⟨Z977,(R Z5156 u100 100),Z977,Z977⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),Z6000,(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R (R Z2885 u40 40) u54 54),Z6768,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1183,(R (R Z5370 u32 32) u96 96),Z1183,Z1183⟩,⟨(R u108 Z2223 108),Z6140,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),Z6921,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4781,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1404,(R (R Z5604 u32 32) u96 96),Z1404,Z1404⟩,⟨Z2386,(R Z6379 u88 88),Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z7089 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1736,(R Z5768 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2636 113),Z6539,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7423,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3722,Z7677,(R (R Z189 u76 76) u100 100)⟩,⟨Z1016,Z5214,Z1016,Z1016⟩,⟨Z2113,(R Z6047 u88 88),Z2113,Z2113⟩,⟨(R u113 Z2947 113),(R Z6797 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z4212 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1259,Z5441,Z1259,Z1259⟩,⟨Z2295,Z6248,Z2295,Z2295⟩,⟨Z3115,(R Z6956 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z619 15),(R Z4821 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1471,(R (R Z5661 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6414,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1811,Z5821,Z1811,Z1811⟩,⟨Z2678,Z6587,Z2678,Z2678⟩,⟨Z3519,(R Z7500 u88 88),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35054 ok35054)
