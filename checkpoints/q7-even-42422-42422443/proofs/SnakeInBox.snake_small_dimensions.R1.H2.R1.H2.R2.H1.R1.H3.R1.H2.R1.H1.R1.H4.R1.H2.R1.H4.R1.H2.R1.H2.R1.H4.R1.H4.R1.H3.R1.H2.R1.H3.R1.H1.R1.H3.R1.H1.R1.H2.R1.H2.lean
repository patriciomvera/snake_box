import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16629 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080987069562355808) (lf 90117) (lf 90117)) (node (lf 66524279136281) (lf 118753631862864) (lf 66524279136281) (lf 66524279136281)) (lf 2007269) (lf 3342691)) (node (node (lf 13892722831) (lf 891787499385962504) (lf 13892722831) (lf 13892722831)) (node (lf 1613893) (lf 74774038790152) (lf 1613893) (lf 1613893)) (lf 16846315731) (lf 981896878617214992)) (node (node (lf 18143888187405) (lf 972858889748545556) (lf 18143888187405) (lf 18143888187405)) (node (lf 5436465169) (lf 882786895388819476) (lf 5436465169) (lf 5436465169)) (lf 1056863) (lf 810733698323644444)) (node (node (lf 57727112241161) (lf 105015709368376) (lf 57727112241161) (lf 57727112241161)) (node (lf 53332555816989) (lf 1098976173398786098) (lf 53332555816989) (lf 53332555816989)) (lf 3490079) (lf 102266258800686))) (node (node (node (lf 4630585349) (lf 1080977168320561230) (lf 4630585349) (lf 4630585349)) (node (lf 12886417588) (lf 1044957723190165586) (lf 12886417588) (lf 12886417588)) (lf 8121098345) (lf 3252619)) (node (node (lf 3422773267) (lf 1098953083654496264) (lf 3422773267) (lf 3422773267)) (node (lf 7047012421) (lf 882780298319200264) (lf 7047012421) (lf 7047012421)) (lf 138554908639412) (lf 95660598951960)) (node (node (lf 221207) (lf 1004411579695415334) (lf 221207) (lf 221207)) (node (lf 981902380672499858) (lf 828743702544842772) (lf 981902380672499858) (lf 981902380672499858)) (lf 2023663) (lf 9297996768450533867548)) (node (node (lf 1581201) (lf 127556167467068) (lf 1581201) (lf 1581201)) (node (lf 1135030266232520860) (lf 9002902921859335503928) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3424567) (lf 12080578612))) (node (node (node (lf 10134560903) (lf 1008923972329013334) (lf 10134560903) (lf 10134560903)) (node (lf 35738221977629) (lf 127550597431391) (lf 35738221977629) (lf 35738221977629)) (lf 1639378441600868458) (lf 11677491246)) (node (node (lf 99516339626117) (lf 122608700391436) (lf 99516339626117) (lf 99516339626117)) (node (lf 7047094281) (lf 8560181037701221892104) (lf 7047094281) (lf 7047094281)) (lf 113643749955258445950812216) (lf 100063611633688)) (node (node (lf 1564823) (lf 108864469516330) (lf 1564823) (lf 1564823)) (node (lf 9076798002144061571222) (lf 990873289130475540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249050817) (lf 837769590141796392)) (node (node (lf 31339638579221) (lf 1044957722250641476) (lf 31339638579221) (lf 31339638579221)) (node (lf 106390194929471084095471648) (lf 891820483728162884) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3178821) (lf 8265123232001670463546))) (node (node (node (lf 2885787659) (lf 122604673400840) (lf 2885787659) (lf 2885787659)) (node (lf 1581121) (lf 1098953083653816328) (lf 1581121) (lf 1581121)) (lf 62129722695761) (lf 7084252365015470014480)) (node (node (lf 48932092846101) (lf 860278798225293332) (lf 48932092846101) (lf 48932092846101)) (node (lf 8634058123378647646346) (lf 1098976173398310924) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 70926889558125) (lf 981897974504865816)) (node (node (lf 12953329821) (lf 122607492530226) (lf 12953329821) (lf 12953329821)) (node (lf 15034163414) (lf 134148203872298) (lf 15034163414) (lf 15034163414)) (lf 3490065) (lf 981897974504865832)) (node (node (lf 134702591025301) (lf 1044957722384859206) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925351) (lf 1098987168515063878) (lf 1925351) (lf 1925351)) (lf 3391835) (lf 1080969471739166784)))) (node (node (node (node (lf 548875) (lf 138552156323960) (lf 548875) (lf 548875)) (node (lf 31339638497305) (lf 127550328922192) (lf 31339638497305) (lf 31339638497305)) (lf 7047274535) (lf 3309933)) (node (node (lf 44531361898509) (lf 122604673957896) (lf 44531361898509) (lf 44531361898509)) (node (lf 1026932878448541828) (lf 7231925392399170682888) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 68727597867061) (lf 113259361976336)) (node (node (lf 51131384569869) (lf 1044916484390510612) (lf 51131384569869) (lf 51131384569869)) (node (lf 6510223377) (lf 7231925398996240449556) (lf 6510223377) (lf 6510223377)) (lf 974943) (lf 10469310492)) (node (node (lf 1333122668064743432) (lf 107758515421244) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1567305453124927516) (lf 972878680487854136) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3244331) (lf 113261375242286))) (node (node (node (lf 10000343173) (lf 14362280022) (lf 10000343173) (lf 10000343173)) (node (lf 67623924949035) (lf 1004423677678944344) (lf 67623924949035) (lf 67623924949035)) (lf 131957033582820) (lf 3449251)) (node (node (lf 12013707411) (lf 122605478772748) (lf 12013707411) (lf 12013707411)) (node (lf 5436399625) (lf 990866690986704904) (lf 5436399625) (lf 5436399625)) (lf 8121147479) (lf 13690535960)) (node (node (lf 778263) (lf 1044940128051331110) (lf 778263) (lf 778263)) (node (lf 48934106587207) (lf 1044916484390223892) (lf 48934106587207) (lf 48934106587207)) (lf 9445859000902036996286) (lf 117658213859356)) (node (node (lf 1466419) (lf 891820491177246788) (lf 1466419) (lf 1466419)) (node (lf 794719) (lf 7969939296925250109496) (lf 794719) (lf 794719)) (lf 3506491) (lf 864791192066850870))) (node (node (node (lf 13355901063) (lf 9298167939321234718810) (lf 13355901063) (lf 13355901063)) (node (lf 11658630518499585720348) (lf 1099005867393450088) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 7584211047) (lf 16107044899)) (node (node (lf 810733704834072708) (lf 115461539381260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 58829979639883) (lf 1098953083654373384) (lf 58829979639883) (lf 58829979639883)) (lf 8389615707) (lf 12885426200)) (node (node (lf 8191210140627507527822) (lf 118760074313770) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 6510288983) (lf 1044926379995037734) (lf 6510288983) (lf 6510288983)) (lf 3162371) (lf 864793387331960872)) (node (node (lf 64324987412501) (lf 1098986074036666436) (lf 64324987412501) (lf 64324987412501)) (node (lf 141302345441441) (lf 972885277557784644) (lf 141302345441441) (lf 141302345441441)) (lf 3342661) (lf 1080966173204283450))) (node (node (node (lf 13624369291) (lf 105012487602184) (lf 13624369291) (lf 13624369291)) (node (lf 96718788228421268288241696) (lf 7305577260705321746440) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 140753663541480) (lf 112159850037264)) (node (node (lf 84628054252196339615170568) (lf 1004400583371014164) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 13758972100) (lf 1044936275599491084) (lf 13758972100) (lf 13758972100)) (lf 68726792364093) (lf 15033171992)) (node (node (lf 319523) (lf 1044940128856637490) (lf 319523) (lf 319523)) (node (lf 104576584825608357357895706) (lf 1098976173398392882) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293461) (lf 16107044904)) (node (node (lf 93696104730989123407855638) (lf 111057050402890) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089999768121016514) (lf 134148204101712) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3244381) (lf 14362968150)))) (node (node (node (node (lf 1204357) (lf 131955220676686) (lf 1204357) (lf 1204357)) (node (lf 66524816023593) (lf 134153237332048) (lf 66524816023593) (lf 66524816023593)) (lf 15638257863) (lf 3457393)) (node (node (lf 9731956873) (lf 1004421473286946824) (lf 9731956873) (lf 9731956873)) (node (lf 118211393151111) (lf 9002812823478508863496) (lf 118211393151111) (lf 118211393151111)) (lf 13724936101522781798452) (lf 8265105194513416765456)) (node (node (lf 121506840682645) (lf 1099000914557960212) (lf 121506840682645) (lf 121506840682645)) (node (lf 63228026216531) (lf 801722104780570644) (lf 63228026216531) (lf 63228026216531)) (lf 2105591) (lf 6862972507520915324956)) (node (node (lf 25841409253391) (lf 122609103093820) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709890977949) (lf 882806687403638840) (lf 123709890977949) (lf 123709890977949)) (lf 3359023) (lf 131953073193006))) (node (node (node (lf 13221666949) (lf 138553095848026) (lf 13221666949) (lf 13221666949)) (node (lf 137451705688242) (lf 118754504335448) (lf 137451705688242) (lf 137451705688242)) (lf 16108036326) (lf 3187075)) (node (node (lf 14161436819) (lf 14965620748) (lf 14161436819) (lf 14161436819)) (node (lf 5973352517) (lf 7305793433487435923464) (lf 5973352517) (lf 5973352517)) (lf 16577880247) (lf 8053391384)) (node (node (lf 1319055) (lf 1099000915765919782) (lf 1319055) (lf 1319055)) (node (lf 135804250415315) (lf 882786898073387028) (lf 135804250415315) (lf 135804250415315)) (lf 8658034801) (lf 138548935098396)) (node (node (lf 92487031319405306755432466) (lf 107758515519556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843423) (lf 1044936275868319800) (lf 1843423) (lf 1843423)) (lf 3350935) (lf 119858981978166))) (node (node (node (lf 1677860873) (lf 1135039055815180400) (lf 1677860873) (lf 1677860873)) (node (lf 532543) (lf 801715503818178568) (lf 532543) (lf 532543)) (lf 7449731119) (lf 864770297587499024)) (node (node (lf 3691192343) (lf 127556167467020) (lf 3691192343) (lf 3691192343)) (node (lf 120410416455883) (lf 1098953083654602760) (lf 120410416455883) (lf 120410416455883)) (lf 16980599019) (lf 105561169854488)) (node (node (lf 6509830173) (lf 134155384815658) (lf 6509830173) (lf 6509830173)) (node (lf 5973401625) (lf 101160438923306) (lf 5973401625) (lf 5973401625)) (lf 3178765) (lf 1008911876090232872)) (node (node (lf 64325524299797) (lf 108864469598278) (lf 64325524299797) (lf 64325524299797)) (node (lf 1153045214564941984) (lf 8560262135479863541828) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260747) (lf 113262583201856))) (node (node (node (lf 1206980094371930122) (lf 74771019038728) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 565315) (lf 666607518889443336) (lf 565315) (lf 565315)) (lf 7986896947) (lf 95667175669776)) (node (node (lf 6107144219) (lf 882810540257738772) (lf 6107144219) (lf 6107144219)) (node (lf 131405532717255) (lf 107759387836428) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245789) (lf 1008923970718318616)) (node (node (lf 1368103) (lf 122607492759602) (lf 1368103) (lf 1368103)) (node (lf 138003542139083) (lf 882803390747803698) (lf 138003542139083) (lf 138003542139083)) (lf 3424537) (lf 123153356161064)) (node (node (lf 9076653869361651826838) (lf 1004423676739420234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047258181) (lf 3375457) (lf 1671288)))) (node (node (node (node (lf 873778601320824964) (lf 8855419053356566134862) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 105565532897460) (lf 972892974609006674) (lf 105565532897460) (lf 105565532897460)) (lf 16577781959) (lf 3178869)) (node (node (lf 1543675923) (lf 1044957718224109576) (lf 1543675923) (lf 1543675923)) (node (lf 1035945575395639430) (lf 7969822176946659196936) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135041812513980596) (lf 1134986279257047056)) (node (node (lf 120956816408724) (lf 1004403883113906214) (lf 120956816408724) (lf 120956816408724)) (node (lf 12470512451469747699730) (lf 7305739396888977145876) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2056439) (lf 6863008536317934354460)) (node (node (lf 1071961176664227982) (lf 122609640030268) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103322218701) (lf 9002893914660080746552) (lf 139103322218701) (lf 139103322218701)) (lf 3277107) (lf 1135002771931463726))) (node (node (node (lf 4764803079) (lf 16107110512) (lf 4764803079) (lf 4764803079)) (node (lf 68723839311931) (lf 1099000919121363032) (lf 68723839311931) (lf 68723839311931)) (lf 7181262891) (lf 3359103)) (node (node (lf 83417800140907063963435012) (lf 122607894986764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 5973254153) (lf 882780301003620360) (lf 5973254153) (lf 5973254153)) (lf 66528306077785) (lf 864790088797028376)) (node (node (lf 1269903) (lf 12818284586) (lf 1269903) (lf 1269903)) (node (lf 118211661586583) (lf 9002902902068126203924) (lf 118211661586583) (lf 118211661586583)) (lf 8657969217) (lf 11677319208)) (node (node (lf 1089973376486105234) (lf 972885278027612228) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1843297) (lf 107759387836476) (lf 1843297) (lf 1843297)) (lf 3473729) (lf 9298023806540972556346))) (node (node (node (lf 79174032212100) (lf 115461539487826) (lf 79174032212100) (lf 79174032212100)) (node (lf 1581247) (lf 74772159496200) (lf 1581247) (lf 1581247)) (lf 16040943823) (lf 1080943082922508304)) (node (node (lf 14429642887) (lf 14966161420) (lf 14429642887) (lf 14429642887)) (node (lf 129207314800843) (lf 909808493555515404) (lf 129207314800843) (lf 129207314800843)) (lf 16846250203) (lf 13691191320)) (node (node (lf 4362346513) (lf 1004410480989077554) (lf 4362346513) (lf 4362346513)) (node (lf 66526963769369) (lf 1044942872669356074) (lf 66526963769369) (lf 66526963769369)) (lf 3326221) (lf 1671208)) (node (node (lf 16443154611) (lf 972886377539240006) (lf 16443154611) (lf 16443154611)) (node (lf 106994141370981130044981282) (lf 972886377069412422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195219) (lf 12885884992))) (node (node (node (lf 3154255887) (lf 882810539452432392) (lf 3154255887) (lf 3154255887)) (node (lf 1614019) (lf 74770817564680) (lf 1614019) (lf 1614019)) (lf 16846332147) (lf 864770301345923088)) (node (node (lf 14698127515) (lf 81370236452884) (lf 14698127515) (lf 14698127515)) (node (lf 999912930287337614) (lf 127550597431308) (lf 999912930287337614) (lf 999912930287337614)) (lf 140754468946140) (lf 123153356161048)) (node (node (lf 126456052433063) (lf 1004411580903374904) (lf 126456052433063) (lf 126456052433063)) (node (lf 9224371956933029609626) (lf 9002902918560800620594) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3391773) (lf 98967723868206)) (node (node (lf 35737953558553) (lf 1098989367538212938) (lf 35737953558553) (lf 35737953558553)) (lf 16443580645) (lf 3490145) (lf 117661435363414))))) (node (node (node (node (node (lf 286725) (lf 123158993502304) (lf 286725) (lf 286725)) (node (lf 35737953542185) (lf 122610042732624) (lf 35737953542185) (lf 35737953542185)) (lf 1876165) (lf 3178861)) (node (node (lf 13892706439) (lf 1004411577682149384) (lf 13892706439) (lf 13892706439)) (node (lf 1459221259480481796) (lf 1098953083654062088) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16309182643) (lf 1008918476381487120)) (node (node (lf 33537050976269) (lf 1004421474092253204) (lf 33537050976269) (lf 33537050976269)) (node (lf 62128917192783) (lf 81371108556820) (lf 62128917192783) (lf 62128917192783)) (lf 1007735) (lf 819740897712603164)) (node (node (lf 57728185999369) (lf 122607895412792) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725718605853) (lf 882806686598266936) (lf 68725718605853) (lf 68725718605853)) (lf 3522847) (lf 9297996778346138517550))) (node (node (node (lf 1409392645) (lf 119861129461846) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 122609640243282) (lf 1531963) (lf 1531963)) (lf 66528037642281) (lf 3375481)) (node (node (lf 5570453523) (lf 1099000913752653832) (lf 5570453523) (lf 5570453523)) (node (lf 4765294601) (lf 891787497708158984) (lf 4765294601) (lf 4765294601)) (lf 2023543) (lf 98959536488472)) (node (node (lf 778267) (lf 1004413778718703654) (lf 778267) (lf 778267)) (node (lf 1089988771729391762) (lf 882786895388966932) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023647) (lf 9298023790048298139676)) (node (node (lf 1974465) (lf 127558314950716) (lf 1974465) (lf 1974465)) (node (lf 1135028616763637916) (lf 972878680488017976) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522871) (lf 8265123228703135580212))) (node (node (node (lf 11208302727) (lf 9298167937122211463254) (lf 11208302727) (lf 11208302727)) (node (lf 68723839311925) (lf 127558314983528) (lf 68723839311925) (lf 68723839311925)) (lf 1639378441399517284) (lf 1671203)) (node (node (lf 85771907383428) (lf 122608834625548) (lf 85771907383428) (lf 85771907383428)) (node (lf 7047159817) (lf 972852292208951304) (lf 7047159817) (lf 7047159817)) (lf 113643491687329514818043960) (lf 1135007169977434136)) (node (node (lf 1826967) (lf 122609103093802) (lf 1826967) (lf 1826967)) (node (lf 9076798002144061472918) (lf 1044916484659019796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17248952545) (lf 864791188308672552)) (node (node (lf 64325255864371) (lf 107764958199876) (lf 64325255864371) (lf 64325255864371)) (node (lf 106390194929471083827036192) (lf 7969885260326791331908) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3227973) (lf 8855419042361449857082))) (node (node (node (lf 5033271307) (lf 860268901815189512) (lf 5033271307) (lf 5033271307)) (node (lf 35738222010401) (lf 6567707497755597504520) (lf 35738222010401) (lf 35738222010401)) (lf 13577380161132323242088) (lf 9297861653864642740240)) (node (node (lf 84626873552489231146975240) (lf 105013292908564) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8634058124478159274122) (lf 882806686598234124) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 68727329366109) (lf 1080977167783411736)) (node (node (lf 15100813469) (lf 1004418177570586674) (lf 15100813469) (lf 15100813469)) (node (lf 1835225) (lf 134148204101674) (lf 1835225) (lf 1835225)) (lf 3522833) (lf 14362001448)) (node (node (lf 16443154581) (lf 122608834936902) (lf 16443154581) (lf 16443154581)) (node (lf 1990887) (lf 1044953867785797712) (lf 1990887) (lf 1990887)) (lf 3440987) (lf 13826097230)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117661569302606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 66524279119913) (lf 127558314950736) (lf 66524279119913) (lf 66524279119913)) (lf 7449927719) (lf 3342701)) (node (node (lf 44531361882121) (lf 945860934235734024) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630279) (lf 801715505831755784) (lf 1630279) (lf 1630279)) (lf 13724936103172250681444) (lf 119856431841296)) (node (node (lf 85837127663781805736280084) (lf 1044957719029415956) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7583965201) (lf 7453286327881157722132) (lf 7583965201) (lf 7583965201)) (lf 909407) (lf 1080949679992406044)) (node (node (lf 10994736874783047434250) (lf 122608700391484) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1567320846489067548) (lf 1044936275599523896) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3260715) (lf 117659421818926))) (node (node (node (lf 1122437) (lf 123159932829786) (lf 1122437) (lf 1122437)) (node (lf 94905178124558541550665754) (lf 1044953867785855064) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 131957033582820) (lf 3473785)) (node (node (lf 14161191059) (lf 105014500835340) (lf 14161191059) (lf 14161191059)) (node (lf 7047159879) (lf 1044909887320457224) (lf 7047159879) (lf 7047159879)) (lf 8121147447) (lf 327704)) (node (node (lf 86441664369572614215221262) (lf 105014501408806) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 65426781003799) (lf 81371108704276) (lf 65426781003799) (lf 65426781003799)) (lf 8658067577) (lf 119857237147676)) (node (node (lf 92484965266054652776169490) (lf 891820484734795844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 778331) (lf 8560262128882793775160) (lf 778331) (lf 778331)) (lf 3522875) (lf 9298023804341949300790))) (node (node (node (lf 13356032135) (lf 1080983765390327898) (lf 13356032135) (lf 13356032135)) (node (lf 11658900736126696767540) (lf 134148204101727) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 7584211023) (lf 16107044931)) (node (node (lf 98966516703364) (lf 122609640030220) (lf 98966516703364) (lf 98966516703364)) (node (lf 12175328519692063694914) (lf 8560262102494514708488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8389615675) (lf 981890277923356696)) (node (node (lf 2214830105) (lf 122610311200810) (lf 2214830105) (lf 2214830105)) (node (lf 66526963769431) (lf 882803388063301674) (lf 66526963769431) (lf 66526963769431)) (lf 3227907) (lf 1135009369000722472)) (node (node (lf 33538930286613) (lf 1098986069003329604) (lf 33538930286613) (lf 33538930286613)) (node (lf 1153045214564942040) (lf 1044942872669454404) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3457353) (lf 13691781184))) (node (node (node (lf 111061010333835) (lf 860285394489851912) (lf 111061010333835) (lf 111061010333835)) (node (lf 11806492703664705601568) (lf 666607517010395144) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1990771) (lf 9664004112)) (node (node (lf 84628054252200188107210760) (lf 860288693830090772) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 14765629642) (lf 107756703416332) (lf 14765629642) (lf 14765629642)) (lf 114852675792889672658419772) (lf 16107044888)) (node (node (lf 352291) (lf 1044932977064927282) (lf 352291) (lf 352291)) (node (lf 104576584825607806998102042) (lf 7305793456577180106802) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326229) (lf 983080)) (node (node (lf 93696104730989123407757334) (lf 122609103142986) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 1099005860212736104) (lf 1876069) (lf 1876069)) (lf 3277149) (lf 14631403610)))) (node (node (node (node (lf 1138823) (lf 13825409102) (lf 1138823) (lf 1138823)) (node (lf 66524816023577) (lf 134148203995216) (lf 66524816023577) (lf 66524816023577)) (lf 15638257831) (lf 3482023)) (node (node (lf 10805715081) (lf 1004423672310235144) (lf 10805715081) (lf 10805715081)) (node (lf 1035945575865442498) (lf 828737102253850632) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104664576181) (lf 8265123208911926280208)) (node (node (lf 87971467575444) (lf 105014500868134) (lf 87971467575444) (lf 87971467575444)) (node (lf 50033618214931) (lf 9002812830075578630164) (lf 50033618214931) (lf 50033618214931)) (lf 2105583) (lf 95667980976156)) (node (node (lf 61026049810471) (lf 12818448444) (lf 61026049810471) (lf 61026049810471)) (node (lf 139103053766861) (lf 7969876246530466807864) (lf 139103053766861) (lf 139103053766861)) (lf 3457327) (lf 11677925422))) (node (node (node (lf 1613957) (lf 131956428636256) (lf 1613957) (lf 1613957)) (node (lf 1126004372998078618) (lf 122610042896472) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16108036324) (lf 3219847)) (node (node (lf 1220629) (lf 105015306240012) (lf 1220629) (lf 1220629)) (node (lf 7047094341) (lf 882780299124572168) (lf 7047094341) (lf 7047094341)) (lf 16577781975) (lf 138546786926616)) (node (node (lf 1564833) (lf 105015306240042) (lf 1564833) (lf 1564833)) (node (lf 119311441748119) (lf 9002893894868871446548) (lf 119311441748119) (lf 119311441748119)) (lf 8658034785) (lf 8265123215508996046876)) (node (node (lf 102816619602099) (lf 122608700489796) (lf 102816619602099) (lf 102816619602099)) (node (lf 1827035) (lf 891820483057057852) (lf 1827035) (lf 1827035)) (lf 3375425) (lf 131953610063926))) (node (node (node (lf 2751602697) (lf 105012488036360) (lf 2751602697) (lf 2751602697)) (node (lf 516155) (lf 828737101985054728) (lf 516155) (lf 516155)) (lf 16175194347) (lf 112159849906192)) (node (node (lf 5838675991) (lf 127550328922124) (lf 5838675991) (lf 5838675991)) (node (lf 129206509478091) (lf 81366679191564) (lf 129206509478091) (lf 129206509478091)) (lf 16980599003) (lf 1135012667535654936)) (node (node (lf 2214797329) (lf 860288695843356722) (lf 2214797329) (lf 2214797329)) (node (lf 66526426882073) (lf 972878680487821354) (lf 66526426882073) (lf 66526426882073)) (lf 3244301) (lf 1080969471201902632)) (node (node (lf 12416622771) (lf 108858027147334) (lf 12416622771) (lf 12416622771)) (node (lf 1153045214564909216) (lf 1044942872938086468) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3211601) (lf 8855365002464456196160))) (node (node (node (lf 1206980094170578948) (lf 105012487749640) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 581699) (lf 9002677715489687502856) (lf 581699) (lf 581699)) (lf 8255332403) (lf 98965710602256)) (node (node (lf 6107389979) (lf 1004410478975811604) (lf 6107389979) (lf 6107389979)) (node (lf 113813078204559) (lf 1098986069003108364) (lf 113813078204559) (lf 113813078204559)) (lf 141304224719069) (lf 1080981565829988376)) (node (node (lf 30239724216359) (lf 1098983324385181746) (lf 30239724216359) (lf 30239724216359)) (node (lf 121510733373595) (lf 9002893911361545863218) (lf 121510733373595) (lf 121510733373595)) (lf 3490073) (lf 131949449314344)) (node (node (lf 9076653868811560468630) (lf 1044946171204460618) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852630117) (lf 3408225) (lf 16913105020)))) (node (node (node (node (lf 1089541) (lf 981897976518230094) (lf 1089541) (lf 1089541)) (node (lf 105565532897460) (lf 1004421478253002834) (lf 105565532897460) (lf 105565532897460)) (lf 15503777959) (lf 3228021)) (node (node (lf 3422724115) (lf 105012488142856) (lf 3422724115) (lf 3422724115)) (node (lf 8486466157489704943750) (lf 8560117987306438590472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 138554908754100) (lf 819740897712504856)) (node (node (lf 120957017759892) (lf 105014501015590) (lf 120957017759892) (lf 120957017759892)) (node (lf 102158438020456222074355730) (lf 828743700665794580) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056431) (lf 7084369465202851627036)) (node (node (lf 1581231) (lf 118760074313788) (lf 1581231) (lf 1581231)) (node (lf 123709890863261) (lf 891813886658396216) (lf 123709890863261) (lf 123709890863261)) (lf 3309875) (lf 6863008549512073887796))) (node (node (node (lf 2617368583) (lf 138554572243056) (lf 2617368583) (lf 2617368583)) (node (lf 33539064504349) (lf 1044957723861254236) (lf 33539064504349) (lf 33539064504349)) (lf 137454927306954) (lf 3383707)) (node (node (lf 10182836929063844724740) (lf 12818284556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7046995977) (lf 9002893888271801679880) (lf 7046995977) (lf 7046995977)) (lf 66528306077753) (lf 12080021528)) (node (node (lf 1564827) (lf 14965768234) (lf 1564827) (lf 1564827)) (node (lf 135804116066455) (lf 909808495837659156) (lf 135804116066455) (lf 135804116066455)) (lf 8657838145) (lf 864790088797028392)) (node (node (lf 1089973376620322962) (lf 1004421477313478724) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 53332555800657) (lf 1098986069003108412) (lf 53332555800657) (lf 53332555800657)) (lf 3506497) (lf 113262180548666))) (node (node (node (lf 9195012228) (lf 127558314950719) (lf 9195012228) (lf 9195012228)) (node (lf 1564859) (lf 990866690986311688) (lf 1564859) (lf 1564859)) (lf 16040911055) (lf 79172890460176)) (node (node (lf 14429905047) (lf 134153237331980) (lf 14429905047) (lf 14429905047)) (node (lf 120410416439435) (lf 81371108376588) (lf 120410416439435) (lf 120410416439435)) (lf 16846119099) (lf 138552156323864)) (node (node (lf 6509830161) (lf 891817741525762098) (lf 6509830161) (lf 6509830161)) (node (lf 8120901657) (lf 107759387836458) (lf 8120901657) (lf 8120901657)) (lf 3375377) (lf 131955086458920)) (node (node (lf 134702322573461) (lf 1004421477447696454) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892581) (lf 1044943972181082182) (lf 1892581) (lf 1892581)) (lf 3227987) (lf 8265123235300205346880))) (node (node (node (lf 5301739535) (lf 882780300131205128) (lf 5301739535) (lf 5301739535)) (node (lf 1630403) (lf 882780298319052808) (lf 1630403) (lf 1630403)) (lf 16443662547) (lf 9298023783451228373008)) (node (node (lf 14698373275) (lf 122605479264276) (lf 14698373275) (lf 14698373275)) (node (lf 1071978770998050958) (lf 134148204101644) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 139105000128732) (lf 131949449314328)) (node (node (lf 126455515504774) (lf 105015709139000) (lf 126455515504774) (lf 126455515504774)) (node (lf 9224371956382669815962) (lf 1044932977064804402) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440925) (lf 6863008546213539004462)) (node (node (lf 66524816023607) (lf 1099000918181838922) (lf 66524816023607) (lf 66524816023607)) (lf 15638241477) (lf 3514795) (lf 1008926176989413466))))) (node (node (node (node (node (lf 548869) (lf 1135030265090900064) (lf 548869) (lf 548869)) (node (lf 35737953542169) (lf 120952655151184) (lf 35737953542169) (lf 35737953542169)) (lf 1892455) (lf 3244397)) (node (node (lf 13892968591) (lf 1004413776705437704) (lf 13892968591) (lf 13892968591)) (node (lf 125358017388738) (lf 6789203534629336137736) (lf 125358017388738) (lf 125358017388738)) (lf 9224480056519836713138) (lf 1080976070419546128)) (node (node (lf 51129237020685) (lf 1004423673115541524) (lf 51129237020685) (lf 51129237020685)) (node (lf 53331750412305) (lf 6789203541226405904404) (lf 53331750412305) (lf 53331750412305)) (lf 1007711) (lf 837755296490520604)) (node (node (lf 1333122667058085896) (lf 1099000916973879352) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 68725987057693) (lf 891813885987225656) (lf 68725987057693) (lf 68725987057693)) (lf 3424553) (lf 105564793733166))) (node (node (node (lf 4630618117) (lf 123159664394326) (lf 4630618117) (lf 4630618117)) (node (lf 33539064487979) (lf 1098993765584724050) (lf 33539064487979) (lf 33539064487979)) (lf 7584161833) (lf 3408249)) (node (node (lf 10134659219) (lf 105013292728332) (lf 10134659219) (lf 10134659219)) (node (lf 5973352519) (lf 909801896486076424) (lf 5973352519) (lf 5973352519)) (lf 8121147507) (lf 100059182333976)) (node (node (lf 188431) (lf 122606687223846) (lf 188431) (lf 188431)) (node (lf 1089990970752647314) (lf 891794094777925652) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 1958111) (lf 13691486236)) (node (node (lf 1974417) (lf 14966161468) (lf 1974417) (lf 1974417)) (node (lf 1135030266232406172) (lf 1044936275599687736) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3359035) (lf 7084387493895012302902))) (node (node (node (lf 13355786375) (lf 8855446081551400173658) (lf 13355786375) (lf 13355786375)) (node (lf 68723839311901) (lf 1099005865245966440) (lf 68723839311901) (lf 68723839311901)) (lf 1639378441600868452) (lf 1671363)) (node (node (lf 98966516703378) (lf 6375997452) (lf 98966516703378) (lf 98966516703378)) (node (lf 12101532535098593296392) (lf 1044909887320621064) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 113643749955258445145505848) (lf 864793387331960856)) (node (node (lf 1564815) (lf 6375997482) (lf 1564815) (lf 1564815)) (node (lf 9076798001593970114710) (lf 9003056024455457079316) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17248952513) (lf 100063611633704)) (node (node (lf 33538661834773) (lf 107759388057668) (lf 33538661834773) (lf 33538661834773)) (node (lf 141302345474265) (lf 8560181070686570725444) (lf 141302345474265) (lf 141302345474265)) (lf 3260741) (lf 9298140900131284402234))) (node (node (node (lf 2885804043) (lf 1004384089891045384) (lf 2885804043) (lf 2885804043)) (node (lf 70922862567481) (lf 6789068426640514777096) (lf 70922862567481) (lf 70922862567481)) (lf 13577380161132323209296) (lf 783705503087001616)) (node (node (lf 84628054144109948558278664) (lf 122605478952980) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 121509793849541) (lf 891813885987192844) (lf 121509793849541) (lf 121509793849541)) (lf 68727329366077) (lf 14362001432)) (node (node (lf 15100813457) (lf 972882534818578482) (lf 15100813457) (lf 15100813457)) (node (lf 51133398278219) (lf 7969822200036403380274) (lf 51133398278219) (lf 51133398278219)) (lf 3178773) (lf 14630469672)) (node (node (lf 1098979476296319124) (lf 1098987168514957382) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990891) (lf 127550597431376) (lf 1990891) (lf 1990891)) (lf 3490139) (lf 981897982155374670)))) (node (node (node (node (lf 1106053) (lf 119860592590926) (lf 1106053) (lf 1106053)) (node (lf 66524279119897) (lf 7248535632) (lf 66524279119897) (lf 66524279119897)) (lf 16040927463) (lf 3285391)) (node (node (lf 10035172900632860393480) (lf 1004418174752014344) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 47834057990151) (lf 8560090965708674318344) (lf 47834057990151) (lf 47834057990151)) (lf 112434676557187077582389300) (lf 123154966773776)) (node (node (lf 85837127663781805736280076) (lf 122605479493652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 62128917192721) (lf 801722102901522452) (lf 62128917192721) (lf 62128917192721)) (lf 115457138689183988937637950) (lf 85769960357916)) (node (node (lf 10994736881380117200906) (lf 108864469516348) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 123709890977997) (lf 101162318004280) (lf 123709890977997) (lf 123709890977997)) (lf 3309867) (lf 119858445107246))) (node (node (node (lf 13221568645) (lf 131956025983066) (lf 13221568645) (lf 13221568645)) (node (lf 94905178124558541550600218) (lf 1044957723592818776) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 131957033582820) (lf 3506553)) (node (node (lf 14161207443) (lf 122606686879756) (lf 14161207443) (lf 14161207443)) (node (lf 5973270537) (lf 74774038937608) (lf 5973270537) (lf 5973270537)) (lf 7986798647) (lf 123151745089560)) (node (node (lf 1319067) (lf 122606687453222) (lf 1319067) (lf 1319067)) (node (lf 103367511432038939215052822) (lf 7453367392674450538516) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8658067553) (lf 123155772080156)) (node (node (lf 92487031319406406334308386) (lf 1004411581708681284) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 778327) (lf 972878681830260792) (lf 778327) (lf 778327)) (lf 3178813) (lf 1008918478931623990))) (node (node (node (lf 1122313) (lf 1080987063925211232) (lf 1122313) (lf 1122313)) (node (lf 11658900734477227950108) (lf 134155384815724) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 7584210991) (lf 702640708586242064)) (node (node (lf 1237015) (lf 118760074313740) (lf 1237015) (lf 1237015)) (node (lf 12175328513094792527882) (lf 1044909887589253128) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8255135803) (lf 1008911876090232856)) (node (node (lf 2214830097) (lf 127556167467050) (lf 2214830097) (lf 2214830097)) (node (lf 53332287348761) (lf 1098976173398310954) (lf 53332287348761) (lf 53332287348761)) (lf 3285391) (lf 112163071459368)) (node (node (lf 64325524332597) (lf 1099000917779185732) (lf 64325524332597) (lf 64325524332597)) (node (lf 1013431976714764448) (lf 107759387934788) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162443) (lf 1008918479602712640))) (node (node (node (lf 9887580933094851559428) (lf 1004400582565707784) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11806492703664705568800) (lf 8117233999950018412552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 7852679251) (lf 1008885487810969616)) (node (node (lf 84628054252200188107194376) (lf 1004403881905946644) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 14765629636) (lf 107757508788236) (lf 14765629636) (lf 14765629636)) (lf 114852675792889672658288700) (lf 983064)) (node (node (lf 417827) (lf 1044957721042681906) (lf 417827) (lf 417827)) (node (lf 121510733439179) (lf 882803388868755506) (lf 121510733439179) (lf 121510733439179)) (lf 3375385) (lf 16912449576)) (node (node (lf 9076653869361651925158) (lf 1004418179181199434) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315726437) (lf 3293533) (lf 15034056800)))) (node (node (node (node (lf 1204359) (lf 138552290541646) (lf 1204359) (lf 1204359)) (node (lf 66524279021593) (lf 134155384815696) (lf 66524279021593) (lf 66524279021593)) (lf 16040911047) (lf 3506545)) (node (node (lf 87970662170760) (lf 1044940126038065160) (lf 87970662170760) (lf 87970662170760)) (node (lf 963883583311200390) (lf 7231952413996934955016) (lf 963883583311200390) (lf 963883583311200390)) (lf 139104664461493) (lf 1008885489422041104)) (node (node (lf 990879889489084564) (lf 860285396503117862) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12470512453668972421186) (lf 828743699323617300) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105567) (lf 9297942725255005323292)) (node (node (lf 11142328850567594819598) (lf 6375997500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733389981) (lf 8560172056890246201400) (lf 121510733389981) (lf 121510733389981)) (lf 3162419) (lf 138550143057966))) (node (node (node (lf 1105927) (lf 15033368672) (lf 1105927) (lf 1105927)) (node (lf 137451705688218) (lf 1098997069152944216) (lf 137451705688218) (lf 137451705688218)) (lf 7315742795) (lf 3391869)) (node (node (lf 15944596496389) (lf 122607492284428) (lf 15944596496389) (lf 15944596496389)) (node (lf 5436383241) (lf 7969876220142187741192) (lf 5436383241) (lf 5436383241)) (lf 16577781943) (lf 11677319192)) (node (node (lf 1826977) (lf 122607492284458) (lf 1826977) (lf 1826977)) (node (lf 119311441649815) (lf 891794095449096212) (lf 119311441649815) (lf 119311441649815)) (lf 8658034753) (lf 1080949680529866780)) (node (node (lf 837769598330101906) (lf 945863686705791044) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1827031) (lf 107757508788284) (lf 1827031) (lf 1827031)) (lf 3408193) (lf 8265123229802647207990))) (node (node (node (lf 2751668233) (lf 105013293342740) (lf 2751668233) (lf 2751668233)) (node (lf 516151) (lf 74770817318920) (lf 516151) (lf 516151)) (lf 16175194343) (lf 9663873040)) (node (node (lf 5838659591) (lf 127558314950668) (lf 5838659591) (lf 5838659591)) (node (lf 113813212455051) (lf 801722100888010764) (lf 113813212455051) (lf 113813212455051)) (lf 16980598971) (lf 1671192)) (node (node (lf 4362346521) (lf 122607492366386) (lf 4362346521) (lf 4362346521)) (node (lf 8120967257) (lf 1044936275599491114) (lf 8120967257) (lf 8120967257)) (lf 3260685) (lf 105561169854504)) (node (node (lf 134702591025331) (lf 122608834707526) (lf 134702591025331) (lf 134702591025331)) (node (lf 876645) (lf 9003056050843736145988) (lf 876645) (lf 876645)) (lf 3260753) (lf 119859653066816))) (node (node (node (lf 1206980094371930116) (lf 74773166522376) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 614467) (lf 747672310303211528) (lf 614467) (lf 614467)) (lf 7718199347) (lf 7084387473004291375120)) (node (node (lf 10537361547) (lf 1004411578487455764) (lf 10537361547) (lf 10537361547)) (node (lf 131405532717199) (lf 127550328799244) (lf 131405532717199) (lf 131405532717199)) (lf 1153060609606975708) (lf 117655797940248)) (node (node (lf 56628003266567) (lf 1099000916571226162) (lf 56628003266567) (lf 56628003266567)) (node (lf 138003407855819) (lf 891810588123512882) (lf 138003407855819) (lf 138003407855819)) (lf 3522841) (lf 1135039055815114792)) (node (node (lf 1515577) (lf 1044957722653294666) (lf 1515577) (lf 1515577)) (lf 7315693637) (lf 3440993) (lf 981902380201885782)))) (node (node (node (node (lf 872488965) (lf 1008919574282502222) (lf 872488965) (lf 872488965)) (node (lf 12416630964) (lf 1004423677276291154) (lf 12416630964) (lf 12416630964)) (lf 9076870068535266164902) (lf 3277173)) (node (node (lf 5570207763) (lf 122604674187272) (lf 5570207763) (lf 5570207763)) (node (lf 5436399685) (lf 828737105475076104) (lf 5436399685) (lf 5436399685)) (lf 134706416615604) (lf 927827290380009496)) (node (node (lf 270359) (lf 882810541465698342) (lf 270359) (lf 270359)) (node (lf 133605361377491) (lf 7969822183543728963604) (lf 133605361377491) (lf 133605361377491)) (lf 2056415) (lf 9297978754052024352796)) (node (node (lf 1433745) (lf 122610042732604) (lf 1433745) (lf 1433745)) (node (lf 139103322218653) (lf 7969885253729721565240) (lf 139103322218653) (lf 139103322218653)) (lf 3326259) (lf 7084369478396991160372))) (node (node (node (lf 2617434119) (lf 8855419057754612645974) (lf 2617434119) (lf 2617434119)) (node (lf 68723570860085) (lf 122610311331932) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314408036) (lf 3506559)) (node (node (lf 10182836931262867980292) (lf 14965768204) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7047159889) (lf 891787498379329544) (lf 7047159889) (lf 7047159889)) (lf 66527500640313) (lf 837769590141796376)) (node (node (lf 1826971) (lf 107764957872170) (lf 1826971) (lf 1826971)) (node (lf 9076798002144061571270) (lf 81371108868116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17249050865) (lf 12080021544)) (node (node (lf 1482805) (lf 1004423676336767044) (lf 1482805) (lf 1482805)) (node (lf 106389051217826615441096736) (lf 108857020432444) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3522881) (lf 119859250413626))) (node (node (node (lf 9664798854) (lf 127556167467103) (lf 9664798854) (lf 9664798854)) (node (lf 1564855) (lf 1044909887320064008) (lf 1564855) (lf 1564855)) (lf 16040714415) (lf 1134986279256260624)) (node (node (lf 48929945346069) (lf 134148203995148) (lf 48929945346069) (lf 48929945346069)) (node (lf 8634058124478226456770) (lf 107756703268876) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 9298289549712696230074) (lf 13825064984)) (node (node (lf 6510092321) (lf 1004411580500721714) (lf 6510092321) (lf 6510092321)) (node (lf 15034163414) (lf 1098986069003108394) (lf 15034163414) (lf 15034163414)) (lf 3440913) (lf 13691191336)) (node (node (lf 12416622741) (lf 1004423676470984774) (lf 12416622741) (lf 12416622741)) (node (lf 1925349) (lf 108858899562566) (lf 1925349) (lf 1925349)) (lf 3277139) (lf 8855446067257749012544))) (node (node (node (lf 3154239495) (lf 1004410478170505224) (lf 3154239495) (lf 3154239495)) (node (lf 1663171) (lf 74772159741960) (lf 1663171) (lf 1663171)) (lf 16443662515) (lf 927853683088670736)) (node (node (lf 1286173) (lf 1004418175557320724) (lf 1286173) (lf 1286173)) (node (lf 1071978770998018190) (lf 828743699055067156) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140754468896988) (lf 1135039055815114776)) (node (node (lf 31338833174537) (lf 972882535221231672) (lf 31338833174537) (lf 31338833174537)) (node (lf 1810525) (lf 1098976173398556722) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 100067235512366)) (node (node (lf 31339772715033) (lf 115455096930384) (lf 31339772715033) (lf 31339772715033)) (lf 1908965) (lf 3539297) (lf 1080983771027472474))))) (node (node (node (node (node (lf 155659) (lf 131955086524528) (lf 155659) (lf 155659)) (node (lf 66524816023605) (lf 122610311200848) (lf 66524816023605) (lf 66524816023605)) (lf 7047274567) (lf 3260781)) (node (node (lf 1187857) (lf 105012487913480) (lf 1187857) (lf 1187857)) (node (lf 125357547602052) (lf 801715504489578504) (lf 125357547602052) (lf 125357547602052)) (lf 2007157) (lf 1135019265948090384)) (node (node (lf 51131384569877) (lf 1044940126843371540) (lf 51131384569877) (lf 51131384569877)) (node (lf 7584096337) (lf 801722101559345172) (lf 7584096337) (lf 7584096337)) (lf 974959) (lf 864776894657396764)) (node (node (lf 10920940896786378440712) (lf 107764957872188) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1567320846489067610) (lf 101160438956088) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162411) (lf 13691633710))) (node (node (node (lf 4630683653) (lf 131955757547606) (lf 4630683653) (lf 4630683653)) (node (lf 32439015923739) (lf 1099000918718709842) (lf 32439015923739) (lf 32439015923739)) (lf 8121032745) (lf 3424633)) (node (node (lf 10403094675) (lf 81370235961356) (lf 10403094675) (lf 10403094675)) (node (lf 7047094343) (lf 74772159889416) (lf 7047094343) (lf 7047094343)) (lf 8121147495) (lf 105557411561496)) (node (node (lf 516119) (lf 1004421475300212774) (lf 516119) (lf 516119)) (node (lf 8929206034056095482002) (lf 81369229656084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1958079) (lf 113260167282716)) (node (node (lf 131954281660560) (lf 134155384815676) (lf 131954281660560) (lf 131954281660560)) (node (lf 1826911) (lf 101162318168120) (lf 1826911) (lf 1826911)) (lf 3473723) (lf 9297996782744185028662))) (node (node (node (lf 13355835527) (lf 1008926171352268890) (lf 13355835527) (lf 13355835527)) (node (lf 68723570810909) (lf 1099005860212703327) (lf 68723570810909) (lf 68723570810909)) (lf 7584211051) (lf 15033983072)) (node (node (lf 98966046916740) (lf 14965932044) (lf 98966046916740) (lf 98966046916740)) (node (lf 1663051) (lf 74774039101448) (lf 1663051) (lf 1663051)) (lf 113643749955257345633878072) (lf 112163071459352)) (node (node (lf 1826959) (lf 14965932074) (lf 1826959) (lf 1826959)) (node (lf 1777753) (lf 828753596270444582) (lf 1777753) (lf 1777753)) (lf 17248821441) (lf 1135007169977434152)) (node (node (lf 64325524299827) (lf 122608700719172) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709890961569) (lf 891820485607211076) (lf 123709890961569) (lf 123709890961569)) (lf 3293509) (lf 9298167921729048674362))) (node (node (node (lf 13624270987) (lf 1004393985495842824) (lf 13624270987) (lf 13624270987)) (node (lf 11806208975238779568160) (lf 666607515668217864) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 17248952553) (lf 864770297587630096)) (node (node (lf 84628054252200188107210772) (lf 860285395295158292) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 120960038027460) (lf 972878680487821324) (lf 120960038027460) (lf 120960038027460)) (lf 68727329235005) (lf 14630469656)) (node (node (lf 15101075617) (lf 972875382422962226) (lf 15101075617) (lf 15101075617)) (node (lf 104576584825608357357961242) (lf 882803388063383602) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277077) (lf 15033172008)) (node (node (lf 31339772796967) (lf 1099000917913403462) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 1099005860212703312) (lf 1990851) (lf 1990851)) (lf 3539291) (lf 1008919579919646798)))) (node (node (node (node (lf 1138821) (lf 123159127523406) (lf 1138821) (lf 1138821)) (node (lf 35737953443865) (lf 14966161488) (lf 35737953443865) (lf 35737953443865)) (lf 16577798375) (lf 3441009)) (node (node (lf 10035389081661512728584) (lf 972852292678778888) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 127008023109831) (lf 801715507710803976) (lf 127008023109831) (lf 127008023109831)) (lf 13724918087124272316468) (lf 131951059927056)) (node (node (lf 121506572230805) (lf 1098959680724262932) (lf 121506572230805) (lf 121506572230805)) (node (lf 12396716473473078771728) (lf 8117369114535909539860) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105595) (lf 1134992876326158364)) (node (node (lf 1433647) (lf 122608834625596) (lf 1433647) (lf 1433647)) (node (lf 139103322218715) (lf 7305793459875714990136) (lf 139103322218715) (lf 139103322218715)) (lf 3326251) (lf 123156980039726))) (node (node (node (lf 1220741) (lf 14630715482) (lf 1220741) (lf 1220741)) (node (lf 104466155454618) (lf 118760074477656) (lf 104466155454618) (lf 104466155454618)) (lf 15638249700) (lf 3539321)) (node (node (lf 14161240211) (lf 12818137100) (lf 14161240211) (lf 14161240211)) (node (lf 7047012361) (lf 1098953083654209544) (lf 7047012361) (lf 7047012361)) (lf 16577880279) (lf 131948911853592)) (node (node (lf 1319063) (lf 1098983323579875366) (lf 1319063) (lf 1319063)) (node (lf 119311441748167) (lf 882786896194338836) (lf 119311441748167) (lf 119311441748167)) (lf 8658067521) (lf 131951865233436)) (node (node (lf 92487031301390908245950482) (lf 1004413780731969604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 778319) (lf 9002983986652628320312) (lf 778319) (lf 778319)) (lf 3277117) (lf 1135019268498227254))) (node (node (node (lf 22541666230281) (lf 9298240000213807661152) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564735) (lf 666607512983797768) (lf 1564735) (lf 1564735)) (lf 7449927727) (lf 79167521751056)) (node (node (lf 1677910023) (lf 122610042732556) (lf 1677910023) (lf 1677910023)) (node (lf 12175328519691862294538) (lf 9003056017858387312648) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980599027) (lf 1080969471201902616)) (node (node (lf 4362346525) (lf 134153237332010) (lf 4362346525) (lf 4362346525)) (node (lf 8120901719) (lf 882806686598234154) (lf 8120901719) (lf 8120901719)) (lf 3326211) (lf 12885426216)) (node (node (lf 64325255864341) (lf 1004413780866187334) (lf 64325255864341) (lf 64325255864341)) (node (lf 9445746397716005191840) (lf 1098986069003206724) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3244363) (lf 112163071918144))) (node (node (node (lf 1206973497100812292) (lf 860288693024784392) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1153027620231119008) (lf 8559955857719852957704) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7852679219) (lf 1134986279256391696)) (node (node (lf 3959660571) (lf 122605479100436) (lf 3959660571) (lf 3959660571)) (node (lf 44535523139655) (lf 1044942872669356044) (lf 44535523139655) (lf 44535523139655)) (lf 114852675792889672121417788) (lf 16912449560)) (node (node (lf 15302295684) (lf 105015306715186) (lf 15302295684) (lf 15302295684)) (node (lf 138003542139091) (lf 8560172053591711318066) (lf 138003542139091) (lf 138003542139091)) (lf 3408153) (lf 1008926169741606952)) (node (node (lf 9076653869361651925142) (lf 1004421477716131914) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852597349) (lf 3318163) (lf 16107798640)))) (node (node (node (node (lf 1204363) (lf 8265105228598277226574) (lf 1204363) (lf 1204363)) (node (lf 106115288719541) (lf 972892981051457618) (lf 106115288719541) (lf 106115288719541)) (lf 16040911015) (lf 3539313)) (node (node (lf 1204243) (lf 1044909887320743944) (lf 1204243) (lf 1204243)) (node (lf 1035941177349128326) (lf 828737103596027912) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 138554908754148) (lf 1080943083460100112)) (node (node (lf 120957017759898) (lf 860288695038050342) (lf 120957017759898) (lf 120957017759898)) (node (lf 12470404365078690807826) (lf 7231952420594004721684) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105535) (lf 6862999529118679597084)) (node (node (lf 16040452263) (lf 14965932092) (lf 16040452263) (lf 16040452263)) (node (lf 139103053766813) (lf 882806689282687032) (lf 139103053766813) (lf 139103053766813)) (lf 3227955) (lf 1080959576134516782))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (node (lf 35738222026781) (lf 1098997064119607384) (lf 35738222026781) (lf 35738222026781)) (lf 7315742763) (lf 3416479)) (node (node (lf 29139004497941) (lf 105015708942348) (lf 29139004497941) (lf 29139004497941)) (node (lf 7047159877) (lf 8560172030501967134728) (lf 7047159877) (lf 7047159877)) (lf 16577650871) (lf 1135002771930857496)) (node (node (lf 1269911) (lf 105015708942378) (lf 1269911) (lf 1269911)) (node (lf 135804116164807) (lf 891794097328144404) (lf 135804116164807) (lf 135804116164807)) (lf 8657969249) (lf 837765192095219752)) (node (node (lf 1089973376620331187) (lf 1004418178778546244) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 1827023) (lf 1044942872669356092) (lf 1827023) (lf 1827023)) (lf 3440961) (lf 1135007169977974838))) (node (node (node (lf 79174032212100) (lf 107764958093380) (lf 79174032212100) (lf 79174032212100)) (node (lf 516143) (lf 882780298318807048) (lf 516143) (lf 516143)) (lf 16175194319) (lf 1008885487810838544)) (node (node (lf 14429642899) (lf 12818677772) (lf 14429642899) (lf 14429642899)) (node (lf 129207314784459) (lf 828743699054886924) (lf 129207314784459) (lf 129207314784459)) (lf 16846315739) (lf 123158993305624)) (node (node (lf 6509830169) (lf 882810542271004722) (lf 6509830169) (lf 6509830169)) (node (lf 6510288921) (lf 107757508788266) (lf 6510288921) (lf 6510288921)) (lf 3293453) (lf 1135012667535654952)) (node (node (lf 12148170901) (lf 945864779774967878) (lf 12148170901) (lf 12148170901)) (node (lf 942187) (lf 1098986069003436100) (lf 942187) (lf 942187)) (lf 3162451) (lf 131954281152576))) (node (node (node (lf 1171471) (lf 122604673794056) (lf 1171471) (lf 1171471)) (node (lf 680003) (lf 828737101985300488) (lf 680003) (lf 680003)) (lf 16577896691) (lf 9297996761853464100880)) (node (node (lf 12550643867) (lf 1004413777510744084) (lf 12550643867) (lf 12550643867)) (node (lf 1071978770998051014) (lf 134148203872268) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140754468946164) (lf 1080987063388209176)) (node (node (lf 100067236438150) (lf 882810542673657912) (lf 100067236438150) (lf 100067236438150)) (node (lf 9224371956933029675162) (lf 891810590002561074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3375389) (lf 138546787581992)) (node (node (lf 35737953558569) (lf 122609103372362) (lf 35737953558569) (lf 35737953558569)) (lf 7852564549) (lf 3473761) (lf 1008923977966157910)))) (node (node (node (node (lf 1409359877) (lf 9298167932724164952142) (lf 1409359877) (lf 1409359877)) (node (lf 12886417590) (lf 1044950569250971730) (lf 12886417590) (lf 12886417590)) (lf 1908841) (lf 3309941)) (node (node (lf 3422740499) (lf 1098983321566609416) (lf 3422740499) (lf 3422740499)) (node (lf 5973270597) (lf 9002839845076273135624) (lf 5973270597) (lf 5973270597)) (lf 1135041812513980596) (lf 10469212184)) (node (node (lf 778273) (lf 1004410480183771174) (lf 778273) (lf 778273)) (node (lf 1089990970954113218) (lf 8560117993903508357140) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2056383) (lf 7084387479601361141788)) (node (node (lf 1974447) (lf 122610311200828) (lf 1974447) (lf 1974447)) (node (lf 139103053652125) (lf 8560181064089500958776) (lf 139103053652125) (lf 139103053652125)) (lf 3359031) (lf 131953475846196))) (node (node (node (lf 9597689991) (lf 8855446079352376918102) (lf 9597689991) (lf 9597689991)) (node (lf 68723570860061) (lf 127556167499880) (lf 68723570860061) (lf 68723570860061)) (lf 1639371844329750628) (lf 11677319203)) (node (node (lf 99516339626131) (lf 107764957872140) (lf 99516339626131) (lf 99516339626131)) (node (lf 5973352457) (lf 7969885227341442498568) (lf 5973352457) (lf 5973352457)) (lf 113643749955258445950943288) (lf 864791188308672536)) (node (node (lf 1237135) (lf 122608700391466) (lf 1237135) (lf 1237135)) (node (lf 8191327264458147414166) (lf 1098959680724140052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249050849) (lf 1135006070465789992)) (node (node (lf 33538930286643) (lf 1044942872669577284) (lf 33538930286643) (lf 33538930286643)) (node (lf 106390194929471084095537184) (lf 127550328799292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3547567) (lf 131953878499386))) (node (node (node (lf 9664798852) (lf 134153237332063) (lf 9664798852) (lf 9664798852)) (node (lf 1564847) (lf 74774038544392) (lf 1564847) (lf 1564847)) (lf 1974385) (lf 6862891436130552741904)) (node (node (lf 31337759285257) (lf 134155384815628) (lf 31337759285257) (lf 31337759285257)) (node (lf 8043708269824413548682) (lf 882803388063301644) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2072701) (lf 963883575726948376)) (node (node (lf 10805813393) (lf 97862910869554) (lf 10805813393) (lf 10805813393)) (node (lf 1777878) (lf 127550328799274) (lf 1777878) (lf 1777878)) (lf 3457297) (lf 13825065000)) (node (node (lf 16443187381) (lf 1044943972181205062) (lf 16443187381) (lf 16443187381)) (node (lf 1990885) (lf 8560262136579375169606) (lf 1990885) (lf 1990885)) (lf 3359063) (lf 1008911877701107776))) (node (node (node (lf 5301985295) (lf 891817738707189768) (lf 5301985295) (lf 5301985295)) (node (lf 1728707) (lf 1044909887320309768) (lf 1728707) (lf 1728707)) (lf 16577880275) (lf 13691387920)) (node (node (lf 15944730714125) (lf 972882532805312532) (lf 15944730714125) (lf 15944730714125)) (node (lf 6510223439) (lf 81367887331348) (lf 6510223439) (lf 6510223439)) (lf 1056887) (lf 138546787581976)) (node (node (lf 57728185999399) (lf 1004421476508172344) (lf 57728185999399) (lf 57728185999399)) (node (lf 68725987057755) (lf 9003056040948131495986) (lf 68725987057755) (lf 68725987057755)) (lf 3359007) (lf 7084387489496965791790)) (node (node (lf 66524279136297) (lf 122609640030288) (lf 66524279136297) (lf 66524279136297)) (lf 16443547845) (lf 3162467) (lf 119860458618970))))))
set_option maxRecDepth 524288 in
private def p16629 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18562fc86148d831b040474c598342017261dc411085d30d604786c108c930c62ee85c49853058c2204c11805e2fb61fe816e807f00fc02081488a1b04ac28646c18ac6185a352c45705f918f622b84688c7714b431cc385077d18de27683f309dd18d61a98c108c670fcc614463187e630c2310c25118750a2613e82888c3b095c63746138d4a1b02308c3b118b517ee1288c588bdf09c463245e5804e30d20d5c16d035509b6128826c831b05ac0c6418b82d6062a1e0c3a9078107ae12a81ea832b095c0ca42cd84ea0b320d8c16d036106b60b681ac8b7f09445f6426984a209a2133c25104cd0a0e1388282863309dc18c431584ee0c5218dc27706350c5e13b831686d30eac1b4457f8b7e15fa2dec5bf0b7916ae2df85aa8b4716fc2d145758b7e15d22b1c5bf0ac504ae2fd812a8afb17ec2be45b18bf617922b0c5fb0ac115ce2fd8572801716c400545598b6215622cec5b10b3917b62f785ec8aaf17bc2ab460d8c2618422e5c6130b95164e30985928c0318dc31a45e18c6e17822c1c63b0b05153e31d854e8bbf18ec2ef45a58c7616922cfc63b0b3d17fe306861c8bd718342f545af8c1a16ba2f4c6210bd1173e31085ce8aa718842a945d38c66174a1ecc63107b1152631885488baf18c42eb450d8c7a14322c1c6390a190f662ff83d88b0318041ec412b8b0204aa2bfc5830255153e2bf812a8017153c005454b8a96002a2a4c549001531fe0188c048457094c115422d84a608b21b5c3ab06d50d9e1d58366865b0eb419642cf84ea0b3a165c27505950efe1d483be877b0ea41de474382ba1d0a118c25b04610a1e13c8286818b0ecc06243d387620f4a137c25904dd315e0ad8c56986f14ec61b4c438906310a60bc271182d046e129811a98ef0fec5fe419984be0662142c27905090b8e13e82e285bf09f416f42dd84fa0b7217cc3b705f10bde1db82f685fb0edc17e41ed84ba07b20f8c25d03e107ce12e81f2863f09fc18f422f84b608ba193c27f064d0c8613f8320853309ec14c4345876a0d121a1c3b506850d061da834083df09740f7429b84f60a6a14bc27b052d0a4e13d8292852b09ec14a42e184fa0b82192c27f06490cf61da833c867f0ed419f43cf87620f3a1bdc3b306f50dde1d9837686f30ecc1bc40f584fa03d21e6c3b107990f2e1d883ca87a30ec41e84a4f84f6293a625c27f18ed30762008c4a98270ed46094bf784ba3072536c03117ed18a62fa85718c5215c22c2c6290b09168631485a094bb171c30f4a5b8ad2187a527c04b08360a6a3a1c3a90a760efa118c4d504610f0e1d483c2850f00b41434455882610ba229c45508a60fa235fc5f50c4f18a431346a58d7e1d0c35381fb0d491d0e10982010e851afe10a81ff04221afa3a2caab14ba040c53741078e8a296c0838109149d296e536810314b531f6209842a8e8b299c52a810515511b063a286c08f5314f427b423384b608ca2c7c5b10b1d0a2617282888e8b1ea410781f90e891ea63aa81fd0f511b0636086b103ee1b4263dc01500ad31e61da83b106b931de1d983b5063d06be0b681ae864709fc055832298eb10dc0b58c2a84df15041374c7384fe0c8a638c02900b505e6209817898df01e40ca423584b608d2636c0f7022d31a66348c6b82d601840c643d38a860f4a634cc010aa1319e0128c6587ea0a0a2c3c3f5086e09c40b58061004a06342c382828b8f17bc2e34c6388063186019816e8933100424c45698bde15a22b5c5b10ad5317e1f083e309b90bee1d8808105f5317612c854702ce09ba62dc54707a13166297826898af0ea429b830d0781312e0f18c4a98ab01846174c5387e613942214c518b2a1592627c27b076e0ed414d4c498a8e31222cac6310b2931360ee8c4b805e05ba624c3b102ce0f4a623c081012931166228bcd07ee2fa2622c3f307ea2f3a621c0b1064d07a612a81e8986f094461b45918c7616422bcc133028a0252268c6370af1133e26884cf07d1310612c826e987f0fe42154c3d889a119227ec3b7010a13f261dc3a902ba30dc1e08c398b7617e62fd85f8986f0574136411b899a03cc1154119823204b408d4c2b87b230ac2214c358392026c05e4c3389aa14a2618c4e3088530be00e808b00dd306e2018c1b172530b61ec8c2b8c0618c42ff4c2989c61242613c461184b10d421f4c23886e10fa610c5c30c0b18843024c1989ca12422c3cc190b0d307e301843e8a9b153430e8490983b12dc06d81ee98370ff45d182b31755306631885c0982f0fdc0138282982b027405e4c13896e036c1a045678c1a159a2e6c5cd0c621542608c0d30952303e0758445898a032e2b985fb0c590316269837680bf032c00880c480bb017c006805c88830ec41e943d5888a0f542204c0d886a110a052c0a7014a052227ec45d05f513ee27d850f09f9302e1db82fa9813117c2164c078c621732602c2790511300e13c840305112fde13c8bf6980318c42c345dd8a9a17722ccc54d0b312ffe00e802115d92ff613c828697f7110c5fcc5cd0c62180a5fbc3ff051116262cb855f8c421622250c5f701b3184c2af40d781ae036400c426b84a209aa24dc4a107be126a5fac12f026e045a3fcc6d910060d343fc40f581ea03e41704bf38a2e1454087811102912fc60988139022d2fbe28b850f01ee08ca5f6c15d04d1) (ReplayFast.packedGroup 6 0x2ec2e4473187620ecc3988831070220da68dc47d03710b7e17282de9a33137c1d042df87660edc16f82dd001e0f7460246df8dbe0ec41da835d145a1bb41a586e89a2f0ed41d98d0e9a2b0ed41d983b705260a541f0801305c5296e52d84908de7147428a84f88de304d409e81168dbf149428a846914160ec41da83b70dbe1bc418186f29907320c1364c578a6e0c3462b86158c2a1192641cc830b710c9e1da83b308d611b446580ab064d34461da83b31a21344e23d8c4a9a2302ac1904d0f84fe310a686c8c3149e22b2685c04505290dfe1bf872a89df14bc26484ee99db0fd46764d0988e6132c0d84c338a7a30ca628cc5103610b3e03182ce8b1306c42c4859a9a0f104414b45658bae159248acc2d1229341625983e89a071b541ac87ec9a03022c5f44cff811601d267ec06300dd33de0318435059930660e88c190206187c2b48c1499eb135427b40bb8ad602ea678c5190a2232ae24a84f697f7018c21a8bfb0599153e2f8854f0b651f1e0a78caa800f001c0d847c5886e110a390c5bd0c5d16763e287c707021c822c0c1b10b3a1602032c5950b5900ee29a826c801705a4032803b0015159e2b385c50505336e67886090885232630c848c914b336c67a88d7197e33dc39188bf114a06f446488bb183233ee678861e99e7096c12e8cf299f3074c66d4cbf84b609740eb8cbe99ef33d41fb88be99eb096c12e88db19e711f40ec81b699e3171c60b4cef87c60f7c2174ced8506308421f4c1988da3062675c4370c610b3e1b282ce935310dc4a6487990f20abc4d44ce3801a2ff20dac79b02f316342ab879c82ef05e4293851708d206d40bb825f04b215e40d34c7388f631ca670c2251279274615182b513a1337e15082bb10fd31de06580e698d70db418f406d8aa201b2497c015018d24ae030806e925310dc1ec417982f206d248ec25d04b2184a48dc3af00fe04aa0bcc25d04be05e248bc3fb18fd2456230843e9227011414c48e188f6125a455c3fb05091ee612e8259043d1c8e12d825d0e3f02c424181ba8e3300c463b41b58f72238445581b50a3e096c28b8133027624ac48d81131226040c38f8719122e077c0e9892f09ee245427282250e411c7e48d892b036a147c12d851704b21c7c112891503b224bc27b84e50e451c6648d81b50a3e096c28b871903ee1c141128239122a24743874719923606d428f825b0a2e097438c82250472245438e891d83b213da3dcc1b50a3e096c28b825d04b2078c0ee81d7125e245c48a891b125613dc48984e5044a1e9c3a581f70f711e7603080728f3708942cdc43718d50c8e197832283870ffc14341b599c6096c12e8cdb122a06d4670879b1236089448941b599b62454631891d19d6338c12e8259125e070c47081b5004e24a43ce846f035e166c2ca85690c3202ec247821319bd24a666d81c91229070e497825b04ba096465f892903862452675cc63123a0fd44954ce384ba096410c8ce299cf11bc24741b584b6097404b809b036a2452671cce304b2339c48b4ce987f60a1a673cce703ee07f435c4ce78d4607e439d4ce584ba096410c4929925e097412c802f02de0ff449487a1043612ec48b4ce399b6245412e825919c224bc0e1c1c319bd338666d891504ba096460e88e10382337e10c891699bb00ac200816e99b7096c12e81b7036a0f7c66cc01102dd05de12e825f008605da66bc2430bf5335609881390225334e2a18c8087a705941e94cd1826e0dea0afc15f022d18a60ab8051061218a2658c53f19613196632826c999f03bc666c4cb045518460b38610878314b41bf83c0999705942204cc982b60c241e145a38b4617f2663c20101a212ac0f54cc586a62092420c8410df20d3c378484186a20d6c4204cc386aa1bb23bbc4210eed0d261ab83488deb055c075434986aa0d2437a47f986b21fe2056c0af015a05223e1c4cb09921f0a652c155048614bc10282688ab70144652443388ba021417e443188620f6c21940dd82b60ea4047855b01b2153c2fb80dd0785330602880ea997f02a40da4cbd81b60d0a65dc2d104a7143c28983790272302a066c2530b4a153c11580cd035207ba65cc171030d32de2ac85c89933058c64c403f805200fc00c4cb58ae216dc1364cb387f21272658c39907a132be0b1839b193132b60a9804f011d32ae135810d0afa16ea1cec53f073932a60218018994f0ff42174ca581a203aa651c0f9022d30d62128053186918a61e1862901d932862218c9f8ab2182a64ec119183a13ea646c5bb0bf20f0a61ec04500b11876269838f09f117c61228c8c889f08fc22745918bee183406c85f10b2201e42268c3d0c3a06040474c9b873213e2116c0ef099608b264cc54307a113be13584ef0c0216d22e5c5cb0bed325e028808e992b056c0288357078618a40754c938a7e0e6464044a189420f0a2f9c26918b603aa227c4cb01de094c1c2852d02a20ea42f885f30b4a1344300822d0456042c08684ef09da18dc030843708de026c21f8603180216541ec818b035e12b42278582899b03cc266822c9923010c0bd4c8f882605ea646c52f04d5322e029808e86d303c41c184c906d132260b1839b07a1321e07d84db06f131962b085ba873b0e746324c8587f210ba641c60d08c932060b283d098df00ac5f64c6582c60f4262dc5730b75)) (q (ReplayFast.packedGroup 6 0x1bb2164c3b5076e220c5278866851b0ed41db8979149e24620e1c3b5076e343208bc2ab054226ea035c0031152045c005806b1186101c46c83ed11b2237c16483271a22232c13b8c751161045e08b828c80d70a3446c800b00d60edc1da8a4f115a0fb468888cb04ee0c9c0e186190592122c25c8c79119d0b2627288bc838710240e188b0851b22e446c800b051a1184463428d983a237c00584bb0a4a14542348838838705ac1f6892880d7045c46f40358152075c0dc83df02dd001608480728007000c005806b059201ac4728035120a0014488828d19d623cc3048403050e155c47d8c5510c90016005803500d614940a38515026a001447981c308d223ec432809508750b2616f800511e5076e1c18385105501ae0058035000601ac16486bf1a22147409e89b708da11d44e68959046a076a164cd1107da1afc49f848f136e05ac21b8277122a26ca146c27119d63084633411788023132035cc1d1a22002c292851d0a2a0ec409a813d07660b7c27a846918c606f40eb8235022e0b24146843700d6266450e896309ca08942ce406b87da11b40358c5309ca1534303406b932e01ac4cf42c992a2289c4d3897508ea028c41b428d9296251c035c4e308c220ea01ac00b000634544f182a7141d001616482a111e9000e146800b0ff20fb4688800313da190c1824003806a0a343fc843500c63444002806b0006002c1f683b1076613a42e485c30ab21814039844301fa3462035c00b07da26bc24789b704ea30744e6846d00d520de112858880d7262c035893e860b09dc60e89fb1322250c236806b89ca31d2002c02f00061fe40058525028e145409a806b08d20254002830513d610ee230808b0d1d0c161f6851d0a2a0ec41d98063086a0c1421d84430c12155c03980fd0742318c0f184f68877100c1d883b309be0e8407e899709ca28540f1849f08fa251c0da8960860b018c1f68c27193e30ba002c3ed076222144448461184e180c3048c070aae33dc67e83051065000e00d8025003a000c4d7806b1109000e01287f9086a0014001800b07da344421d848f136e30744e6846d185613944c5443b803610762018bfc80d7100c13c8d110a4a14740a38515076204f429183b31a4630740b781d709ee1214035843b07420fa405f8ca908391fe63fc8837004a318c4e348379086227441b89f70ff2018c13a885b0b8217242ac802f1132347c0644899812e02a42a4816d12e1216e3fc802f02de318c1f584e9138d210e01487f9125e31c23fcc1dd0ff120de1da83b7007200dc4f18a4f12591fe64c186df8286145409a852303ae31040f786128d7f0aec15082b313aa348c44444e980160adc63c84e88bcf057429d826d18721d0a274c28313750a3647b828d0016149428a83b711f60bbc486846905cf1184408428d801623d46918865058223ea01ac03505190b2669182bb10c90a3600588fb054e23d469182c110c900d614684e9006a31e468883b305ce0b241d88835077627fa173c3b30592286a01ac28d006a13a46888c7907620ed41d985e705ce28e22f3c00b0972179c50d44e987620ed4274835d13dd13a6688834709d1190e1da83b70812101c4918a4f139d1286250808e891f0ed41db8409080e0d2e48f8a4f13590c4e1da83b7124e293c4ed43118086016a173ca2706ca20ac1a58822859f0ed41db8931149e279a164c365105d0a36175800b0a4a145451e8a0708d211843f7403580160b3c35f87f90dbe26f4173802500160fc46898a1d00c609d41da83b3076e1fa43f587e30c860a0c1888313059217042a483d9006a0a3424747f993e21b7e17383b1026a04f41d987eb0fda0e0408b87248d7f0bac53645e786ca051c1d8813507660edc406882b0bce0eec177830513b6349434545e787660ed4411800b076e280c19489d5149e348c492888903021d92274c14707620ed409a89ed13de27c44f583bb104a0ca44e78d23012a179c44242cf9a26241447b88fd121a0fb421a82cf180e180c60684e911dd123e2028c4f13b9076e23e80a903b606e21a6c79d196e17ba005c00b183a0d32116c48f07620ed41168828891f0ec41da848e869b235463c8a2d13461b7c1d883b5026a04f4485811302060d322f3c08b0d190d36394834d0e5916ae2368a5b1829002e36f83b118f228b40058353045b0d3441a400b9492002c4e085ab18f228b428a85e713ea1b7c28e83b1076a08b41728a3b1416290c27a83bb09c6210a116c3b1076a08b22f3cd2313c21b7c1da83b714160bbc40983531015178e04380568b5716ac44c88d5028e04d450580950116149428a83b10d1a0c0c234868e802b0ed41d98321189600541f18c4e8b57226446a8147026a0edc505809501161a22005c00b004a23522bfc6bf0989002e36f83b1076a002c63c8a2d091f0d6466240c7815200bc063422d8ff21fda005ca49001611b41fb82830b8a17fc2458a4309ca268a005cd1d14920fdc14185c50bfe17042ca85c90dbe216c1da83a70766288413f8c4312da20dc237856b07ee09c40e485e501361244247814b01e234240d881af07060d9c11f80d10bc6179c2d085ab0afe331c005822c9a3b0ed41d983b110460d7468e4d27842a18d2692c0951a470ed41db8d0a9a4315342e24d1f81fa01ca68ec3b1076620ac516834b105d20de688890a8177) (ReplayFast.packedGroup 6 0x1c1611c87048e931c1c3ab823f0e91230e461891b172a0a745cf468380461a0a24cc1d909311f7629887dc911308044444837896e20da3fcc41b0ff116060b6858093070c2c61a491f873e3272206c51b0a26103427b87cf892a10ba36cc91f11091b1e10782110dd9060e0c186c70db21f3a363c211042a1b1a36cc20f0db10aae4c18bc105562f2a4c1c2b7053e2f6a4bcc29f056e0ac45ed426781d605ee62d82668087010c0bd45e9870e17a42e149718f021e1411b871292db249415882bf152925862ac860b07a9252e10886f8928f08dc3e5494382ca311a49fc103036924c63a082370e0508c60d98230925f2e8c54c82c1175524b652982bb15c51dce3b9875304261aba494c05501d51d3621384251071105e21384250df5060e354875d04261d320bdc41702f505f6494818302fa2d22494cba503022d1a493cba5168e060454b492597222a5c15d8ba49247248c1aa83570d61248e356835b0ee124562138425100d22b64568a7b14fe0acc53e48ad915a0b0448a448389062aac55082b3154d120e24182c105762ed2241cbb7056a2efa058c4830161248621b8061194201ba48fc5370c29246e46182b3054e2e3a330c5350cc209b241ac42108c9172e2e588350dd1246629c826c922b0ad45ac44638842118a1b3c4c901e20e0c1b3467b8cbe19ea482c4890cc2329233ac39905d9198639084c28c7314ac1ac86388cbf197c330823f0ce9197e11c82450cbd114e0ae83c281db146c48280ed08a502c6058832489eb0e3c27a490d953e0a8c5cc48fd836623f4119490b895607ec3b148d98a36144c64d407182b614cc184807091ab09143b1483586b620d225cc51b0a422352162c4b90589210e0ab884284d314d413440ab8156030a414c08105f11f7629985350fb91d8e29a87628fcf14d43f3434f869e0d441ad8828869f0d3c37643a187422b0c5e482a317b121065618bc905762f8a36bc8d90dad0d261a48840920b124c3d4449988fa126247ec13703dd20d61ab8834802f005c06140e7829609a42db85bb0ae215f407348fb840a1e82032c065049903de07b86e5836608ca073c6e501cd23de206842885bf116c16f44c784fe09ec19e44c3898e13fc261476d89121db2472cbe317920a845ec48d986b6200a46ac37b026e0d122f9c0d30be5231e46387929197122439e48c789121de2461cba517360a845c848b998ee1302458c1b317ed22b65af82bb16ad036e06d81f282cf059c65848a98e5e02dc3cf489d94b22bd415d8aec913304b41bb438586b620e203ac385048a01d2444c0d103d1221629b83c290f3034407345fb8bf615b2433c4ab0402131242dc4ab01a2303a421c3590a66032e07580cb098120de06d81f090030d5c66445fb8b3e07aa2f0c14f048a17ea08ec5e10b69038e05b80e281db146c2898caa81d303b408e80e88dcb048408546cf842a1b3a1a7c34f0dc917ce0aa85f28e531ca441c47f9809605ea222c4ab088a156a3f3c1550ec709a43a1c72109891ca6375835910651c9e244883a8b970d5c6614013801e004c02d457f895603442864041808601040f944b98b960f0a03ac743187212e2038c3550afe0f0a000c075000201c2352c0451a0d06c6237809b0361045604d8114800b01840024685804e0a0a341c3f3183119f600e8cfe8c530d5c314455b82a6156a321c30919290c9e0a883268c43096c61945f1804a0a0a2dfc3ed184d095e12b891a8b3b337c43c454d83ba3392292c23f199d13a60a785f0897b09c463344b98a7616fa247c0810d49062e03084370315122e0228c7088eb12dc65e4459881a103c29441e9895607a21dfc0f906ed0eee0b183cc852b012414a43a187420ad41548bc287432afc14e8ab4808f011c0a442ff85fe1a0c18087e685ff0c2417f867c86f30de418483070d090de6341830b10010abe1df837907760abc1d04379877e0de455982a7156d0efe22c83bb077e0e8222cc37915610efe1dd82c117810e861d08bca87770ad415d82a317b50e8616082a917890de61bc8ac505422af21bcc2b3053a2b02194c3b701020522193c381077d0c0e2f485da85cf055437c42df88b20fa2164c38d05a232ec1e8812d02620de428d8c0a851b14ec31041af8bfa16f461b411788060a1208ac46f035d000e1648135027a107c63c8117051a233c00180b305be045420f800314520414292851507620edc3968727140611a4181872e85bf149428a83b7083e0b7c4f78a3308d20b9c501428d822e344c16485250a2a0edc20f8327051a287416f89ed144611a44ff82e785de0b9a146c41f05920ca41da828d104e1d8c2118828864f0b2420f832706520df41d883b5026a04f41d08729022a02cc00188250776231a1d0c32907620ed41d0838110490c9e1be8d13076204d409e841f1196000c08280b3022a0c9c4ff43a1876a0ecc1948822822f0b2463c8116864f0eec396430589ee0e82164c43b060a0b2415d83268877100c1a5c03317f90c9e1da83b706950c4e059806a860b348c18243118056016a182c921059f00ac188422d83be33720e1c1df18c50386203840901c231e418940e1845a101c20480e1059e12e437640e181c2070c1ff8c6081c3077c070428d8a4a145423441c3856e123a070c4070812107c07080030385038663c840708120c4c14680e1097a))) (q (q (ReplayFast.packedGroup 6 0xa0e18183470c22003c14b8c870a120ebc08f82d505921f4436e87bb04260a0c3b1805104721a24649881485ab0c0c1a38611061e0a1419986d505c21f2a007c347001e0b5417a83290c220b5c199c61106060c3c1d787e30fe21b543e5841b04260a3c141842900a2334c33f42d7861e0a1418189bf0f961fc436a821305ad0ca61d482d50fd90bd616a831685c3084c4df82d7856a0a0a16ac2d705aa0b441d7881285bb0ebc1d4880e85af0b54168834706060ebc36e80a90ebd0b56007830313ee184414bc3470a120eac08f8501105e1b9c3ea82130e8503964ef829d137d02a602a80a88053020417e400f87560eb4007802910460ebc1d683a9071a0b4440b40a9842a0a0a041c3ab075a1fd2033c3ad00b30ea43fb4029862e003e181830f07560e9c1d482d70052016404180a905ba0b840078067180a26fc42b80e505fa048c1e387fa81cb0e9c289851b08ae26da054c2e500b202a41818431137d02a602c830305ca26fc01482d7061e10bc20889ab055221ec009805d091e0b8a041c05900520b5c181830f027201a417082e305ca26fc041845705fa0a3c217408391ee10a420882fc80b300a416b8303061e020c02c813900d20b8c14e80a905fa0a5c4ef40a980520b5c041805900d20b841718303061e0cbc14780e5085e02a2141c509023e04a42808c0e810700a41d583a9078e20aa02cc029075e0eac4068283065e01640a2852705f90166014828306660eac1d383a902920ca417a808310560cbc1d383c508fe0c940088059053a0ad4440428380520eac3f5828300520c0c072429788ae23da091c33505e60522072c0b306fa0d1c28483ab0246047c0948501075220ac1cd83990dce017c417872b10620ad4072856f0ae61344316810b052e131411f87b103ea22c43de4283802e0fdc16a83150bba171460b8283004a229a16ac0a9061e0a7461d89d681530c0c00b8a1f12120c542ee85c5182d00a616b8303002e0db41b8837305aa1b8c16d85bf078e0f141c880a9143e0c542ee85c50fa60c0c42e827d061e0e9c01480d702920bcc17a834513da3412014c3030052121615a8896815309f418783a70bc617640548029090a26dc22b8528890b0ad442940a98bb2035c06183450152104424245e384fa0c3c00b83a70bc6305c2e0829d0bb2175c18a885913ae0bc429445e3874e21542f189b68fa7305c48445bf8b7e1752371c5d30b7f0ebc1d4838d05a2203a242c48507d10b5600b83af075216fc172838d07260b444e282d5103d178e22b85d90a5116fe2df85d48bb3103c25783e88bab0ea43f645bf86e20c0c18783a7078a0a144df885708b210ba16bc5bf05ae0b642e9c3af0fc516fe24583af07560b4c406448b87561faa181c5bf09160acc18145bf861e0d2a245c2b3061e0a9c16089ab07d70a1c44043bb87560eb441143898bd60e22187c403061d0e1e022805a861f0c3c00b4317875a1fa2055c0ab14810c561d583ad08da0c52187c3eb07b60eac1d683fd061e0ad415982b1053a225c51589df12260cbc50f846d062a17742e28283004a234a187c3fd137e0a9c4d583038582029c43d42cb87560eb423682cb06060c52165c3ab07520b2a16ac4e513110a461d583ad08da0a442f742cb89c60e1a148cc31062902ae1d783ab086a0b2a00bc01713960ad414e88a113ca029e0228310802f005c48780a711420b0415482bf148e279451b83fb08222ff4006829911ba0cbc0458a2500620fec1d783a90bb2174c604830e814f005c487802d149633a45fe8a4707b60a9c15e846113ca28dc0228913065e289405385dd0061029e1d783a90baa178c187403187560eb404e8316802f122c4e580170e32291a00bc01713f20ebc1d58a4b086a0b2c60386030b7d005e24589cb002e00661728116802f122c4e5899f075e0ea400b82d1101e292c24589cb00621c64523846100320d1c30880b30a120ebc08f81290a02029c64c87d30dc6208410988b8814f02ac06180a706ee143c28d8469102100661e583bb079a143c0558898802f27dc24589cb149600c41d783ab0e32291c2308019103232bc00b89b28033292c24589cb0e32291c23089f707560eb416a801913ea20f200cc48b13961c64523803104f2217c1d389f1114227ec17982910032016404980a493f70a9c4f249f787560ea441549f58a8618f2245c9f111420a7424589e493e30b0415a8a470e32272a4f7c39f09f510f627283f3087911161ad844490cf054c0278d26852f0d6c433404b80960a5a20dc41b0fda0c24183867f091e1fba20dc41b0fde0c2c33f8c810102144c17e441b8a86115c1e8813105f90a5e20d8296868712cc1a143dd87c20f74217447f890211fc29449ed895e14a4240834493d711e423b852892ff05641808c8a92fb25fc4be814893c709b409285b70ae227522adc15903f232d42ad49e182b227822e6ccfd0b9a33da4f0cc65011d27560a98cc089ff13fc13649cf8a6e273a232c50708c9273e0ad830d0785271e1fb85e508de296a4c1c44d00f2260a4e0c4190a5126de22c842893670bac17183dd17fa0bb23b6c76d0ed524364868ba0935f0e6c1dd49ad889a20d2135c15904d520d6298883493471dac21087688e871d0c136499f8062300a4cbc1bd0439264629a815d186e0d5464640038006002a48dc4110859) (ReplayFast.packedGroup 6 0x6e18b8067001e11ec1f383df07c6144c287851101060bcc60582db05a20a14055834101ae006c2a18429002d006e00784f3074a03f400d847b08fa11ac1d6849b0b9606f406089671432240404d83190aca02f2055c3c506c5020e1c882fc80cf003c1d480830262019c1ef847908f609ec17c89f705e6302c22b883311ee02ac212876684f7020c1d583a905ea20aa033c13101060ccc13d806704fe0b7c19482d905a20fa4259828f01e909fe1d48083066609fc16887ec84ff003c1ff83a905d21fb2033c32502620ccc13d83a700cd09ee13f827d04f60b82033c2df05f6019c16b83e905b2302c0a2831d0a510cce04189f6864b003c1ff83f9002d0bd616880830ba904c619a808386e20dd400783ab074e0dec0438083064a0b241cc82f502620a5a192c37b0616020c0078375068e0eac1d387eb06961fbc1c7813184b20ce2041c441026203d4099837b001e0e9c185808305920a1432287ef002e115c1fc832481070dd41bd8087001e0eac1d382f50fd6115c1cc808306650dee1d583a319960dea1d1c3ab068e0f44373882f01521d9214bc3ab105e1b9c1a3800f090e142408f81290a021f541d1829687a30b241a386d50fe21d64054c42701510b5636a800f090e142408f81290a021f2c16a83a384260b040654375875632041ba837b8d160b2433f437587960d1c308800f090e14241d5811f025214041ba82c90697003c2438509023e04a428086d50f960d2c3f843758faa1b9c417834b80a20d2a1b8c3ab075a0a0c411434b8426032a1a2c21718b90d0e23c847b077d0cfe3fb82d105d10cf607d84db04650cee269838f0a5204cc1e8433988ae27ac199c333092d0cde1d583a9108d0cce1fc846886370c6c24289be864309b439084be863b146419b82f2851f02040a2813f074e14a418e827b051e003c16b83f908d20de218ec34506ea0bda18dc2b3058221ea187c0cb05821f9a142c3ff05090bc61fc849681eb116c14782fc81cb039415982a7135502ae007847b08fa11ac1d583ad13e625ac50f80a30636176c2e780aa802f005c4dc82bd137d020e4f5847b08ee05041a0401785660ac4515400f8642005c00780f5088204cc098812f01060f2c1c682f1061e0e9c32282fb064a148416f831d06810c9616b8529181612bc1924321802e020c00780f507960c0e1d7832081eb020c00b80f5075e0c0c190c38d0fc50c0e007801701ea150c1d783cd02ca2044185868881eb005c041830f05920a14187800f01060bc428884c705f6005c2a1842901e90bee1f1828f00cd0bc61d783ad1016020c00b828385920c5a00bc01705b9019e16f82f705fa0b6409f834307d1005e00b808300ce0c7413f800f061e0a0c178828505a20dc2178c2f113720a744ec42f1854a0ac44d54283861e0d2c07a832100cf020c007806705a20a0c17d80f50822244c17842fb8106019c1688283001e0c0c18782fb145610441994283875a0ea414142fb861e0a9415f83eb06060c3c17d833399c60a6217dc411050e225a178c2f113720ad444742f1857e0ac443d4017875a0ea44128083001e0bec00b85210a360bc46688340802f003c17d828f04f6020c18782d701060ccc09f8c0b061e005c19c80f4802f003c17d83330676020c09f8c0b05a20a3c609801686730b441424017874e0504294800f06060c3c00b811f075210a429e8545100a1f3436b87ad1462139448588028667003c17d828f04f6020c18783410a3212bc1798c0b064b0b641f44321851e0c3c21742f382720bcc1bd42fb867e0cf409f852105f9020e04189f6815b0804222408387560eb441180830916003c0568341025e11042a18513079a04fc19e830f091e0a3c605842905ca03d2041c00f075e0eac2888521088204c40418c0b1019020e00780ad0a221104097833f04f60f2c61484b3095e020c187848f08360e8a041c00f015a0c3c29f83cb08820e640978083068212cc142842f01eb003c18184d8815b27dc25c800f07560f4c05684d1185203d41d183ca81eb0eac1e9800f13ee12e405680f509a21104099830f05f60ebc1d587e485f709fc1d3845708fe0bf418f8337051e0cca07ac68106161ff2056c3a71996059428985170a7e0f34056848f07460c8419282fb05fa0f9419c80f502910f4e4fb84b9001e0c0c18783a709ae332c1e981650a26145c1e680ad091e0c9417d83e305ca10a426cca2b056226fa26bc9f7001e135c220813309720c3c1d583a7091e1a2c18584d908ae20b226cc27f08fe0bf4605831f051e106a26bc9f7075613462a182f48973003c1d581310882150c247808105e9123e1d783ab1019106e16983e885f30bdc17c8521072304fc1a2437185be0bda141c2f71052115c348830b107d003e14183ab075220ac14183af0752203c187800f06e20e4417b827b06510e4622b851b061e003c14183710752191c41982df06160c743f6868d06f604b4623828705d10dc61418335875a0ea4412428385060eec14183ad066a0b243f44335875e0eb44054333899e14a2194c2f718160cbc147813905ae0dea170c4b905ed0a0e141834706060eac170838d105e1b9c054876485eb1a2c185882c85c30d1c18187f10daa02a43ac42d789ae13641f442d58a12047c36a87cb0fe61c9410988d485070c0c1d78611052e0a0c40982c90fe1)) (q (ReplayFast.packedGroup 6 0x2ac41528ab2855b0ab415f82b917810b5e29c8c8285ab015453741af8a7606ba162c12f18810a5e12880f10a9d0a3e26a87a8850b055448c4071884e07fc03841af835e114a104c209042a1e82094c24502510a0e15e8bc484ff053c078810a84fb132429784ec84f72c740eb8b6484f309e413e82e90c8909be472829d05662f7a132c51909ed04b60968c4082c30584137426382ae18e42d1888884a70d5421382c4849f0d6406882010de907a6106873a80eb1cbc3eb883300ea20ea0f0c1e10441064e30283d48323150467a417982461b22003c225000e063206dc4b701b505d61b680b082cb05e42cd414587fa31320a0c14102ca318c0334141933623345178145146a05044b28723142e1a0c65f88fe828b06440a0c1770282147c0a28517026604ec12e8259133605d40f181dd146a25f40f38a2f09ee13943db87ab04221d1a0bac8ff133604cc09d88cd0226040c0ba8a35133605dc28f851704ba097c51784f709ca1c3c38e81730e2905d647f899b119a040c099813b022605dc0a0825b028a097412c81df12fa079c34d871b041e24c20b2ca2f02ca28d40ba819199e625920bac8cd004a25240b28a3502ea266c0818c1d11fd05d60da899a82cb25240ba8165142d05d6466872312ca161c112899a82cb05944b2846f014605d425e88cc82eb10dc1fa827102ee05a42e08c0107b22334030818b02ea00942a44165886e0fd4140827102ee05a465f8723114a23fc50b802500c212f404e846d0b82152460083d902ea062a09fc5310b6e16e4313860d0263119426241298a5e03c41c187c682471bb4094819b03421954355853102461a7c0a689830d6904a60d186ea82471bb4091854719121b52091c1290dd2056c0b081a30dd60c3409186ef0a56066c35586b5084611342c88c5707820df465186e68253068432a4123923e1b5208fc44d0a6e273c186861481ef0dbc18f40e591961cfa06bc4b706bd032e1fa83f107ee2faa062c9150eba10843ad40c184221b3a055c6fb041e1f82050c0250699027e23a87f9106d02061fd8c3a80cf02044ab806710ae05dc12d824f04ba0964055897703ce22fc0608987138624f43d281bf0f36098c13281930322162c2cc81ab035a028404f847308e21432055c08112ae1534478809b015606f40ef89c908de02044ab80c1138624f42c488be81571534478808112ae096c099813b0182261c08988bf038a040c38b40678156019c67c895680cf02ac4c3854d11e2096c099813b04be030403388be815702ac0408957018333844c34081914a270c0408986815725dc12d825d04be09643bd877f03ee1cda054c023020601ca040c25b04ba1c7c6798cbf136a272434188f080cf044c081871080b305540ac8656802f005c21d89bc803705ac0308548802f0edc50386bf053a0ad400589dd0d4a224a007c3af001e005c1d58067068e206c37080a90ec1003e00d80d7071a184400b83af0fa2006c06b838d001e01641ce8343092e0ffc1764059802e0ebc02c881300ce0d1c00b800f090e14241d7811f02521404040869d0426032c16086608103019c1a38017001e121c28483af023e04a428086dd102a084c122830e80b3006c0338081074e14fc06b8cb1025a016419888d9067502061af80678036003c06080c5015602041ff83cd025a238403340d7802e174a062c017091d030600b83af0756203400b83af01820bb43f140c1803602ae00b8302810314fc1c783ca80cf0ddc28783ca80b30e3c062401b85ba005e06083250182019c2888059098e02ac00d80170a260bec06b80e507d20b64605808106f10396033801701ca003a06bc0670036005c07b800e80b3006c00b8067001e035c02c80f7997613cc24b4059875a02ac02c40e58a7a125a06bc0ab075a0ea400783ff067e006a060c3630157006c03380ab068e0b242a3853f01820b543f840c18156003c0338517002e006c29f83c50792094c141849707f20ffc1d380f90246039200dc0670036151c29f8017001e125c14b832480370ea41d5801b018205943ed82110edd030606b801b00ce0eac1d4813101ee21242a0853d0fb6030442240f7803604fc31785bd0c46167c06b80670a1e0eac08f8129075205943ed80f704d1059603383ab07521514422830b03421a4a098c01b027e18ac30680d700ce003c243850b0a0a0eac08f81290a020ea40988463108904c629e8545109204c43ed413f801e121c284850109820af425f41318a1e188c312862f0b3e18042de84eb01ef335c12282390f461ccc3e08bef01ee06a40f487b481af019c2a3853f0036005c00784870a120eac08f81290a0202ac1a384c1092e18bc1ff83f90b7a035c36580cb009a0c6a06bc11f0a0209b2060c00f090e142408f850108c20c82055c0670a7e005c055800e80370cdc00b8067001e14fc00d80ab864a125a041c1650799006e03383ab0a7e005c00783c5092e0ffc17687fe802f019c00d80830a8e0a5c00d83bb00ce020c2a1800f08f60f7c1f185130a220d04214812f027e0f34605801705ca0a12041c9f7003702ac033850f0a26003c23d808305a2006c1bb81370a220eb41d487f706c60d02055c0670a1e144c007847b01060b4400d83bf06ee04b429f8547079a1fc41a382d48037019c007850f0a2611ec04182d10035020e17b82f31815) (ReplayFast.packedGroup 6 0xb6616c82e8858b0b14174429b85360d321aec76b0e9e084c355429b8536083c10a87de869b1d443b882130d590a9667e8c9f18490a0e152828284130824369421d843a1aca152c749048a08dc3a542838e1e1c14383426f89ca2b220e7c1cf09ca243209ac0e11965000e09a800284131d5c0fe87aa8287050c104826f17860a9c5e8420992f20a94141420384120d34101820b0da10d361a687a0805b00b41c3434d842a084435c433b924a0c4e18982c1056a2e52189ca9505662a6a182cd030fe10b8e1ed83e3092d0b16171837305d90aae41b835e8537252c36642998d461a9c10386b0851b1fb414687ca83e7086c0f942798a6614ac4274277951e2ddc1518b7083b7076c54e425391521baa001c003053108d610d806a843b07e43a3421b896a12c419b41818302086c551829d1541086e15482b51765076e5cb82b5174d073e5498b8305462e120e1ca5315c60a8c57241c1970e2a4c15a8b82837f29dc5a882b5169d06de52d80bc836724b45744181977a2a9c1518bb482d731a449541498b5e15520a3c71903c9050e15588e4827b0d5c18481ae825b14cc0ad805304a504560d9812c81c7072408a4047829e081407140038006011a09ac00304f1038600189ea81bf000c22c40a58006188201fc003007d025600180a480d7000c294401780060522006c4611845000e006801700060ed41db829d0562342c63c89da802f0b1463c8a02801b00340018015805a1072006cc79058a26ea005c3df0855000e001800b18220c4a001c00307620ed4006801506ba0d2406f81790dda08443554015801a000c36f400b8016050a006c0030381002e63c800b058a000c0068c1d01bd003607086ba80170b1400181e318f2037c4818891133a04d40a3813d0226233c04a8a0302060dfa001c017002a0034035800b06f2038409a813d03be070c00181131182262c0c0887c802b0034035800b02d6218401380e1002a027410d85c90ad602f40818876802b223400a82a1110506060c081030e0105ae00682bb0015005e09a8379002d050e09a8017827a044c00b400d801a04d41bc813d0226077c00bc1db002e147428a83b107660c12006c3fd06f2147409e816f001a004411a8143191e067c63e4143826a04f408981db002e147428a83b107660c140a185231a3607cc0e740e1837e03840b58d131a2e25d20b5c0e1036e06fc0b5897512c62554116840110da08740018523028605c40f98997036d08760db8379037e23a400f809d04ee06f4631816f12b2003414d88b512ba040c01c833b126905ae07081b706f206f428e813d02d608d410e8c6f07fa318c0b7837b001a004414d8d1b13ce244451388df12a2228c4e6827300720274081833b8036154416e421d8a3a04f411a816b01c206f419d8c6300d6008c081834d0016087445182bb13990d360db81bd045a318c4a889cd069a293219dc51d027a08d407088df043b06f4200833a84370fc4342416b81c2269c20081bd0a3a04f411a833a81c3086c03581d1117a0ecc1da81b706f20874687821b00d607444cc846d04ee002c1f780e1037a24ec0b5837707b21704631898b097a26921bbc437134908760df895503a223a210dc1bd07fa05bc006829b18de318c10d81d106ee262a10dc1bd07fa06dc0b7800d053631bc1bc8c6310ca23cc15188f4836f06dc0e0c14702860ec41da8135027a31e41a4897c837f06dc0de81bf038e07140e0821b183a23b20e0c91103820c4a10dc06b07f206a40a18523043a08840f981a318f9073e24e83e30436068c61f41c1828a26120dfcc79058a26720dbc1cf183a06dc0e081bf11dd06de0de81b707fa05bc00881cf0a3a04f411a8d1b183a25540e588e8839f06f40db838f039e073460888ee871f06dc0de8c111222072c4d341b780d6073c0e581b70006269a0dbc06b0396073c4d3806b0382072c0de817103ea2554291814303e2147409e847d046a06da1bfc08b0c990dee1bd8027004221921bdc8f3003e21f214dc3b5076e104414d40df828e050c09a813d01bd0de60a2831286ef21dc151898e86eb12441eb8c5286e307244e3436f8842109438640bb982e009c05d40df92fa224406f8902858b0ec41da834883b70b141b7873106de0ec41d981db06fe1cb20edc3b10766076a1b7c37d0de10b161be86f2841b083448241ef8a5a190a096c217025a23f40f7850f05890db623783f309ca10dc248861918021654003435987ee138c69085ee86a718dc67b8bf918490d2e2a8879c86870d4c2f940498a8e3222023c049008d03ee07d84db0dc90cfe0a980510d8220d219dccd91a3509e620a89c081db09e407642df84f20b7a01fc279007d0ce613c84ce866f09e41f4433587ae18c2199c09b08de1602133c15504cd08ce122823280e312ac038433180f625fa07bc48101ed0ca61fb85f080b3057402c400f801e23e2192c00f13610c860078a08863f003c502431d801e231218dc00f14190c5e00789e8861f003c4fe430d801e284a181c00f13a50bee0078a0084ab09542bf42f9829618e217bc04f01190bd629f861c85e7003c4a242e1801e257a0afc00f132903e607c839502bd0b76012879c85b714f423442d9871a0b8a13ec309132108ce1c1827c825b1464288812d04650ab622582d6853f0e8416c82ad05620a7c55e42d9855a)))) (q (q (q (ReplayFast.packedGroup 6 0x11e0aa824102f6011a0ccc43519ee1734603830b183d051e15f82bd1535051627181ee82830b44175400d801a29cc21d8b33056a2cfa006c02b00b6011459c800d168a0a8421d8b32801b33a45998b3f0056003414e8b38818f075c0634137804e159c05e412787ee1242088c3b3166101b603080230136040c00d806c821f10dc6168c2281871c2405b873c817f33c410d40938612024a04fc53504221d0a04ac30b1589024e299835500a61282048c43108aa027a006c3a3187900065708001001a2a446318b7318de2dfc015805b008a0a845bc4057812e0322006c001021e044415d8b7f07fa2e045a6801d1256156415d8b7f0c160fd4611845f0019000605f800115222df415a8b730582051c5bf400d854610b42088b788003049c5c08ae100ae021c0588b7f16fa02444b98093012a00ac5a6800d0c12155c06180fd0001015e0588b7f0056015c0228b79054e2df2093c0bf03c904460458b7c821f318c5b940bf817e10ec5b940bf817e2a4415d82a316fe08245bc40bf970202c45bf80bf16e60acc5be40bf81622dfc5b48c6303ba2c4c5708b4d0046040c3ce85590c1600345be40b187460172039c0610abe154c302859b00e608fc3e240418f3608942c585af049900fe0588145052600fc5cb8bb105662e9a01fc04101620a4c0a28b9507da02fc01f84df01fa2b8c5a78cdd03de007454a40418162051402084df01fa043c574802503de2d52087c0b1028a010405f803f052633740d984df01fa043c22186090576155c16e8a76821f10dc15d8a76817f0e744f78305028a02c414982ff175a0e841498b9315ce137c07e81b716a502c601f816103d100fe0b080bf073e060c17f80bf007e02c41cf8293073a03f41828b65175a2c745c48b93004e2b9c0da8b52816302fc1cb80b1021e07641ce836304ca00fc0de8293073a137c07e8127026e0d02087c0bf073e05840c140bf823200fe01f81e309f500fe088810f017e0514149839d03320bfc2e58141002600fa17fc39d06c506661b18198802f13ec00b8bf306ed016602c826c84cb14441324145828a10c2093c349175e2e4c5d4812716390a4e48f811681c313cc27880e105250a3629a84be833f05640464145923e22ac0cf81a500ba05120cfc53d082632141fe819e828b027c677814503be32ca0a2c145013e07d40d2839d05fe068c27d837d051905160a28cd507fa115c61d82fc828b245c1fe814507910f460d182208793069422a805d013d0f060288668836f06dc16e41ef8f3a06de64f87c4824f009c1fb85aa81bb14b40f780dd0c510486237809b036d03760928121024e037219fc079089a0cfa1dfc0d306a224a2109c15300a20d6c29a821313c627820c6c437031907260d08014836307240d843bb86c62b2a1dbc42510a10ed61c58a8b16f60aec5b643b382062bc2005c00b19650ec60f38740874f10dc1c743a58e9a268a1d1c1a508610e8606583ed07e62f521cac0cb072a2f541f98bd2872b0fb41f78bd687230a8c59a438f87e6336a1c5c38b151a0acc544438b85820ad45b7413f884204fa1bfc10507150dde28f84f686bb2a9c0818a5884f30ee413c433f86160cfa199c1c906650cee223844907b10ce61cd811885c719ec32f8677046e198a0b5c43902d50b0e0818af48573019c15c829d056a21fa15cc06713a2221a158c2b105c60acc15a8ace83b7058c1cd8c6c833306640ed82b9056e0b0c55942b983b62f2c15c8ac485c72aec1608bd484f309e4296853710a10ac65f38bcf05762b2210ec06702820ae415b889483b70afc15882bd156d005e088810f002d073e3bb87748387316400a41c18f061d2c0b987a681cb1db407287a0837f009c0108a66833f0ce427b409f837e027c0cf85430c7a0abc02581a30c2506fe19d809f834605e40d1819f034a117c04f834707fa0d7c2178837082208740ed81c1037e070c0e784df073a0f543018c010b36251c39241cf85c6073c3e588090db61a1c3d785350ab50876208854308be19d417682e3071a076c0df81c3039e0f5421b80610c16163c0c6822318be087406f41fd853a29a20fbc1f7041e07f43d241f78d8a07dc35e434f80a21a9a188ca1109ca264a14ac873113e139444d421d80ce25ec15a886e833f0d8c04f40ed886e33b206bc53d01d9027e10e80d70346067c309809f069e066206bc96d01ad05e61ae86c702f208543ec421d88760a7c104c411194d07c65c98a99056a2e8a060c209043a0302025c04b03e1054622781508527037c19b41f1906e0a4c14a841903e1021622e8084833321040cc8acb05662ad20ccc2c1056a2f4206bca9917560aec5c94085810a0662020c3f107ea2ec200ac05d034a10c40208311008a00540a140418442074c10f831101ae0102076c0ed08d104de09b837686f30de41bf42998ed20c1c3b34203886e05aa0f4c203053207a410988fa83d307a43aa4379884e0de43f0437f86f21d4a11ac25d0469087610781f70d85030610e820881571dcc06080aa86f712ac068884285b30b64176400b87c6002a1b7c36f0e6a109c38542df85be0bf21bcc42508421d521a1c535068500460088c7a86ef04bc089400d87da00321a1c21306850dce0e3836c852f053c14b434d861626b2096c309025900d6017803484f314c413c415182a218ea14bc3ab052d) (ReplayFast.packedGroup 6 0x10dc1d38c2b10c608742ce846b08da0c8c4454045804a096c12c82bb129a29144d084e503de03f402240b9947e0aec44d407d837626343cd895a80db1ee4033806d004a097c12c83a3034e117c48e898101da24da036c25d04b222ec45288b300da000410c406d915e08940bb825b04ba096445b81e703ee1d0200ac259002901a604d80b880730cbc639402780020882004c00107a1001602980550ca500060348117000a000402d8027179a0aa41048bc6800b016c1fe8001004e0a8c15a842f08222f72000c039000a01f430f85c7036e305c00080bb000a00e403e861f0aae016c1fe806d08be00240138add01c62d5a03ec1bd000202ec01c83f309ca11bc248400987e6089421b81b10b2e157c0c6800908561014199406d837a000401c83f3022202ea032c4e503a5016e00080390176001401381df037a06dc1ca806500da01f402d8b5a80fb01b4081807c80db2be415d8af080cb02ec01c84e5036e009c00081c3000a06f4032806d020601041b88b5880db2bbc15a889c80cb02ec01c84e503be06dc1ca8001004e00140de806d05762b741128437000e0194301843d08c20522036c4e5024100e603481df017a00e408b8beb17ae0acc5f44039800a02ec0ef80bd15f6009c0008069115608245eb8be104e200e45b18d0100d902f60db80bb000a009c00f800103be037c0ef80bb000a009c00f8001021a040c15a80bc821b077c01382b515ed038e081867c817702ec03481c3115608240c040bb80d2045c0c9407d813604da013c1c300d2045c0938aa103ba077c5578005004e06f4000846f06b209c409c887110ea026c0b681f514f210dc60b80bb026e17042e285c3029630042ca83d90bfe181407181b10922339c0688229044e13840b5810d0036308c0c5807d067609520b5c4ad0af615dc2d08583081607aa093c1c303be0014034800103ba049c08b8abb150605ac01381b514c105ae0b58127822e06f423784e503fa33ec09341fd88de026c53d82250b12295a0eec1c31502077c0e18ad1000a000455681bd00b6297a0e9c22500c904860118103024105ae0818a608003070c0e9816b03be2a1c0fe800100d200140de811703ba2a220b5c16b00d2074c08b822f056a0aa41048b6a845f074c0b58069022e2db4151820916e907f60b581d300d2070c455820904ed0776272806f14a105ae0e9806902d6077408b8b7083bb05ac0e981df000201a40e1811716de2a245b68461022e2d9c5a58437087a18242ab8c5515bd06de0198069180505ae0e981c3036e0a0415d838b1515019603281b081bf2bcc081816a817b2bdc0da8b6080d3070c0ef80df00d202f453081df03862b44557800503a6000401181b5150502f621d8069017a077c5eb8bbb000a007c0e9800101be2bcc0b5c1b516b901a621d816b00d2064a0b5c1dd000a07f40b580bd01be08bc1608aec845f007c1f784e503de2d5c23089610cf907f60ee816b017a01a40e1800503a610ec5508ab31512139423083d50c0616540d882251159077621d80bd03862ae40b582c1179905ae05e806902d610ec5e9416b817a01a40e1816b08762ada0b5c005003e0fcc05e80df00d2074c0de816b0242139421d8bb682d710ec5b740bd81be01a40e1800503a605ac60b85c90ad6179405e81b7951a0ad45bd40bd83a600140b580df182e17242b585e5038602f415d8a8e817b06dc002816b182e170c30285c50bfe06f405e41b780d20a040c9c1c3090505ae03481df0502070c15840df8876037c0ee8005038601a40b582b305760d720b5c745056a0b0c5df411189ca11bc24881930c35037e0ef80df15e6037c0e98adf01be2bac0ee811101be2bac0de81b681bf01a40e180050206120a034c20908760ff40e181d300d210c41ee8cef085e05ac33a854305da0ae41c680df045e13720dbc36d15b905ae1b181c3053d04e61f983f7177101a609c806905d104e609c83fd02d60f8c1f282c505fa115c215416b87fa04e416f82c507c210ba0a4caed02062ed2084c14f007502f627283f306e901be13283d7071d016e0818023013611bc1128c5101790116141805305c500160ee805b008a29c456d801d1656074c58881df001a06f40378b03044a045c0028b4105ca2cf459d808b02d500162738109000a0524126405b83ba01140158387166e016c5a182a7167901be02d804503ba2d0c59882b31679016e0ee804500b610ec598405b841202c40ee805b056a0e4202dc1fd14d501160de81df03ba003402284e500de016c0db826587e6124452e84bc836f07740de81df001a01140e98ad506da2b4a02dc43b03ba077c006804503a606f402d406f80de077c0ee800d008a13941f981d307ae11bc56a84430c12155c2e384bd161200cc20182870512298c5878b0d021219f2037c1df03ba003402284e507e6074c21d81b707ae11bc2218ad516162c24304806317f600942ab806f06022c320dbc1dd0876077c006804509ca0fcc0de84910c3e186c2e38605088610d456c84bd1659016e584836d1601001e600859508de001a022c1dd036e00ac1328b2300b60114592829d164d09960db802b03ba077c00681d3160e11bc0b683f319d22ca41c38b2504e6101c5938461021e2bfa0dbc1dd036e086e21d8b22836f077453381b3856a2c9a0cac44d032905ee29f84d309e9)) (q (ReplayFast.packedGroup 6 0x230c30981a1055e036c46180dd0026010c014819d19220f8416c818281bb0aac0a140db86c6050a06bc0d706120c2c37b40d78cb20c1c32b40c38186048a066c2130d590306274811d06d100ae309821f005502fe0ae815b0cf102be100837a81530c2406e4047840a011a052c07b1021005e01f81a102322fc45fa81e1002d027e21d867481171abc21086b080e3015432c406f86920d84015402186ae0c24010880080d70d8c015c06b1532306c0158ba300de2eac5d68ae702de2d4c5c483ed08c2018461186030c1230042ab879b015209ea037c06b01622a62035c04d153207c44978ba3055202045ce4005800a0f0435440459152017c02d4039884e0b52018c2790785007e011801f14a900b60008bec803b2c6c56b8039162e00745328031163e00b41538b1880630074532803919d22c5a00ecb2100722c5c045801d18c62bf40188b15086e080c2ac82250c162c1462981d9001900e601c82b514c900e615980b1163d00c656b8c5515f9006610a84ab049e03440b985fa8007000c066400f8256000e001800f183a0062001c31d008a00941d583a90636000c18f806b0bdd000e022806f0642000c15b82fa800701bc190807106060064018830f008a11ec14083ad075200e419780af18d603dc17487f7078a0f1c001407185420112037c01900620c3c18e804506360fd401283f911c2137c0af810303de0bca018c31d008a00c42ee85c5097a0c6a022c43b0649006618e830d0636006418f84e3008a0c94037800f080631fc1d783ab09f620540a0883080df01bc0e8815e80df138c1d4837f0bd6181c2f6861f066a18ca00cc30d0636006418783f3075e057c2728bfb062e05d417081c706da0bca00cc06f064a01c418b82cb00320c7a038c3af19ee17442ee831480df0094148406b8b8a04141c4404587560ea42f4832880230f7467782f107f232cc2068010804301440a985f50bee15c406c80eb024a027200ac7930d6a032c3388051002a1e2403d8301013a15742c28739084e08540c440158f2600541ad86b4802b005439c87930f1e032c338812d051601c43be842700a6056c29986b506c6085431a84750f15005606f87910a86115c00a81a3004201ac3ca839d051e035c022846880d7038c3c240218f0a1e044b88239073a1e5200ac0df0f22005403581f501be1e4422b826100de00843ca406f8f26032c338815904d216cc2d285b70b0a150c1ce84690e720f7420f8053013e061c48584a30a0612a40b8877d014a1e2c06d806f0f0206a4060406b8f26038403580df0f22068c3c28457017e1e5401080e3848a1c4c657878680431e1c3c28791195e0b24389878d02520e0c01040bf8f220b6c3c8839d01ae1e14065867102b21e4c485877d0a6a1e4431f864105ea1e3439c83dd04d6084404f80bf0b662e3433084a5094e02942d283f3021e13343c040d792e2029414780d7081e1f3a035c79301be1e440d1878508ae150c3bc80e100d6090c1208795073a1c4a070c4270e7101ae065867102b21e4c3bc820704d216cc2d285b70c4e1d8c48584c30946140c254877d118e01ac3c58bf70f2a135426981a9073a03043c040df819619c422f84310f26108418580cb0ce21ce4029805d1589032e0d280cb01be067435a8791041e0a142db8585084a01540c440df833a1ce2069c15501a60efc1a8856d0ae2177c2db84ff065903563cf87271071032e0d0819d0f090116005853d0089032620981f301b604bc1af83ce8183046c11580ef0e55004600880e080070044001406b802201aa021c197008502f6416883b0fae04a439740bb99de0bc205cc0b300c502760a98c96812f052c43c407d83522222039c493092a0cda037c54302f6134c1fc823480db006c1a5406783a2139403740638002079202dc21b00b62ca41598b2680b706cc0588a66808b004409a403787f6246a010c4e90b6a18042dd85b10afa16cc297814f04a20eac27784c904fe0da41b382330c6e008c13a8063184a11b404e82a50c06301c2eb8cf7063201ec14b832b01aa160c2a484510c7d00560d18784802310ec036806704e205dc0b48011002a01144d08a3f112a0fd4010803719e623444a6896900c206d403980fd0206152c4838097005e078c0644045802a0044036806719e6011402d8ce4808b011415d886e808b0aec4348873008a21aa00ac01100da019c60e8cf3045a0052022c22500f9005600a894d11a2268451f890712d2009449f4015826604ec08983f1008a009400a80b90566264a05cc17704b6096405c88e712de254c081817f03de137c14140b9844a01f44c0893f11d501f60bb825b04ba05fc1d8404582ee096c12e88bb116622bc45b81e7044a05fc3a0401582ee097449c893311c624dc0f3810302fe1c0a008c011114a145c28f84f702ee096c12e825f117622cc46b88db115e139411281c0802301b403380cb0a2e147c27b80450022005448e8980802300ac008894d135229144d08c5309ca180c1d38c01120e1e6c65f89688023004449c894f09ca01f41508c3d128101f612e82590392030449b4011804a0acc008808706222482008c43702ee1024138816904b6097412f8259034e117c21f810f0c0611ac1508c01002230f403e404580ce01b406585170a3e13dc138817702d215e405c8045112a21a444f82950812) (ReplayFast.packedGroup 6 0xaec24188ad113a2f941018921044a137c01c84990769009601a802507460a04016c0a7005100960208ac907ee021c52c8025005a29f44908ac6808330745358a59154e29f45638103014100fe1408c4507ea0fc40058be480771084212876a80732efc2728be6806b10ec003402d958e09bc553402382fa249c53a817f1589001e5768bcd176a2d5c0038b2f004605240168bcf188a13940f7402d805a2db40ec847d0802001c597814915da008c5ab8bcd02ca088c66c81b8805b001c597814915da008c5ab8bb5179a07143cd822500ca026c020858d0b162f3c2c484df0ad216642d7840108d6127c03481ab049200040fc8b90800f2f345ab8437176a2bb40178c1d179e31142728035005a2fb45c881bd03ae2db43cd822508de001c2c585ad0c321664125848d03f606b201acc1d179e00bc5e68b57086e2ed457680391722000401d8b6d006a088c2cd8c010c06314a01dc4e5038e089423780410b1203f402b403997962f345da8c1d179e13946228b57086e00e425d803b16da11bc00388c8807730745e78bcb09762ed401c81d70f4100e60e681cb179e3074597402b869e199a00ac0ab060e0a6a008c0710ed1003602f800c801710c4233800900160fe42178455081e00440d183cb005620dc0f681d9002900ae2e5802a80431a8408f864e802f0a34390803a801710ec05883f9190a10c404880bb0022068c00b400980020024005401988760fe4048401787f20f7429e8221043e07540648362802b07a4037400380061e7c3b48839041601b400a80170e5e1bac129805f0086011411d87bf0322002c0e18038802b005c39780030f3e20ec12380450dd5000e375801500061da402387d70042312200ac0030ed2011c3eb868f009e006400a883b1072005c397883300ee121c05740218ed2000c347804f107200640ff8015107614ac00b872f029a0d1c1d2885a8033005441d88390ed2005c39780030d1e1ecc37580470fae085c08a87bf047e03bc2658019104e2fdc0d4822b0b5217e417c8c5d10650066295842710cd005641c876900061a3c3758047009e1f5c01087b3007e20cc00c819b002900fe0018769008e1f5c0b380da8043085c01f40178dd601cc010883b002e14ac41c4017802e20cc37580030d1e01243cf834510721ecc1d280ac8093005c41986eb037a0124001868f18ba066c0fa801500f202742ae8627004220e41c280d5074a130a00bc839004220ec001868f0dd6014400b80a880430124001868f073a20cc41c853306aa01d43eb816103ea00843754075907209840d781f50c26081c01f879e80db01d43eb40498006012403687d68093000c34783091066012406d40738fae000c0394077837a1bac41c86490c9620cc394815105f21efc2fa81150ae21ecc1318201012e06a405c4075800601b2039c0470ed1000e00180da8087017c129801c802f08543b4400383421bac3eb8155000620b4021883b192620cc29d8073002e1cbc19385fd0b7a03841364017873e005a039c0431076324c39440438fae1bac3b4820f00e60d1c3eb852f000620b43758155010e09b42dd85b50afa16c430080430e5e26bc394807280871324297815501e209141c180c10252030c021810a80e7000c41684c90fae14bc26f86eb02aa021c055876904da16dc2dd85b50ae216c430080730e5e02f412283830182030c02180e680e71f5c375805501d202cc08c833906fa179c41940038fae038c07c872f0fae01ec41d824500e61e7c03b86eb02aa032c03a85e1071a0b2464085b70b7616cc41c88110a22168403f807d04ae03443d980fb0f7e132c000800280f701dc37587d702aa0e4c27d883902f2121c1d2866080ef0d1c394838d010501ce37587d701f21cbc05b81bd00be0814110801c80db1da4375804781b61a3c10780dd041e0984036872f008e01cc07280d90b721782036c68f009e083c0ac839d107614bc13685b70b7615c42b089af068e03ac092808d0d1e01cc1988811041e0564397839d107614bc13685b30b4a16ec2d885b70ae2013c06d872f073a20ec0b1864b03b60e6c16487bf0f860f34175882d04720d1c16380f306d61334666826701d2028c067802300d901ce107868f02b2098406d80e50a5e09142f085bb0b6a16c4300833110220b2441680c1070613241a980c2808f083c02380d90b72042441c40478d1e03dc027820f01fa05641308093033e005403b812500f6011c408843309fa1e7c14580d301b6209c05282d301ea0e6403984fa81ef083c06e40e58d1e1f5c10780db1076027c06e40a58fae02f40cf82c90149024e03c82f6807f00fc04987d6807f0984375803f04621cbc3df87d7046e1da41078431074a2e2a049c0e5002a1bac01f872f0296068462e868f106601e43b4809310710396072819b0fad039611887bf0dd603840c780cb0d1e00fc39786eb046e1da441c804f06862a4c41382cf106d01f607780f10f7e20b407d833d00fa1eca071c769041e1baa070c20f0ed1037e0ab83570db1037609e8832818703041b3836509dd003607280c30019036e3ac80db0f961b54107815500aa037413685b70b0a1fc4213818881bb14d43f840db8daa068433f819b002a068c3f7833f0fe102d605a805500a6195205ac66b00a21aaa021c0b50c6e0a92014c2af00ba004e15781c90342))) (q (q (ReplayFast.packedGroup 5 0x1c40348003012a0102041c00f158901f603e805f0612006a011c00f0045020603f849a809b1bfc03f86f8807f00fc0408002807f1aec3d0803f0006013410a873c81030c2c01f4039884e00e203fc09f01b501de62e817880eb01d4213807680fb0c2c1838034807300ec03d401180720042001c039000501ee01c8768809300e4024407780720eda016c039005900c601c803080eb00e40e7407380720dba038c03906f101be01c829880db00e4062406b80721f72034c0390861019e01c87c880cb00e437b406380721e5a00dc0390035018601c884a80bf00e4426405d80721cd202dc039100d016601c86fc808700e4428402f8072010a00ac0390155001e00a8923000d005602a8053003a00bc4c88014800f1dac00381af019a00ca01cc1a3001e05e40238027804e0022014c03900aa005200ec05500a600a2004c00908762a52004ca9d05022a5400e8a9f00122a6c1598a96803b29dc02d80590039016e5298a9500ce002a02cc0c7150a0dcc00540578aba013e2c28188809b1084298835b009a185c3178130809b158c2ba809d024a275200cc50705ad004602980108013002400c4037806e014c359402180421ab2015cc5d03d1001e003802a8023001c0084021800e0082025c007017d012600380d6808f001c05a4045800e0162002c0070009010e00381a68083001c32a403f800e19ca01ec0070cc900e60038666806f001c32e4035800e1a52019c0070cd900be00386568053001c32d4025800e19ba00fc0070d31006e0038696802b001c32840138cf2001e00381a1004d001e0098007006a069400a8431028e01aa00ac1a1002a004e21d801f034a006c02584310025007e01a89428037317400380350c26006c1048312803706942188028801f00d402e400b955a009400d800b155e0fcc53c8c230c12171c0078c1118c6016c60b8aa0801f0004012800b001e079438c802507fa024200dc02507fa007c22f800f0016018c631801a803f117c012871907fa006e48d8180801f003c0eb802f17da0092007c0250016007c55081bf00b606a452a8aad154e2a845578c170b9215642e08c0104e221c453c80a101da161c1d3818b1256040407f8525011216a42d3800f0b2602640ca803d0035007e01c8aad07fa016c553803300162abc53c8a55003e0fcc01f845f006e2a8c1448aa505de066201fc061086e2abc1f98c230c06301c01f8289154900fe16682ef01022a8a01ccaad1552016c0058aaf14f22954083801f07e6051201ac43b0746029c0094015800e069400a402d882e022a012c43b005a120a003c1a5086210ec0128087000e00fc5ff8007009a) (ReplayFast.packedGroup 4 0x3c0058007077201a40168acd001a01342728004801b00b4001800f007e001c03f80690022003402c401180d2001c0078003002a0024110802d002201fc020801703361adc1a6804f0c1d005e006803e8027126c5674011807e01fc359800d891200160408ace8007005401f800700fe004400d803b0ed60014001800d008200dc0ac830b0912004a006c35b00a2083401240058036001c03f8611000a126c1cd800c802b001c0fa802a8027006400b4007800e004c01c819b002a004400d806f124600840288033007a113406f401b80a601540204011802201ea00ac069001e172c1dd40078026000c0358179008a001c020804904fa01942e5813e800f01a401c8179001e001c1ad83ba800f001c024805500dd004e2e5876b002600bc00a803b00d2003c00e83ba802b01f402f8063003601e4029815b011e03642fb8031077a15041be84f909a601841c0805b123e0172009c07d0026017c0cd8003002a06ba009c0270ed601f4034801303ea066c011876b0006083c03e829b02e200ec3b588850bea161402080530309009e0cd800300960b9a009c03b0ed6004c0cd8002802701f429c826d035e0ab42db8035103a16140298cb90109000e001874f00a600a2001c0270006004c185807100d2020a013c00f0e9e021c10a8026810f)) (q (ReplayFast.packedGroup 2 0x7d403b40018006003c00080088007003c003807f00d200fc00180050072004c00581d1038e29bc0638a8c800b0014001800f002a0024110800700fe1dac006804300ea007c185819b0f3201e402b8cac801b003c005803f048e08f4006803b00e6019c0ed806c801b01fc0078069159a139400940058006) (ReplayFast.packedGroup 0 0x2380070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16629 : (runProg 6 (evenMask 217) (s16629,get4 s16629 0) p16629).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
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
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h42 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s16629 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5811 u38 38),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1404,(R Z6635 u104 104),Z1404,Z1404⟩,(R u113 (R u82 Z2576 82) 113),Z3774⟩,⟨⟨(R u79 Z335 79),Z5995,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1712,(R (R Z6791 u85 85) u118 118),Z1712,Z1712⟩,(R u113 Z2955 113),(R Z4871 u38 38)⟩,⟨⟨Z682,Z6151,Z682,Z682⟩,⟨(R u36 Z2037 36),(R Z7072 u85 85),(R u36 Z2037 36),(R u36 Z2037 36)⟩,(R u63 Z3235 63),(R Z5059 u84 84)⟩,⟨⟨Z980,(R Z6486 u118 118),Z980,Z980⟩,⟨Z2352,(R Z7632 u118 118),Z2352,Z2352⟩,Z3465,(R (R Z5447 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5835 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6664,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R u36 Z2664 36),Z3854⟩,⟨⟨(R u1 Z423 1),Z6027,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u36 Z1821 36),(R Z6829 u94 94),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z3017 u106 106) u124 124),(R (R Z4922 u76 76) u84 84)⟩,⟨⟨(R u15 Z731 15),Z6260,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2131 u106 106),(R Z7116 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3257 127),Z5137⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),(R Z6522 u94 94),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2397 u106 106),Z7659,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3575,(R (R (R Z5570 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5858 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1512,(R Z6703 u118 118),Z1512,Z1512⟩,(R (R Z2777 u22 22) u38 38),(R (R Z4343 u42 42) u106 106)⟩,⟨⟨Z502,(R Z6064 u70 70),Z502,Z502⟩,⟨(R u36 Z1837 36),Z6853,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z3094,(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R u79 Z752 79),(R Z6314 u85 85),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2238,(R Z7168 u118 118),Z2238,Z2238⟩,(R u127 Z3294 127),(R Z5235 u84 84)⟩,⟨⟨Z1291,Z6560,Z1291,Z1291⟩,⟨Z2478,(R Z7734 u104 104),Z2478,Z2478⟩,Z3632,Z5698⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5956 u70 70),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1606,(R Z6730 u70 70),Z1606,Z1606⟩,Z2871,Z4757⟩,⟨⟨Z581,Z6106,Z581,Z581⟩,⟨Z1922,(R Z6970 u70 70),Z1922,Z1922⟩,Z3188,(R Z5031 u76 76)⟩,⟨⟨(R u79 Z787 79),(R Z6424 u104 104),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R Z7473 u85 85) u104 104),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,Z3397,(R Z5287 u84 84)⟩,⟨⟨Z1330,Z6592,Z1330,Z1330⟩,⟨(R u113 Z2530 113),(R Z7796 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3735,(R Z5750 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5816 u38 38) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1408,(R Z6643 u104 104),Z1408,Z1408⟩,(R u49 Z2598 49),Z3816⟩,⟨⟨Z357,(R Z6004 u104 104),Z357,Z357⟩,⟨(R Z1763 u106 106),Z6808,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2978,(R (R Z4876 u42 42) u106 106)⟩,⟨⟨Z691,Z6159,Z691,Z691⟩,⟨(R u36 Z2048 36),Z7097,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u63 Z3242 63),(R (R (R Z5066 u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R Z6495 u94 94),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7638 u94 94),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3521,(R (R Z5481 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1465,Z6676,Z1465,Z1465⟩,(R (R Z2694 u100 100) u124 124),Z3861⟩,⟨⟨(R u65 Z440 65),(R Z6032 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u36 Z1825 36),(R Z6835 u94 94),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u63 Z3024 63),(R (R (R Z4928 u38 38) u76 76) u84 84)⟩,⟨⟨(R u15 Z737 15),Z6282,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2191,(R Z7125 u94 94),Z2191,Z2191⟩,(R u127 Z3263 127),(R (R Z5172 u42 42) u106 106)⟩,⟨⟨Z1235,Z6534,Z1235,Z1235⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7673,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3595,(R Z5606 u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5865,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1521 u22 22),Z6708,(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u63 Z2811 63),(R (R Z4661 u42 42) u106 106)⟩,⟨⟨(R Z510 u106 106),(R Z6078 u70 70),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1885,(R Z6868 u104 104),Z1885,Z1885⟩,(R u63 Z3127 63),(R (R (R Z5005 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z757 79),(R Z6330 u85 85),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z2247 36),(R Z7380 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3317,(R Z5247 u84 84)⟩,⟨⟨Z1298,Z6566,Z1298,Z1298⟩,⟨Z2499,(R Z7749 u104 104),Z2499,Z2499⟩,Z3641,(R Z5705 u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5970 u85 85),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1629,Z6739,Z1629,Z1629⟩,(R (R Z2906 u104 104) u118 118),(R (R Z4775 u38 38) u84 84)⟩,⟨⟨Z589,Z6120,Z589,Z589⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6979 u70 70),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,Z3197,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6438,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2319,(R Z7587 u94 94),Z2319,Z2319⟩,Z3418,(R (R (R Z5295 u42 42) u84 84) u106 106)⟩,⟨⟨Z1364,(R Z6603 u104 104),Z1364,Z1364⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7832 u104 104) u118 118),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3745,(R (R (R Z5796 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5820 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1412,(R Z6650 u104 104),Z1412,Z1412⟩,(R u113 Z2623 113),Z3829⟩,⟨⟨(R u88 Z385 88),Z6012,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1809,Z6817,Z1809,Z1809⟩,(R Z2990 u42 42),Z4890⟩,⟨⟨Z710,Z6168,Z710,Z710⟩,⟨Z2095,(R Z7105 u118 118),Z2095,Z2095⟩,(R u127 Z3249 127),Z5090⟩,⟨⟨Z1141,(R Z6504 u94 94),Z1141,Z1141⟩,⟨Z2378,(R Z7645 u104 104),Z2378,Z2378⟩,Z3536,(R (R Z5491 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5846 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6683 u118 118),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R (R Z2698 u84 84) u100 100) u124 124),Z3866⟩,⟨⟨(R u65 Z452 65),(R (R Z6044 u70 70) u85 85),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u36 Z1829 36),Z6839,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u127 Z3057 127),(R (R (R Z4935 u76 76) u84 84) u124 124)⟩,⟨⟨(R u79 Z744 79),Z6292,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2218,(R Z7135 u118 118),Z2218,Z2218⟩,(R u63 Z3269 63),(R (R Z5177 u42 42) u106 106)⟩,⟨⟨Z1260,(R Z6543 u104 104),Z1260,Z1260⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7685 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3613,(R (R Z5633 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5872 u124 124),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6718 u70 70),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2826 63),(R Z4740 u76 76)⟩,⟨⟨(R u15 Z518 15),(R Z6090 u70 70),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1899,(R Z6883 u118 118),Z1899,Z1899⟩,(R u127 Z3152 127),(R (R Z5010 u76 76) u124 124)⟩,⟨⟨(R u15 Z762 15),(R Z6348 u85 85),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z2251 36),(R (R Z7427 u85 85) u104 104),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3372,(R Z5264 u84 84)⟩,⟨⟨Z1307,(R Z6574 u104 104),Z1307,Z1307⟩,⟨(R Z2504 u104 104),Z7760,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3666,(R (R Z5725 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R Z5985 u94 94),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6746 u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2927 49),(R (R Z4806 u42 42) u106 106)⟩,⟨⟨(R u15 Z622 15),Z6130,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2015,(R (R Z6999 u70 70) u118 118),Z2015,Z2015⟩,Z3209,(R Z5043 u76 76)⟩,⟨⟨Z917,(R Z6444 u118 118),Z917,Z917⟩,⟨Z2329,(R Z7595 u118 118),Z2329,Z2329⟩,Z3434,(R (R Z5308 u84 84) u124 124)⟩,⟨⟨Z1392,Z6616,Z1392,Z1392⟩,(R u49 Z2544 49),Z3758,(R (R (R (R Z5800 u38 38) u42 42) u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5829,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6655,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u113 Z2634 113),Z3842⟩,⟨⟨(R u1 Z408 1),Z6020,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1815 u100 100),Z6824,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3013 u124 124),(R Z4903 u124 124)⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z6248,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z2107 u42 42),Z7109,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3253 127),Z5115⟩,⟨⟨(R Z1181 u85 85),(R Z6512 u94 94),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2388,Z7651,Z2388,Z2388⟩,Z3559,(R Z5508 u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5850 u42 42) u106 106) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1504,Z6688,Z1504,Z1504⟩,(R u49 Z2719 49),Z3880⟩,⟨⟨Z480,(R Z6056 u70 70),Z480,Z480⟩,⟨(R u36 Z1833 36),(R Z6846 u118 118),(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z3085,(R Z4968 u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6306 u85 85) u94 94),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2230,Z7144,Z2230,Z2230⟩,(R u63 Z3273 63),(R (R (R Z5215 u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1286 u81 81),Z6551,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2454,(R (R Z7695 u94 94) u118 118),Z2454,Z2454⟩,Z3617,Z5662⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5931,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6724 u70 70) u104 104),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2846 127),(R Z4748 u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z6096 u70 70) u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1911,(R Z6893 u70 70),Z1911,Z1911⟩,(R u127 Z3164 127),(R (R (R Z5027 u38 38) u76 76) u124 124)⟩,⟨⟨(R u15 Z766 15),Z6412,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2261,(R Z7450 u85 85),Z2261,Z2261⟩,Z3380,(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106)⟩,⟨⟨(R u82 Z1323 82),Z6583,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u49 Z2524 49),(R Z7777 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3699,(R (R (R Z5736 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5990,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6782 u85 85) u94 94),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2943 113),(R Z4857 u124 124)⟩,⟨⟨(R u79 Z648 79),(R Z6143 u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z2025 u104 104),(R (R Z7034 u70 70) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3227 u94 94) u118 118),(R (R Z5052 u76 76) u124 124)⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z6460,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2345,Z7604,Z2345,Z2345⟩,Z3452,(R (R Z5424 u42 42) u106 106)⟩,⟨⟨Z1400,Z6627,Z1400,Z1400⟩,(R u113 Z2569 113),Z3762,(R (R Z5805 u38 38) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5812 u38 38) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1405,(R Z6636 u104 104),Z1405,Z1405⟩,(R u113 (R u82 Z2577 82) 113),Z3810⟩,⟨⟨(R u79 Z344 79),Z5996,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z6792 u85 85),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R u113 Z2958 113),(R Z4872 u38 38)⟩,⟨⟨Z688,Z6152,Z688,Z688⟩,⟨Z2038,(R (R Z7080 u85 85) u118 118),Z2038,Z2038⟩,(R u63 Z3237 63),(R Z5060 u84 84)⟩,⟨⟨Z990,(R Z6488 u118 118),Z990,Z990⟩,⟨Z2358,(R Z7633 u94 94),Z2358,Z2358⟩,Z3467,Z5453⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5838 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,(R Z6668 u118 118),Z1447,Z1447⟩,Z2665,Z3858⟩,⟨⟨(R u1 Z426 1),Z6028,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1822 36),(R Z6830 u94 94),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z3018,(R (R Z4923 u76 76) u84 84)⟩,⟨⟨(R u15 Z734 15),Z6264,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z2133 u106 106),(R Z7118 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3258 127),Z5147⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),(R Z6524 u94 94),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2399 u106 106),(R Z7668 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3579,Z5577⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5859,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1513,(R Z6704 u118 118),Z1513,Z1513⟩,(R (R Z2778 u22 22) u38 38),(R (R (R Z4593 u38 38) u42 42) u106 106)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6068 u70 70),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u36 Z1838 36),(R Z6864 u104 104),(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z3095,(R Z4990 u76 76)⟩,⟨⟨(R u79 Z753 79),(R Z6320 u85 85),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2240,(R Z7170 u118 118),Z2240,Z2240⟩,(R u127 Z3298 127),(R Z5236 u84 84)⟩,⟨⟨Z1292,(R Z6562 u118 118),Z1292,Z1292⟩,⟨Z2479,Z7736,Z2479,Z2479⟩,Z3635,Z5699⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5958,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1618,Z6735,Z1618,Z1618⟩,(R Z2881 u24 24),Z4767⟩,⟨⟨Z586,(R Z6110 u85 85),Z586,Z586⟩,⟨Z1923,(R Z6972 u70 70),Z1923,Z1923⟩,Z3194,(R Z5033 u76 76)⟩,⟨⟨(R u79 Z788 79),Z6428,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R Z7488 u85 85) u118 118),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,Z3399,(R (R (R Z5292 u42 42) u84 84) u106 106)⟩,⟨⟨(R u82 Z1334 82),(R Z6596 u118 118),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u113 Z2531 113),(R Z7824 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3737,(R (R (R Z5789 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5817 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1409,(R Z6644 u104 104),Z1409,Z1409⟩,(R u49 Z2607 49),Z3817⟩,⟨⟨Z366,Z6006,Z366,Z366⟩,⟨Z1765,(R Z6811 u104 104),Z1765,Z1765⟩,(R Z2986 u42 42),(R (R Z4884 u42 42) u106 106)⟩,⟨⟨Z694,Z6160,Z694,Z694⟩,⟨(R u36 Z2049 36),Z7099,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R u63 Z3244 63),(R Z5070 u84 84)⟩,⟨⟨(R Z1046 u22 22),(R Z6496 u94 94),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z7640 u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3522,(R (R Z5488 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5843 u42 42) u106 106),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1470,Z6679,Z1470,Z1470⟩,(R (R Z2695 u84 84) u124 124),Z3862⟩,⟨⟨(R u65 Z441 65),(R Z6038 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u36 Z1826 36),(R Z6836 u94 94),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u63 Z3025 63),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106)⟩,⟨⟨(R u15 Z741 15),(R Z6286 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2205,(R (R Z7126 u94 94) u118 118),Z2205,Z2205⟩,(R u63 Z3265 63),(R (R Z5173 u42 42) u106 106)⟩,⟨⟨Z1256,Z6535,Z1256,Z1256⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7679,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3596,Z5607⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5866 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1522 u22 22),(R Z6711 u118 118),(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u63 Z2814 63),(R (R Z4663 u42 42) u106 106)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6080 u70 70),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1892 u38 38),Z6875,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3128 63),(R Z5007 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z6336 u85 85),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2248,(R Z7413 u85 85),Z2248,Z2248⟩,Z3321,(R Z5257 u84 84)⟩,⟨⟨Z1300,Z6567,Z1300,Z1300⟩,⟨(R Z2501 u104 104),(R Z7751 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3656,(R (R (R Z5718 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z5978,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R Z1630 u24 24),(R Z6741 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2912,(R (R (R Z4777 u42 42) u84 84) u106 106)⟩,⟨⟨Z590,Z6122,Z590,Z590⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R Z6982 u70 70) u94 94),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3199,(R (R (R Z5039 u42 42) u76 76) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6439,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2321,Z7588,Z2321,Z2321⟩,Z3420,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124)⟩,⟨⟨Z1366,(R Z6604 u104 104),Z1366,Z1366⟩,⟨Z2541,(R Z7852 u118 118),Z2541,Z2541⟩,Z3746,(R (R (R Z5797 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5821 u42 42) u106 106) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1413,(R Z6651 u104 104),Z1413,Z1413⟩,(R u113 Z2624 113),Z3830⟩,⟨⟨(R u88 Z396 88),Z6016,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1812 u100 100),(R Z6818 u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2998,Z4894⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6234 u85 85),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2096,Z7106,Z2096,Z2096⟩,(R u127 Z3250 127),(R (R Z5095 u42 42) u106 106)⟩,⟨⟨Z1142,(R (R Z6506 u94 94) u104 104),Z1142,Z1142⟩,⟨Z2382,Z7647,Z2382,Z2382⟩,Z3540,(R (R (R Z5492 u42 42) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z5847 u42 42) u106 106),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1496 u94 94),(R Z6684 u118 118),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R (R Z2699 u84 84) u100 100) u124 124),Z3868⟩,⟨⟨Z459,(R Z6050 u70 70),Z459,Z459⟩,⟨(R u36 Z1830 36),(R Z6841 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u127 Z3061 127),(R (R Z4936 u76 76) u84 84)⟩,⟨⟨(R u79 Z745 79),(R Z6298 u85 85),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2219,Z7136,Z2219,Z2219⟩,(R u63 Z3270 63),Z5183⟩,⟨⟨Z1262,(R Z6544 u104 104),Z1262,Z1262⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7688 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3614,(R (R Z5635 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5875,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6719 u70 70),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2834 127),(R (R Z4742 u38 38) u76 76)⟩,⟨⟨(R u15 Z519 15),(R Z6091 u70 70),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1900,(R (R Z6886 u70 70) u85 85),Z1900,Z1900⟩,(R u127 Z3153 127),(R Z5011 u76 76)⟩,⟨⟨(R u15 Z763 15),Z6402,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2252,(R Z7429 u85 85),Z2252,Z2252⟩,Z3375,(R Z5265 u84 84)⟩,⟨⟨(R u82 Z1316 82),(R Z6575 u104 104),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2505 u104 104),(R Z7766 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3690,Z5729⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5986 u94 94),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6747,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2930 49),(R (R Z4819 u42 42) u106 106)⟩,⟨⟨(R u15 Z634 15),Z6132,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2016,(R Z7000 u70 70),Z2016,Z2016⟩,Z3215,(R Z5044 u76 76)⟩,⟨⟨Z922,Z6446,Z922,Z922⟩,⟨Z2330,Z7596,Z2330,Z2330⟩,Z3437,(R (R Z5310 u84 84) u124 124)⟩,⟨⟨Z1393,Z6619,Z1393,Z1393⟩,(R u49 Z2546 49),Z3759,(R (R (R Z5801 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5830 u124 124),Z35,Z35⟩,⟨(R (R Z1442 u84 84) u124 124),Z6656,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u113 Z2636 113),Z3845⟩,⟨⟨(R u1 Z414 1),(R Z6022 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1817,Z6826,Z1817,Z1817⟩,(R (R Z3014 u106 106) u124 124),(R Z4908 u76 76)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6250 u94 94),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z2109,(R Z7111 u104 104),Z2109,Z2109⟩,(R u127 Z3254 127),Z5116⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),(R Z6514 u94 94),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2389,(R Z7653 u104 104),Z2389,Z2389⟩,Z3560,Z5509⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5851 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1506,Z6692,Z1506,Z1506⟩,(R (R Z2750 u85 85) u118 118),Z3881⟩,⟨⟨(R Z483 u42 42),(R (R Z6058 u70 70) u94 94),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u36 Z1834 36),Z6847,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z3086,(R (R (R Z4972 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z749 79),(R (R Z6308 u85 85) u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2235,(R Z7150 u118 118),Z2235,Z2235⟩,(R u63 Z3274 63),(R Z5224 u84 84)⟩,⟨⟨(R Z1287 u81 81),Z6552,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2465,(R Z7696 u94 94),Z2465,Z2465⟩,Z3618,(R (R Z5680 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5942,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6727 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2849 127),(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R u79 Z557 79),(R Z6098 u70 70),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1912,(R (R Z6899 u70 70) u118 118),Z1912,Z1912⟩,(R u127 Z3166 127),(R (R Z5028 u38 38) u76 76)⟩,⟨⟨(R u15 Z767 15),Z6414,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z2262 36),(R (R Z7451 u85 85) u118 118),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3392,(R (R Z5282 u38 38) u84 84)⟩,⟨⟨Z1324,Z6584,Z1324,Z1324⟩,⟨(R u113 Z2525 113),(R Z7779 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3701,Z5743⟩⟩,⟨⟨⟨(R u15 Z309 15),Z5991,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6783 u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2946 113),Z4858⟩,⟨⟨(R u79 Z660 79),(R Z6144 u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z2027 u104 104),(R (R Z7036 u70 70) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3228 u94 94) u118 118),(R (R Z5054 u76 76) u124 124)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6466 u104 104),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2347,(R Z7615 u104 104),Z2347,Z2347⟩,Z3454,Z5431⟩,⟨⟨Z1401,Z6628,Z1401,Z1401⟩,(R u113 Z2570 113),Z3763,(R Z5807 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5813 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1406,(R Z6639 u104 104),Z1406,Z1406⟩,Z2594,Z3813⟩,⟨⟨(R u79 Z346 79),Z6000,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6806,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,Z2961,(R Z4873 u38 38)⟩,⟨⟨Z689,Z6156,Z689,Z689⟩,⟨Z2039,Z7095,Z2039,Z2039⟩,(R u63 Z3239 63),(R Z5061 u84 84)⟩,⟨⟨(R (R Z993 u18 18) u24 24),Z6492,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2364,(R Z7634 u94 94),Z2364,Z2364⟩,Z3510,(R (R Z5457 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5839 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1452,Z6671,Z1452,Z1452⟩,(R u36 Z2666 36),Z3859⟩,⟨⟨(R u65 Z434 65),(R Z6030 u70 70),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u36 Z1823 36),(R Z6831 u94 94),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u63 Z3019 63),(R (R Z4924 u76 76) u84 84)⟩,⟨⟨(R u15 Z735 15),(R Z6268 u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z2134 u106 106),(R Z7119 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3260 127),(R (R (R Z5158 u38 38) u42 42) u106 106)⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),(R (R Z6528 u94 94) u118 118),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2400 u106 106),(R Z7670 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3589,Z5587⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5863,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1516,Z6706,Z1516,Z1516⟩,(R (R Z2779 u22 22) u38 38),(R (R (R Z4596 u38 38) u42 42) u106 106)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z6075 u70 70) u104 104),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u36 Z1843 36),(R Z6866 u104 104),(R u36 Z1843 36),(R u36 Z1843 36)⟩,Z3096,(R Z4991 u76 76)⟩,⟨⟨(R u79 Z754 79),(R (R Z6323 u85 85) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2241,Z7171,Z2241,Z2241⟩,(R u127 Z3299 127),(R (R Z5245 u84 84) u124 124)⟩,⟨⟨Z1294,(R Z6563 u118 118),Z1294,Z1294⟩,⟨Z2492,Z7738,Z2492,Z2492⟩,Z3637,Z5701⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5960,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1619,Z6736,Z1619,Z1619⟩,(R Z2884 u24 24),(R Z4769 u84 84)⟩,⟨⟨Z587,(R Z6112 u85 85),Z587,Z587⟩,⟨Z1955,(R Z6973 u70 70),Z1955,Z1955⟩,Z3195,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z793 79),Z6430,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2300,Z7573,Z2300,Z2300⟩,Z3412,(R (R (R Z5293 u42 42) u84 84) u106 106)⟩,⟨⟨(R Z1337 u94 94),Z6599,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z7830 u104 104) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3739,(R Z5791 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5818 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1410,(R (R Z6647 u104 104) u118 118),Z1410,Z1410⟩,(R u113 Z2621 113),Z3823⟩,⟨⟨(R Z374 u24 24),Z6008,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1783,Z6815,Z1783,Z1783⟩,Z2987,(R (R Z4885 u42 42) u106 106)⟩,⟨⟨Z695,(R Z6164 u118 118),Z695,Z695⟩,⟨Z2050,(R Z7100 u104 104),Z2050,Z2050⟩,(R u63 Z3247 63),(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z6498 u94 94),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2376,(R (R Z7641 u94 94) u118 118),Z2376,Z2376⟩,Z3524,(R (R Z5489 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5844 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1471,Z6680,Z1471,Z1471⟩,(R (R Z2696 u84 84) u100 100),Z3863⟩,⟨⟨(R u65 Z447 65),(R Z6040 u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u36 Z1827 36),(R (R Z6837 u94 94) u118 118),(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u63 Z3036 63),(R (R Z4933 u76 76) u84 84)⟩,⟨⟨(R u79 Z742 79),(R Z6288 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2214,Z7129,Z2214,Z2214⟩,(R u63 Z3267 63),(R (R Z5174 u42 42) u106 106)⟩,⟨⟨Z1257,Z6536,Z1257,Z1257⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7680 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3598,(R Z5621 u38 38)⟩⟩,⟨⟨⟨Z141,(R Z5869 u124 124),Z141,Z141⟩,⟨(R Z1525 u22 22),(R Z6712 u118 118),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u63 Z2815 63),(R Z4733 u76 76)⟩,⟨⟨Z512,(R Z6082 u70 70),Z512,Z512⟩,⟨(R Z1894 u38 38),(R Z6881 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3140 63),(R Z5008 u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z6338 u85 85),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2249,(R Z7422 u85 85),Z2249,Z2249⟩,Z3324,(R (R Z5259 u38 38) u84 84)⟩,⟨⟨Z1301,Z6568,Z1301,Z1301⟩,⟨(R Z2502 u104 104),(R (R Z7752 u104 104) u118 118),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3661,(R Z5721 u38 38)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5980,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1631 u24 24),Z6744,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u49 Z2920 49),(R Z4780 u84 84)⟩,⟨⟨Z591,Z6124,Z591,Z591⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R Z6994 u70 70) u104 104),(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,Z3200,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6440,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2326,(R Z7590 u104 104),Z2326,Z2326⟩,Z3432,(R (R (R Z5297 u42 42) u84 84) u106 106)⟩,⟨⟨Z1389,Z6608,Z1389,Z1389⟩,(R u49 Z2542 49),Z3747,(R (R (R Z5798 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5822 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1414,(R Z6652 u104 104),Z1414,Z1414⟩,(R u113 Z2632 113),Z3831⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6018,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1813 u100 100),Z6819,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3009,(R Z4899 u124 124)⟩,⟨⟨(R Z719 u70 70),Z6242,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z2104 u42 42),(R Z7107 u94 94),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3251 127),Z5101⟩,⟨⟨(R Z1154 u24 24),(R (R Z6507 u94 94) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2383,Z7649,Z2383,Z2383⟩,Z3553,(R (R Z5493 u42 42) u106 106)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5848 u42 42) u106 106) u124 124),Z88,Z88⟩,⟨(R (R Z1497 u85 85) u94 94),Z6686,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,(R u49 Z2706 49),Z3874⟩,⟨⟨Z470,(R Z6052 u70 70),Z470,Z470⟩,⟨(R u36 Z1831 36),Z6843,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u127 Z3062 127),(R (R (R Z4959 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z746 79),(R Z6300 u85 85),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2224,(R Z7138 u104 104),Z2224,Z2224⟩,(R u63 Z3271 63),(R Z5190 u124 124)⟩,⟨⟨(R Z1282 u81 81),Z6546,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7690 u94 94) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3615,Z5643⟩⟩,⟨⟨⟨(R u36 Z161 36),Z5883,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6720 u70 70) u94 94),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2837 127),(R (R (R Z4744 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z530 15),(R Z6092 u70 70),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1901,(R Z6888 u70 70),Z1901,Z1901⟩,(R u127 Z3154 127),(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z764 15),(R Z6408 u94 94),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u36 Z2259 36),(R Z7431 u85 85),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3376,(R (R Z5266 u84 84) u124 124)⟩,⟨⟨Z1318,(R Z6576 u104 104),Z1318,Z1318⟩,⟨(R u49 Z2510 49),Z7767,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3692,(R (R Z5733 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5987 u94 94),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6772 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2932 49),Z4838⟩,⟨⟨(R u79 Z646 79),Z6136,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2019,(R (R Z7019 u70 70) u104 104),Z2019,Z2019⟩,(R Z3224 u118 118),(R (R Z5045 u76 76) u124 124)⟩,⟨⟨Z936,Z6448,Z936,Z936⟩,⟨Z2338,(R Z7598 u104 104),Z2338,Z2338⟩,Z3439,(R Z5311 u84 84)⟩,⟨⟨Z1394,Z6620,Z1394,Z1394⟩,(R u49 Z2547 49),Z3760,(R Z5802 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5833 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6660,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,Z2645,Z3847⟩,⟨⟨(R u1 Z415 1),(R Z6024 u118 118),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1819 36),(R Z6827 u118 118),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R Z3015 u106 106) u124 124),(R Z4913 u76 76)⟩,⟨⟨(R u15 Z727 15),Z6254,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2121,Z7113,Z2121,Z2121⟩,(R u127 Z3255 127),Z5126⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),(R Z6516 u94 94),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2390,Z7655,Z2390,Z2390⟩,Z3561,Z5510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5854,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1507,(R Z6696 u118 118),Z1507,Z1507⟩,(R Z2775 u22 22),Z3885⟩,⟨⟨(R Z484 u42 42),(R (R Z6060 u70 70) u94 94),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u36 Z1835 36),(R Z6849 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z3091,(R Z4979 u76 76)⟩,⟨⟨(R u79 Z750 79),(R Z6310 u85 85),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2236,(R (R Z7156 u104 104) u118 118),Z2236,Z2236⟩,(R u127 Z3292 127),(R (R (R Z5228 u42 42) u84 84) u106 106)⟩,⟨⟨Z1288,Z6556,Z1288,Z1288⟩,⟨Z2476,(R (R Z7698 u94 94) u104 104),Z2476,Z2476⟩,Z3619,(R (R Z5688 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z5943,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6728 u70 70),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2852 127),(R Z4750 u76 76)⟩,⟨⟨Z569,(R Z6099 u70 70),Z569,Z569⟩,⟨Z1918,(R (R Z6936 u70 70) u85 85),Z1918,Z1918⟩,Z3175,(R (R (R Z5029 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z768 15),Z6416,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7452 u85 85),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3394,(R (R (R Z5283 u38 38) u84 84) u124 124)⟩,⟨⟨(R u82 Z1328 82),Z6588,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u113 Z2526 113),(R (R Z7780 u104 104) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3703,Z5747⟩⟩,⟨⟨⟨(R u15 Z317 15),Z5992,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6786 u85 85) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2947 113),(R Z4868 u38 38)⟩,⟨⟨Z671,Z6148,Z671,Z671⟩,⟨(R Z2028 u104 104),(R Z7070 u85 85),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R (R Z3229 u94 94) u118 118),(R Z5055 u76 76)⟩,⟨⟨Z978,Z6474,Z978,Z978⟩,⟨Z2348,(R Z7617 u104 104),Z2348,Z2348⟩,Z3456,(R (R Z5436 u42 42) u106 106)⟩,⟨⟨Z1402,(R Z6631 u104 104),Z1402,Z1402⟩,(R u113 (R u82 Z2571 82) 113),Z3764,(R Z5808 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5814 u38 38) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1407,(R Z6640 u104 104),Z1407,Z1407⟩,(R u49 Z2597 49),Z3814⟩,⟨⟨Z353,(R Z6002 u104 104),Z353,Z353⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z6807 u94 94),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2965,(R Z4875 u38 38)⟩,⟨⟨Z690,Z6158,Z690,Z690⟩,⟨(R u36 Z2047 36),(R Z7096 u94 94),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3241 63),(R Z5062 u84 84)⟩,⟨⟨(R Z995 u24 24),(R Z6494 u94 94),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7636 u94 94) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3517,(R (R (R Z5474 u38 38) u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5840 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1464,Z6672,Z1464,Z1464⟩,(R u36 Z2667 36),Z3860⟩,⟨⟨(R u65 Z437 65),(R Z6031 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u36 Z1824 36),(R (R Z6832 u94 94) u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u63 Z3023 63),(R (R Z4926 u76 76) u84 84)⟩,⟨⟨(R u15 Z736 15),Z6276,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2135,(R (R Z7121 u94 94) u104 104),Z2135,Z2135⟩,(R u127 Z3261 127),(R (R Z5165 u42 42) u106 106)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z6532 u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2401,(R (R Z7671 u104 104) u118 118),Z2401,Z2401⟩,Z3594,Z5597⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5864 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1519,Z6707,Z1519,Z1519⟩,(R u63 Z2808 63),(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6076 u70 70) u104 104),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1871,(R (R Z6867 u104 104) u118 118),Z1871,Z1871⟩,Z3097,(R (R Z5003 u38 38) u76 76)⟩,⟨⟨(R u79 Z755 79),(R (R Z6324 u85 85) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2242,(R Z7336 u104 104),Z2242,Z2242⟩,(R u127 Z3300 127),(R Z5246 u84 84)⟩,⟨⟨Z1295,(R Z6564 u118 118),Z1295,Z1295⟩,⟨Z2493,(R Z7739 u118 118),Z2493,Z2493⟩,Z3639,Z5704⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5968,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1627 u24 24),(R Z6737 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u88 Z2903 88),(R Z4773 u84 84)⟩,⟨⟨Z588,Z6118,Z588,Z588⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6977 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,Z3196,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩,⟨⟨(R u79 Z794 79),Z6431,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2318,(R Z7578 u94 94),Z2318,Z2318⟩,Z3417,(R (R (R Z5294 u42 42) u84 84) u106 106)⟩,⟨⟨Z1343,Z6600,Z1343,Z1343⟩,⟨(R u113 Z2537 113),(R Z7831 u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3741,(R Z5792 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5819 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1411,(R (R Z6648 u104 104) u118 118),Z1411,Z1411⟩,(R u113 Z2622 113),Z3828⟩,⟨⟨(R Z378 u24 24),Z6011,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1808,(R Z6816 u118 118),Z1808,Z1808⟩,(R Z2989 u42 42),(R (R Z4886 u42 42) u106 106)⟩,⟨⟨Z704,Z6167,Z704,Z704⟩,⟨(R Z2054 u38 38),Z7103,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 Z3248 127),(R Z5072 u84 84)⟩,⟨⟨Z1129,(R Z6500 u94 94),Z1129,Z1129⟩,⟨Z2377,Z7643,Z2377,Z2377⟩,Z3525,(R (R Z5490 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z5845 u42 42) u106 106) u124 124),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z6682 u118 118),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,(R (R (R Z2697 u84 84) u100 100) u124 124),Z3864⟩,⟨⟨(R u65 Z450 65),(R (R Z6042 u70 70) u85 85),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1828 36),(R Z6838 u94 94),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3056 127),(R (R Z4934 u76 76) u84 84)⟩,⟨⟨(R u79 Z743 79),Z6290,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2217,(R Z7130 u104 104),Z2217,Z2217⟩,(R u63 Z3268 63),(R (R Z5175 u42 42) u106 106)⟩,⟨⟨Z1259,Z6540,Z1259,Z1259⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7681,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3602,(R Z5624 u38 38)⟩⟩,⟨⟨⟨Z158,Z5870,Z158,Z158⟩,⟨Z1553,(R Z6713 u70 70),Z1553,Z1553⟩,(R u63 Z2824 63),(R (R Z4734 u76 76) u84 84)⟩,⟨⟨(R u15 Z517 15),(R Z6084 u70 70),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1896 u38 38),Z6882,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z3151 127),(R Z5009 u76 76)⟩,⟨⟨(R u15 Z761 15),(R Z6346 u85 85),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z2250 36),(R Z7424 u85 85),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3327,(R (R (R Z5261 u42 42) u84 84) u106 106)⟩,⟨⟨Z1304,Z6572,Z1304,Z1304⟩,⟨Z2503,(R Z7753 u104 104),Z2503,Z2503⟩,Z3665,(R (R Z5723 u38 38) u124 124)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z5982,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1655 u94 94),Z6745,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u49 Z2921 49),(R Z4783 u84 84)⟩,⟨⟨(R u15 Z621 15),(R Z6128 u94 94),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1978,(R Z6998 u70 70),Z1978,Z1978⟩,Z3201,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z6442 u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z2327,Z7594,Z2327,Z2327⟩,Z3433,(R Z5303 u84 84)⟩,⟨⟨Z1390,Z6612,Z1390,Z1390⟩,(R u49 Z2543 49),Z3756,(R (R (R Z5799 u38 38) u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1421,Z6654,Z1421,Z1421⟩,(R u113 Z2633 113),Z3832⟩,⟨⟨Z406,Z6019,Z406,Z406⟩,⟨(R Z1814 u100 100),(R Z6822 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z3012 u106 106) u124 124),(R Z4901 u124 124)⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z6246,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z2105 u42 42),Z7108,(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3252 127),Z5103⟩,⟨⟨(R u88 Z1162 88),(R (R Z6508 u94 94) u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2384,(R Z7650 u118 118),Z2384,Z2384⟩,Z3557,(R Z5506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5849 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1503,Z6687,Z1503,Z1503⟩,(R u49 Z2707 49),Z3875⟩,⟨⟨Z471,(R Z6054 u70 70),Z471,Z471⟩,⟨(R u36 Z1832 36),Z6845,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z3063 127),(R Z4965 u76 76)⟩,⟨⟨(R u79 Z747 79),(R Z6302 u85 85),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2229,(R Z7143 u118 118),Z2229,Z2229⟩,(R u63 Z3272 63),(R Z5210 u84 84)⟩,⟨⟨(R Z1283 u81 81),Z6548,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7694 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3616,(R Z5652 u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z5915,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6721 u70 70),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2840 127),(R Z4747 u76 76)⟩,⟨⟨(R u79 Z551 79),(R (R Z6094 u70 70) u118 118),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1905,(R Z6889 u70 70),Z1905,Z1905⟩,(R u127 Z3162 127),(R (R Z5025 u38 38) u76 76)⟩,⟨⟨(R u15 Z765 15),Z6410,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z2260 36),(R (R Z7446 u85 85) u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3378,(R Z5267 u84 84)⟩,⟨⟨(R u82 Z1322 82),Z6579,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u49 Z2518 49),(R Z7768 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3697,(R (R Z5735 u42 42) u106 106)⟩⟩,⟨⟨⟨Z300,(R Z5988 u94 94),Z300,Z300⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6781 u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2940 113),Z4848⟩,⟨⟨(R u79 Z647 79),Z6140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2024 u104 104),(R (R Z7021 u70 70) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3225 u94 94) u118 118),(R Z5051 u76 76)⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z6454,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2344,(R Z7603 u118 118),Z2344,Z2344⟩,Z3451,(R (R Z5312 u84 84) u124 124)⟩,⟨⟨Z1399,(R Z6624 u118 118),Z1399,Z1399⟩,(R u49 Z2549 49),Z3761,(R Z5803 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5834,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6663,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,Z2647,Z3848⟩,⟨⟨(R u1 Z420 1),Z6026,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u36 Z1820 36),Z6828,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R Z3016 u106 106),(R (R (R Z4914 u42 42) u76 76) u106 106)⟩,⟨⟨(R u15 Z730 15),Z6256,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2130 u106 106),Z7115,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3256 127),Z5127⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),(R Z6520 u94 94),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2394,Z7657,Z2394,Z2394⟩,Z3572,(R (R Z5569 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5857,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1510,(R Z6702 u118 118),Z1510,Z1510⟩,(R (R Z2776 u22 22) u38 38),(R (R Z4341 u42 42) u106 106)⟩,⟨⟨Z491,(R Z6062 u70 70),Z491,Z491⟩,⟨(R u36 Z1836 36),Z6851,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z3093,(R Z4980 u76 76)⟩,⟨⟨(R u79 Z751 79),(R Z6312 u85 85),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2237,(R Z7157 u104 104),Z2237,Z2237⟩,(R u127 Z3293 127),(R Z5234 u84 84)⟩,⟨⟨Z1289,Z6559,Z1289,Z1289⟩,⟨Z2477,(R (R Z7715 u94 94) u104 104),Z2477,Z2477⟩,Z3620,(R (R Z5690 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z5951,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6729 u70 70) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2859,Z4756⟩,⟨⟨Z579,(R Z6100 u70 70),Z579,Z579⟩,⟨Z1919,(R Z6961 u70 70),Z1919,Z1919⟩,Z3177,(R Z5030 u76 76)⟩,⟨⟨(R u79 Z786 79),(R Z6423 u104 104),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R Z7471 u85 85) u104 104),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,Z3395,(R (R (R Z5285 u42 42) u84 84) u106 106)⟩,⟨⟨(R u82 Z1329 82),Z6591,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u113 Z2527 113),Z7788,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3716,(R Z5748 u124 124)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5994,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6790 u85 85),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2952 113),(R (R (R Z4869 u38 38) u42 42) u106 106)⟩,⟨⟨Z676,Z6150,Z676,Z676⟩,⟨(R u36 Z2035 36),(R (R Z7071 u85 85) u94 94),(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R u63 Z3233 63),(R (R Z5056 u76 76) u124 124)⟩,⟨⟨Z979,Z6476,Z979,Z979⟩,⟨Z2351,Z7631,Z2351,Z2351⟩,Z3460,Z5443⟩,⟨⟨Z1403,(R Z6632 u104 104),Z1403,Z1403⟩,(R u113 Z2575 113),Z3765,(R (R Z5809 u38 38) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16629 ok16629)
