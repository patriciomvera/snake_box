import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 8265006119719660945432) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953868503918762827842) (lf 1117009263874179148) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 15906676901) (lf 111062083518506) (lf 15906676901) (lf 15906676901))) (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005338443943) (lf 9150593952646429409308) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 103363220307976) (lf 44535388921925) (lf 44535388921925)) (node (lf 15973843152) (lf 120958225186866) (lf 15973843152) (lf 15973843152))) (node (node (lf 44531361882121) (lf 16644595832) (lf 44531361882121) (lf 44531361882121)) (node (lf 12550824083) (lf 138550143057966) (lf 12550824083) (lf 12550824083)) (node (lf 120410819158163) (lf 93467883945996) (lf 120410819158163) (lf 120410819158163)) (lf 8389501021)) (node (node (lf 7896026202252887867526) (lf 927851479636181008) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416524441) (lf 8265006136212335362102) (lf 12416524441) (lf 12416524441)) (node (lf 51133398294605) (lf 8707773011286746021908) (lf 51133398294605) (lf 51133398294605)) (lf 3490065))) (node (node (node (lf 1204363) (lf 3293515) (lf 1204363) (lf 1204363)) (node (lf 1319063) (lf 9298275989428408090648) (lf 1319063) (lf 1319063)) (node (lf 56630687883271) (lf 9298167936022699835476) (lf 56630687883271) (lf 56630687883271)) (node (lf 8121016361) (lf 107764488110136) (lf 8121016361) (lf 8121016361))) (node (node (lf 900812294652502150) (lf 3383707) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 31338833158153) (lf 7600842277067709333544) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468997) (lf 7453331357280361742344) (lf 59929625468997) (lf 59929625468997)) (node (lf 1675407239156744276) (lf 8117504242315940200504) (lf 1675407239156744276) (lf 1675407239156744276))) (node (node (lf 12013707411) (lf 864774695634010128) (lf 12013707411) (lf 12013707411)) (node (lf 103366442500244) (lf 12885524544) (lf 103366442500244) (lf 103366442500244)) (node (lf 5704818709) (lf 101164465455116) (lf 5704818709) (lf 5704818709)) (lf 1056879)) (node (node (lf 101715631349897) (lf 963886874261880848) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104750433446281242) (lf 9298059835337991585850) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890978005) (lf 108862657576996) (lf 123709890978005) (lf 123709890978005)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 10805813401) (lf 116558702215196) (lf 10805813401) (lf 10805813401)) (node (lf 1646665) (lf 8117197971152999383048) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 111063828348996) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624369291) (lf 123156241842192) (lf 13624369291) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 9150449844055423057960) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 8707754990291166740488) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 8117504248913009967172) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 927833887449874448) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 13825065036) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 8117504218126684389388) (lf 118211661586583) (lf 118211661586583)) (lf 8658034753)) (node (node (lf 14698111123) (lf 7084306412609045069848) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 8265069192104676802624) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 8117414159328276348964) (lf 1843297) (lf 1843297)) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3539297) (lf 4765048839) (lf 4765048839)) (node (lf 1351717) (lf 7822320292945868685340) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 7305649318299359805448) (lf 114362699792520) (lf 114362699792520)) (node (lf 7449927727) (lf 120960238452816) (lf 7449927727) (lf 7449927727))) (node (node (lf 10470137988) (lf 11678277678) (lf 10470137988) (lf 10470137988)) (node (lf 1360112928808026126) (lf 9150539916047970631720) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 53331750363153) (lf 6936642381429482881036) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389615675) (lf 129757136912476) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 16643981328) (lf 1677910023) (lf 1677910023)) (node (lf 66524816023593) (lf 138553095848026) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 7674647256766074994708) (lf 121510733439131) (lf 121510733439131)) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 136349643374616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441222253865271328) (lf 8043735289215570313288) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 1892581) (lf 101166210285606) (lf 1892581) (lf 1892581)) (lf 3424567)))) (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 8117414157133615939732) (lf 7600959361861928157208) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377215173) (lf 1117015860944044108) (lf 125908377215173) (lf 125908377215173)) (node (lf 909415) (lf 97867943788586) (lf 909415) (lf 909415))) (node (node (lf 79791760605864921497911300) (lf 3309941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360903) (lf 100066832859176) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 1114120) (lf 51132458688581) (lf 51132458688581)) (node (lf 1990771) (lf 7453367412465659838520) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728588) (lf 864793393975787578) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685090995) (lf 116560447045686) (lf 12685090995) (lf 12685090995)) (node (lf 8929188018558074372242) (lf 107761535320076) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 114852675792889672121417788)) (node (node (lf 31337759285257) (lf 1117002666804314128) (lf 31337759285257) (lf 31337759285257)) (node (lf 136902151184553) (lf 7822320307239519846454) (lf 136902151184553) (lf 136902151184553)) (node (lf 51133398229021) (lf 115458653700116) (lf 51133398229021) (lf 51133398229021)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 1237135) (lf 7379454319987958022172) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 9298276029010826690656) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843396739112) (lf 1507384) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 2885787659) (lf 3506559) (lf 2885787659) (lf 2885787659)) (node (lf 10920724715757726105608) (lf 8264961092519480180776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 100344827939109294114947084) (lf 8117414143935113560072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 8707746011679214305340) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 1116976278524854288) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 119859653066816) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 103363488743436) (lf 121510330671253) (lf 121510330671253)) (lf 2105595)) (node (node (lf 828746454143238280) (lf 1135026961187029008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138001394393259) (lf 7600959383852160712768) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733455517) (lf 120957285662756) (lf 121510733455517) (lf 121510733455517)) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 15100813465) (lf 136349911810076) (lf 15100813465) (lf 15100813465)) (node (lf 5436416069) (lf 81372987424776) (lf 5436416069) (lf 5436416069)) (node (lf 15772246187) (lf 129755526299716) (lf 15772246187) (lf 15772246187))) (node (node (lf 15944059559947) (lf 819744752580083736) (lf 15944059559947) (lf 15944059559947)) (node (lf 129204361715851) (lf 7896107275837910876200) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071971074416623758) (lf 114358336749576) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9150697582724241866934) (lf 129755526299716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 1134999473395925008) (lf 10537345173) (lf 10537345173)) (node (lf 1107986675685277862) (lf 16643981388) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 118211594469526) (lf 90169885884436) (lf 118211594469526) (lf 118211594469526)) (lf 17249050849)) (node (node (lf 8043618171440365453450) (lf 9150341748868272947224) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 9298140903429819285568) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976316379168) (lf 8707745998485074772004) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 11342749829) (lf 9298059818845317169180) (lf 11342749829) (lf 11342749829)) (node (lf 58829174317131) (lf 91268592222216) (lf 58829174317131) (lf 58829174317131)) (node (lf 1958119) (lf 1933420) (lf 1958119) (lf 1958119))) (node (node (lf 3154255887) (lf 13422362659) (lf 3154255887) (lf 3154255887)) (node (lf 130853629149350) (lf 9298140890235679752232) (lf 130853629149350) (lf 130853629149350)) (node (lf 123159329751240) (lf 7674512144379207122956) (lf 123159329751240) (lf 123159329751240)) (lf 16980599003)) (node (node (lf 5838659603) (lf 900819985864507408) (lf 5838659603) (lf 5838659603)) (node (lf 12416639145) (lf 7379562416274619760686) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 8117396136133673811988) (lf 120410684874907) (lf 120410684874907)) (lf 3318163)) (node (node (lf 121506572230805) (lf 7379517368183718068248) (lf 121506572230805) (lf 121506572230805)) (node (lf 140750441906336) (lf 9150566955237920948296) (lf 140750441906336) (lf 140750441906336)) (node (lf 1876131) (lf 114360350015526) (lf 1876131) (lf 1876131)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1138821) (lf 1138821)) (node (lf 270363) (lf 9298059816646293913624) (lf 270363) (lf 270363)) (node (lf 1026937276696404162) (lf 8265123242996786741326) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6912794663) (lf 101167015591986) (lf 6912794663) (lf 6912794663))) (node (node (lf 110512261111943) (lf 3187075) (lf 110512261111943) (lf 110512261111943)) (node (lf 8486322021408760414342) (lf 11274911784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 51132458688525) (lf 7453286321284087955464) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880275) (lf 8707746009480191049784) (lf 16577880275) (lf 16577880275))) (node (node (lf 1543675923) (lf 138549404860492) (lf 1543675923) (lf 1543675923)) (node (lf 12685041813) (lf 105565599039546) (lf 12685041813) (lf 12685041813)) (node (lf 51132995625029) (lf 1146892) (lf 51132995625029) (lf 51132995625029)) (lf 141304224653501)) (node (node (lf 10330428900450345598984) (lf 117653516156944) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 8265096208204882935862) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 91270471270436) (lf 53332555767837) (lf 53332555767837)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1409359877) (lf 1409359877)) (node (lf 4362346525) (lf 9297915703657241051164) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520135) (lf 76974940848136) (lf 127007083520135) (lf 127007083520135)) (node (lf 8255283307) (lf 108864268189756) (lf 8255283307) (lf 8255283307))) (node (node (lf 5033517067) (lf 286736) (lf 5033517067) (lf 5033517067)) (node (lf 101716168319113) (lf 7379535391378320605224) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322785372643846045710) (lf 7674728314962298044424) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7986798679) (lf 115461338054716) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944596496403) (lf 85767007469584) (lf 15944596496403) (lf 15944596496403)) (node (lf 11437233557518980268054) (lf 13422395464) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 117112082825364) (lf 107761535320076) (lf 117112082825364) (lf 117112082825364)) (lf 2056431)) (node (node (lf 3959660571) (lf 6715317487938654404632) (lf 3959660571) (lf 3959660571)) (node (lf 1126003273486450858) (lf 9150485886046581620800) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218653) (lf 7674647265562168016932) (lf 139103322218653) (lf 139103322218653)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 303139) (lf 7379517370382741323804) (lf 303139) (lf 303139)) (node (lf 12101424440460528091144) (lf 7305577260705321746440) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 200119438647402) (lf 1622086) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053937981793255562) (lf 9298059825442386935848) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53331750412365) (lf 120955406614536) (lf 53331750412365) (lf 53331750412365)) (node (lf 17181909238) (lf 114362765934666) (lf 17181909238) (lf 17181909238))) (node (node (lf 14295441557) (lf 12885426192) (lf 14295441557) (lf 14295441557)) (node (lf 1515577) (lf 136353267253326) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 103364025614356) (lf 1794139) (lf 1794139)) (lf 17249018049)) (node (node (lf 33537319477269) (lf 102264782405656) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472861) (lf 954873077803089992) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589652176) (lf 114360215797796) (lf 140752589652176) (lf 140752589652176)) (lf 3522863))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 1368103) (lf 1116978477548535836) (lf 1368103) (lf 1368103)) (node (lf 120410416439435) (lf 6936741458422261956616) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 8707746006181656166450) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 1597516) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 100067235512366) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 7231862344203410636812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16846250203)) (node (node (lf 10268893319) (lf 1008908577555300368) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 1116988373153185838) (lf 106115288719513) (lf 106115288719513)) (node (lf 1126020867820241050) (lf 7453367392674450538516) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3211529)) (node (node (lf 88521223348365) (lf 9297978751853001097240) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 101166210285606) (lf 1892515) (lf 1892515)) (lf 3178813)))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 1138823) (lf 1138823)) (node (lf 221199) (lf 9150539907251877609496) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 115460666966066) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261243017) (lf 3416479) (lf 110512261243017) (lf 110512261243017)) (node (lf 22542605918217) (lf 119858042454056) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388872717) (lf 7674674271766769500168) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 7674755362948341383224) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570256915) (lf 702645106632753168) (lf 5570256915) (lf 5570256915)) (node (lf 12416491669) (lf 123157785346106) (lf 12416491669) (lf 12416491669)) (node (lf 46734814781461) (lf 6936804511016068513804) (lf 46734814781461) (lf 46734814781461)) (lf 1153060609606779068)) (node (node (lf 101715094462601) (lf 138546787221520) (lf 101715094462601) (lf 101715094462601)) (node (lf 67624059232299) (lf 9298167919530025418806) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725718556749) (lf 97867541135396) (lf 68725718556749) (lf 68725718556749)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3227987) (lf 2483134469) (lf 2483134469)) (node (lf 6509830169) (lf 105563585773596) (lf 6509830169) (lf 6509830169)) (node (lf 7896134315035445444742) (lf 7453115184498247565320) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 1540156) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624254603) (lf 105564055535632) (lf 13624254603) (lf 13624254603)) (node (lf 828755251310133384) (lf 7379562412976084877352) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967755) (lf 8707745983091911983112) (lf 131405666967755) (lf 131405666967755)) (node (lf 16712130791) (lf 7674755369545411149892) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 11274616848) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 119860189937736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1540295949585891350) (lf 7674755338759085572108) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 8658067577)) (node (node (lf 10537361547) (lf 9150287705672744402968) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 981890277923455040) (lf 1548349) (lf 1548349)) (node (lf 9298167940976811344028) (lf 7674674287159932289060) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3162407))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 8265006121918684200988) (lf 1351843) (lf 1351843)) (node (lf 114912455598217) (lf 8707529810309797806088) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484331) (lf 120959835799626) (lf 16980484331) (lf 16980484331))) (node (node (lf 85771370446980) (lf 11274616867) (lf 85771370446980) (lf 85771370446980)) (node (lf 25841409253391) (lf 1008898681950797864) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 6272559594774731063308) (lf 53331750412305) (lf 53331750412305)) (node (lf 140754200477880) (lf 115462680232016) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14295408773) (lf 14227767312) (lf 14295408773) (lf 14295408773)) (node (lf 31339772715033) (lf 136353669906516) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696388745191374874) (lf 120956211920916) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3162371)) (node (node (lf 51131384569869) (lf 113259898847256) (lf 51131384569869) (lf 51131384569869)) (node (lf 1441187618913452064) (lf 1135017065582264392) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 140752589553824) (lf 129753378816036) (lf 140752589553824) (lf 140752589553824)) (lf 3277107))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 9150539909450900865052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981897982089117834) (lf 8117333079141820743688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960209) (lf 8117477217419641045042) (lf 16040960209) (lf 16040960209))) (node (node (lf 11745222791) (lf 15033172003) (lf 11745222791) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 113261375242286) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 120410953392339) (lf 8707601870102859120652) (lf 120410953392339) (lf 120410953392339)) (lf 2072701)) (node (node (lf 14429642899) (lf 954868679756480528) (lf 14429642899) (lf 14429642899)) (node (lf 136901614297241) (lf 9298167915131978907694) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817045) (lf 8707745989688981749780) (lf 53332555817045) (lf 53332555817045)) (lf 3326221)) (node (node (lf 121506840682637) (lf 7379562404179991855128) (lf 121506840682637) (lf 121506840682637)) (node (lf 1663171) (lf 1135020364117164108) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 101166478721066) (lf 1990851) (lf 1990851)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 121508719730829) (lf 9150449835259330035736) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953832472922519257092) (lf 1135023662652096588) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15369543845) (lf 114360618450986) (lf 15369543845) (lf 15369543845))) (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 100616656707719) (lf 9298167905236374257692) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 107761266884616) (lf 51132727140427) (lf 51132727140427)) (node (lf 140753462198480) (lf 103366441533496) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10035172900632860393480) (lf 16912769148) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16308986035) (lf 105565330604086) (lf 16308986035) (lf 16308986035)) (node (lf 133605361377491) (lf 97865930522636) (lf 133605361377491) (lf 133605361377491)) (lf 8389500989)) (node (node (lf 1253401) (lf 954873077803057168) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9150449851752004452406) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 114359142055956) (lf 68725718605909) (lf 68725718605909)) (lf 3522833))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 1319055) (lf 92369446043676) (lf 1319055) (lf 1319055)) (node (lf 98531217785703672605851654) (lf 9298276022413756923988) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8120770601) (lf 108863999754296) (lf 8120770601) (lf 8120770601))) (node (node (lf 900812294652502148) (lf 3408255) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 3825541157) (lf 7084369471799921393704) (lf 3825541157) (lf 3825541157)) (node (lf 51132458639373) (lf 7674692286165279014920) (lf 51132458639373) (lf 51132458639373)) (node (lf 204517485248626) (lf 120958627840056) (lf 204517485248626) (lf 204517485248626))) (node (node (lf 14161191059) (lf 900803493189845008) (lf 14161191059) (lf 14161191059)) (node (lf 101167016476820) (lf 113262583201856) (lf 101167016476820) (lf 101167016476820)) (node (lf 121510330785989) (lf 8117396131735627300876) (lf 121510330785989) (lf 121510330785989)) (lf 1007735)) (node (node (lf 6789122479188201341064) (lf 981901273039798288) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11585104750433446215706) (lf 1116994970222952506) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103322218715) (lf 111061680865316) (lf 139103322218715) (lf 139103322218715)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3408215) (lf 9463472261) (lf 9463472261)) (node (lf 12953329821) (lf 117658213859356) (lf 12953329821) (lf 12953329821)) (node (lf 4899528773) (lf 8707493781512778776584) (lf 4899528773) (lf 4899528773)) (node (lf 16040943787) (lf 114362363281476) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 138549404860432) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 9298023796645367906344) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071971074416656582) (lf 111059801817096) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16577781975) (lf 115461874925636) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 954855485616750608) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 14227767372) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 120955675049996) (lf 135804116164759) (lf 135804116164759)) (lf 8657838145)) (node (node (lf 12550627467) (lf 7379454317788934766616) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114716) (lf 8265096213702441074752) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1585337444088905808) (lf 7453367401470543560740) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3162411))) (node (node (node (lf 79187223900077411688054791) (lf 3162467) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 160531382312994) (lf 8043681221830785957916) (lf 160531382312994) (lf 160531382312994)) (node (lf 114362699776136) (lf 7453223270889304653832) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449731119) (lf 129756331606096) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 12215148598) (lf 1171471) (lf 1171471)) (node (lf 1360147563759845390) (lf 9298113868637915480104) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 14027448521) (lf 7231790286609372577804) (lf 14027448521) (lf 14027448521)) (lf 8255135803)) (node (node (lf 3691192343) (lf 16912449552) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023577) (lf 136354475212896) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 97866467393556) (lf 138003542139083) (lf 138003542139083)) (lf 3260675)) (node (node (lf 85837127663780156267462668) (lf 138548666662936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115490054304) (lf 8265096218100487585864) (lf 106115490054304) (lf 106115490054304)) (node (lf 1925349) (lf 103365233573926) (lf 1925349) (lf 1925349)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3260741) (lf 155659) (lf 155659)) (node (lf 8117414157133615939724) (lf 8043681219631762702360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111478853765) (lf 1135030259721961548) (lf 117111478853765) (lf 117111478853765)) (node (lf 843847) (lf 107763548586026) (lf 843847) (lf 843847))) (node (node (lf 79791760605869319544422404) (lf 3342709) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6715398561535624495238) (lf 102265856147496) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928551710789) (lf 120955406614536) (lf 59928551710789) (lf 59928551710789)) (node (lf 942163) (lf 7674728341350577111096) (lf 942163) (lf 942163))) (node (node (lf 10035389081661512728584) (lf 963875884313002048) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416606373) (lf 123157516910646) (lf 12416606373) (lf 12416606373)) (node (lf 8929206032956583854226) (lf 108861046964236) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 139105067180253)) (node (node (lf 84626873552489231146975240) (lf 1135017065582231568) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 9150485880549023481910) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718605853) (lf 8117513229723985657876) (lf 68725718605853) (lf 68725718605853)) (lf 3293461))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 87971266216078) (lf 756690504405811228) (lf 87971266216078) (lf 87971266216078)) (node (lf 113812943986823) (lf 5460866824533992112136) (lf 113812943986823) (lf 113812943986823)) (node (lf 197920146653224) (lf 120958627840056) (lf 197920146653224) (lf 197920146653224))) (node (node (lf 5033271307) (lf 1335363) (lf 5033271307) (lf 5033271307)) (node (lf 101716168335525) (lf 9150404808059149271080) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114897932) (lf 8707709954294892953608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147495) (lf 111063291478076) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 10469212176) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 123158187999296) (lf 31339772796967) (lf 31339772796967)) (node (lf 120960574963908) (lf 8117414146134136815628) (lf 120960574963908) (lf 120960574963908)) (lf 2105591)) (node (node (lf 828750302635278472) (lf 1117015860944044048) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 102816351084699) (lf 7822320312737077985344) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 129753378816036) (lf 139103053766813) (lf 139103053766813)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 15101075617) (lf 138548935098396) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 6567707497755597504520) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 111063962566726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626571) (lf 864780748853870616) (lf 42332338626571) (lf 42332338626571)) (node (lf 129205167022219) (lf 8043681228427855724584) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071970524325265550) (lf 115457848393736) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2039929) (lf 114362497499206) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 11677319184) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107986675685277846) (lf 16912449612) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135254360342678) (lf 8707601874500905631764) (lf 135254360342678) (lf 135254360342678)) (lf 17249050817)) (node (node (lf 1286173) (lf 9297915701458217795608) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 9150593972437638709312) (lf 139100906021021) (lf 139100906021021)) (node (lf 1585337444088807456) (lf 108862657576996) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 15369314469) (lf 954848888547278876) (lf 15369314469) (lf 15369314469)) (node (lf 58829979623499) (lf 91268592222216) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958095) (lf 129757136912476) (lf 1958095) (lf 1958095))) (node (node (lf 5301739535) (lf 13423108168) (lf 5301739535) (lf 5301739535)) (node (lf 130853629149326) (lf 9150593959243499175976) (lf 130853629149326) (lf 130853629149326)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 5838659591) (lf 954863182198259728) (lf 5838659591) (lf 5838659591)) (node (lf 12416639129) (lf 7600959373956556062766) (lf 12416639129) (lf 12416639129)) (node (lf 138003407790235) (lf 7674692292762348781588) (lf 138003407790235) (lf 138003407790235)) (lf 3350935)) (node (node (lf 103914386186381) (lf 819738700165857304) (lf 103914386186381) (lf 103914386186381)) (node (lf 140750441873568) (lf 9298140907827865796680) (lf 140750441873568) (lf 140750441873568)) (node (lf 1925351) (lf 1359910) (lf 1925351) (lf 1925351)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 1204357) (lf 1204357)) (node (lf 270359) (lf 954846689524023320) (lf 270359) (lf 270359)) (node (lf 954873085387358340) (lf 9298140911126400680014) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 103366038880306) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 8486322024707295297670) (lf 113260972589096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 97865662087176) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 7674737348549831868472) (lf 16577880243) (lf 16577880243))) (node (node (lf 1812111379) (lf 1135020366734786638) (lf 1812111379) (lf 1812111379)) (node (lf 12013838485) (lf 109963645616186) (lf 12013838485) (lf 12013838485)) (node (lf 6241820755) (lf 120955675049996) (lf 6241820755) (lf 6241820755)) (lf 139104127525053)) (node (node (lf 10330428900450345582600) (lf 119852807847952) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064487979) (lf 9150539923744552026166) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057741) (lf 6936723459416915230756) (lf 68725987057741) (lf 68725987057741)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 6509830173) (lf 95667980976156) (lf 6509830173) (lf 6509830173)) (node (lf 127008023109831) (lf 6936606350433440595976) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 111063291478076) (lf 7315742795) (lf 7315742795))) (node (node (lf 9597722763) (lf 1335312) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 837761894768394280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12322920481182758551566) (lf 7748515291257270468616) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7986798647) (lf 120958896275516) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 954848888546885648) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512781245968695318) (lf 113263120072776) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 990909030104334484) (lf 8117450174931155845132) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023663)) (node (node (lf 6107144219) (lf 6862891440528599253016) (lf 6107144219) (lf 6107144219)) (node (lf 1126003273486450842) (lf 9298059838636526469184) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103053717661) (lf 97867541135396) (lf 139103053717661) (lf 139103053717661)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 319523) (lf 7822239228152575868956) (lf 319523) (lf 319523)) (node (lf 114912455614661) (lf 7453151213295266594824) (lf 114912455614661) (lf 114912455614661)) (node (lf 200118431989836) (lf 120959567364166) (lf 200118431989836) (lf 200118431989836))) (node (node (lf 9887797105876965343236) (lf 10469531676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1053944578863022218) (lf 927833887450169384) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523155985) (lf 129751499767816) (lf 44535523155985) (lf 44535523155985)) (node (lf 140754200477880) (lf 8117504252211544850506) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537312389) (lf 13422362640) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 138552290541646) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278219) (lf 107762072190996) (lf 51133398278219) (lf 51133398278219)) (lf 2105569)) (node (node (lf 33537050976269) (lf 105563317338136) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 981894675969966152) (lf 16980091037) (lf 16980091037)) (node (lf 123709823778976) (lf 8117504231320823922724) (lf 123709823778976) (lf 123709823778976)) (lf 3162419))) (node (node (node (lf 13355901063) (lf 3342697) (lf 13355901063) (lf 13355901063)) (node (lf 30239724216359) (lf 1134992876326453276) (lf 30239724216359) (lf 30239724216359)) (node (lf 129206509461643) (lf 7231889363602151653384) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040911055) (lf 108863597101106) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 13825761358) (lf 5301985295) (lf 5301985295)) (node (lf 32439284424723) (lf 105564793733166) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438002440724053245970) (lf 7453223273088327909388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846250171)) (node (node (lf 12282175639) (lf 900825483422728208) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184567) (lf 8265069182209072152622) (lf 136902151184567) (lf 136902151184567)) (node (lf 1126020867820175514) (lf 7748515297854340235284) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3293449)) (node (node (lf 103914654638229) (lf 7084387477402337886232) (lf 103914654638229) (lf 103914654638229)) (node (lf 680003) (lf 981897974504865868) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 188431) (lf 8265123213309972791320) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 9150566961834990714964) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1458226) (lf 15503777959) (lf 15503777959))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751782949) (lf 123156577386536) (lf 2751782949) (lf 2751782949)) (node (lf 59929625501773) (lf 101164197019656) (lf 59929625501773) (lf 59929625501773)) (node (lf 1126035163082014898) (lf 111063023042616) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5570453523) (lf 756688302966505488) (lf 5570453523) (lf 5570453523)) (node (lf 12684927125) (lf 136351925076026) (lf 12684927125) (lf 12684927125)) (node (lf 5704933397) (lf 7231952416195958210572) (lf 5704933397) (lf 5704933397)) (lf 9445872513899808129212)) (node (node (lf 88520954912905) (lf 954876376337989648) (lf 88520954912905) (lf 88520954912905)) (node (lf 32439015923739) (lf 900822185156345914) (lf 32439015923739) (lf 32439015923739)) (node (lf 51132995575837) (lf 101166076067876) (lf 51132995575837) (lf 51132995575837)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (node (lf 4362346513) (lf 109961632350236) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 7674476113383164837896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 120958896275516) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476787339) (lf 10939367440) (lf 11476787339) (lf 11476787339)) (node (lf 101166412513416) (lf 864783492532666408) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 7453376393276635529224) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130775) (lf 111063828348996) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 819747494782369808) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669491) (lf 123158724870216) (lf 135802102669491) (lf 135802102669491)) (node (lf 1540295949585793046) (lf 111060070252556) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 8658067553)) (node (node (lf 12550643867) (lf 9297861658262689251352) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1008911876090331200) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 8117396144929766834212) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 9150449837458353291292) (lf 1368227) (lf 1368227)) (node (lf 114362699792580) (lf 6272631650169745866760) (lf 114362699792580) (lf 114362699792580)) (node (lf 16980484325) (lf 129755928952906) (lf 16980484325) (lf 16980484325))) (node (node (lf 9463480452) (lf 11275624488) (lf 9463480452) (lf 9463480452)) (node (lf 61026049810471) (lf 1116985074618302504) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 81373255860236) (lf 53331750395977) (lf 53331750395977)) (node (lf 17181909176) (lf 120960238452816) (lf 17181909176) (lf 17181909176))) (node (node (lf 7822122132367603810436) (lf 14362001424) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136297) (lf 138552693194836) (lf 66524279136297) (lf 66524279136297)) (node (lf 12765696388745191309338) (lf 129752305074196) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3187075)) (node (node (lf 85835946946058649289785356) (lf 116558433779736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1441222253865304120) (lf 8043708267617806041160) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 942183) (lf 93469628776486) (lf 942183) (lf 942183)) (lf 3309875))) (node (node (node (lf 40133315338247) (lf 3342701) (lf 40133315338247) (lf 40133315338247)) (node (lf 88859811120682653817520134) (lf 9298113862040845713436) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053955576127045770) (lf 8707628889501600137224) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17248919761) (lf 114361155321906) (lf 17248919761) (lf 17248919761))) (node (node (lf 13892706439) (lf 15033720928) (lf 13892706439) (lf 13892706439)) (node (lf 12550856883) (lf 116559910174766) (lf 12550856883) (lf 12550856883)) (node (lf 133605092925651) (lf 91268860657676) (lf 133605092925651) (lf 133605092925651)) (lf 8389615725)) (node (node (lf 12282159239) (lf 1008911876090232848) (lf 12282159239) (lf 12282159239)) (node (lf 12953526441) (lf 7379562420672666271798) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817037) (lf 108861583835156) (lf 53332555817037) (lf 53332555817037)) (lf 3375377)) (node (node (lf 121508719763613) (lf 864774696439644184) (lf 121508719763613) (lf 121508719763613)) (node (lf 1728707) (lf 963886874261880908) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 103365502009386) (lf 1990819) (lf 1990819)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 155653) (lf 155653)) (node (lf 6936696433977169445004) (lf 9298023787849274884120) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953868501719538221060) (lf 1008926169741606988) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 129757741613220) (lf 1392682) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 40134926016521) (lf 3228021) (lf 40134926016521) (lf 40134926016521)) (node (lf 127005875314855) (lf 9298275991627431346204) (lf 127005875314855) (lf 127005875314855)) (node (lf 59928820162635) (lf 111059801817096) (lf 59928820162635) (lf 59928820162635)) (node (lf 17181819088) (lf 8117414170323392626744) (lf 17181819088) (lf 17181819088))) (node (node (lf 82209907356971112272592904) (lf 864791194952532022) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 133603213598867) (lf 109963377180726) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056162730178) (lf 101164465455116) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 8389369917)) (node (node (lf 13745439023113) (lf 981894675969933328) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9298023804341949300790) (lf 16711622809) (lf 16711622809)) (node (lf 51133398294557) (lf 8117504222524730900500) (lf 51133398294557) (lf 51133398294557)) (lf 3178773))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 1269911) (lf 6862945485923151052828) (lf 1269911) (lf 1269911)) (node (lf 98531217821732469624815622) (lf 9150593986731289870426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 197920146899016) (lf 111063023042616) (lf 197920146899016) (lf 197920146899016))) (node (node (lf 1138699) (lf 3441023) (lf 1138699) (lf 1138699)) (node (lf 2751766537) (lf 819747496258879528) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 7748479262460251439112) (lf 59928551661581) (lf 59928551661581)) (node (lf 204517216763988) (lf 129754720993336) (lf 204517216763988) (lf 204517216763988))) (node (node (lf 12013723795) (lf 83567984181264) (lf 12013723795) (lf 12013723795)) (node (lf 103366039732372) (lf 116561118134336) (lf 103366039732372) (lf 103366039732372)) (node (lf 121510330785941) (lf 8707691942095406694412) (lf 121510330785941) (lf 121510330785941)) (lf 974959)) (node (node (lf 720660063086346376) (lf 1008922871206674448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648939) (lf 8265123232001670463546) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 114360215797796) (lf 123709890977949) (lf 123709890977949)) (lf 3440927))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 15100813469) (lf 119857237147676) (lf 15100813469) (lf 15100813469)) (node (lf 5436416071) (lf 6051198663690790535176) (lf 5436416071) (lf 5436416071)) (node (lf 16846250187) (lf 1605700) (lf 16846250187) (lf 16846250187))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082649227) (lf 900812289551695912) (lf 102816082649227) (lf 102816082649227)) (node (lf 936862535504150670) (lf 8117477194329896861704) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16577781943) (lf 8117513256112264724548) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408787) (lf 1008898681950502928) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418967) (lf 14362001484) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 129751768203276) (lf 135804116066455) (lf 135804116066455)) (lf 17249050873)) (node (node (lf 14698111115) (lf 756688305382555672) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 9150539929242110165056) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401323032608) (lf 107763145932836) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3260771) (lf 9597689991) (lf 9597689991)) (node (lf 1315073083908046852) (lf 8265042150715703230492) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1663051) (lf 90169080578056) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1720402) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140973579) (lf 12483584058) (lf 1140973579) (lf 1140973579)) (node (lf 96218744414351) (lf 9298122875837170237480) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101206735) (lf 7305577262904345001996) (lf 15101206735) (lf 15101206735)) (lf 16980599027)) (node (node (lf 5838675991) (lf 900815587817930768) (lf 5838675991) (lf 5838675991)) (node (lf 66524279021593) (lf 138553498501216) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 6936804515414115024916) (lf 121510733373595) (lf 121510733373595)) (lf 3285391)) (node (node (lf 85837127663781805736230924) (lf 7084333434206809341976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441906360) (lf 9150539933640156676168) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990885) (lf 107763280150566) (lf 1990885) (lf 1990885)) (lf 3506487)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8117414155484147122316) (lf 8265042148516679974936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907571875973) (lf 1135043453861691468) (lf 125907571875973) (lf 125907571875973)) (node (lf 843815) (lf 114360618450986) (lf 843815) (lf 843815))) (node (node (lf 92919001325703) (lf 3252619) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322024707362447522) (lf 105564391079976) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 42336231399437) (lf 129751499767816) (lf 42336231399437) (lf 42336231399437)) (node (lf 942131) (lf 107764488110136) (lf 942131) (lf 942131))) (node (node (lf 10035389081661512712200) (lf 1116998271643877440) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416606357) (lf 136351656640566) (lf 12416606357) (lf 12416606357)) (node (lf 8929206034056095482002) (lf 111060070252556) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 139105067180221)) (node (node (lf 10330428900450345598996) (lf 113254932774928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136901614182553) (lf 954863182198439990) (lf 136901614182553) (lf 136901614182553)) (node (lf 53332555767885) (lf 120956211920916) (lf 53332555767885) (lf 53332555767885)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3440975) (lf 1089541) (lf 1089541)) (node (lf 2214830105) (lf 7822176177757792567324) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 6051162634893771505672) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 129754720993336) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 89620666875920) (lf 2885804043) (lf 2885804043)) (node (lf 92919941079177) (lf 9297978760649094119464) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695823) (lf 7305793433487435923464) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 114361826410556) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 864776894657298448) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 136352327729216) (lf 30239992635415) (lf 30239992635415)) (node (lf 990909030104334484) (lf 7453367388276404027404) (lf 990909030104334484) (lf 990909030104334484)) (lf 2105583)) (node (node (lf 828750302635262088) (lf 1135030259721961488) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 138001260109995) (lf 8043681241621995257920) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218709) (lf 7305712384087305895972) (lf 139103322218709) (lf 139103322218709)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 1008911880453062808) (lf 7822203199355556839452) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4899512329) (lf 6789068426640514777096) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 114362497499206) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 1116982327987077144) (lf 42333143932939) (lf 42333143932939)) (node (lf 837765199679471754) (lf 8265042157312772997160) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 8117513223126915891208) (lf 1712209) (lf 1712209)) (node (lf 991351) (lf 115462009143366) (lf 991351) (lf 991351))) (node (node (lf 10268876933) (lf 12214255632) (lf 10268876933) (lf 10268876933)) (node (lf 1107986675685179542) (lf 116562057658446) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 135254360244374) (lf 91269397528596) (lf 135254360244374) (lf 135254360244374)) (lf 2105593)) (node (node (lf 15944730714125) (lf 95667712540696) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559197) (lf 9298167925027583557696) (lf 12953559197) (lf 12953559197)) (node (lf 141302345474257) (lf 111061680865316) (lf 141302345474257) (lf 141302345474257)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (node (lf 15369281669) (lf 981870486714155036) (lf 15369281669) (lf 15369281669)) (node (lf 99740291179273090748661770) (lf 93467615510536) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958063) (lf 8707709977384637136946) (lf 1958063) (lf 1958063))) (node (node (lf 5301723147) (lf 13423370312) (lf 5301723147) (lf 5301723147)) (node (lf 130853629116558) (lf 9298167911833444024360) (lf 130853629116558) (lf 130853629116558)) (node (lf 50033618231379) (lf 8707529812508821061644) (lf 50033618231379) (lf 50033618231379)) (lf 16846315739)) (node (node (lf 5838921751) (lf 1116992771199516688) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8265042160611307880494) (lf 16711622839) (lf 16711622839)) (node (lf 1126020867820241098) (lf 103364025614356) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3408135)) (node (node (lf 121506572230797) (lf 8264961083723387158552) (lf 121506572230797) (lf 121506572230797)) (node (lf 565315) (lf 9150593976835685220424) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 120957419880486) (lf 1990887) (lf 1990887)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 270351) (lf 1008889885857775640) (lf 270351) (lf 270351)) (node (lf 1026930679425286276) (lf 9150593980134220103758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 107764085456946) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 1384489) (lf 116559507521576) (lf 1384489) (lf 1384489)) (node (lf 51132727140421) (lf 8117369107938839773192) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315731) (lf 108863999754296) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1135026963804553306) (lf 3422724115) (lf 3422724115)) (node (lf 12685090981) (lf 12482871354) (lf 12685090981) (lf 12685090981)) (node (lf 51132995624981) (lf 129751768203276) (lf 51132995624981) (lf 51132995624981)) (lf 1153060609606910172)) (node (node (lf 84122774184073) (lf 123151745384464) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064487963) (lf 8265123229802647207990) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332555702301) (lf 7453250307880231714852) (lf 53332555702301) (lf 53332555702301)) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (node (lf 2214797329) (lf 100066027552796) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 7231754255613330292744) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315742763) (lf 114361826410556) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403029131) (lf 548880) (lf 10403029131) (lf 10403029131)) (node (lf 101166412513444) (lf 7822257249148155150376) (lf 101166412513444) (lf 101166412513444)) (node (lf 12322920481182758518798) (lf 107761266884616) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7986667575) (lf 7674737355146901635140) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 1008892084880637968) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11437512781245968597014) (lf 116561655005256) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 120960574849172) (lf 8707745985290935238668) (lf 120960574849172) (lf 120960574849172)) (lf 140754267586798)) (node (node (lf 6107389979) (lf 7084252369413516525592) (lf 6107389979) (lf 6107389979)) (node (lf 1126003273486385306) (lf 927847081589702720) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1135030266232520916) (lf 8707664933691781955620) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 352291) (lf 9150404801462079504412) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 81372987424776) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441399517260) (lf 114362765934666) (lf 1639378441399517260) (lf 1639378441399517260))) (node (node (lf 9887797112474035109892) (lf 864780749122306076) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8633913991695749628042) (lf 954855485617045544) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 8707854069482969071624) (lf 53331750412361) (lf 53331750412361)) (node (lf 140754200477880) (lf 120959835799626) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 117108525670533) (lf 622608) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 117661971955796) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765696388745191374922) (lf 114359142055956) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2105537)) (node (node (lf 51129237020685) (lf 109961363914776) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 1008916274136842312) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 140752589652128) (lf 115459727441956) (lf 140752589652128) (lf 140752589652128)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 56628003266567) (lf 8043735265026314502172) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314768011) (lf 7453250292487068925960) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 8117459203021131530290) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 14362632278) (lf 11745222795) (lf 11745222795)) (node (lf 11289920815357227327522) (lf 109962840309806) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102158438020455122562727954) (lf 90169349013516) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846119099)) (node (node (lf 14429659287) (lf 105558217064464) (lf 14429659287) (lf 14429659287)) (node (lf 101717107875993) (lf 9150512897748741242926) (lf 101717107875993) (lf 101717107875993)) (node (lf 1126020317460381850) (lf 107762072190996) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178765)) (node (node (lf 121506840682645) (lf 7379535382582227583000) (lf 121506840682645) (lf 121506840682645)) (node (lf 1614019) (lf 1008919572671742028) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 114360350015526) (lf 1925315) (lf 1925315)) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 1288047087359016974) (lf 9150593950447406153752) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 47834058006599) (lf 9298140914424935563348) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 129754318340146) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3825541159) (lf 136350717116456) (lf 3825541159) (lf 3825541159)) (node (lf 51132727140365) (lf 7231970428395444469768) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389599347) (lf 8707773031077955321912) (lf 8389599347) (lf 8389599347))) (node (node (lf 10134659219) (lf 10200743952) (lf 10134659219) (lf 10134659219)) (node (lf 846777896962130068) (lf 138550948364346) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 6241820741) (lf 7453313345080875483148) (lf 6241820741) (lf 6241820741)) (lf 1153060608667254972)) (node (node (lf 101715631349909) (lf 1008919572671741968) (lf 101715631349909) (lf 101715631349909)) (node (lf 67623924949035) (lf 7822320309438543102010) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718556701) (lf 103365099356196) (lf 68725718556701) (lf 68725718556701)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3293523) (lf 2483200005) (lf 2483200005)) (node (lf 6509830161) (lf 10469605404) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 7748263089678137262088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 129754989428796) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 113260637044752) (lf 13624270987) (lf 13624270987)) (node (lf 101166412497032) (lf 7822284270745919422504) (lf 101166412497032) (lf 101166412497032)) (node (lf 131405666967751) (lf 7674737322161552801800) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712130743) (lf 8117477227315245695044) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268876947) (lf 900812289282998288) (lf 10268876947) (lf 10268876947)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419007622332438) (lf 8117477196528920117260) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8658067521)) (node (node (lf 14698127515) (lf 92369177608216) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 1116998268757835840) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 7305757420083579682852) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 900805692481929244) (lf 1400995) (lf 1400995)) (node (lf 936859236700815496) (lf 90169080578056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 138554371817700) (lf 115462680232016) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10470137994) (lf 11274838056) (lf 10470137994) (lf 10470137994)) (node (lf 61026049810447) (lf 1134999473396219944) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388905489) (lf 6567707499954620760076) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056315) (lf 120960372670546) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 14630469648) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 7305712375291212873748) (lf 121510733439179) (lf 121510733439179)) (lf 3195139)) (node (node (lf 85837127537679366701088780) (lf 117657945423896) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664571351072) (lf 9150512912042392404040) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 942187) (lf 6936741474914936373286) (lf 942187) (lf 942187)) (lf 3359031))) (node (node (node (lf 40133852209159) (lf 3211631) (lf 40133852209159) (lf 40133852209159)) (node (lf 100617059377319) (lf 8265123215508996046876) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173196812426) (lf 97865662087176) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140753462198480) (lf 8117504239017405317170) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 13892968591) (lf 15033983072) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 123156980039726) (lf 12282388627) (lf 12282388627)) (node (lf 118211795902611) (lf 6936723446222775697420) (lf 118211795902611) (lf 118211795902611)) (lf 8658067565)) (node (node (lf 14429642887) (lf 1116998268757737488) (lf 14429642887) (lf 14429642887)) (node (lf 12953526425) (lf 864791189114060854) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057755) (lf 8707754996888236507156) (lf 68725987057755) (lf 68725987057755)) (lf 3440913)) (node (node (lf 103914386137229) (lf 7600923333064909127704) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 981901273039798348) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 107763548586026) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473729))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 8117288054694580748428) (lf 900803493458673688) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11953868503918561476612) (lf 1135026961187029068) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 120957688315946) (lf 1892455) (lf 1892455))) (node (node (lf 40134926082057) (lf 3277173) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774343) (lf 95668786282536) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535388921869) (lf 114358336749576) (lf 44535388921869) (lf 44535388921869)) (node (lf 17181802704) (lf 7305793459875714990136) (lf 17181802704) (lf 17181802704))) (node (node (lf 10035389073414974177288) (lf 1135007172595253302) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 12214435894) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8043744303020015894674) (lf 103363488743436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68726792364093)) (node (node (lf 18143619751945) (lf 1008916274136809488) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288604825) (lf 900819986133090358) (lf 106115288604825) (lf 106115288604825)) (node (lf 68725718605901) (lf 8707800032884510294036) (lf 68725718605901) (lf 68725718605901)) (lf 3195157))) (node (node (node (lf 1335443) (lf 3539277) (lf 1335443) (lf 1335443)) (node (lf 1269903) (lf 7084306414808068325404) (lf 1269903) (lf 1269903)) (node (lf 118211393167559) (lf 9298167939321234718810) (lf 118211393167559) (lf 118211393167559)) (node (lf 197918938693672) (lf 114361557975096) (lf 197918938693672) (lf 197918938693672))) (node (node (lf 1006739467) (lf 3473791) (lf 1006739467) (lf 1006739467)) (node (lf 3825541129) (lf 7822239234749645635624) (lf 3825541129) (lf 3825541129)) (node (lf 59929625468941) (lf 103363220307976) (lf 59929625468941) (lf 59929625468941)) (node (lf 204517485199444) (lf 107764756545596) (lf 204517485199444) (lf 204517485199444))) (node (node (lf 14161207443) (lf 1008889885857349648) (lf 14161207443) (lf 14161207443)) (node (lf 103366442385556) (lf 117660629778496) (lf 103366442385556) (lf 103366442385556)) (node (lf 117112149942421) (lf 7674692288364302270476) (lf 117112149942421) (lf 117112149942421)) (lf 1720445434587955310)) (node (node (lf 828750302635278484) (lf 1008926169741606928) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001394393267) (lf 900825483691229248) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103053766869) (lf 1343524) (lf 139103053766869) (lf 139103053766869)) (lf 3473695))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 12953329817) (lf 123155772080156) (lf 12953329817) (lf 12953329817)) (node (lf 4899528713) (lf 6272559592575707807752) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 120959433146436) (lf 16846250155) (lf 16846250155))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 7600959370658021179432) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071971074416656526) (lf 8707773004689676255240) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16577650871) (lf 120959433146436) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 1116985074618007568) (lf 86321931657349) (lf 86321931657349)) (node (lf 828762948696850582) (lf 15033172044) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135254360342726) (lf 90169885884436) (lf 135254360342726) (lf 135254360342726)) (lf 2105597)) (node (node (lf 14698373275) (lf 7822176175558769311768) (lf 14698373275) (lf 14698373275)) (node (lf 12685107357) (lf 8265123235300205346880) (lf 12685107357) (lf 12685107357)) (node (lf 1585337444088905760) (lf 8117450188125295378468) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 160531180961796) (lf 9150485866255372320796) (lf 160531180961796) (lf 160531180961796)) (node (lf 50033081294923) (lf 8707601867903835865096) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 1802332) (lf 1958123) (lf 1958123))) (node (node (lf 1140973575) (lf 12886237248) (lf 1140973575) (lf 1140973575)) (node (lf 96218677297294) (lf 8265123222106065813544) (lf 96218677297294) (lf 96218677297294)) (node (lf 15101206729) (lf 7453151215494289850380) (lf 15101206729) (lf 15101206729)) (lf 16980599019)) (node (node (lf 3691175955) (lf 864791188308672528) (lf 3691175955) (lf 3691175955)) (node (lf 12953526455) (lf 138555109113976) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 101165002326036) (lf 138003407855819) (lf 138003407855819)) (lf 3293443)) (node (node (lf 86322065875085) (lf 7084369463003828371480) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620096901280) (lf 9298113886230101524552) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1876163) (lf 108862791794726) (lf 1876163) (lf 1876163)) (lf 3522871)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 9150485864056349065240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 9150539936938691559502) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 8117504234619358806058) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 3449251) (lf 110511187370119) (lf 110511187370119)) (node (lf 8486285992611741450374) (lf 109962437656616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59929625469003) (lf 6936777487219280986120) (lf 59929625469003) (lf 59929625469003)) (node (lf 7718199347) (lf 8117450199120411656248) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 12685041829) (lf 138550679928886) (lf 12685041829) (lf 12685041829)) (node (lf 1744981) (lf 114358605185036) (lf 1744981) (lf 1744981)) (lf 141304224653533)) (node (node (lf 10330428896601853558792) (lf 116553870311440) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9150449853405433495704) (lf 1116992771199696950) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 68725987057749) (lf 129752305074196) (lf 68725987057749) (lf 68725987057749)) (lf 3375385))) (node (node (node (lf 872488965) (lf 3457359) (lf 872488965) (lf 872488965)) (node (lf 2214830097) (lf 8264898035527627112476) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 6272523563778688778248) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449976939) (lf 107764756545596) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033385995) (lf 92369915805712) (lf 5033385995) (lf 5033385995)) (node (lf 101716168335497) (lf 7084387486198430908456) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139655) (lf 7453367386077380771848) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147447) (lf 8117504244514963456060) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 900805692213133328) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 138551351017536) (lf 65424633258023) (lf 65424633258023)) (node (lf 120960574963860) (lf 7674728317161321299980) (lf 120960574963860) (lf 120960574963860)) (lf 2056439)) (node (node (lf 1269787) (lf 85772107743256) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 8265042170506912530496) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890928797) (lf 7453286336677250744356) (lf 123709890928797) (lf 123709890928797)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 6936642379230459625480) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478797) (lf 115462009143366) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 15944059559941) (lf 10469269532) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944579064422562) (lf 9150485872852442087464) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523156041) (lf 8707809033486695284744) (lf 44535523156041) (lf 44535523156041)) (node (lf 991289) (lf 120959567364166) (lf 991289) (lf 991289))) (node (node (lf 117108257235077) (lf 12482723856) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107986125593821334) (lf 123159127523406) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108003719927611542) (lf 101165002326036) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17249018081)) (node (node (lf 18143888187405) (lf 100065759117336) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980123837) (lf 927851479636213832) (lf 16980123837) (lf 16980123837)) (node (lf 123709890896033) (lf 8707773020082839044132) (lf 123709890896033) (lf 123709890896033)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 1026913085091496068) (lf 1008892084881031196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99740291233316286277107722) (lf 6567806576947399835656) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943823) (lf 107764085456946) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154239495) (lf 1335372) (lf 3154239495) (lf 3154239495)) (node (lf 1071952929991475342) (lf 9298275998224501112872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 47834460741651) (lf 90169349013516) (lf 47834460741651) (lf 47834460741651)) (lf 16846315707)) (node (node (lf 10268893331) (lf 900822184887795728) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 9150485876150976970798) (lf 106115288719529) (lf 106115288719529)) (node (lf 990912328639266970) (lf 8707709960891962720276) (lf 990912328639266970) (lf 990912328639266970)) (lf 3457287)) (node (node (lf 121508719730843) (lf 9150404799263056248856) (lf 121508719730843) (lf 121508719730843)) (node (lf 581699) (lf 9298167929425630068808) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 97867675353126) (lf 1892547) (lf 1892547)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 221207) (lf 1116976278525280280) (lf 221207) (lf 221207)) (node (lf 8412670170696942895236) (lf 9298167932724164952142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 114361155321906) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261111941) (lf 3391869) (lf 110512261111941) (lf 110512261111941)) (node (lf 31338833174565) (lf 117659019165736) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928820162629) (lf 7231952413996934955016) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315699) (lf 8117459206319666413624) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1135030262339436640) (lf 5570207763) (lf 5570207763)) (node (lf 12685090965) (lf 116560715481146) (lf 12685090965) (lf 12685090965)) (node (lf 5704933445) (lf 6936777489418304241676) (lf 5704933445) (lf 5704933445)) (lf 1153060609606910140)) (node (node (lf 101715094462613) (lf 136347495530512) (lf 101715094462613) (lf 101715094462613)) (node (lf 33539064422427) (lf 9150593966940080570422) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057693) (lf 93469494558756) (lf 68725987057693) (lf 68725987057693)) (lf 3490073))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1409392645) (lf 1409392645)) (node (lf 4362346521) (lf 102265050841116) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489772093634) (lf 7305541231908302716936) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 115461338054716) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476770955) (lf 102265520603152) (lf 11476770955) (lf 11476770955)) (node (lf 92919873962120) (lf 9297996775047603634216) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858300615) (lf 8117450172732132589576) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130803) (lf 108864805060676) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981044251920580612) (lf 1134992876326060048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957927) (lf 117661166649416) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 108861046964236) (lf 1761367) (lf 1761367)) (lf 2105473)) (node (node (lf 10537361555) (lf 7379400274593406222360) (lf 10537361555) (lf 10537361555)) (node (lf 1126002723126591642) (lf 954868679756578880) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008927827197329564) (lf 7305739405685070168100) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 417827) (lf 7379562406379015110684) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 8117233999950018412552) (lf 114912455614601) (lf 114912455614601)) (node (lf 200119438647372) (lf 1654858) (lf 200119438647372) (lf 200119438647372))) (node (node (lf 85771370446980) (lf 1134996726765027356) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433647) (lf 981877083783921704) (lf 1433647) (lf 1433647)) (node (lf 44535523123217) (lf 6051198665889813790732) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712122552) (lf 129755928952906) (lf 16712122552) (lf 16712122552))) (node (node (lf 14295474325) (lf 13825064976) (lf 14295474325) (lf 14295474325)) (node (lf 66524816023607) (lf 123159530176596) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765561280206010400794) (lf 1212436) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 17248821441)) (node (node (lf 51131384569877) (lf 10201169944) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581121) (lf 1117002666804346952) (lf 1581121) (lf 1581121)) (node (lf 1153045214430625952) (lf 120957285662756) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227955))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540137479) (lf 8265096193911231774748) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 93467615510536) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040714415) (lf 111062620389426) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 14631067738) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 11677564974) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 102158438020456222074355730) (lf 8117306059743079727116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 9298289549712696230074)) (node (node (lf 12282159251) (lf 927847081589604368) (lf 12282159251) (lf 12282159251)) (node (lf 136901614297257) (lf 9150539919346505515054) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 8117450179329202356244) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 103914654638221) (lf 9297996766251510611992) (lf 103914654638221) (lf 103914654638221)) (node (lf 1630403) (lf 1117005965339246668) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 97867943788586) (lf 1925283) (lf 1925283)) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 1319067) (lf 9298167903037351002136) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 9150593983432754987092) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121016393) (lf 103366441533496) (lf 8121016393) (lf 8121016393))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751782921) (lf 138549740404776) (lf 2751782921) (lf 2751782921)) (node (lf 59928820162573) (lf 7305757404690416893960) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389599317) (lf 114361557975096) (lf 8389599317) (lf 8389599317))) (node (node (lf 10403094675) (lf 819738698689216528) (lf 10403094675) (lf 10403094675)) (node (lf 103366442500260) (lf 109964048269376) (lf 103366442500260) (lf 103366442500260)) (node (lf 6241820693) (lf 7674674273965792755724) (lf 6241820693) (lf 6241820693)) (lf 1056891)) (node (node (lf 101715094446217) (lf 1117005965339246608) (lf 101715094446217) (lf 101715094446217)) (node (lf 11584825526706189451290) (lf 8043681238323460374586) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725718491165) (lf 107763145932836) (lf 68725718491165) (lf 68725718491165)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3342675) (lf 4630683653) (lf 4630683653)) (node (lf 6510092321) (lf 113260167282716) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 76974940848136) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 108864805060676) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476885643) (lf 119857706909712) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 8265006128515753967656) (lf 1400875) (lf 1400875)) (node (lf 114912858267791) (lf 108860778528776) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880279) (lf 114362363281476) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108257235091) (lf 92364077334544) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 138551887888456) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 114358605185036) (lf 135804116164807) (lf 135804116164807)) (lf 8658034785)) (node (node (lf 12550627475) (lf 6715371531134182948888) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 1135012667535753280) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232471708) (lf 103365099356196) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 1466531) (lf 7600959364060951412764) (lf 1466531) (lf 1466531)) (node (lf 110514207752328) (lf 7231862342004387381256) (lf 110514207752328) (lf 110514207752328)) (node (lf 1957999) (lf 1704016) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 1134999476013858856) (lf 85771370446980) (lf 85771370446980)) (node (lf 61026049777679) (lf 8265096200508301541416) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395921) (lf 6789068428839538032652) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389615707) (lf 129756465823826) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 15033171984) (lf 1677910035) (lf 1677910035)) (node (lf 35737953443865) (lf 123159932829786) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003542139091) (lf 7453286327881157722132) (lf 138003542139091) (lf 138003542139091)) (lf 3219847)) (node (node (lf 85837127663781805736280084) (lf 123155503644696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441222253865304096) (lf 9298086864632337252424) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 13060808272824844697634) (lf 97867675353126) (lf 13060808272824844697634) (lf 13060808272824844697634)) (lf 3408183))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (node (lf 96218610196615) (lf 9298140883638609985564) (lf 96218610196615) (lf 96218610196615)) (node (lf 8634058124478159274122) (lf 101164197019656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181819116) (lf 115460666966066) (lf 17181819116) (lf 17181819116))) (node (node (lf 927837190347636870) (lf 16644333688) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16308953267) (lf 136351119769646) (lf 16308953267) (lf 16308953267)) (node (lf 133605361361107) (lf 7231871351402665394188) (lf 133605361361107) (lf 133605361361107)) (lf 8658067517)) (node (node (lf 14429905047) (lf 109956263641104) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 7822284278442500816950) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 111060607123476) (lf 53332555816989) (lf 53332555816989)) (lf 3457297)) (node (node (lf 121506572181645) (lf 8043645190834743672856) (lf 121506572181645) (lf 121506572181645)) (node (lf 46734412161093) (lf 1008922871206674508) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 108863060230186) (lf 15906676933) (lf 15906676933)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p30739 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfc2025035827240ce7d284048f83223c3e047e1911e1f82818c06d045540be336867ea05b1a94815c405205320344445027822a2aaa812c24307d1408e12383e8a0431e2c444501f8bfe106280ec6590cb617f280dc1c50d454066034807508bd405e03a861b087d405612f86eb0dca0c1a809c0f901ea00aa202c3ed0809404600b85e701c1403e3a185c6a01b16b42ea500b9ab238ec0e98d12a013402428d85171ae940266c485211d85401e37485ab0e3114261fd8508a00b05d47f9500384b2011c7ee85e101c1400611883bb0362077a762c51b1d891e8640187a09fdb08fc7f64fff836a1b8c27685589ffb1bac1d84aa38cd2199c2fe49e782e60d1a4e0c2330b22171a4dfc9e7154627041ab89be95470d8c1ae8aa293cf0d941ad836113cd3fee7fd8ffd03ae07646154ffd98ae074c6204ffb989e30cc0ea8ca89ff301a47fbc04501353e8e3018fa295570fb401f81371f4a1012284c6990a11272655589c89feb3fa45244ff38d8610b42a64ff18492069a284c12d0a113fbe507808113113fb63a185c71ed20f7a7f5c3f90c9217f27f4cb2d07762c6a7f3c21f044a068a5c1c04700d2026a560c2490ba92aae560835f06aa2aaa560cac106b22e0a4f7c055083127264f789c906a6280a7eccfd9048208941044fe58246142a7f1cfdb1fb93f8600d809a9fbf0c1c01582c503860ed27eec06905213f6e30c86150e690bde12b82f69fb309040d14fd787f6048c2844fd58dd60eca7b1c7471ec53f4e1fd85089fa318040704fcf90e21dce42987729f9b091c1e783e69f9703a41714fc98dd60ed27e3c64901860b4a7e2c24307c519d617486718cea19c42fe4fc384aa02a41614fc189ce3efe3a985d89f7b118c22f84bd087d3ade22684471d6d3eee3ab83ea9f7311342024fb784b20aac1a582929d7b127424c84871d793ed639787290db13ece0ba854a8ed30fc431b87691f593ec601d84069f5f087c11281a49f5b095405882c2901b214c4064fab843e08940d54fa9822e00f428d82671e3204da3c5c8530f153e9e1b286a49f4b203c3c6c7f50f193e8e02a80e09f4317ac2f686f69df3186c77c4f9f8eae092c1f443d187a21d2c1f44f9d8e7a0f727cdc63504aa02a479482c11f331f0c3d64f978fa61e127cacf790e8a1cd27c8c7571f213e4e05882c08fa722443e94f91849617620d6cd9f053237920d4c1a9044206b27c7c1510a693e36096850c9f1700d42014f8987ee01bc07e843e9f0f01340704f859e0200ac0db822a9f071fdc3e5c8a10f953e066a382991a993dfe2e481dd1efb215c3ccc8990f313dee0ba81aa9ef31b9c37285fc84df36946f48299190d038612c826e81bb037400880e0851f096c1474f77817211ea77cc25b1df13dd610c81089ee706cc2ad4f0b81fa3c2a7b8c0b908f93dbe37684ff0ae13db611f8f671ed717247b4c7ff10bb217c42e4f67847e0f827b2c6e3036a0e827b1c6670e693d862d785d49ebf1bd439a420f80a61052106c20d043e083a7aec521022a04e27adc61100c210927acc0891eaf1ebc3b8c8930ee13d560e585bc9ea7072c2a886f90b793d4602581ff01c11b6e37587348daf1b6c39586d69e9f21dc3d84f4d854a09927a5c02f093e04040694f4988ae15327a3c7030ca93d162ef88751122218a7a1c7010a3e1a9a131c25104c53ca61288f289e8309441334f3f8c6a194a79ec241034d3cee0f381f104553ce600780da9e6f202443bc88d10ed3cd60f580d69e6707dc06b4f318e061a9a797c04b01b11d963b288870d4d3cb6363817f06953cae2268c9a9e5300e41334f278c66194a40dc81b11221eb2792c19b032a08aa791c03f0a42101a790c5f90bca106278fc51b022e04e278ec6c702fe152a78dc1391e331ecc3c4c87f0f113c5e3d887618ec221dc3294f15809e1052341c66b0d053c4e111822105da1ccc1a64f118cda0bb2351c6e90ae1028e05b80d68143028c00780a08d0f0fe435146818d021cb43434f0f8c66123c32a46a38c92030c23d411f8de60ec208ec11f023a08aa003c033000e1a8c6d34dfd8a8a1b22351c0310d4600b430183f5083203840ab8d568d4700d40188d53005a036c05b80e103fe07f47178dfd1c8e0c4c18c8e151c421c1434680050d9e1a8c786c7d31122220a785c677098d208633b84ca8f7f05cc1b581a28ed71dac3df48119122206a3adc75b1021001e0178d10800b001c00288209e132044448886a8e3b1d1c38e4825910220926cac6350c6636523e1c8910f852076409881c9e0f123c7234f0582ea08aa41dc765107521b630584228ebf1d7c436482187261a3417c47d98eca1f62409c75f10251f5e1fa86030fad1da623687690f911eee44987ba8faf114c20a47698ed220823dcc8910f711f163eb888d0f893c0e42d877f91021dfa780c17902fa00aa77fc17b02ee00aa77ec17102de00aa77dc0e902153be603a82909def0884112820a9deb090474ec17303553a467488e9d094a3a22748c493091a3a42350c6cf0d413bce0f481f504553bc6111822704153bbe221844d197d099612882649ddb1ca44cec1bb0765133e26d84dd099e2672775c06d00e208aa774c04f08313b9e7738ee9005e00cc66b4ee99dce311401c8c2a9dcf00c401b803d18593b967728d4509463b82772c4a50942350a771c23f07b9) (ReplayFast.packedGroup 6 0x89c263511f86de0fac88ec72b0e5a445288dc2711f951e860d886e10f42078288cc7930edd445e02e860d0f4d445613e82ed04520d327f1c0fd1fc5444e03c90e4a22309142e9510f848a3f02886c04f203d442e0228f93005544260cf8045220f3e4c04d45c79f52171a882c0490825440e3c987fb07c11e4630b843c83bb08b409981930f220772880c1bd0b4a082a82ec23f20b943fe4228858885710ac26450fd9096215a87dd0631ecd43e61ef81e121ef1e7c3ff50f581d60422879d099080916c63a485b0a1e302dc877c66705a143b633590aca1d7210442a85ca8d271a4c36450618e9241820b0c16102be0bdc874c7d90ec542ce0d890b2a1cf06dc0dc802aa1cb09c415d50e382ea1532859c3bf216543860b181908f4b1dfc3d250df909620aa43dc1bb1f911de63bc887aa1bb344c68484891a19436e2468e48a1b31afc39a50d788ce435633184b2a1a71bbc1d990d18d261cd2867c243219b1d541f450cb8c5243263af87aea18f1ffc42e85caa18b431425184911c814316723848d1cb11bce37983b4a18709040d550c18e5e152a38dc6e90b461c6a85fc7ad1e8142f61e0873d07bd42ee11790b910eb0efc43a50b98b2e1cec2e450b78e620ed285ac1b121671b841d150b18c7e0b3a857c73d215542b63aa8684a1570f7c384887f0ff142a60a3813b0055429e422853aa14b1d5c1c350a38106042a850c14b0351427e27c8fb2a13b172c81e8190a137013c20950998f6e203a84bc083021a425678185caa127168c2ea50918dc6119c2ad508f87ba41340c8508d9dfe0d32845c0f30969422637a8574870f091c1c383eaa10f15d42b984f90b7d421620e86b502da14ea43ac6e10362165c39d823310aa215c3f4879910fe0e8c1d081df03c21c2405486350d1a0454068865310ea1f0c3e987ab05820bdc359866110c5420e0b9834a913b03a41ef906302110c1637781bf060a0eda3d0c7090f422272840c29902053ee60f08fb9021141fe0da855aa0fb088c11481a4a0f705cc1a6507980d20a3a7bacf7503c141de2ff84108b6309142d885d6a0eb09142ec5073837a15ca838c085021541be30d843ca0db06cc2c586df0ab541ae7a78654a0d309040a582068317086c0c55067838e1bd42b950658e661532831c7810ffd41862d8904aa0bf1d0c1ef505d8e863dac1ef505b82e6069a82cc77f0215415e05c80dea0ab125c684505383c23df42e450518dd215ca3c8c7990f21413e1af83d8a09b1e5c3ff504b848a1752824cf93013d411e414877aa07719b41754fe38cee0baa7efc66305c53ee63bf879c9f6f1b7c2ac4fb1845206aa7d4c87f10ad3e4e032806704551e9e00687a69f17091c1f54867843a219a7bfc66b09913d8e00c809a9ebb1b7c7b94f33898210fa4e4c0eb021526fe335868491531cec453c5970b8d229633682e89147097c7ef48a19f6e0a3a44fc25b2075226612d8fe2912f08cc7bf48938e7e171a448c4a51f61223e01a8fb88dcf1b9c7b1476981621da2446c9bf1391221e1288fa891030fb47c5486d8c6e3e4a42fc3ef10d9099e01e826690a7010c799484f807e3d72161c25505850b0612a82c0900708ec77d442587de109213dc25304f509e6129827888db0fc423642f984ae0be217ac25705e9100e1f6840288030fb4200440787da101a279c3f309e5108e1f7842289e30fcc27844f787e613da3d1c8030f45200640188008fcf200c3f347d190061f423c1c8030f05087642f821c8f3f217c3cf483190be20c23fac85f109d1e0642f87808f2f217c3cb47b78fea1eda3bcc7f50ef10036429800c8eef214c3bb483d90a620f23b3c8810ecd20be440882e8f9b22043e64845911e211243fc899112d212e44c884a9047226441147eb91321faa431c8a110c51db6450876c90932284424484191422102414c8a110511fa645087e88fbb22843ee487d90fe221a3f9c87f0fe5207e446881e8ccb224c33247ab91221eaa3acc8910eb120d644888348e4f229c393486991461c9a433c8a90e4d2196452872690c7227c393466590fa19922efc8650bbd1eae43185de8f5321a42ef47a790ce177a10ec7a904391e963d3821c8f471eac10e476f8f4a08723b6c7a30439018e3b680628ecf1dbc031400d8ece00323b1c76300191d763ae800c8eb31d64006504580a614a420c446f87e211ba27ac3f309e9407e1fa901ea01f08fc8075003855a400a5c1c2ad17053eee1258fba9fbb096c7ee4ee987ea3ba24f7c3f513dd3fae12e8fea9fcb0fec7f24fcd86fa3f327b3c7431ecd3eb631b8fac9f1b1a647c64f7187f23dc2791c3ed1e453d861228f609eef0fe47bb4f5b87de3d6a790c04f1e41083e1fa820e9e2b0fd478a42cd84ba0b32168c25d05a10b3e12e82ce882f0fd420b441587ea1052209c3f5082510661fa841888230fd4208447f87f211fa23cc3f908f111de1fc84768a0b0fec282429184b60a42146c25b05190a4e12d829285a70974169450d87f61432283c3fb0a0d0a2e12d828a887b0fdc21e430784be0c1a16ac25d05a910fe1fb843e88770fdc21d443787ee10da21cc3f7087111ee1fc847a88fb0fe423e450b87f6142a80bc3f7202d410e3008f869f8f09747e343d184860f42820c66d0d0940fe0c6903d90b21e4e4478792a0770a2c148861505d540e677c845ea06f)) (q (ReplayFast.packedGroup 6 0xb4008800f00f63194345811707e6094403e8c43246213cc27a85370aa210f423e8c371872182c31985530bbe310443e87890d4e3c7c37c8f5480fb334c34581171e521eb43da87b3106a1e2c43e84f51e3e1a9c7a1855103961be42de8cd080f71a2c08b85e307e61eec03e82d504a20a9413287ad0f6a1ecc41a878b0eee21f427a8f1f0d4e15440e581d50df211f42de8ee100f63b5216ac68b022e178c2f083f31bb211b412b82d50f1620f478f8db7088e017c5e880cd001911b691a85e30bc236c431088371072204c40f846d092636bc23d84b7095a36b4327c60b088e017c211446da46a36c42f08bd1088e36b421d9229095a36bc055863308d9188627984f50a6e154421e847d1b5a48dc6d742d585aa1e1441a923a85ab222434586a50d9a1b3c6ec86a70df636f408b83f31e3e04dc0e68185247220ec6d987db04ae0bdc17c82d50c42188c2ef864f17a10b561c887bd0ec6183402e82790bbe0b5c31a82d51b2d1d8e3e483350fbe1f8c3f587cd074618d405485df05821d8c30480ef05c536f690581d311121e2c78f4db789e614dc21e8dca80fb178403e868b022e48f44418889106a1e2c2798f1f026e14dc0e98b35031210f42238db7061236f291ec5e100fa1a2c2f186a50d9e48ec41f878d1e3e074c6df83091c5148ee3458117247313cc27a85370aa210f423e8dd91b9a372c91bc493088e2f4203ec11707e60944152807d04c91eee345811719ea0a9413287ad0f6a1ecc41a878b10fa13d478f86a70aa2072c37c858b0f7544ee306913a8f7716f46a1475d8c16111c31440d38f761d7203dc0ab09261d64069807b17a148d624f844f17a148ce249846ca38b111c42f407d8f6a1e2c09b91c500fa2cd28e2d1c5168548c6128883f245f1edc133522d8f1a04da915c0c101860ed2914c5e30bc212dc21d801908f5489e21b843f00d6118a912c039006630d2911c55d1fc94886346826505ee1f4c3d6521fa17a48763b687f6a1f308c487c52198236486290dc0411e81486634784f48cab122c3198654a42f002c17c52158c7a1972909c7d30fe148463a083e0963b0f0458e520f8042004c06d520d808647fc04e51b7808646da905c51b0d163cc2904c6cf0d49481e009802101b148162a9846e9f9f02247e78626903b2074236520384ca42642015201801e47fe00c80da96f72dec1ae8bb0a3fb03343ac51fb86ba0d8c58151f98bd619728fbc00f01c147d63f0876ea3e70e4c5ce51f18f6e098a8f7c60b0c4d47b60908306a3d70d4c5c951e98c7a3dda813c521204d467602082650f5e1d7c8ce51e78c9e1eaa8f2d0f304c9471e8e38806a3c7182c8e451e1895a217a8efc60b088e47228e1d1c309e5477631a87aaa3b7003c20a51d98c6e11b28ebca1723a7474c5c751d58bd611ea8e9c35506ba2ef240ac83b1029432e8658264a3a300cc13251cf8e8615ec7b651cd87423eb28e5c8130eb9247e48f83571241467e08a919ea3931ebc8e3c75f0c4d47163d687b50eb21e2c0668138a38720f43da51c1801a1ed28dfc61b00ea0a4a8dec47708f217ac8ddc019052546e631e8f70a36f02748dac01901b143de87b81dea36702ac3da877701a946c62ae8f70a35f01ac21e51ad87a628e28d5c12d0d320c1a8d4c0490829469e596835516193e9e3468115234e0bdc3ed87d30f16220c7d38136a34f0d641ad813720421a928d2c77901a9468e1c991a18c6a3f0a8cfc1371e320992212c4470c16017c212519d8886182c314519b8d1e046c2795199809210628cbc68d0d494656034828a9f7f13947df51938dc2218a8c8c7dd0fed463e12e825b05d10e1e3aa8386a31b1d3433f50d18d2e43428c5c6e10e11435607990d4a31305d40d251878e561ccc33f51858d5a059429d482f847a03ac41785ca9eaf091c1f1408b81163d5c1325183838e1bd42b846d58e8a1b528c0c74f0da9418e83183e0a2ff1b141a7517d8e8645e28bdc23d09b243d28bcc23d09c2172a8bbc6b502da0cd28bac1650d5a14e28b9c2f106491e861df87a0a2e331fc1528d9a8fcf172c8b287e710c145be77f802b05fa0d2a8b6cf010a9945ae2c58585184145a602682bca2cf1d541f5515d86ba45728b2c35d02c6458e3578334a2c345845b0857f149545862be85971489457e11c8190a2bb058c8a9412b836e0812093c12b024e08aa86dc5010b75351676b90db1a89456e27c8546a2b311648825157a10605cc18881a6a2ab164c2ca858d14f5454e39f909d8472427260ac1bb13570f1c10245d3848a16bc2e9499f982a26ac268899e982b137c2698c14a2a306ec115442b81f619ac215514f83760ed28a6c7290d09452e04190e0a29319dc07e84c8a28f115415b41f383e604728a2c0b7228718fc168487b879621ea82fc23f20bd41fe371907e9eeb08bc3c0879f1ee94506068822f09be42e47818108851303e414482eca27f04fc0a7802a8f4b1e940845095847a4254085513d89f2152a89dc05d04f544ae33b912aa273020c0c847578eae175289bc64705a544d63cb87e4950344d4540859f181144d62cb859314e144ce022809c905f12cc417885aa263059410e512f82fe15325bac0eb01d22dd2896d01305d944ae07e82eca25306ec10451278436042a892cf0b1f8e3f8a88cd1190321429e853882ca2471ca439691218ae6) (ReplayFast.packedGroup 6 0x1d5a2b2c0c10aca11f26bdc0b705a5339639687310e2933863a286d089e71d442794cdda1fa171266cc35706aa287253dc03d14f5335e34682f690db1cfc11c90eb22e90dc61b881a68d6300f478d82648bbb1ac453b4553855a027a08cc5530bba0462133c25104ce3e644364cc187961c6265dc3d301b92aae17582928f0f00fc20288050fa6045417b916515551dc63b8878699230abc7ee4c678be6179432e4c6380824792366c0b705a1144628884890d99022e02e808a98c317fc78a4c5b90d61d6c7ad4c5984aa477262bd10d18a7055c06e49ef8c0627ba5cdc4af17351896312880698a311344404c4f8c7e0b4a626c23f0e860f847b4900e989713640759094988f067c1578ff8988b014c80f46258ebe1892615c78502712e6e0308611084529ee345883b1e3d226e422876e8ecb1d9440548958bc247e2443c5ff208920fe22c91a8907b17cc286480fa45a203a3ebc0550fad03c61e9871681db03b4078875890774084353483986960d3417f8837850a17f23f1c00f0bc210523efc87d10dd1f7609185068ecf0fec7c647638c7a11da393c06b08711c2635681650e820d8c1f087fb0f2621140c886db888e14ea358ca7b0afa29d2355c6f5038e0ed2330c3c1077e27ca307c73d0dbe42aa2efd0c521b913ce123838b07d5108612d825905690b5603a906e84eb0f247ea41cf8e9a1b620b5c7470db503be1ba834c819b0454346813700fb3e5c17c40638ec6018c345807d0a1e00b412880cd0fbe1eec07782f1039e05ac13387ad0f6a1ecc3e188350f1621f427a8f1f0d4e1a940e681d50e721b7c384889b112a1fd43f491cd0ab5073e345850f0092004479487ad106a13d42a8847d04a209d4661416b81de00b4066807d0a1e1f7c3dd80630092004463b82d3074a329a077c0cd00fa1f7c016850f0f760944345804904ce221c3d687b50f661ee43e988350f1621f427a84f31e3e1a9c3528165039e073436f87390d5a324c17c82f706ba06443c787dd0fd221043b6886322ee42d429d82d90c1e0a6c0308278819b014c02480cc80c701240298063019b045c62a406380fa03bc345840b0a1e012402a8053005a003c0318c4518a6094405590bf0bd618b41f988350f561d64279853708421f8a031c76300fa018c12b862d0d16143c1f982670f5a20d40b587aa80c7012402a8063019a1d8c91780550092018c066862d0d16143c1f9883f0f5205ae279860b0816003c2f58537087a012465f41198156124490240cd84a20954633863f18b5018e024805500c6094463240638c5a1a2c1f981190f56018c0168dbd01de17ac345840b0a1e012402a800f07e620d427a84f30a6e10f40b580cd0eb210846308cbb04eb177c13340cd8156318c6488ca118ea32ec40983a5083e03345cd416b90223d9437181b50fde1fd40b587590156318c2ad81d5102505ae0b5842118c232ec40982d5039e03c410e4063805a36f4316868b0a1e0fcc12a827500c61eaa13ac25502331eb4133876280c702a412a87c31f86018c16040ef82321d8a031c3f3106a1d6427a84f302d603bc13a84211eca1fac03141198e4e0bc401680530092143c324863d0c5a1a2c1f982510d623d0408b81190f5a1ecc62c8c470f861eac43e8f311f363f0c35386a50cc21b8439c86ab10d21fac1d047278092014c3b186b10236045c62546b18a1e003c016804908161a2c31e86491e821ecc43e86a50d4e1ce4128862d07e61eb43d588350bd613d427985370dbe10f441b8c770d6209440548f9b0eb219840b580ef04ea10843b38726906f31ec66080a908421d6240fc2f90f8a46822eec5dd09e9204e78d8f288fc710f4628407d80fa1f7e024805318a901f603e87628d9b154c5fe407d805a094403e86cd0092075466847c98c7e19723dec63f07920b4a366c251005a099c28d868b022e1b323ddc1d31e363d023bbc63d08f51d8e024805518c91b363d687b50f6620d43c5887d09ea3c7c7a986a6881b0944133407d9e3e1e243d982668017192423e4009809e012402a8053005a004400785ff081a103c03d851b18aa178c2f08ceb00fa00242f185e11a92002c6bf46218b6a06f42df44f78b6a16fc278c1bd0ae9002e23e847b054a09943d6875b095a193c2a888350d16002c27b8537087a35ea005c2a504ca1eb43ad84ad0c9e002c6bd82a504ca1ed43bb8f4b096e360a004cd4b1b021a2c152846d08fa11ec3d687b50aa212b43ad88350ee6193c6be843d096e14dc6c384f7089e0404004808880fb01f46c7446d854a474203ec6211a9101ee2f285e30bc200b40098011001e0fcc275807b00fa11b46768cd704a21a2c7a687ad0f661f0c3ad883510fa3cc467084f119ce18cc3d5860b19ca10f429b86cd19ba1d8c66c8fad1e3a0e4418347638bca004c1d28f1d060d13c623e847b0aa212b4278864f0a6e10f4672446d88da363a366c2a50d16046c8e191d088db178c2f0846d1a91188615282650bbf1ec443b85bc88db0a9413287b110ee11b46bf85bd8c66124c329446d8d160a9413287ad106a1d6c23e847b0aa212b427a84f1001214dc21e91c51af50b560558633246501f62f18c59188a30ac3458f290f5a1ed43d988350eee21f435386a51e621be438086cf189e315c6268309189648642a8847d0b7a314c0e580ab0926035203dc5e30bc2))) (q (q (ReplayFast.packedGroup 6 0x2d496453138b2a2b52988c30f076d4c3e33584e8a61b09040a483811fb20824049808d036e06e4015825904be0c72985c22506954c2688f8530a60f199c32e5305889a30fa981c02102b54c061b1859524314bbe1b192eea5ff05741a752fd86f60f92321c643059d3d561b38fba814701340514f318b2a225a4cec3c7060626723f2c5a91e611e5e7aa87e510ba1e5c449851f0319489e913845aa5f742d441887fea5ab007421d50a781324b5226ac0f309aa429a962c36b2589140e281869aa5f308f426c85caa5ef03a457c52f589ce1a02979c22d03be0f72978cb231642119c59452ef826608dc1e0859d1f3a077e3fd87ff0f261e7c0ef52ed8b4e3dba909d21307854bae1d8912fa25e0eca92ac1c305a11dbe92a876ea5ab0e0496a52e9829206a2973c1bb078e0bec1d952e584b6097c1a441df83be0632078c7310e5a03c26bfc6731afd497e92f87fea5c70c0c1d94f3189fe3cc2970c1c707a94b7e22b82bca5bb438c8b58f9a9d4b3a9474684a51a414b6e1c08f9aa5a70da413e92d2a5b31cc439984fb0d354b5e025815aa5ab05440d452d385fe0d22968c54b0a8e05f421d51fb87f60fdc2a351a7a3f6469a88fc25f07f61a642fe4f1386de447c13e8f12a59f0dec1e783e4918f231446385fca59b23fc48085fc91fb23ec47e85fca5970dac84152c983da037a963c2ff06954b1617f9082a58710fc039834e8dc71b8c0da8558a583135c07590a6a57f13ec2a352bd8bfa13ec78e52bb84923f0295cc38d039d4ade2c98b20a56b06f410352b381fe08aa958c23312594abe2c6858f169505e62a681790a8d4ab605d82d0a5573f4c2ba52a99d7e110c7655091a122437e86f90b4a54f03cc853c16d214d171e2e3918aa4170d8c90550a7883a1ad4853509d8e764272749ce9308863a2a952cb3b1666134459852a395222a6c2688a9283c704cc0f152a18b5641ca94fc73f0b954a760688a3aa5370bec796529982fe0d3a94bc3cd219d4a562e084df15a53e2e1be8f8aa52705b429c529181024572947c079056d0dce1b986d2a51b087c2b850a7a14e12d2945c59707824862944c369064d4a1e2d6853482f305e4285528588363d6a941c27d06d20ad293cc16524f14a0617d8274a4ff08941a7527d82c63d5293dc5730ada07047e94f6b8e863dac77147e78e7e1f9a93cc41d0d5a14ea3f3c2390fcd3bbe2d185729d6f3adc777527780323a4293ac32306020f52939c11d030149c65ad85931685102620486049d230da41494129825208aa692ce911a4a346c2458d1ca4df49bc663848d188549be2458cc2a4db2bcc1b189cca4d7122c2035269838e06fc2854f59806611b4223805f1eb11dce3b98088a4cf05fc1a6526586f63eea931c04104c9498600d809ca407010490141059e06041292fc831096949761018ce4a4b708c41e08f9ca4b3212c3fc446f824e142a108c4f31491079640d846e83c7078c10881e483271cc43968716831f064c109818e83bf085c0ef525781a22a4292ac7e11ea93df62cb8fc31efa0792929d0171f120b9a928c43b01f20b9a927ca07174e0d8c5eb524d874a0c8a925c741211d492603882909e6b02d479a4dcf8172036a6e4c049013933e66e48cf9091a373a923c1c7076d491603a828ea47301c491c5243a3f2412c06e51918e8208dc8c852058e621cb49024eef9dde32d2920c6af02c6219a91fc06900ce0d3a91ec73f0472172a8dac00f236948ee80c8290a4730cf41485237849217628e2c011238948d659e8363163d46468b2919107b948ce1ab89cea4631cb439986d2a11f08dc847520b846e482a917c2030a6940fe81f85caa45b107429d5225847e482a90cd00f1ed23b8a905c743218e3b8a902c5ad0e2947e610180dca3cb049c28651dd8e5a1ccc3684dc3951a2a7c1de8a8a99e733cc6e1849319e133ce252848b19e5474605b80daa39b2d2c58a83bd1641471600c809ca3870ed48a781c301bd46b602180daa33f059484e516b80d610ea8abc68d022a0be28a6d1c70805452e08a8cd6a2772a7c51183c1151944be05f82d0a20324ac4a783bf12c5204e01c8812a1d71cc48a65097846a425a658c23b19611eee01c87baa1bb00f48cf482f89b220ba86bc36b22ad431611a914a913b08ec44e50bf8072099285ec3cf235942e62bf916aa16b03cc86b5091836a4242827c235209d3b560bd8ed4a1570a7c89d40ef82e603ba837c0412449408611890bc9f9b09148804fc3846642e27cdc2491ef53e5e3a4900c91230fb4448488f87da223a771c7431dc510ae271842a9f1b1d2c7e64f838082100a53dc51b14f52b4e56984d915b10b06054863505813db62ae847c9eb71b1c8974f4b8b523d2a7aac6af06653d4e2d291109e9b02dc05982ea9e9713e47984f438042004c0fc80d89e6306f42b84f298e661cc434d8aa29e3f01cc21c4f1b844a08841034ee18c2610ea4c6c06f0455133e267898d132a135c5fa498d89c213544c64ed585060d326ecce5f197b32240808d1099630f647c18fca995b32b42238cad197a11146584cad9bb232b275ac2b1014132b665e8cac9bb311342278eb48d6304543584cbd8892110c65e4dcb861a0c241044db7846e06326d8c25b07ee186c7bc4919846208ec11b89189b1f0adc6c3c669052535fe33785fc9afb1d0c7b647578496) (ReplayFast.packedGroup 6 0x54c8094fdf81e63f7a42fc7fb0ffe211442e918525f247bc784885ea82b1ae435b85fca8270f8410d87fb0f2644e2826c35f209950463a6901d0d6e1b4a831c23b20c5503e1bc907aa81b16b42e8540b8d761b42a04c23b0102418e831810aa80f139433594058ea61a123c6c78d02714136040915f209a3d9a6dbc1650e820f843fd8793108a36dc28d9174a27308d489c540388e2132aa00c45727bd4ffe1b18f66a7fb1aec2a653fb909e1a3441d53f9878e453a9fbcc89089a39129facb1f06c22cf29dcd3b905460a746c8531d886e4c749f9c6170e694fc67d78206882f180c20b53ef85aa0bb433b931ca7db051c09d9013045606e485453eba31e00ac809806905d93bd61ba8ef4a7d308ec1ef53e78cc643549e882e2a5ab418c0844f1982e6068a09acf19026923b62f892d491d723ac476802aa7cb17b498a53e3a73a356672385211ab14f8604f806500d613229dcd3b91b354f7e035809ea7bb014c20953db8c8a11da9ecc7310e5219fa9ebc7290e5e1b429eac74127a708fc86353d190621f3a9e7c2490e9e17629e6c74d0d0947068e08264a797088c7884a25877a28929e4c1d503b235429e3cab114520eec55c4aaf944e2b0c1df8aaea78b14848794dbd806e36f2997c73f265d2e7e3758b9e925b08d44964eef8dd23bba967c74b259d4b1e36092c6a5a71b04969527d86ba49f295fc6bf257d4036124900ca117198c84552c58d824b123f2c6ed0fc92676377899ca5431ba495052678d8e499a922c61b248905860b181609f7b4d747de5391a7224f1c9e28bbca78f0d4c1b08b8ea78b0d6c5be53c38c2a19b483c53c18546369a9dfc4bd1dc14ef63898326a7730a6c6f05389a7124ef49dc8bbca77b0d841b289fa88033cdc20053bb8946125468f53b986be285a9dbc0471fa14ed624a84831c814ece2b081c8a7630a6c90153af8c8211da91acb21246a28f275fcebf275b128c69f53ab80d63b826facdd1053637d29d4c19904554e9e6d3829b1bd54e962ff91a8a74701a49c153a1844a15c269cc4891a71294e2c48595183129365298273149933fe67f829b19e14e7e24e84a31c854e7628f851d1aa52e5e6ce829b1bc52a9e1ab8aa6957f2afc1a98361172d4e6e30a828ca733148c4f75397963e35f459d5395957235f456652f382664bca9c9ca8d153a0d5c544539195b62aec1ab8aa4a71f2a344de836315394e365448a9b137a457454e538b951a35f454d4b19957635f456c4aeb96322caa55fcbcb06b62e02554cabf15520d5c5754f2b9e56388290dca8d244a2a6a384c2370e11476605891d8962f2c9452083bb162d406e80d877680c301843d350f3a43601048795385a70a0e3a9c4c9c515b60d8c55d509986c20d6c58142a1854231a27c1d21b21323e0a9b1c32726c60c7a9c3c327270b0cdc19253838c2a0a3a865c29b21954e0672285211aad4dfe1518c5ca6fb1a2c353537b98d2317414b8c7ea6f332249bbcdeb0532369a9bac1c704e94dce728844719114dbe644829f1bd54c869b79320a6e332241528da699333a2c2268c989be337c414f8c9aa6df32242258e44a05b00fc290902ca6171a6498553679ca2110c7225233a4662c7a954d3672551469e8d389d2a6a315fc5fe523394760eec5894e9384b209a40154e87a34e48cc4f04b9f87920ed252ac1b303622e7a222ce930892111474349b19362295291ac3bb16293366093850693630d8c4d849ed99b24d441b189ec9b1748d44ea4d779b16145c6bb519d9ca239148ce8da6a6db1cc4399869aa6d734447228e571b4e123490149eb86ae0d8c4f55221822a4882288ce671c8a395c2888e64a6d34d947fa5367888a112471f50c7a18e3d9a9b2c6cf1c514d8e090815aa6c308fc9afc7430b963da482f4b19948e0eec58c483986d24b9441c483786d24b940bf9267258e20da92acffd24aa3f529aec3f707ea117a9adc12d0a61295652a835513714d660928306a6af0c1c1925355a27a16ea9a9c8011dc54d4666c8b96a64f0704993534f89fe16fa74cc48d1d314d3641490d4a697026415d5339a6720aea9a4c2250452031477e53478b4e1c52829c23d01a21654829427b80c209ea9a2c1570419229e39c88a6a6871694839478d8f1a21ca997c741265d2dce07580e916e54d0627385d0a67f0af419e82b6925b08dc116892ca67b167c4ca4e9f8d9e3a7a94fc23d253d4cee11f85caa673026427450319d9640c41494105820a1722985c12d0a1525f60b98eca92db0bec98583b292cf010c04e491f92da247c1b1835d12cd25b64be892906aa25b299bc21f0bad4cd6091852aa66718d43d3531f99924c7c74f533185fe1a6a4d8c9b506ae26c2675cd49007233aa997c73917993a5674a84431d19171e2cb85c682530bfc18f4125824a04a2996c12302b54cae6948eab091a3a9a198c16306614ca6309843e9af312346bc50ab8f7242aa993c5750ae614042df4ecb80e2361a65fcecb089e111465f4ecb9992111c76553259daa45ba991cea7089a329a990ccc9089a3afa98fc1891b054c7630984368507007400c800f05063bfc03b51fb86d2361a8b6d1fb22d93b6e7688ebf1db2144476d4fbd9f7a184c22f4f7d84663df298dc73d18514c662cf858b18094c5e320847aa52b02d4059822a92834a544a084d1127d4c56037843aa593)) (q (ReplayFast.packedGroup 6 0x37be1b3824721ae3d5a6d7c755208136b626c8df49ac719ac9944d61813a011c15a4009882600242084d5f8c7e35ea6aec747205d31660b9924890d721ac62c8939010e247262cc085010626f2435ca8f12a602044ea48158d8e4a62409c55d26151e9ea3e90168c9f4a744a94563896e50ba27ac00b1fc611e2211c0bd097611e2054c56327b5018e2528e6f094e018c0548d6327ba14a474040a9893e39ec2498e7700c6358c2538e81208a14a42f185e50c06488c22c844101520fbc249860b1cfe36cc649864f0d160a94061886b18b23822054c063093e124c25380a9084613d403d8e7d081e358227acd5d081e39d2211ce791abe103e29493dc80f748a425b8415001e00448ea843a80c701ec03180a99b5a3d62031c493093e018c008807b082a39dc73992291cf501ee031807b006e127c249949f0a4602a46d994431c32182c1f780a5022e1a2c73d8e7708b2030c6498e0900be095499940a980f6527c291850f04a210343d687b310fa0fbc3058e7f0d16479c9be406380f6129c7848f591cfe103c031862d006e124c1f981170846017c73b860b0c923824345825501521e9a211ce7300c6124c20788130bc617ac2299443082a36bc00784b70875103e24f8e7b00c6178c211406380c601eca4f85231cfd018e207849f00c639ec211c83f1925018e24f8e7b00c6110403d81170a1e124c6f7805f1cee11f423d860b0aa212b4211881509e937be0318dad88a639ca031c49f1cf601ec2879443081e105403191fd092636b4409c07b0a1e124c409805d1bde39dc9f38e729b5b36bc8268daca3fb017c8fe440f80f6129c2078e7f1e13148c740440f87ea01ec20785e91e1200ac02c86030a1e47f66d98813822e0fcc01b8251081a204c8fe87ac9e1301ec301850f0926129c7848e77021e11f42a88db3081a1eb441a84f51cfd3c26291850108fa39e203dc07b002610642f18413004252644f78f089eb3127c73d407b893e39eca4e949700f652644f78453006e36cc73f8f591ce501eea4c807913de04bc32680c70822104c03d8e7ea92f526c24984a7292d527e2538e80a93b526c24984a7292e146c73f4f5984a211b41f9811700be3d643d680cb0eb1525e73b94971d01526ea4c89ef0be6179420c841100223c2624f84931cf6193e22084531ce636cc73b82a508f63c24256864ea933324c24f91591cf5525e2ae850aa92b09f4176540f8d7a503aa49c5911af947d60b191f524f947c60d883bf03c10e2e3a8838aa1c30d548704f59854a3d62445d1f1111509de3e982530d1a04543d5875904ee335aa48d0d1060d523e1148548a91b1d4c83a543f8c020af27b6c5351eda14c210acdf91c220e4c70f410d808a50fa083c107042a0432a45c51f1bad522611283b2a5fb1d5497e50f98e7a06cc2c590f8a90f1b0417f834ea1fb172487e855a9e0f122c78354858eaa0f92971c6ef25c5414e26f905287c70d9c1f1548381fa11bea10846ea9030d847b353a386ce499a939c297053231fa150c2a11bc1440e1bf86d6831f063c11b910285ef046c17b51a78e664e8c1a64e998c7a11f26dbc2371b6d3a26939822a9a3f17dc2f4865c9a3b3a2468d8d1f09023472744ce991d16121c7444e9989323a62743ce87234d51fe2f0843ca8fb3c7477c547b9eb6491493354798ea619b439a46d98e9a0ddc36c547785fa0d1aa3ad0e7040951ce04c81a884f32a8c33f40d381a609e2a38c03703a6035278bcf17217d51be5838b2106ae2d22826c4b708f53a1e1eb8e86924f08dc11d892690bf1ffc42e917d0ff621143c983630e7e46140b2904d22be017c42f546d86d641ea953c663254d51ae1a993c984e6378266dd3c919b6075c683546994d6300c2cb8bfea8870154a21406184a60182864c1170a3613d634584f48ebb0a9423690c90eb9519e3aa867e909706f412285a50411210e4258842a8cb2a8c34241c1838a0702a22c0432889518e0ba946184820692a2fc22322cd516e0e390890a12516aa2ec1c728b71bd41d9438b8716091c1f3519988b6466423054598cd6130a95fc053083107060e0802aa2b70e140d4447589f24afc8ad85490e5e1b0c1128f010bfa11d42ba540d8e9e1b4299bc749281942260e390888de31d242d193371ddd1bb637686f10bf9515e33584c6a8ab030423e530380224c0aa29c4410829514631d863d0ad9513e22a91a8a89b1d34a05544b899a1a02a24c5251fc9511e2929222a88b02e401554438c061052a20c0b30172131aa1fc123005550f63a985d0a8771d4c34142f78d1e0bdaa1cc74b07c94f9e25b8453285d21ae43591ee9ed703cc9f3476f847e3daa088c113022204543b74553808e01a42a9400b8186002aa17c075285d50de1e9871ca86b1aec36954339dd60a4aa18cd31088634daa17c61b08753e667cc8f40a8531d54336902f1f3e3eec1b3837b079e0f1444a9427189e50a2a16c6c30a9944de1fd84fd20250ea61d49136a82f19b4788941705d126de5148081136d50ae04089f4a8530ba417580f90521509e00c80f505223c42a12c687283611eaa11ce6b1cb2124c68954218d2a1a4439a454f8d7e1cd434a854e9e133c248f7541f8bfe1052a0ec7770d0e506e07a82eaa833148c83b541781ea0b4a503ca0712fe020456250718476135c83841558286055480952f98282) (ReplayFast.packedGroup 6 0x1aa48c982370d5a231ca0792cc90a3119c479484da9f2239a3ecc1bd0b5241a23e6c48f196d1aa6470825f04b609746f18dfb1c2609cc16d82d90736238c8c9821d0c1f1aa497f455b8482052c10441af86be0d4c0a488c8800b4bf4470825f04ba538c1d883af24fe1b740d7821f0376183c48788df120e245446b835304e600143e6855b0b1224423e6c8e1109a21443e688011fbe3d9c4898fbf122d001630788df24fe241c1c888e104e6097c12c825b04ba378c6c88ddb1bbe3eb43e387c30fb21eb4002460f84be09741d781bb0c1e2342002c0051e81183e97e860f0782239a307c8e11b26183c13988da9b2749fc471460f84b609646c9825f04ba37741d781bb29c60e4497e88e711ee23442c5823121f2183c01c8f99234149fe12f825b04ba0ec41d7872f24fd4bf697e9504aa17097c12d836f06920d1c39583e784420f9aa82c01d002a236ca8281830136219aa82c5fb0bd217dc2f89505118d542639d85caa9db007400a94ecaa0f007412c825b002a408c6ce8de301360a64640550584be09641be831eaa07097c12c837f063d23364f3801f11994ff60ba93fc90cf096412d9378865b097c12d815d065a238c1b48346865f0e74196832f10cd22dea54860f116d54061e994c6a9ff03ac83154fd82920c72a7dc59720b953e61de88e4a9ef23441dd88e4a9eb03ac91654f38e92168c3748714916f22fca7188b6a9e30ef49f4540986be5022470c8e11fff096c12e88a49087210c7ff4025836608bc01254ef804617dc00a84e709ca507c23d85dea9db026c95d809ea9d715dca5854e98dd21c62a73c1510645538e0e394e2a5e7097c12e83c91ff948b63a09062a2fb1d0c83143e38e5e1cac1e283e307651c9620e8829108212d4392922ca2e74bcc8be50dd82c61e4c3f0818d24fa04bc8b94fa7807e3e9a0c5c2350316040a206c29b21b904d6206803d02694f3e35c861ca76b4f740d2500b8092027a308c611276a39642408e468c23395473084891c85018630880608b3b16142ce8591184d336e66d900a9ad713949e74d279a4e3abc0ea8d6aa9cb08cc118822f12f5538e12f825d0dea0edaa70c231045e22e2082c2330b2a137c0688104a9bf15d42b786e90b7d536e00b822901ee03ec0d5810d034d535e6868e41094a396aa44c1891911135633184d4a7a71d3436846b58e864f4a1bcc6bd06f2073a276c6b509d949ce93982a0a6bb1cc438c52f39e06200a8c0c6bd2301487e0d9921e8f2f08e40b187969e0f39ac7838e58a5271cbc38c4fa9a9523ea4807512986a23eea87bc74106c64bca276c4ed252540fe26894daa07b1ffc3c08802a02308e481f500d88ce3b427aec66b0cfd3a6e3a4900c9d1b40f4449490185f60c72478c2711fbd1f161e391288d1f1a3c3e245f9848208142fac225034d17be39e90628bcf107484543f9a1ee4fa21fbc4671eb90fd614c8c7c804b03443d2401f8d7a0d2200bc01f07ea0fdc00b802505623a3436b86cf1201005e1fb9011002e0fe41fb801f0bf2179c2fa85ef05623a6c36b86cf2599005e00b848d11e11f1608d82f987260be43e28fac804b40441fb4017804a005c06d8d1087f70e0404f43f787f60fd41fb93669a8b067c04e4d3b9a8a34ec75d84931a610fee9ae8da707f643cc28b8e649a77122c69d535d87ea391200fd4d726ba007a69dc4a51a7523ae17d8349068e1cbca4446d98d7a1b62014c48d1a21007e0128029003e005c4754cc3996a330c2458cd2a9bb39142458e569103194c79b888084f7184413d54db8af64242a6cc2010a6120ae85a84671056208c25454d787ea0fdc75b54d58efe216c2e45167848e459aa69c33f05210f8e10f83e68487090c1e683e2a2cb1f848b254d1879e50e28f8c755205d14e606891f089df0bec18f41698eb205a42778538a99f08941108208a99b3b7428b8ec6a99705d42a453418ea64d02a64c6eb0e31208607e8820a98f09040a48208a98b1d1c38c54c38bc217b413c54c18d2a1412a5fd09b27ba081aa5ec243079a08229f6d38f27d9493677c912aa2a349341934cf984824542679ccf319f152ee02193dea56b090495a54b98e1e1c2c39a5355a6aa16faa5bc4b70eed52d63aa8f8aa967508428554b18ea6412aa57cfbf22d552b63868894a9573c9410354a9877a462a53ac57b0b2a163453a54a7a10e16eaa52c55f0ded528e2c9858d15c552861ff84509d7f19ac9d546398c7218ec39a4e7d9cfa3afc24e8d30a93f163c56e549da52a4aca86bc37d1ead0fa686b83e8a93719b473b4def86d637bc123872b07d5526633885fd0c7e0baaa4bc63d1ed9522e17d83d4a8fb1c2c29a4d49a91635229f6ca9b151a288c9458a9ea7cf3c2c3d353ad83fe4442239c0f708e54df609e81a6a66709049f681a6a653088c0d352bda2561a1a94ec4fd0a614a6630b86bb087d492624c803b080540ae81586a6a45315742dd52238b7e16ec90bc55d0a61436e86d85bea3fb4c9c2dd4e098c7e38225e0c4d31781479e1fb842d2579435e11182ec85fb0bf4796504d82923cf27e2c3cd1f893d667a680da9e1300ec740c60d229939de3a386849ceb39dc73a4e7d892a4eb273cc64d0d0139de240848d1a7d39d676884991a7539ce39587330d0938661c992170585382662782cf01760bb2239c473098d37d602382ad01c1)))) (q (q (q (ReplayFast.packedGroup 6 0x22ba23fc38101390fde44e9265065a00141ea94e307ed0cb644e88bd115a00142f480230bee005406b83d529c611fc428800507aa538c47080e904be096c6f48e1711ee234448188e7065a08bc90f48bf822a423245ec8ad29da00142f480230bee005406b83d529c611fc45e885189ce105468f88ef29ae214447b48bd84b2096c13788da915b4994433d4ed10ce236a1fbc8e1117622b445e88c3117e437c1fb489da32622cc47788f311ce22748308902913b238400283b90e7a22749f487ff0ff220c443f90b521aa23dc249849129c6235c4725193879a0012296ca530349050e28081430a592636039898c9eeb03447ba51918e960f3c38c517d9f3a081a8b7c0c30c920b4289fc2411fce0812896c0fb0055416e1b5905aa23309040a481a48ab716a40de855aa21706cc7db925924b543f60d9823321f9222e151888b241143e605c90e7809e036a86ec6e90e2d42a6396822b1dd605cc5298f4d0525425e2928fd6a11b09448e048438b421754110913c8c27184c9f944ed908613b200bc017266541c600b9498a0d3005ca615031802e44b2086c0170219407600b94448ddb005c3764475802e11d213cc01704f1070600b81c0a027005ca3a4fad802e51927d4c01727d5055600b81549f3b005c8734f99802e50427cac01728293e1600b92f89ef3005c8464f65802e4d2241cc017107120de00b88369d27005c7494283802e0a0a794c01726493c0600b930c9aff005c6bf4eff802e3ca277ec01722dd38ce00b90a89bf7005c89f4671802e19c26eec0172215364e00b901c9547005c55148a3802e228a33ac0170ce9345e00b8f9499fb005c7c24cb1802e3de2637c0171dfd294e00b8efc9363005c780402b802e00aa2fec0170bf9249e34384f5275e506a48bc663196124461e78902918f17ec2f485f70be2238c463825f04b60dac4f3490d807633da485c6bb039d24261148149034d241639e8fa88b8f08cc2e346a98bca1aa2476c23b07c1237e39e94f087ef161c1fb48d78e7a52a2466c3c121f1232e3749346899f133c95248c981d641c2453c74326752196336949490c708fc493476d82ee51da337c6b719c111ce337847280f7114c03d441780aa105a38dc01705ae238480945c78e76171a354c5ed2611058612b81608c2b0f5c4d8439d86c6492a1cbc4e1212d0e562cd8a5285bb08b445342db8c2a40c210ac35d218906d61aa9190835f3f8c929401f879a239a002c01f05b600140d7821511f623bc459823d09be433c9af88e6835f001416d85f7004611ec950801f11de23cc47b84671c65007e38d88b3003e237c0d781b504762384074825f04b6236c16e839d118a23fc3a0836307c21ffc10e816302ca238c40a88f4835f00143a382db200e23da00fd2fd0e3623840d7801f0d52241210ac4e50b61007e10a825f04b620541b581af25fa242c00f829511c222cc074871b003a0054465809b046a02040b2911904be09741cb839518dd085697e81af003e1c6c12f825d0429007e16d825f04b20d4400f94fd1195007e1a8825f04b60d641b28905003e24320d7c25f04b61db41a8835f06c223341a882db04be09640d7831c8edb22cc47080e904b2096c3b6886326ee45f2431c8b309be23ba354c2730d511db616d800520c223ea1cec25f04b20e0c18f4399a47a0d7486e885885bb0b6c12f82590292235a16dc8d111660b6c7cf825f04ba00147fe88e5073a239c16e82db0366238411780e9000a05743b6821d07321fdc3e787ef11c64fa41ec8f650e420cac7e5415d8aa2097c12d815d10c6238c40a834711ea05941b588c490c705742fd802702c605b446288f51d36092495d850b1f7e23b42a4439d800a0b6c3a48023002a0e7406b871b10ca238c47b81630b46218c197486591ce06c41ce88e105ba08bc074825f0046096c00a80d711c623bc0688d1719fa0cac488439d91ce0b7411782db04be008c12d8015102a035c1ce8399000a1d2447b88f50b460cbc0b28863918a23bca77860e8e37001412f825d1ffa2392307c2490bad0e76002825f04ba3ff40d888e487332384074825f04b61db43fb93e907b21d041a8801f11fd0cbe3a4871a85bb0b7419783bb11cd0cbe12f825d000a3ff416e94f712110b767cf82db922e097c12e80051ffa238412d88e511a223ec0d8823305ba23246f1839d05b60b6419788e30c1e239c3a5950b2a0e236a197c8e105b20b6c139832f11b61d0c6c942dd91a208cc12f825d000a3ff447281b111c20964a7b83930732239c7c69503118a23fc39f886306a20d9c47186af21ba47d416e886490c7097c12c831e8c1f097c12d874320be1ffc3fb821d0c1e218a6c9d2cf11cd245e01180151166035c468825d1a02245606888ee92271ffc1ec4911a43a0f62426d05f27d22302210c73d27d240844564005a5fa097c12e88df1206001442683c1075e06ec46840058842240c46f80050bf617a42fb85f112220e04463491186d20d4411b8f9d0ff60e0c47f825921ba238a210c4210009243e3a99236920f1d4c7b048dfa5fa239a46bc38106390dde12f825b06ee007a464c25f1c25001697e800511cd1aa612f825b04ba376c1c98dde800b238446d800525fa17ec12f82590bd217dc12d85f104ba240c472884d0e7a378c6ce8dfb04e60b6c14b88e307b620543ff87f711ea) (ReplayFast.packedGroup 6 0x25a44c4835712e527764e789cd13aa276495389dc9e2f198c4174f0d92a225341ab89609da303041154e7b838215c273cc0c50055393e376856c9aef35dc8d5476b8ed609ea706c6331e2d0fce1f783f31c9d079631981e496bb030405e8f24961f3b6473d8e0d1d5a1a3c76844d596ba2cfc5a98b0116ca13545874e198dda15ca6f4c63307e21a2c7a28f269857419c2864119822e075401b8119185535de833876694d7049c0154791838606fc01545458a8a1e4206cc04b032a066c94a8a6b01b2079c7c94b8f86aa0d8c5c74d73a5524eac9904d6184d6197268fc2d51f1202649224c0782e608aa601d23d1ed24ffa5fec6ab26152ee609e814d0e350a8617d83c505412aae16281c3216e0baa536c5ff20e129ae00a9295009638cc06c49b38e92424a4cfc53f0abe15844884915a20a4ed2488c735131a4efa44dc16d11364212481c24911ff05d40d348fd8e360bba47dc4b7202d23de22682a518c523d629287dc91e7180c02a945287570eac1154177a2fe05dc28648ef8a4240cc42748e79aee144c28e8d7291cb02fc11543738d7a0dca471c3691e51235e23d84790c8a15c246ac2a726fd231e1208f1b034d2316a1091e491830d8462647df8e8e1b5439786b91f321c5a352c98d087518a635287df0c510e961d282fb155522ee1588fd0853309cc7b540c9933e2fdc4cb84d91811022e34580c8806700cc14c808a86571a34195914b1e1a482245cd2e30bf922de2529202902300841694119902220d408c48b380421432407cf23007e203a455c44318c521361b091ea8ff300f4865479f90b61dfc29c476982ae52f23b2c9990afa264a378c04323fe027a330cbb90afa2efa2fbcadd0afa2b5a2ebc019013d145e2798c051816160c5ff44f389e6163c2bc8c0689e7300c2be8bfc8843059480844138afe165c60343f987f216449a843f994da15e453543f78e921bac30943e78826104400785e108750f8e2c98d7c874319dca41439b836a058c138928f07390dde33089b3077a26d2179d28304fa4b4c134826b0eda0ace338903085430d9c1f1896d06961ca41f342978022006405f809b03b706849d441618086441a09ac5930edd035e9228f5a819f358405040cd8d1a1c0c31a86a711061f0c3e98e188193010428b902a804b147425087010eca101a00fc5271889007618383090d55005600a88e1116603a406b8025095a00141dc825f04ba22ac48188e507ee0f1c1e288d1116e239c466858b03661cf4210921f01a2032406783f90ffe1fd48368fb70ed2146c3458df702c2033200ac1db11c222cc06b8295000a096412d8391003e072c1ea801500f2020437888c706fa09cc9398d90802b23840ed801f002a072c00280d707220f5414a801d04b604d41398c6901360df42798de106b623fa09ac1db003e00540e5800501ae0e441ea8295003a096412d88c711c6060c1b3809b26f5007e09a801f11a104d60ed88b3052e238403c8081026a09cc4634135800a097c12c825b1bbe3644150831702690a5e00280d707220f5c1ea81db052a097c00e825904b6005414b8ddf1b2231a404d8183029204d609a88c6852f076c4708295003a096400a8273052e3174159809a852f076c4708273116608ec14a80050772097c00e825d002a0a5c1ec87ff0566026c6368c7d07360e82159c183118d04d66a682f30269035e06b800507a6234206bc005079e538445986f905661e0401181cb002a035c0ed88e104b2096c074891506ed0e8647080e904be096c13988c711c6205489888f486ef33bc8408cfa8567076c3ff88b3000a0ee43fc904f07b20d4c46341db9166001442683d303b623420f0c3830dad076e46d82b3000a21341e792f307a61fe445b88e101d20ee42fd85e90bee17c447281b103b61f3c3f787ff27d20f6438f87210e820e8417192cd06560ddc47141dba5e623940d88005079e0f4c45b8025000a0ee42fd85e90bee17c40ed88fd0e86414c47741db8e8e139448a87810f3e23840748005077207840ed81030aee08742eb81850492231245bc23b045e2352426c2b312051fe6002891111cd007e00f80048567236c46b82b30df2009447b88bb056623cc45c873d000a0ee4460884d0b2608fc3fc887f1cf222da479d0ed0049235e46d82b30df2009447788d711e623de68f943a91af1be468f80250eaa1a0a159c02509c6009445984e50566235a479c8e7000a0ee443388fa91af00141dc85fb0bd217dc2f888ef11fa219c47342b3803a096412d8015070e0dec04e82b29187129c72448bd8cd622be2718684915b09247df489d887a32b2433c4df10a3164c82e46f1918a020446d4539847a0422196c58b2215093e117859f0a71009647988b3004a134c477415d89f21522012c15d065a009412788fb11a20fdc00283b90afe4174473424f82ba093a1fbc8e529c623da127c005078a23920aec32d004a22cc0ae88fb049e234445590ba82bb009447d815d12220012196c005079a009447388fb000a0ee49b0415d800a0ee49b088e6804b2274196815d004617dc23d86f111c222cc46888ef11ee03a4012415d90ce0fdc00a85e909ce105401180d710a100960ae802490a317dc011847b11de535c47994f308ce23da1fbc4e70ea6001400e825904b6005438982b715820272196c25904b60cb41fb94ed26f2)) (q (ReplayFast.packedGroup 6 0x2deaaa6c3850dad552e3758b7aaa931ba439a55478d6a2d8a369c6bd0da555164eb84d113b1550e4f1859313ad27464f183bd13a155060a08153005554fe3a0873d16cd535e39a81bb29ad54e60b29538aa7b2cfc1e08a3aaa7717fc32e84150dd2004474c553983221c943c7414d829a04f40155537801e3f4284cd099165a0d4c58644018802194aa9ac6c50c3954cea998b2d06be2782a99c36106ca274aa98c4d116992e6e7ce8b9a9f332c7c9b08b3a8dab3e6435c86d4aa5f3f6c146552d963e489459d52ef96ca277c5b18b5725de291a06bc0d710294abe5968b2f0d3e2c92938d2af24e154ae7608ebd1a653ac65688acd0b2e28a26e0c42d085e4dfa28acdc1054a32a208ccd6d1d663ac46948eab0a2a0462a94c225018a31baa93cf9d1d11549617d83ae945f164c5175523864a54862849008aa3f0704a2a531380421dda5c2c325182a0c1a1accac306b22e128b8c7cb22e134b66a6902d1bc912563a693128907127424184951a59536629a853103de15842dd51319f2644c2989ce730da14b2e5db936117fd45c61398fde9b6f0f54602c2fb259529d61fc8c0517fe161453743f994ea0fe2577c5912625235646a917095cb2bbc4e58ac315c62b941b18db6a777006421f4a2f8b3e28ba2a7c54f285a17f285ac6c30c393a862fe896b8d8625aa713c5bb29b216d26f0d3bb1d42126469141c3818a3e740e183d4873b05941ce4c999a0a389c71093b9216a378253fca7f1cbd2a9656d89c5154a457456c4a7f9cae120c73341ad835a320a2bcc57914fd01ce0398175087d325e6b19440889332642278449192d047608e81270a6144be1ea82fb076d3f3e14f8fce97371e441ea42cda25e0b3240ec42f005502c631b80b0895f0f541849246816302c4257881d1735547632382ce80c30fbc030551ba3ba19faa3bcaed26c22b0a754cad926c22aea736d47705a135be7548d6f204e39b28fbc5e123ed54661879246aa2f11dca8b8478859b0b3c16695178bc60044070517fa85e10dc78f917eaa2b2054a178f5a8fc70a343f1828aa7bb05449ee55138b2a35f2a88c88d1a4a543e4e28ad915b6300c55d550d889a3232a85c30f062a0d2aa83d02f21dd26ee1bb89baaa0b16cc29a5503850a53e25bdc7470e2d27a65bd8a0f13d20d5c4fc54fd8892391234bc697063d53e632c865b1962514aa7bc70d0c7619728ebc65b29553a4644a8e909ceb39d4722432b9aae37ac1958e1a97171d1c32d8fac96f72dec1aa83631715474e14994ad1ed12df601f8d4693d7475c5be89eb13f52df65be91d2a65308a499454f1989e0f243e45311a6220f52407c521101d53be29f87348c97192c2fe4fa99f520f529a7d34f0b7553b605c84ca9daf5084298448989123b5aa71c145005552ae7ca86d09a7b1d1ca5587348db30ad403486d9056912062408d3c8d47169c35154e1a35614ca923c6f5248d535e31c86f6a9a71d1c33f537783ee4dda749c30f076e070c0df8e9281bf4a5406f533380324ccaa61c98d087d52ae309843d0d7e364aa54d01905255266a108fd28ea34ea4a56843a86e71d441b95495931a10f2a43ceeb0515520ea218eb6a8ef178c20a547584464ab42f594328f7f088c5dc87bea8cb19643a3865b0e1a514e3628734a88b0ba4175806d2829268e00c89a2a8770d34184834ea8371af41b686d4955b0d54556530194622b0c4e58aef15da4c0456e54159fb60a42a08c7351fb61b1414850ffa1fe45d297fc52111cd3ea618483b6979718ec37785fc9347003c7d449a1a1b21b0c2fe499b843204124bcc97312d248944c3496b885a1872499c4d91769226e4998979130625ac4d1899b134208c40d9889a97032e0497f8bca9a2f117c23184e3202d238633682d711c2196c68b540f8bfe1f229f9c23912414fae3a984e70d094ed61d487348a071bb42814d81809a47426bcc1271fa52e3e18d853496fb2e3c5be4ced9af23602673cce319da122c6734b7d86ba2df29d5c5210a3e3b1a9d4c61308751b1636286c10bf94dfe376937b838215ca9bbd20f01b6060494a46458c8a1cd29afc24129554d46632844d1b894d2670482e8a68f18fc2fe533b874a0c8a999c021030118a63058628a64b1cd41db90d10d914c3638687110e691b3636685e31f0d3d663368f58a613006c04f4f59809a3d62982c6010cb94bfe1ae8a008a8b01cc2a252fd817603fa97cc241040920ee41d8138a5e7197437285fca5a73e5436952cda60a34c2952d23123193a0e3678e82a51f1c64397861d196149fe31c94b90cb949ce0608776a4b73ff408f8d60a4b31b2431c5253800a089c1118f850409492e30c94d2a4931d1c0c9c1930cfd487e8688343243b18e42fe5209a02e117a8fac22b18de50ca45cc00504d622e27d4c01b1f5147ae11382230411479602791c78cda3d628e0c1f903da08aa7afc16b1ebe16d28d0d0d10649464e0228326a29b526c32e5131830208aa885c5ff0cb9441e305914c9a2f3e5468b50eda90e0e3a86fc04f23a1432e1579078a177413c23050b78342066494a50b58c1a471c924509390e61edc931508d856e421644a8292a10305ac44a504f86d246fa7e7c05d0c1a3f3a819c04323a13ed687583b49f131d3491886848db31d347da86d91ed33f6c1494f45a52a036a79ecf9d04553ca65298f3c92d3) (ReplayFast.packedGroup 6 0x2a7c1df8a8a9a5b36749018e2e9a4b343c6aa81d317f534767ed85fc97f7390c70b88ef1aa929c64778d98873b2edc6008a13073a2fea4e3cc0d177a0f04538488d80263f823fcc5350a62168428646439a923e0c6ba41afa48a186c0d744018c661002195c50f2a41026e05089c709c60cac3438459013654ac69d809b06561fe49e0875507ca519c81783c50c851fe604d832b1ec61fe43aa950728cd1fe61a889c70142138c273957a8c4b1cf4a7f45db99d600dc67a409b8656271c33c80a108b211047b193b72286268c04d802d008a347436b888d0d964e042ed86251bca367c3fc8d528bb7176c3068d2c9a3b271c33c8f630656450c4d1809b008a313c9db9151138e19e47b1832b2286268c04d8045189e4edc33d8d1d071e0f141f48325075a505268ec9c70cf23d8c19591431346026c02293b70cf648fc19f93b5270d1896312840486570cac3a68d1d276e546a68ec32b0dae0cac05089c708ae116444686cb274e46725c1c531064a04b400e850c911b1d34034924b0da10cae5c188a50142271c271845909ce13347b18d1d271a011c9db80e10bc611ec9fd888d0eaa0f94187831b27020cac714488d911a5444692946aa7f74e3405089c7276e116418c831506164e0484b538d9a3a2e0c05089c709ce133403c93a7271934765c180a1138e138c22c84411ec648fc68e8047276e461c4ff523f8142271c271845908823d8c68e8047276e026c8c3830b247d347668e93a71b4e39146888777116e39a268ecd1d0053395c0148e449ff345cc7144b838142271c5c18ff908b22a929f8c221040929b67ff8a6c8fbf0e0c3ef50fd8afe43f2179c36905e54ee611194da8f2f0d743cb53b1a57652ba838cfff20e148be0fe922e910312944405013800a404a240c4cd090137f630b8dfca71f1cacaaf518f8c7a54ea470c65911c10b9617294749a3f186c68f48ef807e23ba209c5950825050e2d481429f4f14847d35031a31e40c2972c52127f520de36388368d5317cc35446759ffe19d2377c6ef2af122a611988a8955703d455549c18e7e2702970c459274943b604b8091002a00aa129c65b0cb200542fe40d384a6034a440c63511013e261e494c89dfb09049f84dada5ca3bf264cd2e1225d271e7b191ad0d024edc0508f63002a271c64c80490bfe026c033842b00d21ddc24a8dad0ea63e448768fac9b5b2b4c5488b4712aa36b45a04d1d9b4e39149d88dea9933326434093b71cea0284220938e926725d44998bba99331a049db8f6301421ddc215809b008a2a962209556938f1a049db8f630142271c024809b085601a43bb8ad32a9d271e7398681276e3d8c03c89c70eaa3eec1f590ad044219ac9e19317069a4ee47c48e75154925064a08ad8938f1a049db80a108823d8c4e3866b27864c5c64c8e7524624e224e3c681276e3d8c05086850e9a116c035809b008a271c68e93c1a71238a24e3d497270238a49e089c6aaf72d1c4aa8b211682136435a554fa7722a4268ed1731a391fe630687f8816339447028e5f1cae02c46f54ad39a22397c2438e56954b24fc5698aa4aa673af4abd8a769ec700447b14db7aa9e2cb200bcc59002e36da8ffc04323fe026a9c7cda71f0639128b9d533271d35d6763851f1ae9425e71c8d959cd2386c0668e04909b3654200464b802a192a1adc84d16fe0d6c5e2429781760a5a82ac0bb017e3c927bccf111d832ee49944e978a6214d42d4850c9d1f13848b945d78022175a6f6c0051c664be2246c5750ae6148c2df448389023b4c6a0848d1d81120624184808933126468a90551a1d126624c8e43094a398a24cc49f093239226ddc019051d271e5708abd06c6271a6dccdb918c63a2a68dc5bf0b7615842984b818aea425c70c49ffa5ca3de2445cedd1bae1a2c44549fd9cce34442488e5693e715d42918e1893cb27fc4f98a0113ca40fc4fe4aada8860af224ecde1155a127468d48ab9b763a3c4558e9693db27b45c04aa795c22a9c55e40618d1a01826f1ca2915a20f0455c4a4d949a37b255bc29d1bc52abe2cb8bd8944f05d42a74a25944e2892556cde11d1d0d661ac8a0494632ab44e54a27955e0f041dd8ab6944b28c45128a26aaf7166c2cf8c20aaf30c0c1d852d9a5b22a8aabbcb99073630a2abac71d21ba16daab9c5bf0bbd1a6e376869aaae30eb419254a79362152a325caa30c954bfea6c94a70a6945563a3951a9d8b4bfc76288e69d7b17048aa8ebcaa571d34a8d4ebda8d2163c2c88a72890354ac75e8480a1b32cf458f83571609364e32d87471b2632c486c556f95461cd2ab6c9df16c60d8c595556b98ce3eb2a81c74704b6540a4d0c9a10e6941a63a69068a1770abc85d556989b62a42ab3c3c92a9527465b383bd1635171e4e889d2877f0efc2e3556589a21ad2aa1c9d313be2744aa14ce19f2a33828fbc28d23ee0a2aab1cb3b0d6a2c7aab0c66d2735557e12d872f0d8a226223cc0c108f151aea358b20aabb3bac147555b96922d1c4eb886d168955669388b56a5df5564957927125dd4ade95b8b2eaab34abc90c92ee9cfb39f473354d7837a535aaabd3811b4e43cc72255558abe16d2a98cb572a622d0aaa9c3c1244951ae57b946b160d5516585827315f9550eaa195450edd55461df8b10aa9f29241e08b66963b0eec58e466f8cde338439786b91b26))) (q (q (ReplayFast.packedGroup 6 0x527c56a4aa78576410a1adc35b154d3d767ae84e8ab0b006498b5583964235f45a3558181a24b32528ca5106ae299aabfc95f01a2291a60fc4e30d052f0e124900097232f0c5c88357183d22de7168e211b3622dc682557d96562d8c1ab8b0aaaf3263411586a501ee00aa5c3cb87174e0d5c5eb55718c9e48cc683554f8d8a41ea844d4992111434e5848b5906ae2c92472c0bb11c93d3e26d84dd12bd195e869954e84c7195c7a78262aad34a54797464f8c9e2cc29ddc47327752f165c9835517892dfe1ae836316fd1aee35c86baaacb12ec1155549a53200643bb537781b600649bb54ed935e0d5451a52f7965e1ad45b252d993924bdc085494795361ad454644d9948e24ac26c8a3e8e0338f43808e3a8d2f1a5c5024945816653b249dc01525b123de6438da511ee390a48dc93b128e246c4a2952984720e62241c48312f531fe63f8d05110237e2a6eca8f1e6f55a454d4a5b8d024c3ca334a4f85760a7230ac615149e26d41ae8a5a956719aca204a2b92a21ad44af44039e6e100a1dfcad915ba28ac1df8ab2a92708a4a94548992a225841b1891c82ab088c0aa8206a72702f411552e9a1a20c82921ce9307a943765bd90dd27b547b651c80d112a142667e486ab08f140865a38b4109b225527fccf030b893e6e5468a9b2aca2a4a55ecabd189a2b7a78fc7130a692bbe29885412a912a862e28f030a7245ec0748aa0945b28b455e8adf15de35f255dcad515b22aeca498a2a959716b438e4a2995b22aec5158ad70afe35f2466cacb14522ae44668ad0946350842824a05863e47b41934971a9ba39a2499c971126527de3369030937713ec298474f8b6e5264a6f437786ee26ec50283bb13ed16462ff820e853b1b5c14e87530e9e16447dd8a311f363eac0d48fb1049206ac60388ad0baa3c7c4438ff911aa2a3454e8a89151e0d5c74a4ff980a23f42518c29d1f7628c43a7c29d25763fe47d188d5137a0a742c884e7287a221c6f845918b2248c414e874f0cfd16462c88fa311aa0a747dd8a8d153a40847d58fb10492301c54483571c514086810829d1f7628c2810d2f505393fae84c93929f8f13e429f8eb88b230a742c8918727ee073c64dd365167928c6435917319350d7e7f590d31f8d0d661ac835f146140063a985d49ff3164414e4f678ea6490a153d42f054d3a2e31c89c18d8e10fa2c8c4e708c50a7636b92e91d162a747fc8a8d15360a740d4812f1f56288c0a88a950b22270442b88610f3220048008a8b1ece40841ab8a9f25022a222a2c54509954ba6974829ca2cf06a40a480dc9ff3459c14e4fb184463ec2745c6d7053a06a446a831300a23f44745918721053a2e14e88d503520c6c7ab90991c510a7636b8ff91f8a5214a6883c52912235414e8fa3061e3a2caafc86b1911522646c8a9b11ba24e45118a9f151621d44544df19c5252246ab4de19bc224e2635c47d1a750d361da91aa854f499c21b8f1f0c2e0d3214ecdf1053a0a9c63542ef8cee0bba79cc43d00323ce235dc6bb08793a2e7458d1685df03f41774f399e7210f2aa7c6f30bf9552629885350a7e4d52a9dd1f90a69548639a86130d914ece00c801b27662632a8dc6c5069154469228460a9c7089c1774e8b88be3cb477c4dc19b823f9273fc05101c139c60ac94e29bc3137c548417da8f60a2c922828d02fa50b224ec49d1bc23a2a6e2cd7f098515a62b4852e8af316742c7857897832f045f14d39822a045c73f429b9be60a6c6e24d159f8e3c2a5d6cbb3175e15f45d64bc1989a2eaa53bd0150e3125064a08abb0d6a2b624bbc73b189525c64b884df09a225da4b8cbc112f5120e4d683bd12e1120624084831a723452031c0631ce10e561ca8a76aa0f070423c53f1964a35f45ab53e797363ea29e2ce6f1d863aec3478e0a95c72d6c59283c11481250e4a18ae3157a219c56f535b99c63d0290bc2ff064934e62518d388aaf06cc2ab51ff844a4fc20f7c1fb03de08aa2b0c5350ac214c26bac5bf28d235d2832c1c10ae940d62b4852a9edb07dc0f5822a94ff4f9c92240b194fe02c2772c03f20693b16092802a9c27150422d4d7192d632c26a8cd511c5e23bc7094ced8cd2187204dd1ff0135239e762851f11cd339e6738ced092612946b84eb98c8211da41ec5310a6a3db42ae883c8ac315842864e638c1a379a461cee51a12230c7234e5b9b3a318c7174d2f8e965522322d2170a69190632086449a2b34bc2488eb89a1b390c6d293c51aa92b4e56980b0824304849ad45078a0e40222a7d34f0a61127e832854e890b398c2428e5b1a29121624f84851a19398e6878e550926398a72dc4871cb539866878e5509223982980c5af268928be5179300a9fb0ea4a0a4ce38082338aa6dc59514d153263a292d2a95f54f458f51d583a64b92757c4b723aa45aa73ccf9d1cf127c67578d4103a636121afc35f06a627c29bac2fb26e9522ea2e800aa49b49348a454759c8a34442528e68a8d716ac1064a3194620d627d3cfe31f8e20826a6c29d1bbe37947d38d4ca7f753f472f53c1864e522c19143a98c8e0ea4ab882d299c700e401e8ce2a76b3be422d538d9692275c5908c03168d48fe55a8abd244a2b7a8cecd4f0a42388255acab5157a0ef45714fe19c8a14747334e179d4e3e0c6df4d259a4a38d26bacec71f06375a6a4ca231536) (ReplayFast.packedGroup 6 0x29f2517d1ab050a447a512c67b0cf24154a48454f8a9e16fa4d4c19d0096065c0a480de934f138ca2b43bf877e289451747658eca269c6d489948ecb26a43b24a1b8b0e2e9450d8c25172a0ef40da4da98b0e26b2614c5df1b512a165408a850b2a30a2880c5bb0abe54827bec0d11ef91a6e2dd934f0d3526a62c9857b135141561428ab68d1f41546fd4515977e13ca1bbc5150d1e0ddc0409100956b16a49a247bb8f763ab24a1cad5156a250a22ec45d248a293a8e4ccdf0a9142a68e482649cf335d47694c27841a3bc40a08e78977f15ec2c98c1c8d1716342c08599184d18a634586288827104c5df50998d0e4262757c4571d5d1f7e00287de85e73ffc179506984924ec276cc6c31db13f5e339927a8d2b18ec34a42e5844e0b927dcc5f120d13b0e1b48ec29d4309749a341c38032070a5c0c25b21511bb63768b809d0b143ca914e43845e3ee24f9c6ed13e535ce3a394f89717096c8fa4abf888235ca55bc25f243d2aa655b8e1e8cdf001433745dd957e2aa22c1cb8b0d0115e62ee85790b05359690482ba89f713ec7504d198d7e3f923eec7dd0bca3f5a48dcbcb229d0e66544891b1536288c54e89bd045e0e6266fc225045253321a5c6c5069507660ea81d903ae337a674cda52406390a57ecaf30d6a2bf24f8cce913e107566b28e8503aa34628d3d1a726b10a0e3648227050543de5908a3d246a2d244eb90f716850d2ea49834aab8715ec52255c18b12291aadfc0291d8d56f60688958ab7718fc92a90b093bf274c35a89deab732c0c35a8b0aab6f4de454a55b58136118a5c2c12b170956ce90780dd10f60c1aad8c6470e6953a682782b6a7274e4c9998e98a9873ebc22f9189298551565ab8b090fce2d623a4c7490b4653a295ed2bd22dd4e4ea2a93931d3156960cc80951e8919c638d867105d5565604a92b1811e00aa7fbc45b08c601ac7fb4431847a4ac2143cbcb076901de218828700ed53be362883895570c1c5558292868f524c1a353578a4a53ba98cc459208a06a2910d2e1056d3b767b482b6977f4c645df4ed9885a151a6e8c20f082216bc1064d838996089c37947bb8f76360a69fc01300a64d5a3ddced9022e37443dd8d3e885310a433984c29da706e40624bb5867618e2278c5bf0b6a2ed42784e5d8d3204b46bf4a7b94f639723aec75d1b4d3aae6ab851f1ccd383e77c88212b2913167859245098935fe8968d7f098d22fe1f7805f117d374e6d38c89054a349a694cd291d5612447594d859aea132a693cd571b4e488470d4ce999d2349a133ced31ba6383c1338d849b1b363428d8edc8fbb1f740de95a4a4c328947594e5ba85e3c2c1fc4b97972e396a6a2c0451a8929ae0099260852f005414b92fd14d5563e1c1958eab5f44b42644ea78a1e3a9aad6c1c12b1155ce0358457277d1a4e30b8692a7df53fc52f53e58a7e18e2283c013008a141a928c613235d19d633a91be981714ac99a850c8ceb3f8c60540f9a7de03e407e8438860b19d418282e698174f94a1785e124a12efe6058589184d2ee65dc82ec8c8755cc3218bbe99d3075c0ec8ce8a66b4cd429a55aba0724de2a93d03926dd0b9e38d82e68f3f08cc2e545c38f3e170a6c7c1532a4d047608e8e9697c332544d04a6386de363a2c2ca6314ba2f442c28bd294c7298c5f0858914c1298e2c0859b14c553bea1094ee97732ee483e475d9ca21d7464455a9861a51726f6cfe3001620820bbc5ed0ece05da641cd9f054a320a5fec50917fa0c92310c6211bda16faad3c0fb052554ce7228c631b4d413e827924487f30b5478e91be872b0fe4a998394aaef55dc50f44c5898a130c07d9382ab4b3f5c3ee85ed1c314ace775833d25654f967f1942f0cea4f9417348e7875e239aacec27d056d36a6ace8da89893312464188ef18f935d6113822304092efe2df8dd5177e35d2ad1c5df145156867f08a2cab3f1c6c1754da99b52480c723559d9b520a94645559b817a1dda8eace391aae386c68891d51c89566677c87a70a4a4e1aacbd37914495656922828b273601b426551e79df2479c80b559388663d6a896c0f72259564603684c8a78b35fc93d535d899203dc74c53138e5a4d72949c30d0d513b1e9bc950e977f2efc7634f83824a524270bc72b2525365e70b8d971f064f1280dd01b0ec549ee21990b48a0b14147e9931324f555962b29564ab1b56342a554a59de6069234ac70b0d2a5292a77d4490abe53bc5fe54cd818a26c2753c325176a40226b8cea71d6533366588718998b1ba4a604c958e6235c25fed4211fad1a3e6668c95195231e43478cc494eb533428e8bfc872b0fe41ca8a749d4f1474753526982ea152c1d8c72b2b190ebe355930b07620ebc34a9268aa6729d42c0859b14f9538e0de856e8b072a0c2c18a7ca8d3001437783af0ce2538a6ead53328d1373656a8adf29462af26d9c0d1020d365e6ea8d971b9a1a3c6d9558f870a026aac6c72f0e662682a2ac63d28a90bbe8a48ef905dd3b0e1b5809a97fb144c7614bbfa1e633d42518dd6976b2ff48d549fba6160c924bbcbb512ea27ec5df808112ed562e17d8c050e5e0ec2a4ec1ef0b7d3d7606e815303e23d12329c1f903da5272201c4030ca520467ae86808c8f191c1d6881129215626376857498ff38b463f8e20ab0f2c8435a8b4685730ae414e549f95b2)) (q (ReplayFast.packedGroup 6 0x529a6c8cda11b22316e62d91ee9b9b1d344e04d738c4e47bc7314cf781ba07e47a24cc58cb61964a9a8d72992b09f48954c21a0ce3f92537d3812a651986330859314dd2c5611e93f2916722cc23e485f96922d2caa18b15164225545a28b4710be237a2b6c28907060a2400a856d0e8e196432d88bd08c619e467b8c21056e0c6400a83150a6a1c6464a86e9198a1d8c2884c2188be1d1c6d88c2099ef0a2400a856d0e8e196432d84630cf21c2c61082b70632117c45e830b17c21c4c38586f90c2610fc90091d49843268468b4a4d949a275a5cbc94f1296255c4ae895f207e25522b6c28908c6138c33c867b09ce133422f889506d20e0467b8dcd0ada0adc5ca8aa50e6a14fc27b8b968adb373467b828906d2118c33c867b09ce117c6b0863d18421cd429f84f70ada14426e6ccf705120e041b4846309c619e433d84e7099a117c44a84410c76358415b8b95209e2a946e68b969ab33f84a994b9784e222543a78a710bbe2aec5cb8d589b9b1cbc14a8f5f2aaa152c114903b1af64daa67bc28908be1104231867b0cf233dc6a4c50f052a54ca46bc94d12c2235c48e4cf786d20c646b085310c764f94610cc672a412ee6a988a70973755fc8f6813512c524164b1895112be24144a74b979eba012c900822923a2415255dd2710b322d9228ac5151842161c60c4aa5a83a18f48dd847a94e351544ed46b194e2367c6a986b11c2929365a48b070fce2d1a516d1ed0d6a55fa46bc7e712bd15be46b856e8abf19e49e7825285130a241c2855e902b2a3454f81351535157eada82890e9a00542af865923ad157e144836d0136138ca268441112a117c91d93d32a9210fc00792011fa2157a0bdc733102a0d3c0bd8d6285130a243d393b7154927066b186848f4f067c04d474f96962d2434f8b4281e703a407989568abf4de49b544fba3421b2490e43e9a39a38e2144c28908c50efe62082a519ed0a261df82890cb619ec27383e9099a005427d874f0342067c04780950abe45f40cf8535276e0d441b587a729ee22647f093a714591e9e29a87190dd20e54733474f89f60efc14483e90e9e0c6433d84e309ce13341a8831706d6052438c95ab01ba1ba49ed95a28e9f0efc7d784fb0a6a0a2427383e9099a0d441b595011fc2549c51644fb877e0a2432d86590cf219ec27184e707d2110400a87130e16514c27d81a1033e023c04a8457276e157c44c8a27064a404c74286430a1216dc8329099162e2e5a321c5310b4e4a4c090850c89f70fa400a86790cf60a2432c865b0e16514c38983bf09c6139c266835108be3be427d8643063205249bc8f9b1575190ea2987351342184c349843f2a6e0c9227dc45f28a6054429884fb284254821dfc2890cb6196433c867b09c60fa400a809b071e117c6b986c528a617b421694b90dd24f6c60594c10a210a2627383e9099a0a241df8643033e0c641a8836b02a20524ad595a08c8705440a485be877f0a241b583bf0a6a0a2444a84e309ce0fa42668351088200543a783150f4e06840cc808f012a157c5cd917d0456566c32147a78a6a530cad582412b411d3e1a8874f0abe083429a8fe119b629023a7c895247614d433c84e309ce1334a618bb904823f8406e8dd5145a336c52643bf89ce138c14483bf1549188625785ba8abf0684ad243bf912a4edc7e89043062a117ca61800f0022090421f8aef0c410a2663388950cf219ec27184e707d21334326809b071e117c3a7855f062e0c343d3935702460efca0e8289087e05fc7ae85df27190efe1c7809b209e035c9bc843f17fa1434900934528ba0efa3d3c09b1e3a1e9c21f801924021ddcadf455f89c619ec1f4838f0136117c3a784e706a2270429a855f26f23f846e6455f899a0fa427384e30cf619e404d845f0abe0ee44e085351a920c241c7874f0652225480c833d051e50742ef80dd241e3db438d802d0136374a6a4cfe1259527061f484cd09ce138c33d86790136117c2af8309071e1d3c19491f91dce27049bc8d269383117c19e833f1a2e1e9c39a9355078e1a522afc38f0e9e026c1a8855f0a6a4e1c192937905f6399c9ce923e8e9f22547e88601001e3a2c32e455f98ce22543a79387064a4de419d8bb505f61cd437b855f201214c44a1474f9fa2180400789c124fd0fa61be83e8897b117c0d28613097a01ca1f4c4e707d20f3406e83c5079e0d9c04d83150cf222549308d4887d3435c04d845f219e433410f86790cf63e7c26683671df20fa43a7831924111d3e04d845f1df219e433d84e3002a487c32c865b17c24d3c3a78e852b6d1d3e7e88011002652dca4c874f1cce537c1ca534f9dae51f4a90521f813613346338895220216fc90f8fd10c02003c008865d087e52dc31d9087268f104c733510195de14d48808530a4f72c949128b56a1232a445438a8b1526424454c4a7198c629c46a35261862e0f141b3805726920a4400c801b189e567a6a4c8950c9a0a349bc8d48a43f22541469209a6f20e628fad5a7099526d648c89b4a0ab40ec1494da9a44a55da542c73305d5266e4cd905295032a045428c0c984b023c29649378b2e16544cc4931926a24c42c98936979319b49c14bc7a5c20af21dfc3bf24c12e9630d845e972b345c15b4a839bd618343134a7d978e161c5dd4a6f8cc215ec5e44413882645845378a830b0e) (q (ReplayFast.packedGroup 6 0x5249fb864f151e30a667782a518612cde273955f0b0b0c64186831707020da41c1837b0cf6139c27282b7285e16446718c290e9241847fe87630b0a15dc2d68b368b0b41843a485d51c2e1c64110854d0dca302c75b85849853139c2c8829509ca0adca178679112a2a946144ce3852a139427382b7285e1a1c614ceb726d516162c28c28902b20545484c8b89f2104a637d50d1c91316e29a92ee8ee31dc459e4bbb891e3aea5dbd47f08292eae2918418972b00841808c4e971b291c9b08a389713551c59649b1967a2c1458f81b513a91dc6582839b163d10262ca8408811304e43b88088823b14d48e089b102392e0e0188fce96bf1c0c7354b57aaa22cba59bd0f71d6e48cc9954b158a7e185c34886c8962738cc0d34abb82de4df2550c32b0645298683590be94532aecaac4a158c2610f2500cbab1afa2f8a2b5cd3b158912e69378c5a818312e4060856b0e690bbe68a82ee9377336c5304717966a1c5c54a499d968e2c8491a921892f72e346008357176d22065d58b8906ae2f9243ac25b00ea00aa143c005050d218e060847a90bf3c647f39432909b556475e8abb168d15ae2b5847c8e2f188c5ac46ef96ae4d84592464ba1b2558a276cb13166a2c1459b84ed1671190e07c8dec8c0b294c0d343e9823e0fa2250d2331faa52ba244c4a1091115b6a708320897b16ec605440d864a190c29a440996be57045a343e98dde17f21a7cf9b1521018608a8060859b369c70d840d1aad0b2e4318b1482b3218c0ac823512f50b1e7248e1d11de356a159ce451bd63c246884297884611e4782426d991639ac7238d131102381a0bdc01518de4acc1a74177aa8a2a6a0acc863162a2802031c06305121a02031c15902a2018c0bb872b02f605d47a4946282f705dc0ac815100c654141be838109c60a2422095570a6a16a4298876703960c54a8b8d511dda473469d920f1f0e179474b417782b205440318289048211049ec867f097a5694047809520260c54aab406382b2054429a857706fa139c266828906a203740318747244605da031c15902a214c429a84e70512005403189bb09f216ec13c9249062a1022031c28901ba05640a885350aee0df427184e7099a0d4433f80631f7a006498b81779a76560a031c15906d60e04144902f0cfe4e6c8c393d901ba054429a853106fa060c27184e7099a143c1a884410342023c04a829702ee232c92486431d720c5469d8063145105de06e81510a6a0df41448d1b244616ec7d48d3b0d560fa20acc2cd09c6139c266828906a200540ac81570a6a14c42d985a905660db41b48ec308be05ec39587290e5a4b9c0bb929d137605fc216826d058e0c248fc81ef01ae015c89b42c782ae14d42d9959926f221d2136c36906160c54a8b80d704da36044268e3884db567c136864a82ef117c3b38d1702ee4b0a0bdc2b31d86117c0ac81570a620a241b493d90cfe40bc3098667248a05ec1858605223d0ace144952b05660c54166844110bd0ace0ac81570a620b3414482b30e561ca4396874d071e15b41638457055e0ac430e8325024246ac88f90ed05964fe2163c289059a0acc3a6838f0ada1ca40ac81570a6a14c427384cd002a117c38b89bb085a15042fe899d1dda4fe4163830b29d126761c791ab064a09a467b893ba8ea4e3238bc74d071e13ac27384cd05122e541348717241e48040c08cf6909b34ec8e64717a8ea556a159c28902b2055c29a85a90b6614c40e582cd09c6110400a91870cfe4f4c75c86670cd20e3c2b68279223e26ec4ce83251aa20ac48e68fbd240234ea0acc2cd09c6139c266828901ba05643a382b306da0da4761845f109a0c6418b86050e2e43746d88d3b1d8d21361598ec308be139c14481592ace0b3412685350a624ecc1b48747249219fc8178309270605ea159c28902b245541448159059a11041c7829524920c542a74159859a139c12684e305120d440ac8315062e536429a862105660db41b4884c856714c427385350b7613e486d918727a60e3c6b98b9482b30b3427184e705120d4400a82b306da0da4761884d06320c343028159028a117c27184e727da4de468b9019248a479c49d8e710592567a426c0dd099a14d49118d3b10990ace14482b306320b34220918727a6217e6a4838e8a9f143ca9942b38a62139c29a85bb09f2436c9118d1b0a9e0b3412684e3051200548c393d3071e15b442f82af012e024489882b105664bf45c1485f871e0a2427380dd09c60d445ca830b28ba34ec42f456d84d61022166c4e705120dfc1bd82cd013615b24bbced722010b363aa828906ce0dec1bf84e7099a4f6494b9467013640bc33382cd2b560e62166c37b0a1e0c2c16690969283489495b484d928225dc4ca8c09177628545fa8081265e53fa2b6c31506f60f3c1e683c50ada213243aca8d2a862a6c54e8dc3241521369bc829a85bb08f4550429b937a288c54d8a9d1272236446e8a9f151621d416e406380c6213414d406399ce33cc8798ce326b633fc3da878b026e0454031484da1e621346da90271a9535ce87680bb226125de35a89768f9b32e43e68cae98b732e46578493186915b69ec94670eaa0d9c336952e85130a242b682b1055e0a542208a839b4e39148498a828f5f316c6c892630f5e1d7c6b94c5b9c7e316c6f24dd38cd225aa27ec02109fa) (ReplayFast.packedGroup 6 0x1a5427486790cf631849079201002a11d46c090430616013492d83831b9e44b4265833f0c8e319c2504647802a34f4950870b29661442250c0151ac2128431d86390a7e419427b851088eb0a6c08f80dd0d2a13a433c867b18c2480419291a105e211d41c08383056e19bc8a286472b620a0436486b71bda3d2c75b8b35167a2754582879716751ade13884cd162a14c48048a708cdf48047f195b3210911d68d0832508ea492cad8866e88eb318489591451d4e11d234ac6790cf6318490780dd09ca212c7b0824520964184a5981ed112a40243528eb7166919be7078fe323720a2c00d801c873725444a68961073624722c2cc7d054a3662250cd61112a496214dc11f002a0a6c1b5838120fa3ebc250867b0cf219bc14485ff1f46161435b94f720763f6ca0794270f79161619291a10b0a227c00d849e8cdf047c14d836b070241f4250837d0cf219ec1a886950cde0ee435b903b0de61c341e48fdb284e313a379c4cd112a31640d2824926e2205235bc28d295a54ba34acfd123ee003c008903b24960a448408c4e8cdf047c14d8faf25f20dac1c0907d094219bc33d941f28861f8c007801129fa40ea250c29b07020df41a884a10512139c2718fa326f20d3a325ceab0599128614d837d023e3ebc00a864b27ee4e0423a831506164be42508e388c9741f478886790cf63ebc1b581830bfe507ca2190770022004c2879143093e13c618482cc893f0c948d083070cae3f2444a4475a7ee4de4a9943999f5e09244c68398859b0b346f5439989ca09248c48438867f14c419d8b150e690cee29a86950a610a6e33d867906760e642ff94f70e6a11d414d833f282a54bc00c94f128890a6e24f833b062a11d41dc84cd06a24de414d837f24350a6e2789297079e0f1414d44f1877213341a8921a88eb19e433d8399067617fca7b8735062a127c1b482b709e20da418a82b70cf219ec2ff94f71fb6138c552845304e20dec1c18295077213341a8864b07a60f1c633940f0d920adc1388a4d002a1adc20584752392148c73389411656286c5b246b7a55e2ee49128da90d3e2d8a325ca4d11ae110427d80d1187e33d469b91e308d913c62ff94f7283e13a400780111ed253c47f1439986760c541dc849f05120e64278837f252e0f3c1e29371053513c618a83b9099a0d449b8921a87330da41c1837b056e09c49fb89b08677127c33c867b023e133400a839906760dec1b3837f252e43347d18223064a468435b84e308a6482413884f10c951ade7d185ff099a507c00792090b0a227a19dc399093e19e433d811f06a20cec35b8fa306d20e0c26686f3041a336c4d78a471472300c52446f393de114c2ff84cd24fe4e6437991ff0b66152463388950d911bce9c68a2d1a211ade1cc833b08a6127c08f80150d6e1bcc3aec3250cf219ec9c38bb5198a442a35bc6790cf60c9422984e3099a00541b48383244209c4278820d0c97336c27d45859d421864ad844fb935e291c51a87e7149113c68d085ff24fe1cbc30c84fb04a63a8455284f10816148c8e4433b8732127c33c867b023e133400a941f288613a48d085852886192c19d4585801e17fca26836d0da21ae4a55843d1a7e3a8431e8d828677510c19285ff071e0cec39a927f231e1612325c35106d20e0c15b827111ae192c64486918106277a1ccc49f023e1334144839906f60d9c1bf929710d630fc62a8ca703a626bc5238a3522ba29221ccc11f093e0a241a884cd07324fdc2bb9396893f19e426684e527d6127c1bd83670eae4a5ca148f9f0aee1c4c18a83c5112a0a349bc869120ee168484846919522288c49c9581151d19be9fb855f8c9e344224fc67927d6139433d811f093e0c54184866f0bfe507ca7b800f0e6a4ea4348867927d6507c007924b26f219ec83b8f610bfe1d7435c86b70abe3a8425793730c9e23323aecee7071e0ca469346918bfe53dc39a9077062a0da41c182b71ed23f6c3ae85d50a5e088c3488a6c8ebb1c4c63389ba8cdf19e49f5867b023e4fdc9c08d110c9e3d8459a449f8cf24fac272867b023e0054337941f093e19e427293eb283e00443bb867b2886468419280130bfe374483b875d0a5e336c575838f1a7e51346154aeba70e4de4511475d8cf24faca0f800f288617fc272867b24fe1cbc19d93a90de70e3c365875c893f00443bb944323420c9400790770bfe0da41c182b71a7e50bc4dd85d50a5e419c10f82210ece127c31f86f2937717fca0c927f0e5e18647b486c9291e41c2337c67927d6047c9fb93811c722cd49809287295d16164fe937115210e66106853527c64fdc4dd411f823e012c8e88f5d1ea203746e7822902ae4434144867b0cf240ec1148319209613a4265904f26f24fdc541411f86320d442c28b37023e0df42668377a6e2251a08fc6790cf60c641868317099a0054aaf828909c6221c00f85ff188a055c1cc837f06da4f5ca55866f0c7e18f408f9451082651141bb90908733557c1448c4502ae007c4438319062e1334575836726e20e62575c28909c60d44575957a966f161418c831707020da41c1837b0cf60adc1388b37051222f44438c45003e055c2668a4d15d719e433d8e6715d6442ca28841295d7385c38c901b02d61ba46948aeb0812570a59bc591099a4fdc59d89d5167a54a458245858b0a0c642738591166e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x291c51f892b01d608f434a80d5021104460af89af022219ac51f866d09ce24ac519827b14824cdc9a08f91147a292c2d08a3909a61ce452283630c8f4bec476427b935e0444273815f04f6191c2d1869f1495191e4d781110cd628fc4958a3d09a6139c52293af201909ee4d781110e5a17420b4d3d314910446088815fa3ba2922088ca470cd619b43378a3f0c8e28ca06ac23d0d2a272401780eb0e7e197c46988cf253e20bc42a80ab0f9620a425a841b00be05a44d78c03010228e4511862101aa1dd43dc875902be09ec1ae8111202109ee511865f146a09ec78986b79f9628ca0b4d29f10b22114055802f0e66234c46790e30d6e290c52086ad0de603540b487748de74a7c42a87cb0cbe1ccc2c685b11472230435a83570cda288c51a8a33223603ba35bd29f10c2200451e85b1147252048538a228d2b1dfc42d929e8cdf19ac26c464792561cfc601929f189628e442a807901021f2c5118fdf06f643922b9ca470ae628f22d8c7551f1a292c2d890228c430dec9678a4b290a16c639f8593125608f42b985c910ae21fc2d8864d0e7e1d54a5a89af0c4240bc5194621847a15cc2e4885b0efe215441480e90b86042c249808321aa28ec45e8a3e8b630ee48c583c5146d15ce26f892a8abf1cfc39d8b668a8708e4746818c8a0f27644e78299139913c678181068957028414e44a186a20a7224fc09b0539120e78e854b150a46fa23fc5a109f2210c2ea872f251911d616982d10e3633e2206c63f04ba19ac4d083ab22864ab400c84c70996138c69e43ab9e16208427180f8875318fc300801d22990cae6568d2485670cac1d48295003a4c841d58319062a0c2c1558d25099e19ac34287471ac218f473a82b287570ea400e832b26420dec1b4829506a20adc1d5866b0d0a1d1c44a83fd1fc64494785800b14de0c5cad443fda37e564414943aba642133c6878ce9273e4e5a195c3a906f60da400e90eb1ce61d4ca3c87350c7219ac55f832b062a0c2c6b092550b6255c2195c2b71ed2006419543a9855e0e0475a8295003a4fec541432b8eee39d4598401d80c24b84144832b00390e6e009930885b30df41bd80a0859b19e46c9401d80c24b8400e828901fe13a476184cd05b2060c1c0819f276e0e6c184870d0e2222649c082cc8737133403092e101fe007414484e905b20e049db85d70332067c0d0832507363f8c07e83ab189d0e6e26692e1051213a416c819f07024edc19283851d8646549c08717081a1aa47eb825285b30a24761807906a202848e282af07060dec895914313be56e46f58e0515fa2e24515915d05b248b4595433f95e22c0c747894c803b0184970801d07024edc0cf81a1070a060c07f82891d8619ec33c889518ce32449c084f127022e1438b8977053500761d4806125c20a248e2839b01420abc89591431d6a0dec1c1829514d603fc76184cd06a219ec33c8c67003a0ee41fe83c7067e4e0493d433f9d2e0cfc23a43fd87720d443108c5a803b319c8a18325003a3a641fbc02927190ea603092e1051247141cd80a106f60e0c53580ff062e3514033806b002a011489692e10cf2132c31e8e9907522ad4779874f1452399a1d4c045002a09340ad8ddd2aca40d21cdc0ff00c24b8414484e881ff0184970828901fe0cae021920108fe1bc20e4ca77064903fe03092e105123b0c33d867909ca07241c08249033e06642eb93b70baa0cac8308c15112a319c6278fdd170a22940f7806501fd0cae12485d5002a0cac32d865929720ec4393829a86572254834829ba6ce157a0e4c0612b1e139433c867b25c20a247618015014229ac75a91c5052a0abc0e48245209641842d2889518ce45ac24186390e6a535c37b8ddd13550726272806125c219e433d84cd051247143bb80a106f60abcac78ec3002a0a6c32d865903920bb49a489a301c6089c11183c902d61bac1d98d451dde3e5c1d882f10656226c5848b5913b60e6c59a41c98536196c14480a106f60abc8e28eb52b1e3b0c8a183a9238a3ad45358ec3002a01ac8b593a90ea20fdc6a286e90392127a1d4c65b002a0ea485a8d92875329ac050801507fa0ee43a4928f0b5a0ea45848b4d166a2bec9538b548753141c0ad8e8485370a2475a91c501420abc14a958f1d862254633916b05360ba44d18d4507521cd4241c6c908eb14dc23a439b842a44d493e429b851222548b58eb501420decac78ec300f20d4414d839a88eb4d9c3d7439b87362c8458f91ed28610e6e1cd953f12320f743ff878125b10ff64ee93670ee10a6e9b394ae823f370c40a4061802a047c14d80dd2402483c23a82890cf244342ff90f9009e439c7ce80b30cf601848fc83d329ee3db42978c670e6a15cc2a1850c80c311d41448453053619e406e84e70cf6480400a804f1f3a437c2ff920f023e01843ae849e80c343e433c90e70166132c8f280dd252e029486f910d018e410c185925b07020aac33d85ff0cf21334326801507fa4a3c885862d1aae32246f58e1b1ca200c403043fd87fa15dc2d98e39239a12ac41388250f06216c24182cb0b89120e0ac848316e6042223ac29b18c2037408f929708ea47e418a8f67197607dc1e381eb0a6a13a444a8d5f1fc61284aae83692865128615b93792702250a23ac29b18c2047c23a836920864e1c9bc93f7151d11d614d811f01ba) (ReplayFast.packedGroup 6 0x17fc182938116b10d4e7438e28860b00749b242e1857a0a7214bc01d0641092e106821399b601fa108cd9907ea377a0dfc45705a905b69db829c82d305a4336934882d305a4023816d062a293a0b6c169008e293c300830b075251a20b4c66d0c020c1431f8fd1206206fc5ca82751ac1044648384e880ff01fc4d7816d01aa29041a98a47257628ec1258a3d02225284088807f135e24ac1a98a4702d229246b58a3f04964aec51d8817103220a43c1908b146650a451c88c905c2288a088c353148e01fc4d78169149235ac51f92bb1476106c20e811082d328f403f89af12560dd451f80eb01aa29041a98a47257628ec0b4816d04260844a508623083a288c52183871eb628e451a874106ae418a108c213042201fc4d780dd01aa29041a98a47257628ec1ba8a3f049223441ee841d148605d4a1689150d3e292c4d982cd052e34ea1eec8190f06205c414807f135e24ac1ba8a3f01d60d4c52392bb147605a425884b52116119c3908a33148a50a451c88c91446179c495823b1032200406a8a4106a6291c1ee869f07721d24525421381aa29041a98a4700fe26bc95d8a3b07fe24ac1ba8a3f01d605a43a9816d11a2106ca178451102e206441487830962422c232846714662914a148a3909b2089c98a8eef0bc217b444a827884230d4c523807f121e26ba06ac0d5049601fc4d7892b042228e411d816d04923a6c95d8753115a292c51d85d5147a28fc2bb85a101d62724522877b0dbe119c41488490aaa12c4275841b083a532c521421180fe26bc108821301aa01fc85289ae8427288c10986231475084e03f89af257616c452340d581aa291a0b6c07f135e0d4c523892b257628ec0428a230ae6084c03f89af12560d4c52392bb14760214511807908f205b451a807906a6291c03f89af257624ac51d8085144609242b98e9c82db290c356807f135e24ac1a98a47257628ec0428a23070e28e43a0823b06ae05b41f087fb108a1b6a2b9c07f070226ba23cc07f135e0d4c96d8a4686eb0d4c523807f115a26ba125c353148e01fc4d7892b2576092c51d43538b8203562b9807f135e0354a5a8a3881ab035451a807f135e1ad41ab954d14910b861c686d681ab24ac11e80d514965424430880106a60b8452486bd08f10b861a98a3900fe26bc495823d01aa292ca848861100221543e585c12902288c1ba86830de628cc07488df146e562c47582bf04e20b82379c37504fa21943b687bf01261c6a341c3b917190d4e03f8def135d035603f89af06a603546f78a3881ab0d4c06a8a230d6a0d84341435381aa288c03f89af146a3e3451c83530d6916c62d88a3c8d6f196432d94ee81ab01fc4d7838714721ad41a888a710b61dfc3a3892b01aa1b5c5248357146a179c519880300f219fca8182ba8bcf0d4436b8a4900fe26bc1c385e7147118863a3873502d632c414094168bcf0d5c1798a3488f328e403f89af1256292c46f8c05146d108600e867e84f7086c84a407f80fe09ec524421786a2073a109c6d7149101fe10985731256291c2f38a4b042e290c0b286b7144601fc1b18621147101fe0b286b70e7608e42e58859108a46143c9886d08f2467c210869f00fe47bc08b878c8d6f02041b2909c842f085c109857314720d8c10986b5148d085e10985730426291c49582170c42288a10bc213148e179c525873b0472172c42a884901020d94948909d146a085c3798f1d09f213ac35b46f38bce292c34f8a408d6f29148b08fb68d2b1a3408a883a8d07506c52445e781aa23442f38a49231a19be32c865b19c1179e3378213148e179c6018a388c43188451e45e78bce4b3c51145e78cde179c8818a488cdf084c2b945e79256084c523874b07ae4a4451a90bd06ce0f9229dc4e50d0511e60b2913884f724ac36b83830306288c040809b1911084e29d8a330426290c0b28479147624ac11a80e90106179c524827b02161df43c991390cc70d4436b45e78a7628cc495808301d208d41098a4302ca1c2451c9129227228f43ca84dd20b114ee06a93eb285228e40c1853b06a20d8ca769181149114ee1098a43147624ac0b280d522721e3c42080f90a764f348a48a4924f228fa29dd429147224ac1098a43010608dc26684e5147e03aca9c42138426513452444d981aa200c1768a328427084c51d847981aa4faa109c21304f724ac125c4dd1479084e109892b01de28e412594291466198c7df8a3e842724ac041823501de28e41098a35042a1e54a14877f1df628ca109c0ef1472084c13893a2842703bc51c821301d250a4519421381de28e411a808302161deca1487cb0d6d03be11a80830e820d8ca09906281ab035451d91dd149209ec335866d125628fc51980ef135e020c11a89c90efa1dec3c988451052085493c908b146a4a1452140ef8cda28cc3358a3f125609ec8ee8a4901aa28ec32f873309b2291c23c8a430d5a10742f392c1105a20cc51a88450fa21e0c29d8fcb042609c44e480ef010a288a23cc2490cd219ac06a87310e5a1ccc0ba90e325ba48dc2ea92d120d2244406e801d0732267c2928479147a245469d44d98cda28cc3358a3f125609ec8ee8a4901aa28ec39f9179189621544148447211509ee06a8a3b02d219ac51f416989ae24aa0afc0eb13921c943bd4111a7fa290a06ac73302d2044433592bb09b2)) (q (ReplayFast.packedGroup 6 0x11142248ebf0d09102624e8b3081ab0d2c310809908121c2c389834b0c420244144874701aa0ad418f8fdb04a64344094866d1b0d03561a585250a620a242048713290a169c2d985ad0aee18843a388bd0cb2005432d92d302960c4c15681692a36495406a8b971d0e3484068899c8a4b10242d387130696188432c865b051214949de8321055a447c6e987668c431d1c45e8289002a118c22f8a4f1aca19e430d8d9288130d2c29a8157259e0d2c295853505121d1c204870d06360ad47ed887f04a619e4a104409869614ac99a93410e8e196400a865b05124b4c3ae93130e3217b434286e90a1a13344b5842d1eb64014204434b8296196c32c8747002a102c27f801f110e33849a0888b10da0c6c189875d268a4c4c38c94851c2e429c2f686e9117a3eb4310901b099a114cadd834b251e1026138840890db222c27f88870cb2196c5e3934110d9222e00e84ff110e4d0473b866b0eeb134472f44ff8816196c3a380151116007444d8bab117a3eb48758685293613fc38c93af21760f2418a914721621dd244dc88b029614bc2d3865b003a11043a38015117a3eb4342949b0ec64db485d830b0606451c8588ad29117196c32c8747002a21fc33c92e10576222c29787130e164ba468e488ba84217f47ed870d0dd628bc190487fa66e196432d886d802a33843a388bd26ca032472f410182023f3a0a5c0dd0b66196c32c8747029619a41e9875c829703742d9814b18c2314c29a414b81ba052c0ab950501b9052e06e85b30e8e439c87c804f01664a8443f8f4511162314436814b0a5d222e2d9865b0cb200546c983b11db24c3429394ce90db013c43f8f4501ba16cc4368c57299d21fe06e90f92542196432d85b3241e1d1c11081f103ee1d742f68ff30a1a14ba436c0dd002a51949bb45038d7e140a430c9f100fd210e5a3895509c22cc2420c2270446081a3aec0150eb90d2694d82d506911b9e02580da88df405c1a4439581ba0c6418d81ff072a50dc0ab89ef1fc21b5c9b2870118450e567ac8601028205240f881e703fe0c4c18c831b002a012c1ca93131c2e11bc42083491f2602746ee80b30dce1d1c5f0913088df0c6c0ff83951c2e012c6e781e720a24c4c821814103e20054775802b0166055c0a487472a0611bc8df85471b1d0e5618c86d703ce012c6e7860118ae055c0ff801518ce225470c8fe514ea0e52380c7010e0a2d7a420c319154d20ee2f0826b051d20ce0ff871c905f0aec33a8eb6905b4434144482b8bfa0a14aa74407807e04e47d284069053259c413c069083920963a99040903b090400a8095011e06640f7917c8257090400a92f9025656547d741b784820054104820d1f5e02d40db80432561206622c900a89a3408440c895f09a2255a40cc4d309be2d3a2c3c23b07b21ffc3c0810901d6206440e8bf50b0e304240ec8670afa2fca40ccbf9182615ec60b45f78bee2bb42c38ad88bef15ec2fb481789263c9c05591a4902b03e48a444fb809a0c9a204ce87149a13ec2048ea2900317fc18284628947341470f8e2b1c42128c91a433b84560ed419d87348ff3097c0618ec48683096c09283411da200aa3f3c7911f911f8e0ab83228fa30a442f693588f8f40242988be48f7f075c62647bd86c24f523dcc7452ae91ebe3bf8efa8c8708a47ae8f45008641f21afc5891055071e32c865b002a19e431083b101f219ec7f1912b0c860eac7d38281038e0f241af479793062f4426f8be28f2b14ac107852e8f1f0b548a483fc8f1b4d743b147838c7a083c20a90770cba004429785a708f91dd622080b08ee30ec42a3475d8e9e1c6432e4751819224cc1b092a28e9f18ec979474b899e397a39ccf150e4b429c4f747218a4240da38dc17f0ce91c5e035845501391bde2ae90088dbf01a4021809e8db70a948ef846c8d630044356c3a922851a0e2ae800a8cfb42dc7b145e9934228521dbcbcb1d422adc1db45e7a3460e4c3e387f30785173e373847a8b974f4484545b1a32602722b9c7470cf915be26184c708aa41f22aac1090a7205622a7c4fd103915164c784e117fd1366041893e896b4f8c358447980864122228ceb713d1107615a809a87ff00e48d990be87eb0a5404d88d487bb08a42a243adab7a2d0a1d3c74127dd0c06502831f06020eb44514375808a069a1a2c50f1fa629d2105c207062e082a19dc3451f050c1630084cd0cf2196c00e86d705c20c14022833b252e052404d82b500d2027427193eb05c2026c03c8e29291255b4743855f047a172c941885b0efe4b6219dc3050c020074170865b0cf217fc2f0833b06ea0e9c36b93651fc216fc27384e522d64d9c59e43a78dae0e569b28b5886eb0b84022812f0dae17a42f285e1099a05440a2809b056a01a404e8e7127d60e5418f8aab05f603549b28fe906e90e5609783b906eb1b5c06a936512c22d245b38f7d16c50cee300801d05c20c14022865b0cf617fc7dd83eb1f16087c04d8295056a01a404e844109c6115c2a785ff0c0216fc981932d0ade29d41ca888b11550c162ff83050c02007417086d70cb619ec33c85e50bc20c9c191812106ea0e9c17d833b0e6a1b1c1a18e97056a0f547c5809a874f0c9ca6c83230a6a14c48d59151078e0e9c91192ff26490dd619181210a6a1b5c2f28fbb1ec21fe42e793c111fe0d4a182c01d0dae) (ReplayFast.packedGroup 6 0x2bd433688fd08ea0b4c03f945d2a962ce459f94af065a41b46f48d6e80b3223c1958fa305560ea414a805911460c541858c6d190231f463483930c1a455c3ea875f11e6189a195c01d00b20c2c18c83e90876072c195443b85120fc606e82b287d30c54821805911460fa461881d319010fa600e805906160c64195d32118910a5e64e88ef191d076604d81a10bb101660ec801d291a0162044c93d09a62b1a02cc319062a18040ec829701123f4400883e9001e0c2c6ba801d00b20a241f8889528ae10ec267832a87e3076418a8319052e0834387870b0c0202247e8801107d2003c6ba801d00b20a241859457099e4ea4195c07906550fa631e8e9928d6197214bc01d00b20a240ec81cb00f20c54185831906a2410c6c0837b0556496c1f4844320c20a5c990857727022f021f4c289081214d214bd3211aa24f8c70d91f31c09076602c828901ba022414b831503b20374300830b04b20fa43278d071a0220ac6814297803a016403c9320820326dc497408980b20a24159405980b2037418c831500b24434185808923d643e414b85d328ae1dd2044c1cb0616180402c910d0a1e31844518079273200742d9846121ce480432e889508e610fc29b80311a7204e43c288351cca466c70d40599f460dec14a8101057e0154451803100f2180418a830b0632096400e83f1039635d41068bab203e16cca2184610a1e061c44a84411cf239cca2b94a7087e01646ec8d3901110fc602a80790c02193412c82130aee2eac80f944307d213fc77f93eb113504067d188a300620aac1d483f1003a34046ed8e03089e04021f8c3a905561804451830b21f2443401890e7014a035432e862d1bee38046ed8257022a1a341f8911687530c5418586ad0752007405f90b121d60eca415c39310550fa67fe889507d120ae4b7923315620df4a15451d8e0a147441548a38632355a44dcdd91209223e02388ba91171a9c814889090ff013482b486d8c92522c6bd482f8562026a415c6a72052223a40dc33d290d16365a98f6b160113ce2c684f28fcf165403f418f8102063a3efc5ed258a0a423ddc0bd225a11ea3d1d20725ad1e3e8ac80d90f1d1e562d985ab26150be608a868d05f11e3e22c8157236d1b0600287e689fb004c27e45fb8d824cc22c6c58d177d140e2fd85028a771d4c29d458b88ae162a38bc0490e2d0f7639983dc859703dca01415982b217041654709802a1d1cab74431847e10c2358c1491b1d070e00881c28caf001432b46719ffe19c212fc25f1cb9140e2f685028843108434242d191ca0b42348d2a31a1e19ce03f92571271131e116822f046224820ecc6b11fa107560ec81d51a46074c6b444c397b212b62be8bd2886b152c2a48617087510a670f82a31b390946120917c830f17fc90a40af8ce602bc2618433086a3732057c4ad0ce6130c30d82b7015d06163488a2a8227044c39f8741175d044e5f68743176102be25686730986186c9bc84ad0ce6131c1118229034a038c26184330c36106c2148e5f1aae395c6d38deb1912113c01e83f104a201744e18ac9159e061c0c29185108e1e8c05781130eb21eb423644ad8ce6131c11184c3086a186c2148f0b095a1c243c793a71a22395c6d38e5f1c0a00e424391d9103609923c7c64312cd1e0e5908b3115ee3a3c5a343fb92ce010c1fd475d864e0534899470d86f60aea067c0cf05751c2633985eb22de4ab42634621864645448d54127a36215742f984230a163d0c093458b896e45aa0f2c493015642fc0f2863309260ffc2c58a608c3b180c41f439b873627da2e8c0431b9d109602f91cb084915b6766844719951496292859f0b262992292d4db17dd128e44a8c670cba3a8431e86751fc647d2222c60d21511026204801d0702143c159849d088a20948e3804d01ba16a48dc8f0b099e23da24ec967236e019403391c0888b102406a844305661114228d1b500da01c48e04445881203547488443803a005415b8c67112a18046b08319061609a47d6863d0ea60acc907920101ba35fc0e5843b099e32b45fd440986d217fca2184152352003c204872d0e6219b476e44098bfe46a42949419288631841c1837b06d200742878409104a0adc7398281088603e43c784cf1bb232fc3dd83b912f1110e2ff85470f06396a204c5ff082a003c8d4944306d20354846414b932e24944ba87091321035606a814b2886196c8d482bd081200743a386850cd617443a5440981aa052ca21865b23520adc15e8415001e083c38587130e8e4a2400e949b1ed1052e0a580d508121c4c2d685b30fbe4b3c3a386590cb6111400e80150e1619e4a2984e9038e114424e90b10946514c4178e2f088626849288e308947007496785b326d112763a3801528a61f7c0b5925513421a4c9b344518c9e436468244458d0a19ac22484cf0c9e343a204c40901aa052c1594409881219e424e870d0dd6111415a95030d2d111624e86e50dd61c3432d801519621cbc204867901aa196422282ad0c3a01ac067882b02a215b2222c14b093a1c349a280150cb6196420486790dd632c4967844501aa293ca81861b0ada054422884a2893b12743a38b8f0e311276204867901aa196c3a382b51fb6094ca10879488131d1c20484498d0a19ac55f4445802a5322204c14b01aa102436b8e7d0d9e2f5a204c7470812))) (q (q (ReplayFast.packedGroup 6 0x45642eb90490bc611f42b28568814f4e9c00080a726de011c14a839b014e4f2c9b78047052a026c053808f020a0054302802113ed041600a8195033604f40a688e505cd029e14a8fa3052a0414821868126de026c8c380472802438c00081cf20f64f643668395296a08b49c09365014e048429a85310d5215848fc834c820b0a549b78001008e04140e9821d045b0a549b7809b030635347108d4f1c2209cc813421d8136279ca5a93650dae054405341d3852a4dbc04d8001296a074c9b286d7043a178c30093d9063605249758ff51551087614a8e7e83a735348ce410586264e049b78295013652d40008047002a01e40e985d727be294c9b286d71e524d9c0d3898916de299c12480e902262fb40828bd683a70a549b7804701c24dbc14a80010dae4d9404d808f296a011c00a85e50c024f648c3868120f6500405390e30a6a14c409091ab0ece00ac74b830f2456169c5548d3b138d0746120901280070e4c383863507861fc43f987c30f660b0c0018f40839b46fc78e90168363110444e41a3864a00041904127808633dc06e85d107ba4184274411d88aa0a22076c08d034503363899438815b0eb403f40a786b62b845c993c916ed028e02780de810f02340498790810b4d943e3407d80fa2dfc4ed407d978a286202dc2fd10e90166263892d136900de04680930055002e14a8a07010a021c4924001806e228c00080ad0d1a0aa402d8703019a002c18580590396360416c8e0a80b3028c43f82b0806f0aa40058059061636044f7850f1b29002e02c8037114602b400082a900fa3b2405381d30015029e3468031022a34d4290844d0a3a3b9420280cd03a2201437f87a1075100de03e80ad0d1a0aa413088a306321c0c01b92cd074634c201bc70303a600dc2f380a725ca4eac8048ebb0d06382a066c44d0745029e249832c80fb228c056805b13de143c1548703006e344202dc0591cd10096346803120561c8481686fd0df6201402d8806801711344774001914602b408a8261062a0c2c1a88001288601f40058c9d0a42009415f80a7186621b40518ca10396122c20340a78a4200fc1f6868d022a12944458891101e101c37e86fb100a202c11681cd0fa621f48a59157232e058c85986af0fda1fbc3f587e1043a21a419a80a70c5e09da012c2610002510c18a800b193a01f44518c71004a3c8c40488771e7d009603e83150016098463886350002510c64e88a3007e02b4346802519520c2c24b84a50916328c6198ca1009a03346529057193a14841f6868d04ae072c0fc81ed052e213c3c288350f56466c3038537083e525464f40cd809a098400583150002510c64e807d114600fc056868d004a32a418c825901da415a005c261114602b4000807d0016510c3468703023a00fc29092e5019a00dc35381cb185e2224026880d24d6415c63a411d8e061a3408a8c7307260be440f83e9195e30d40e5887e801701f40009443114602b413083150632002c381811d25ca06c4106807e823b072c0518ffa801701f40009443015a0984451868d0e06002c44186a70a4232d2005c07d0002510c056826100b2228c41a8d81001630d46de82df1965002e381868d0a421a9c445888510ee195461c800b0d0615448648c3c80fb0004a2180ad04c201644518315195632e403e8c7b023a4b9442787050f0a1e2466a883510163c8c6c084b900161a0c2a890c9199d01f602c826111460004a218cb90a4202b418a8cab072601f48ab8c430fb601343c5884f03960be482b8cc6823b072c0e980a31885000602c826119a6098418a8ca7088202b4130805911460c5418c811d0d1a1c0c1d18127000230d40e980370bce147c6398cb705bf1a0c25c832d195d0006381868d088227bc9cc850f0e3a3fec10680cd0d4e00dc34a8a73110630bc62080010936123c3ad8c3b1872114c34391e1186d049e4518441015a1a3438183a3023a098409381cb03ae028c16f89ef2732143c0668c78874700fc290902a85bf028c63982f910fe32ba093c703088202b413088a311de049c6c08c7305b30e4c1f441b18e0602b4130805911460c541858cb70a3e0334639886d0f9a0b62093c703015a1a3408e826113de4e646c0850f019a1a9c63c888510ee3c3c87c8c74823b02b413088a31996146c6de80cd187e360463b4037806e074c34a40ed83f202e42ae91b1024e108c2f9811c815b0c2c70d405b91de409c11687d322ae06c48a5868d022a095c290803f07da03b41d186350f56016c304924080b7016c056875881db1abc0b1811504ae00fc1f687ed0fde1fac3f0821d10d21e1c07686090c5e0b7c33243e9a426455a1d4c7d322ad0cb631980ab1e8e1de4a38432b889a0a7c74042d9a5ca1a5434680310d4e32e465788850c661d82169cca70e06334a118c51f1b1904e6118921080fb074c01b81150d1a0e4c03e8138856339bc75d82f91c150986158809b05623e8c023826104e711049ef936684c306840cc82b1008e03842f18fa31d86400c02c831506160c6413082d30de209cc2eb84991a76230cab2847a85a706840cc837d05520ac40238fa300b20c5418c808f00c64e047a2901324922b8a154c3151c7109ce761807906a2027c54788e9160a006400d806705b202844a98b1f03060e1411d8b3d0e820f843fd87ff0f821fd4154860d04e6) (ReplayFast.packedGroup 6 0x50c0c684c1084e06d47b1888d1fee20f41a28e7d1c522b546008365142506d622d806b287a1b5c2e88015012a547c9af8f25215a14d49e08aa11baa02b41ad8d22831b0a7c0c3863d08b6050c03581fb287a17441448895002a11dc343847b10c6566c21f80111ec60dd40ba8f05031a091c2b3912f276a029c3484143853e07eca1e8085215a050c3ba418da18239ea0a1c099030e18f422d82890dae174403c865d112a319c1dc84c1084e063474c81b502864cd41ea824d1af2460a0c6c02108e20d14605818c828701e430083b91d3206d40f981431cfa2a841ce41fb8c7a0a7c0c382890cba2254042801508b60c8419a820103f63f042da855d06ba026c04a8f29034e11c4039435d840240240fd845b00d60a2436b8601215a026404b841d064638a403e8f1d1e660d0219ac321010a4fac2df4321810a4fac633818708b60cd4190829f010a16ec911922906ba50740e6435d80d600542388e70866b18f42d785a91c4e1d8c21388b28643061c190890f02a2488a190c1870c7a0a2414f865d0c02107214fc18708c508e63308a7c810b18f4335866d08ee08e42ae8085030e19741448601053e0c8422e429f851219a4336866b0e6609ce22d9227039a3ecc20e40858c7a19ac23b82390aba4c5c00c80112b363ddc43187330cba061c3008abf04e6027414f81db16ba021214fc0190022175c95c809c84e719ac55f8ee10cd219b4139808905660af2044c28f014e022456242739b4a393436d8c86847308e48ee863d0cd63ddc0c382891cfa4d945a442398c7a19ac7bb81871cfa2afc59841d78c7a005432d87130d0a19ac3348aa308ee4c5c4318f772036447c28192ed002200644e084191cfa2afc20c91991fc22f420dad0ed235d063673e839c80bb182c6f34031923a08e4018805d10b2224c2bb818d12c60f4403f857f12ba1ba48c8418d912615dc34f88a90afa256403f895d037a1da202ec0310d5e0d740b187930fc2457c19a829f00f209c4386893880631abc1ae8163047225440da8963077a13ac3c987e104e60c2c0c6927d066a0a7c03f805d00621a3428f81d70d4e482c444844f0ee513ae4a887fb27fd131e2668e7684e70d740b187930fc2063409783d304e50ef61ae81632432403c2a183b910b204bc1de41b586ba1a7c945895900fe055c0da895d0afa486480783b910b20ef63f08272836b0d74945807f0d3e25640de85a9036a15c47a584c709d6256c87f900e836b0d740b1873f04721bd44a783bd24163b8c84781b50ff6113c3c98b830319131e945807f0b5206f42b88f4b09d6256c8ba870526a6211a25cc52517aa1494557852514b910d621a84388913122478344a5928a13a2250c495003a1b5a137c26f052d11fe59f89630106278a1eec45700d6259a0e3c1c722650eb623f872b0e520eb20e3c06700ca3cea0b6c4e307ba1cbc375816d038e547436884a087bb196432d866b09c60054a2989a10e6a1c6480384a5097208848ff83dd02924e4a25cc735094a00544d08a310aee3e54a29902520ee133425c84b70976159474c8ef325f247148048e871d6e280225cc7351f2a514c4d084b9001e01442f48d84897312e47798141225912e66ba81a30d26132a252cf71009a0f7467b44a190f6196c32c84e320ee4094397870b0dca1ba40b684a12402483c1ca801d03463c0451280ce8943083477b814906323f9441c8a75093701f4714416d800205b2244c48917763b2224bc095011e38cc794447581361282221c4cd0ae510de42f8a4e83d307a421b931d03763e820f7c00f0032309209dc23b25a9002695d800882570904a30808f012a3d140e8406fa5f206e409540098276125c221824120c2002403785af0b4a067c1be836b0702123c24d819903de038c1a8807927022d0c4ac8b5b164a11d459a449b8bae00044fd8b85201217cc6358b42892f110c07fc0ff121d123e02181ed209111f63a9867e88eb13742f7444384822424004806f0886051c1208475115a1c9c2d285af19b204ec9b390091669110e00a800f003205c47798f28828f00540a3819504b1104612080150452019407b8b1287330054049808d04b104ee004844322090026004806f84824002004c5af0b4a00240ba806f0a9a532c68c946280130524a308173001209042d785a5027615dc59a9009213630542764009829209042d785a502763ebc1cc841100121784a4a856c87334c841cc8eb683d3263421c413b91ea41f466c406f82ea00541209461294a04ec0a381e900de44b4abc84350bda512223ac1491205110e12085af200110ee041823510b2216c3c9877f0322086c1a6437582ea090412c83751ef5108e774845e883f2d7408643ed8e6a1ba475c41e59b4e39a46888e6703ca395a1f4c827226508c61188d8d0a2636221e1c2b7209e0af21d6d13d09f24e821d4c45905390e6e0f3954103e226321c9c5792172167460e859718310d3611a90a2865f2a343b78a9a865b0ab40b443218c0217fc14482bc861708dc87042f9829217e216fc6ab065e3f3416cc07f05872c745ab42b19c7a341c2528e2e85534e24a369390852f4e545688ac50b262b3213bc0a12a1e002c6644273a4fa0bc40d140578816015a130c3050cb909661208f3c84af1d1c408421d9fb60aea0e9d2e100c1048622085631d6d04160248459107e)) (q (ReplayFast.packedGroup 6 0x2bec6008a79015a303c1af8c1a86e300a444389fc848f091c0b98370873b227c05343778a1e35e4804434589e24a7a18bc59315cd0b96250952a82fb14aca108c0a823f1d0409d40ef81ba114c1bb835102fa139c266929701de0ee48fc831727c649ea077c4cd068a114c273817d06ee0e7422b83bd01de047c15b8369034609c4184806314e23a9c9f1900905ca15048e0411f868a115c22984e706ee0e741de929705124f64038838f25ce4dc41a884cd023d03be94b8d17056e03ba1dec45709c6139c1bb929706a20dac1c08ef926de0d3a1cec00106ef05f4271845308ae00545278ba52032405c1bb8011016602dc05c903b039a46fc2a08f2d19ee0b8429a930b10764dfa1bbc45701b645a414e417d89c6115c00a8377149e05f41cd8f2e82fb405c1ca80b3016e40ec15e817c86ef114c1ce8376874712249c6439d85120e5403181f103fa07fc220801507360c3405b80b9252a0e742448d96873b15043ee43779352018c3d1435d8e9a0d721b2c74d10210d163a69201068a4efc1aec4a10cfd0d16900874d09c64a6436843439dc219fa19ac0d518cd0cb6ab0838f0eaa108218bc3172a75019603284ca824f2db40938986810b021406741c7a5a2152c1149456806325844a6803112bd036606c81c7236d0c8603880dc863f16b4267430189c2137c26142c9926224dc99e89ac85234714021896704f73cd44298f9284a74af469d421d9a7634446d38e691c1a395a103c249180d08066ce8e2f1ada320471b8e350a32112c63141f584f6454a0e4cfdb051d05b69018daa80370d0c30c829100365242093c0e9027503c600a8aa281df0a741a8837681130ad415e80691ed101f60778b2a80ef01dc5be8d9e80ef010401e8d5280e301f4038814900ee07fc10085ab024e00541e8906124921c2c38786d70cb61964044866b28a60d4a044c76309a20fda03ec07100ee16cc0938089110e103c4f780f10886054c72f407180ee16cc0938089002a0f4483087470dae0f4c0d181c924921e544f7826b0e161964038868528a643440b6825309d2087404c9009093501c60448127039209ac03b85b313de0f4c0d1879524921b5c3a38071002a0f4437c86690cf22a8c80484490d120bfc0fa888100fa0264120843683eb38841d18d4e83930f4c1934077a86e0f4c03b81c900e207d4989820d03461d1c907949083eb21ec1e5914504190726a1b8077011200541e994cf0d6d054e22c82bc810b01ac15d407780e2049c044801520c21d1c0a980850d0a19fc32d80d52162072418d8051072a05b470b871902823bc477b84e907da32c47698c2721da01da0e4c7470cfe0ad415e950300d23da48e98696810b022414a90610396339498980850cf219ac18d81fd09a20cb20bdc241040e3c6c11383991fcd054e3758cc080e301c4044801507a650dc0a9826b02d20a0465894c482a7049c044807107a64c4c70b9115064e0c7c0a09015298901c633683d3024e02240388f5924a60bb414081530e8e4924974825282a702241e9807104d600543368f5924a60bb41408cb104fa09fc17581f52a821ac41648747134101c633683d3024e022400a8747064e0c7c7c281531de6434417682eb00e209f4180412787a649240938001064205ea093c001064202241e9836903920cd404480d5221a20b490086590cb61d1c0008321002a41842d5870b1ee20d14342927f1342514c09384e907563b721a2c66b0cf211242678d0c866b1d1c924925d0cfd0c8619a835d0002022415b819f068a0a24000808906ba0adc190806722650d761a280010512022414a82af003a0acc7a893211ab10d160ab8c44865b39846d28d0f07fe3952190c2891eba0aca104cf25013506c67758290811306c404483d305f2127c0d8c1b1066a00743d3800106a20f4483082090e8e108413bc66b09a108266d28c87054a251a0d8c3d324920224000817b803a1d1c1e981a3041a1e5483086f903961a1433584d1064102260bd81b100260f4c02581a3202a0134193804f001e1be40e5874716f61c6400e82890f2a1a14a4d8321089219a43358088836305ec1e983d120c208241a8800104ee068c19685770b6607e43a38335003a474488684a12b660a2467b920101b60e3c2f691a1091e48e4a138175036219ac053808927290cd61e99248865b0f4c13b8209000205ec0e4c747241e0722190cda514f6355213bc20902f60f440fd8149003a12541c742098412052424f420982f60f4c0d18327208650dc0788d8103f221ec10487471f0508261e98327208650dc1148cf682f70f4c00a8277044e088c114832102f6082405983d303fe550470b806d13fd05ee19082770166088c11383d3002a0cb40ff8141061a3e1470b912d02f50cb619082770452088c11383d3041333dc104432184ee088c11383d307a24184021804f009601340d1938704121e542bb85b326f20c9c1a89009157909de1e982770642012c27d4321802a480413b849f053f05cc12c427786da0dac90083d3002a0f44830829f03fe012c0fd8c572a824c4c6e7801d0512510430884cf04ed0a7e00083d30346485c19c91c1286e007400a858283f707f441941f380020aea042c6790e5a075c04241b5865a4eda0c6c7970a8a136c26e89a48287021431e8c670cba061c3008289053e17440fd86d708b6) (ReplayFast.packedGroup 6 0x44843a3871503ae1c620a5c14b09c2137c598414b8296164c26d898a841346bc16a8a4e8297170426684cf05920c044cc858f131e08244bf866b074a09049e690eb1e96052a1d2c9990b1e263c4bf83010b820b240de84cf0cd615dc26686850d0243ac8918895030e3d2ca4a92a8841319ac1eb8208860317041d283010ec90e961d284db09c20f7c4c943a5874a2f4c1efc57f08750e9626f857b13090e7e707912a86973bacaa0413f8452088c09f932885ef11049fb83e726e50bb61a886b4857f007c1444255801632220e9c21f25e9046e04094f481571e0c4aa406784823bd4a1940618ea6139c8ac88190142019c7f88529158100be00f8681015600bca21806127ba0fa2055c02f28861b5c03091a9009244142f0936506460c9c1ef899707720bc403c84cd265252d45de823b01561ffc3fb87810fd22724085880317ee08645b8867713460bb47f183a5057e0e7c5d140aba7d2417c39e8c091d363032030c6d700c100be22c86d7005e27bc030d36500c100be22984590882143c017852726ca0a7414a8e650c523942030c2bd11aa2b6a017c459035237c44eb401f8a6e4b8400f80610539007e2a685450a6e005433d867908a64b842ff81d3057a293c4f78055066a0d2c2908d61214e147444a8639003e1084017405f82ca38a2017c3f323921b241948ab71cae34446448e511c0a386c73280ab005e017c12a82f7023643a200fc5450a6e4b840e982bd13de429c2a6801f26ca37c450b41d383a614da2a6c53725c2018436b45458a6e510c970854500c20af22a2c5370bfe510c10792e1003a23540d48df1138914de4aa85ff0a6e46a478a8dd88a8700041e14537843e397c26889550bfe19ac34287470cba061c239945921ce11546ec452b898a029a290c0d5030d147e5c492f70d3e1bba28ec8951d41146e13480470539014e443805289e300047144499918612642788d3a87670ecc8378c5f005e33c228ccb5d029900e628c8d330072371a28cc0411219144e3a6940710211426675803d0bb5140e33686690cd636ec98b41818026003c1c083690301140631e865d0e22075a02dd26700b645b227fc4cd28b2133a13dc019001e09ea21dc07100fd1036270843b22f1053e7ff80111e9a45f209fcfff029e37ec09f840c89f749149cd84c889e31a1c324956489df083443044ed8cd610aca2c95af030e18f43c6951f0a021a8a275c733162a132a032c06b00c9137602380510351136649391bc89af143c9f18fe514e902c62c8932080a70a2418c85ff030e005400f88952682393c02980b1023a29fc9bc84c3862e399a058c0530f4e1182029c2890bfe061c3e4844100a6118462380b080a7005414485ff030e007c6338c450f920c640299147028a07366bf86710399128e068807e886f38a406681290dae3a1a094c4a300e21c4c002870f0e16196c32c80d528a62a8c41b81290bf609a421b44a382e61c4c00286b6893710c4a728a58892b14c43b381a2891f2cc43118b4888eb2acc268446f81de117a096c12d0645117638d82d4875b16841d6400b940e002c26c89c4889f49b457f4435897e10d20e4c1c9014d0ce694a933f26650c5e2fb8ad7062e2ba2092c3270346049419c83068897527c224d4a315da166456f42cfa35217848d7421f843e0a242ff801527d64d047e084e70ea6199c4438221059e1c4c2d685a3233210644f7800f138227ecac6421fa7d64d047e084e7280e1ccc3348221043e11240c38763244e15742a54449843e3f0412280dd26ca139c36b82cf0bfe39d45a4421fa6823f0412293650442087c273890f0dae3eec00a87130b064b8c7fa8e1f258e3a1a221d0170a7e073221bd32d0a12068a210ce2902ca0372206c8e52b3d0e86336835c82ab089c0aa40d79eb63c744cf930b01ae0e84a8a43ff81d2042c82390d487830f04a7d41d1a772515a0a3c14703a10fde99d83d487bf209c04e43bd802a0ef21e8cf0b09a10f2e18284a2877b19bc8aa428d852a3ee4817828d014d0ece01d8035008230b20eac1d500fd0d7e5a889d906c62c8a179d483057905963678164837708ec11a89d282cb0d7c32683511f8a198ca44847502ca01c40dd82f313c22d9c5968b1b13a208d437090af0aee0ecc888956d10ce2d221d9cb2d13a252245b3873d27d21ffc3c08aff01d2278411a8351099a0ecc889810a86bf1a0423a816500e20d447e2866303760bcc1af82bb04e21b3c1d94121a88604821d9c4cd291227845b38b2d15fe274411a873d07be03a43ff87f70f021f2c1a68fdf1b16138c5a8435f8d021334a4482f300f21b3c4f08b67165a2bfc4e882350e7a40f41ef42e19e5a10fc30b846e859f1d4c00a84e72ad64bd20ddc16503764f6497341bb8376059423a8351078e4b9c47584ef0c760a1445c416586a23f143318e8682bf059411a808302bd09d6209889526fd0826856897482bf135c0af415b843e17d205fd143017e0084008863f255a0b3c038801d06be08240ad8f2504ea0c4c170420986be007431f82cf0dd6450c05f92ad077a1c4c1d9831301aa082417043bd8c7e3e24167435f803a18fc16786eb228602fc00c801107924a047b4835f1fa20c9a1afc01d05760ad497086010c7e0054a64938126ca18fc16786eb00e2450c010916f002a1334326867b0cf203544d0840d2112)))) (q (q (q (ReplayFast.packedGroup 6 0x383c06c8e430f4a0ee40b1838b1379036607180e91e222a1a006ca9b1522137c2878a99036608cc46c88dd0aee414c44b85c90772216442a885b108a21243bf8109020e45ec10d80e701d203940038a93150e19dc72f80d908ca20840068161022e1d643c284e3151e0e5c09b41618836236c2ac86e30e462a2c29e8a97086605ac6c9853f1dbd0036548846b0df215dc326800d0ab21b745bd400d91b2237400640d98466172442b882310aa21240d988970df243f42ab84a90c62003608b800d10f2194205cc295073902de0a488c680df0024595404b829201ba020c5eb2775000e001836903fe07c402085d50e5a1ca439580030172079c77582af072a07f400281490096055caa08dcf06723d349a191bf052617b40bc4041817207c40f38eeb03fa0014aa08003017207c40f38eeb055e0e5402080b3016e4a5499f903b237e0a4c6c385e1128a055c21184e8817307fca5880b902c2012c0a480410f1e03646e784cd03fe0b941d1416186f6000a0a0c15914562e2457e80e90aaa1dfc42d87fd253e484459540b9872a0adc001c6e705ca000c1ca81f1252a02dc05c80b30042079c0a481610082133402580c70282269c0778157105a108c0fd85e124720b9c9bc844b15360b7449c4141800607f40ff8149043e1d5c8308157071e1c040a0818080070e5405b81f103ce05240b0804103fa07fc0e5830d003a000a020c15700821a020a0c1fd000a07c47ad817f252a0e6a001c86b19a631946688c9318ee000c653404183fa07c4866804b03e2079c0fe800502920c340208141105a06b425081a3071d06b67ad817f2a2a564cabc41a3a21a03649908295072a07fc6ac4041872a05240fe800503ce07c40208681221a036415b8339069501060f381f122120c340fe80050282068c41680410736263464b843880834eb488681fd000a07fc02580410c7a47a43dd8f7e80831f7402084ff1db5068e0fd93ad03fa00140ff814903460e6c05c80b708ea1f7458741a3997e118459f886b05a5060602580db1eba4ccc19e8369014e2b920b7c0a726ca2a72012c24103de009404c8057064e0f1c0b782030882029c6d38deb0a1211120b7d32920b61f441914025804a09040f7905b002a0004a39932906ea3e8c07085e50dae0ddc7e2835b1c51015e00a824103de00947ce905b00121f14a5e81b704a2540402b809902de3e8c000922f061e400c9f1822d128505be02b8099002a09040f780251f3a540412894bd0f8a416c0048181045205bc0cc8175203a0c8c6bb87d10a5e08c4053894283030054012824103de0a7a02bc015048207bc012825120b641f40d4852d070202dc44f81a9002a009412081ef1f3a372c00081830c950096120905b0012072c220809528c606947d781a9080206041be80570f8a3bf40db95011b96013c1dc828920724f8c29a894318920b1c0d68211004a3e0202bc095035209041be840122b63ebc00482db00ae08141e981a3077206a41a88cbd0a3d0b6e04a81a906fa518c12081a50302100482d80090406013c81c82db00e216d41778e3926f2370a177c6ab257a516a16dc09528c6013c10185a90929068e04a81a906fa254404a81a3035107be00a81ee834704541c0836b06fa052400482410346254a14fcf4504a1068e1a8895f127228ac62684cd0aee1f14268842b05de0a2c053411587020e141be8351001204543118b8916c613844b041159e6e251a026c44b163101063ee94e2807f03741f38001009a373c135839523a2036c02081651c4238946fc8e2d1ace0e9401f86370916100a020c04d01b602cc00a92011f3a01041f3847d0cfe000416d82411e0a04542f685e5170210ec7c3934b0949045602680152402036c059829f04823e7478283e727b247449fc920f008211f494b80011b9e0b941358395060e045403881a3040641cc26b850d0a662e442798f0712f504560e58e211c4a38b46b38e11091604548ce840687cf01c416d82e5009a005433d9043112a319c6b0920101b618e47ce80b307ce0904782829f0d910f9e000805e874b11048e28f2a85ff00ac13f903085b71a043008041009a1a143a387530d02373c00a920f18ce35fc3ba4041808209ae7d18001074a1082020c66701ba01c402093050d0101060268dcf0cf2037403880410cda43c43338669072a068c16d93e30e0209ac88f853316b509ae8f594cf00021cc48a7866d0bca09ac17f8241234e3f6217fc67902ca026c7168e251c423cac1f342db872a01040d180010e6219b487880dd229e013467b81f9240208a416d85e504d620ec9ac8a4f02e6026a16dc04d01b603740fc92c919ee0e5402081a30002373c03886670cda19a439880151f0e03c488f82ff20120b6c15d95730ee24d9c3549333166a4aec27b404185ca0e548fc93e300024d9429a8b58806b00d40208c5c887703bc79c43e987d20af200dc72b003510462088fb082e3000436b40ed82e203b2195c03506551096112881a84bb17c412e44018002146a167c455059d009e01384fc876f17b434d425b84b60eda0e1ca630579008e01181c287df0fbc21243f3890615221f4c3a10db10f9e245840086930bec1a443df8446190a1d2c26b0e71030632080c08603001448d425d8bc24f120ebc25d0d1d036614480d882970c042e084cf0aee13340a586e90cd6) (ReplayFast.packedGroup 6 0x1adca3741fd85b238e20fdc081152107c610181ff063907be06c939483473dd44894197847608fc4af418d89a213ba0a6c14d265105560028e2880a70b644738ae2803b087c2dd400580a601c463381970bfe03c444a865d000200141b4801d280a07bc0aa8775031a005400283fd228e068a0f7c05300e2319c0cb85ff01e20074a0290e708ea397a0cbc00100a601c444a818d000a0a240cb838106d20acc4b38293056d065e9008154831b07c41448053000a007415990eb104a000c72f81ef1fc63c2c40a863f1ee23d2c0cb818c83e3014c03881d903df0074412877483b317fc3e48fe2839b18fc8b792ad28ad055600282b30bfe476c002800107020acc6e482b70bfe0da40298071002a225463390770f920a4c078840902aa0baa0d8c4e90e95014e00280530362035483b83f08363007406e80050362014c15941b19ce606c43a98639221506c6002836906f6061c000805318c217fc9d2801f20ee1f2410782b7081219d427f81f080a700141bd801d051206c400085ff000a43ac02982b70122025c3e4801527ce01fc00a8e3905861e447da4053800a0da400281d9280a0abc14481b100a643ac0c380dd0bfe005400f87c918ce07bc0e681f108c20f448df41f186a213bc0f884af0825073620591fd0a46073423041f189de35041dc81f083df06c444a82890bfe1f240ec940500a6061c00084190b7e2134007829305ae3c2c268826683b30a240d885ff260d06c614480010bfe001406a87470832003c04b82b7003a1a1482091fa834b17b4142825c833b12045a14181854a351a0a3c63f05a100160028753028e00740ec890f2abd051e10f8004823b19e472f410f8c720982057c8950f920b643c88656806b19ec72f4005830202bc01a8005051217fc26692a30cd639cc03893cd215a014c0c3865d0ade515c2628473071e089c111822921ce50ec10240af800a0a24266803500e2029c2688187098900d60028035051217fc15f80dd04ee13347398501215a4c343e484af082616ec68984871cb100d600282890bfe133400a8277006a0474024919909da134201ac0dd099a00d48568685014e1d1c339913b1a0d00d60028035099a544201ac00505121334a4d818707a10016a6e84cf099a02bc0a38895033a143c00280a10cd6000400a80a7279a4fec641832d006a0ca419b84050b0a201434687d305ea335c1c8810f224a4914147800f2b5d001633580050bae4f8402294970a55067605794dd000206340ce80050f4e4e020cec0a126e1065e9f186832011051e267866b098d02be267866b29ba000426680150bfe4e9420a800f028e1d1c32c80af28224de2057c5ff041e1d3c8c780ae828f537426784cd030e14aa045cd9d1c5e022c71b40ed82920904076913f0126404a07fc1491df902c60478095028d028e0a494628067028c05880330d01028e9d291a90d02461c9ec85e109d251e486580a7070206640d091050222028c3398d10806713a4058847d0cd21d4c81782490012510c0c18ac1081e3ebc0d286a512fa0adc05380dd0ce64dcc67d8c31006633ba05dc0bb0186132a058c01d01fe26fc3a980b081ff243c3a540b18702397ca6e80a706d649340f7400581fe1d1c00e80050e26183c4df874a800b03fc1b5801d070200040cb80b1296a196432d8747002a160c72f86850bda0c943359561000a0c0c88f80a7063e41dc8048b17040103fe05880ff1f5e065c06e8381000202c4a5a907d033a1334a6e84cf28ae061c99092230c9e14d442683be833b225406e800106a200540ce81b118524fdc2ff801f0f921d3c0f88fa9076a0b620f8c4a3173506c606e8351227619cc966801f01b20cba0cec4b9272d065ea5a8381032e01c444a8001001209041a8836b003a04540d8826f014e53720cbcfaf01630074058890f033a05240cb95690632193c1c08c2929ba397a0f7c28b00da13ea0f3c48f152107562378462836f54641ea41b381ba48040048966835b2fbc1b18c4d0296300a0d1c5e30be618f46e24189923e18544cd89ec8303007472f417f86f20a74047923105d23b0444f41798c4219d20b1d52505b105868b98946826f08340ea4005800a3332098c6ed064d045e7f6814b26c104262cf8f74820f53546d940e7a24e454a06cc0d300e2034c2bb80d929621122072c24120b5036606c8593153653ac06940d981a6241c0698577062e06f43b4894915da137c56180d901ce25240728aec81cf272c561835106c60d6454e874d0da5039611e8743218d03662ad83b928ed034e33980dd1a2100367d58fb1040d001e54d8de1001a01fc54d82330aee001c546874320ba35f41dd85c9077244ec1a88a8b10ae169c9ba882315223fac3a287b90c9a50d433984a908ca516a003c00d00fe2a6c11985771272001c2d38a910ce62a5406c80d3021245ec10c80e915263cc454386770e7e34bc54e86b911c2519a069c2331ff1001e03f8a9b153e3f0c42d877f10ae1e6442c87e10e7624e400688dd152219cc8a0824f1b66086410d80e701d203940038a8b00f23cc41e282a128ba04bc54482f1020e26f40c4813106660cc435980d2820f0df40d4400d927200342db40d982663e344de400d8b7601fc54c8a9b046615dc548867309be003438f87430e7e2a3454e80d919ba3dca06cc1b308ca119c54983731512)) (q (ReplayFast.packedGroup 6 0x21410f8017010e03742dd8212810f001400b80870c020c9a043c0870136014c3e480870e2e115c287821f0882001414a8097018600fc8d6816508ea36e2061c053002a005c0438457084e02143b18e791ce6153a043c08500a6319c213842d002a2004100874f01e2021c061845301da0434205867081db005c0028053043e109ca42842d10020c0400a874f18ce03c40618453003e03d448580ec81eb171c268931e81db096474180c881870014029801708c6293c0ea867b1aea1cd481d8442810f005c0298427010a087c2dd808708a62bba043c0dd03190216029842d000a005427c8085010e2004100865d0c7a5624112822707e6293a043c7170a6102160d4909f08ae39ca029c017000a014c14e93df008a4edc193405b812603b4a5786c12465014e0028053054e19ac02d92670d8e0214a81826e80b70b5402d4085800a014c1538e731daa325400b8015034a3c747968699010a17f431e847304be09a43ae83c2810b001417e8f1d1ce63b5400a8601287e16c49dc8037064e2d74a2b4053802e0054029861b00ea0b54a1791bf0cea19ac07e863f1b260984a2b80c30c7e0054002865d0c021d74a1f4053800a005415a82bb0c023afc02d80530c7e38241d8816b1ac1014e02d80050576021400a80f50bd618f48b580531ce607440e34053800a0ad407a9443057602142f5906922d618f431d865900b6242c00b803f05f23afc0358169008e1804a4280150cf612fc39a84eb2b5a16ec17c8f8f010e014c08c40f580b6001415d8ebf056a18040428015076249a407a867b284217f421984e924fe2f0a043c151010d03d600282b5002a0aec75f806b21d634f46b0405b800a0aec03582b5087a17ac2f6805b000a0aec035843d0c2e10e475f82b50c0219eca2184b70c26225493f86e901aa28c4288405b802a160c6b0401780b6001414e93b701ea043c00a8e73093e073ca5a816f053a01ac30d9245002e3f7207ac05b021e005400287470daa0a749db806b13821a14a4d816f28f6558202dc10f037e056c10f845500b61d1c38980d5117a397c7f0953080b7043c0ad8c6700b604b400280f524ce242c0df80991d0e0552096c015000a1d547d6860105690436739802681eb016c0ad8895021e050c0df809900d610fc6b183ab215a073400290eb056a017c921405b82b622540878143037e025c22a806b000a39cc02d843f0756515ca5480f71b59016e00281bf055a043c73990eb02b6319c0a1809701320a5400a805b004e153c07a866d04fa36bcacf82c5060e1f8c1ea40f5884e225422a821f088201ac00294a905c2143c07a831125fd03d600281650219016e0ad8427000a06fc156810f1ce643ac44a8c670286025c04c8455043e01ac00a80f504e652a417e805b0a16071402f9086821b13446dc40f59ce643ac00a866d02f2384c07a802b021a04b207ac02101ea142ca4e937a82f3529c27b8f4d14ea06720adc1bf021e001475f90ad02b6082416a817912163c747398fb306a50826135815b821e06fc75f806b002a00143008df521d639cc69e815b112a08220dfc1bf021e001473982bd039e0c6c0d49443264237c49b28a0e837f043c00a800508c6200428081bf085a10bc13b8e73057a00fc4f78055066a0804013830f19be19c44504277800a293a12cd31f1d3e28744f28851144106fe400810f000a293c2808005202e515c7858229237e39cca8582bc821f001408781bf04b20aec16a84531a2d096633d8457235e52b492841bf821e13341dc823f00d6115c0df88190142175ca5d8727014e52d4a5b940700523aa2087c005021e096422b829c821f19ec33c8277261a043a0adc00502b63ecc0424277800a242c33d80150e5e1b0c36386bf0a7e37f416682610c7a18fc13b82bd05760c6c01f867507e6114c10f8227044615d41f593111c4e210213bc6c3002a1afc16682610c7e001448586c71bfa14fc397806b08ae10d433a82b5010a3a4c1c3837507a90966002823f00d6096435d81ce84b3001403580a1280205d4a5a84dd008a069c99482410cf200540029365153a029c30d82cd07ed056e0ad853f0cf618e412c8005260a0ad20adc53f04b222540ad4259800a4c3475f8a4e82b7001429f81cf0a82056c14e93b702dd056e00a800504d60c6c8758085149e0e1c04684dd02b64ca40b4916b04b20734988426b800a0ad20bcc53f002a001430d8075285e19ac986826f215a05e49dc945706ea0af420f83f682f314fca17866b261a0014135817904df19ec087426b80ea44cc15e4179a85e19ac856853f285e19ac986800502f214fc002834900be0f52133ce23220e38820b7c2b502dd07fe00293a503fe41da12ecbcd16f22e644d68c17143e0d5448b4251904e3722082c1a10209093e20b9105057903060608862847f001414e4231962241fc594422d99162132108c00126e1048e0918dc11fa5083e26990f4840f09ac10389ef0c060004a278df51f4646a4220802f090a03543e48ad2840f27bc7d185210d010816336847c82f705240bd4201800a1f240ffc0d5053906564b480d114a2295a09ec6d702dd021e0f08015027a02647ab8195033601140ff81fd2b161aac1d780870b720e4c1da822b0e5e44b42a58e291d661354869869f1b6d07fe04680150a323d5c0ca819b2ad20054714924906e2) (ReplayFast.packedGroup 6 0x19aca2c86850e8e061c22d402d803a133400b8005005a19aca2c84c90d0a1d1c0c3803901ba0a6a01cc41100bd00b6016801d099a50f473987530c7248dc00284ab086e442c83a80dd002e0a6a016c4cf003900ae0a492b480533414710803b04cd007e117823b14ad007600f8e5f002e007427181ff00e20c8414d401f803a19ac00b801f099603ec07b8015000a0534002849f003e397c002801d0cd6005c26580fb09c6033c00f8e5f0cf6001400e866b002e132c11183eb0452089c41084e3002a319c44a8147060a0f2c12d874f1c52059489781fc8047189c4388873101a1edc20282651b3d007e72f863d04c1007672f801d000a4b84014803f0046007ca68948504c20c6c31e853527c6177c5a1401f803a00a49db82ad0cf2007c00b8015000a1b5c016802b198a0d4a015c005006a0c1433d8679000a098431d802b1c5100d636b8c9a805b008c00e8029276e0ab433d800515824ce2011c01d00524edc15681b5060a00fc33d801f002a0014011865919c201c40668e290e2604a405f8e8726960234327805b1a0d008e33c83050cf649fc397801d00524edc1568047007e4b8400f8015000a098463388950f92008c31e802d1f7652147e2804106360c3c97f86d7068e1b22016c3050cf219ec93f872f007e4b8400281550dae00ac043924e805705943e48047276e00540489243015e38e2014c3050cf619e400e8005006a49fc3978029206603748d681f923f207b4059833b03e100a601a8305003a4b8400f8017000a00a424f83f5083a0fa401c806900560154274809d010e3eec016924f04cd01561828005093e10741f4802b0f92319c33c867b24fe1cbc7ed8069002e005404b821f1c5205948fe85bb21da0704062945f002a3a1c7ad8c990261010602f85be8057001421b4029806a19e4182867b24fe0074970801f002a0014a5a80230cb2338471486c502de4e3c01c809900522e1a011c015003a52d40118679060a19ec93f872f25c2007c1308c67112a1f2431e802b010e2cc2015c017002a001404a808f043e3d942df91fd0b76057401581c10dda4ca40624023860a00140388149001217e413087c9265213a431e8023092d00d600f801d006a19ec04d8ac1060a4b8433c8017002a13a404a808f008218f493987630ba21ddc5ae8261144e1ba42b8824b28423c7c2824041813652d418292e10cf619e400b801500821be432c8ce100e20c8451385df00aa4e3ca08930d02d61ba40be8bfd246a022a02ac32100e219e400b8015000a029c662867327223412020c67b01362b041828679002a22549bf804100a3029c2614041912a1f2404d8005008241e201ac0350073001415a867b0cf218f4a12876304c21ba4a818088806b007400283e9056a00e4028821f012e02640348295060a4b8400f8017002a177c02a803504ea03547f08b4280ab00147e2938c80a3026400284208073007401c81b309d100e600e801f000a0ad418292e100d500d601c8050803f007c220801d002e4e94954401f803a4b8400b9366803b005c002801d08820bcc11f401d800a0a74042801f0bfe001415e803f288627bc0b880d5214e148432e80350c7200746828e250922030c715401d802a17fc00282bd13de035444a874f28861f2429090a7066a05c402a803f003e005c0b289fd175600748e489f305064192061c005110e4d946f889e0810b397c11f8085166200142748fbb057a00fca1f8679149e0054043865919c24184a818e29032a3442043c65d0c7a00a2042c01708bd01ae33d867909d22cc42ef863d284a1d8c3bb865d0e920064a8191d280a705ec0b240519ca6441c723404b81d203ac5b540419d820baa00bc04100e201040428053002e001402884e300d6021c025805e810f51048d6406b80a6030c028c895000a0144035404180a200140438895008201ae80b806b087d0106029808718ce2254028821f002e005400284e3085652146e690eb1ce6032416780410c0205bc193804501da02641269363097a03c4a2b9327225903c600a81c1098211c47448865171503b6022809b035e13147ee819b2106347c3fc404180a6014404380c9059e138c739842b1b9a005c0029485112a037422087c90cba18f40209457044e0a1c16c80ed276e39d42148d2c81db001404c80971b5a0d4a064c0530187138c7398051002a001414e8801057a118c15d865d00aa07648df804111c5021e02980850e8e22bc042874700a2014c00290170d0a115c527408580a200143358d63202e01ae0358a4e80a3014c10f8015000a242c216842700a2364c08e9365019101460298427000a087c00b8085010e03742df884d00a20c9c6338005188a52140768ae305b2030c53a8687075d03b66b880ad1a55030e57182d9184229d2028c053043e21342df80dd18ce005c00a860113de197431e80c327c629d40288122818700140568d2b290a2b8a043c053010e005c01f804b000a017a043c017000a014c4858427043e0c9c0a48087019200d408e849f25be1a12043c00526c902160428157010a014c21380051216087c00b8151010e52142688ead1d3e36da043c05318ce001433d830504c2115c24f8a4f0c721f2415e844300a20514338408580a6109c002890b043e005c04280871eae06a40ba947308ae04ac06e85bb026e1d44277408780a6))) (q (q (ReplayFast.packedGroup 6 0x2b344c38a0d010203dc3bf87fd07c20db4089400b87ae007407d805901da0d44072805509ca254c005810301221dfc3fe921101f9024604881011392297a048c0f51b65002e076836d12a6015427280fb003a03b41a880e50016299c08083a680170394076835101f6015427289530016005ca79801d021216240698a0b17b6046c5f4400b801602445e74109802e03b407d83d701ca53cc4a9801d00b20d44068810903460ee41dd93c7159627d45ce808114aa0772084c753002e0f240c940fb86d603b200ec0ed06d603a459d80ed06a2039402a84e520c203ec084801d0e8204344359062821b03ec02a84e501d62cca084c36d01d9040e0058bcf0c4a2f6207ec36d003903ee830898b0e7a03b41a88923046e0f843fb87cb00aa13944c0875301ca24f400b902f014e23c44b240f794ca36cc5ea40f5808228240408ac681db03d407283d70d9603b2078c0f700bd00761eb80e5003a03c207ac0e901ea039425540f586f203d2006c061001903d60b980f517d903de0b9904c81eb092403081aa81e32a744c48bf11fde18945ee40ed803a38a2074c3d701ca03a435e82170d6903a600e86b4815f262c172823b01ca0f5c00e83e10ffe1fd43c087fb0f262b445ec80e901da2fac0578009048a2844040890717ce16040c78191025e086ca048103018e121c60a907f174102be5ec8bef015e473a076c0e901ca0f5c00e80ed17de02bc35a40ed81ca2b447a98009099a1394508940901d62f7a074cbd9047603941eb801d07c21ffc3c0801714d201045ef80e90a761492074c23b17b203941eb801d07c21ffc3c08a6900822f7c00b953d1eea14ec05740e58096078407283d7005a13c201ac001006902be4c58bd909be2fba025c0cf01d21be40f080e507ae00b44a98b3d047648443ff804b015e54f403f8109166102be00495628097078459e80e507ae00b44a9823b24221fdc3e587ff10ba1cf400b89d5247a2cec3a9853b205e2ccc5988af5009602bc3238fdf018e128c03c8b3904e209140de85a50416293a074c1e101ca0f5c016801701d21d4c29d902f01da033c327804b92a62cf4025811e81db418459f40e983c203941eb802d00aa133407480dd00e21ad45f740e9802e03940f080ed0702095c0748bf081db078407283d7005a0a5400b8e2d1b360af4682895304c6009425140e9835a2842072c0e5163d007e11e8235003e2ebc00489f881cb49943aa80d5802e2042067c4cd00a9032600b9186815740248694093959a2ae47588de320b902261c38ebf011a022403081b100aa12dc030802501ba0b3c00b807901f234ec055408d802e534a044c0610362005c04484b70d010226049808d004a018400a80890b7e16ec0e0909f0e5e421a044c061012602340128015002e4f649bd9346804b015436b80251f8a018400a80c9019e052412080d51c5255f404481730eda2a6c0498399225a06c206acb6316561d044af84cd00f2138c04c905b169e1774a7f40cf80c255b471440c98dae3f1406480cf291238a2067c6d701923f140a482411c52416c78640c9899a1b5c0128fc5019238a4067802d013a018403c8f79047a01ac19f929f06ae216c3d78af2819f00e404e40c98dae00947e2806109c6017c0a482410132416c7f580a7069d030e11e90fb139102265b183611655009602f80250aa609040a480c3182a3f140308015002e01e417c8abb034e4ca482d80b7077205d42bb82d500aa4a942668e2901923facabe8f0d006e022411e85c50e5a215442481b11f4e132c165806b067e11941ab8230804b09040a480c3182a01a404c87df1576009482d83072006539a061c241029201a4061809920664ca482d889e818740cc021805500c2033c10186df0482052400a81a708ba06c498780c2819f010c02a8dcf00d200547ce94c719ee06c498791d107be117426540c9805a54b2062d12b036100a674a8028813b02fc064803f002e033c04e80c51185033e00b80c9008e01842a98a6b13ee01e44088755015503260508055002e0a5415a882904a203242b1821c8193033c0508295105209449b380c8819f005c0308a5a8193005c01688b6813b005c8c393d900c202fc40887470eaa03240b2809d019b0ee4743896d05b1032600b849d018a3a9204ec0610142005c40887550e8e1cdc05f918700f205940c48ed5013a44cc02393c0818b510c12840c382f6251479440bf80c2005c1b2406180c20152045cb31168225540af8b448113005c81793d90111018600b87530116018481784e7288619fc12882b504922f0c4be840f034d022e2738fbb0ea6005c71491870cfe073cab9808a812f01e49e180a7012d02be3a0922d29fe03a45b54097953a2b1c55c94f512790246a7a8bd681174d9c01640879656257ca7f8b4e810b00549bd9073236901ae596896116c63a3c57f405b96422d243de8b4680ab005c340404181a2083a016d0d906a20074020802d15ea44748174041805a512c58f8953008243646c583511f32015403c88030efe216c4538b3a80ab05cc8618fab295e4a0491940419b16007486c895300821bcc57a404186a243640168d8b0012007c0748681099a461c23e907b0cbe09c417187cf0f02042c03c800c80774d541168e6680730524072401da7ea2a3a00bc017005a007410f84d0802f00b400e84cd002e) (ReplayFast.packedGroup 6 0x1540e9944301e604d401980e501ea197c266804112ae24744aa808324ca2542041c8b1116a0d4414a82370e7a0e0c1f089610ff61ffc3fb861f0d3a1e4c41887cb211612cc171844708d20c2c3b587a880831be4a03813900aa074ca21801702a203cc09a803306a2039407a865f022a133493281bb029a01044e981470bde0f84223925e80830d44079814d0376020c0af83ff0bde2c9c23292f11642044c9a183ad00822c920a6cb2313b2020c0a6405980aa074ca21813506de501c09c80f306a21d4c07280f5099a0d343be877b0f261f2c02c8271056e43146889105160e3d84251413983a6039402a9407099a04e40ad9443026a0d440198af9129627340758083069a17bc3be8af30f260e241b78aff042a2bc20adc1d301ca03d43349407026504e60e980e501ea19a4a03813303a6039402a9407099a510c09a835100662be44a589cd160203ac1a6807101a60ef43bf807f15e62bfc3fe813882a3074ca039443026a00cc3a980e501ea005c8778151238a055e1a1937282ab1334063832105ca047c98d813a82a3003c00c8e6c829f059c1f7414d8bde48b45a983bd16a1051e39e953f071a278a0a2c35f2ada3a1c2e2827d10aa4d34227414380ae018403c8955168e2d0426889c90efe216c91e86d7169104f622f81379d6e039209ac061057904ce9b3916b27ed04c62b1861b0b1601ec92284e701db12dc34380ed11f63c7480c82e1002e11040ea81311f8e0af4461826d06264e745a14131896e1a1c47d8f1d0e8e38a4029822d04d903b625b88fb1e3a406417086990d8e02a440980ed0aba3f1c0d484770b9a178c384805f15dd03fea5a84aa802717842f585ed08324afc00880131f5e11ec95540b7802e39a2058c753024501be0a480b7108201bc07f40598cbe0b8a020c07f0b3601641a881330082077c1ec404180fe04cc2cd895123da078c3cd879d0f261dfc020818b1646020c02b8b1e80df01bc058412fa3a2470a044c0990111010611780408183190406040fb81f6145a01cc74d0071040e00b810281fb005c07e401b8e66006a096c0171ab904ae00b94668253005c9024127a23a048a092c0170cfd048e00b902e822b005c9ec411387720b7a086c001270902be2f2810c80df067c40e4039802e0a32004c02b00ae0e04000835100124dc41a7402b802e1a0408a8009005615dca5a8351099a4e5a015c039070a033c0a494b5015e00aca6381b9037a083419080090246044c03786611ccd048e0d884f5073d044e0a494b500560834063835100121ad408a8113024d02be780802b801204541e9800500560524a5a838502262c7c10683b906a20f6c3ff885d201e2cea015c02b02962cea015c351296a0e14089802b175a02bc59d8149041a0ee4015813509590476119822f12bd00f6a728431007a126a08dc6cf1a41042e15a80350575029600b91f0810b0494115405789c60152028c9d703f62552025d4b5013500f611d8934804f3d3c4214005809600f4220800501ba080c00181cb03aa20bc04d8295004d012e01e80dd0406000c02b403d80aa1334172800501ba07ac101800303ee072c01e800b01ca0c5423c83cd06120e3c62484b50306060464190270b0900f600280dd03d600f414893f6807b01540049367036212fc0ed93f6804f0c2425a4005862a009c002845900a9001606e81f703d6012c15b8eeb009e439c8e88f4501664cfc0028ee90bc24152002c04b01ba439c0528295004e000c00285d308a60c2401e8d56800b012c06e81f7009e3d1499f90f921ce0adc0138203000a02140288e66810b114c340405181ba07dc7a281eb1dd609c4038820300060ee4063800506a211842668051128a519c0a793d9010a1d942c383810cc208e412e40518cda3b2a025c027000a4f6406e910f009e01c410181f721be439c87c8f45010a02cc81d842500a1009e013804f01ba01c400283512886042c0258f6700aa06c407e84cd26e20a5a085c1eb03ee012c824402781ba080c001804f03d607dc22094bf1e2a14bc2f0802726e609ec1fd4027931a2edc29f8541004e042a01ecda7191200f470d88bf1ca100de0b68e48802b005401b4119802a0bfa087c0150a31043600a83b682170054abc4109802a541a081c01504f1040600a8cfc81fb19aca3340fb8d16145207ac01708f900d601a8eb5013900d60008553027a0004044803501ea4d9a07bc0e501124d9a07ac61d040d03b634c944681d308d404080e925b22d4457f8b0d22e21dea074c2350102024496c8b0b02ee45943be40e78e8e005c60f83ec81a7005c1e7924880fb456417b401f802e4f640e4401da2324e32006c159171228ac4ef8185012201f2005c01d1eaa002c00e805501ca00342728ba9157225cc4fc808101d6007c085877b0f96029c00b82711fbe08145b4400d86d6003200ec00b163e090c00e40d181a22cea048d23d10b61dfc073401d81ca024400e8367095503464a989d5167a21ac39f81f4812352d400ec00b175e295c00e80910efe216c1bc81130f3d02460058a57012201e400e8baf12e62e9c068853904320b940898f31025e0dac0d4801c812302444b9401d8016295c4b980e5157227e4040801d012336cc5d3401d801627e452b8baf0efe216c7e1923d1766506c5d8400b81ca0f5c07480ed06a2007407d80590016)) (q (ReplayFast.packedGroup 6 0x17400a801100aa0f7402e80e521ce4d9a02ec011016a02cc8e281db00b1008e01f801100aa0a5422080ef08b201dc03582af00ba008a010c021006e46b4008406b8022016601280dc80a700449068011008606640d0802b01bd01067678cd10db6375a01fc03f002100de0088055006e0104556803f02a5010600880dd008200dc0088005299e4464a5891eb219e0154008835105ca031c26690df20760502020c011006e013c02a8523007616bc0f681f900820394a218111261e4dcc15b84bf131a2edc1fc8f4d0201010602a8011007607e402780c901de151c00080db07020ce201dc0dd002100de01b81d500210076008803f0579004600e80530082004400b80590882015c01d8687114a0aac63f801100b2015c01d8687114a09f400e82ab207601b4114892700a601041d0812d0cda029405880c9022a005c035807121860592038c8c30b7e04fc06681b7056101ae7d889ea8077016402b8053008200441d0812d014a02c406480171a7604f4035827d0502345c03889eb1f66028c039803a80e3007403582ab1c5101ae00e805303e501660298041006f4fdc072401d80a6010400880b1052a005c00e80e503624b34637935100b242fc69d87b51c1a20347208c511909007602982b704e20af41a880112b3a01041d981230e6e0e8409680a501620154266801700ae007469d88c308ca136434385772076038c01b8b2d1656254459791410d3e01fc2d493f0806f065c6be83e112be23e45b18b0b010e2d3c3fd87ff0276032c3f0883122c645dc0a784b0803b015c0298011074204b405280b100aa133459080370d0e40ec1148b47169600741e0807e806f004405280b11642015c2208053057a0d4402083b3002e048c39b812d00aa133414a8b4112aa2d1c01b8b4b01d604ec1e0806b102e368a035d20300d63422029c05301320154266804100220e8405280b1002e4e3403882af04a62292038c011014a0e84093835280a700440588053055e0312035ce0d1c81014e02080f7013901060088041024e0e84052835300aa010400880530e4a054a029c053025a19b405280b1021606c4a21824f04fe3f8c05d82bd0092009404e81d7023249d4193405380aa114ca2182bd01120272020c011074204b405280b10192045402a84cd002e0d44020807b08a6039407c805300e201ac015800c80e30a540f2406b8b764d54112848c80a701043eb80548083000402080110cda01544d1845907023722020c04126e60392020c0b700220b5c14a844100ae01ac0208053186101ae6858da1217e1eb43d887c310ee0b042de8dff0d0e392a029c29523de21cc3db804108da33ba020c60b00e1004605b8041002201ac029860b00fa150c685407d8c160a542a1805d1c960aac2498e0d1b41014e688807d0882010402982951cae124c70694431b4d01f60088d1100e30a5431388730f6e42fc0008da680bb183402e404180220004029805500d601ec9b980e500ae0adc0088115008204947ed9277262d0106029805500d601ec9b980e500ae1d1c020405980aa015c25b813680831194008835100d6010402a84cd056e09c42c68059025656140e1405995fa561c7b58b2307c62d3a029c01100d6150c09e402f909a41cc07d401180aa014c02b8441002201ac15e80410192045414a8017039e016409e8603005e27bc28793650c5621bc43e808300e201f437c87090d121a82041ce2d1a0a124c712407d9502508c82293191be224a450e89b914422dd48a04071a142059202cc0c9039e0154266805300ae004403582bb04e2005c20d84531a764d945fb8b710b963f7a029c06b057a0394a2193f6802301ac15e82bb00aa004409080e4802301ac15e82bb0082032408a80570106014c03887470b9e3ae40088019017a3da403e824d06820b8402c8747002e232a03ec06b0576014c3a381150192015402b85cf00323da415e8131214e01664f7813c80a701ac15e805300fa429c041804100a600f4057874d00ae0154266846500d60aec00b8059005e38a46888e69094e051202cc05900aa01ac15d80410181016603582bd00a601f4057874d0106015402b82bb008246fc26c90a7027a13343018059208a02aa02cc68700b202ae6f89365140626e451083c114390166189924726ca0b64540831b1c75014e057874d0106015c03582bd057603c48df84d900b2059402987d9029215744f780aa80b3005c7168d0500b200bc4f784a70b5238aa057c06b00820aec15e8083022a015402b8125262e00647b480af018303b409e40af80aa015c0929317017a006400880c901823ae430189ef02061f947b79319015e09341a0408380ae01ac15e82bb019204543aa83eb02560f9411093170032542c7b4407d80ae1a1c220806b0082005c4f785bf109a09b2035c05500d6116403e406b80aa13340f0806b0082005c041837b1275020e03e806b0082005c012807f023a51d40a189d680fb01ac04e835101ca07840208055099a06c407e800c80d703241c081cf013203941c3807900824d940354059852a005c75280288083074c07280f50cd2501c099813903a6039402a9407099a005ca218151026a0d4401980f3008201f44b18b53169611fc4f18235069a01641ff877f165e119c3fe8b6102260f6203ec1d301ca0154a0380f5025201f2020d4070272) (q (ReplayFast.packedGroup 6 0x32346428c310926275c0f3940b0115002e00b8009000634ec0058e4519120cac6f5400b802a005c0088009000634ec9fb800b08be074c02a84cd001e0d449228013014a04b402640158422003a009c0170012000c69d93f70016018c007400b80aa13340048011158a002c05395611c1e004a007c01500aa00240018017000a116469d80110136001402a80c9039e023c006805708ae1164012806100f213340018b210032003c3a3808d025a4f0c00f82a9005100665fa899518122b6407583610045003e03f83c1001e2b741b08c0c801f01fc6be95530592030c5fc400d8022012a004c00900ae0044006800505390036004866b06ba0024a03835100ae0044007801900360034069802116c6188c54d40218abe00844b0840d13c1008601086231271008620686231379006e0048057280e003c00894b50036016c548401b8012015c015807f296a0064a03800f00220d44017801b2a26188c5b1401b8c462cb200cc00900ae501c007835100222cec59880d1003200ac3f3401986a2004406894b5272d003e421802712a6137c59d4009801e000c02a84cd0032139c00d8021296a002401685770b2a01bc03f4009870a0d444af8b4f16c62cac075811f245a0024251402d870a0d446be8b2312a22cb4075823d0e7e17242e1885b09461dfc4e4800980f20022010c00f00aa133400c84e7003600441a88021005a00be06c938a805b003c016836d007100b602a801909ce00840ac84cd0022003c1a88161171228ac4ef808101222d3ca7a8b2a8043015400c84e7001e1334008835108ca034c1bf8367014a00c401080e915362a4c543855f1e2d008628389bc803700441a88b4712aa08f400d89d700a2024400e837f1691006e1a894b52b0d006600c801b16650066010801903621d4c002801702ad00860d8875308f60324320401b80aa13340088465151e002c582829915ea02c40d8400f8022008400783a900a9003e00a802d0006005c01788c30022008401692bb001e00bc012808f021e38a434386d7006a029c2818095021202a4151801b006e1d541238898806f3fac89781631b7d006e0088323173e006c07340358006004406c80070ce6350a017c02500f201fc01092bb0d0e119400884d1168e2a444aa8b41023a0ffc4e48af70efe02940bf87fd164252045a4402d8022127a010c1b10022008400780050571008628180f4803b2d1c590895501862d02009c0f50361003e0008011053a0044a8b8fa30006011c01280e10bc611ec36b80191ec6043c322800f0dee4f8a007cb59015a046a002c00f1c52004405094b50026003c03080bf000a00b400e8b2b00f2136c596895123da0d1200ec00f017e00b400280610026004403c802109b600bc1b0801c805f136c3a18061007a01e403f89610b2a041a010c00f017e01840088b6306c22a6a009c00f017e01840028013008a00d400880a1006e008407f8b210076045c017403b8772240491a4037800a01fc00780bf00c2004c02280110142359c01b94b5164100de01b87bf022d00be604836115b1008600894b52721003eac7802f007e008400880a1296a003c590835118990086010802f00225374007803a807f008400894dd001e052c01dcc090c462f52017c00f004200bc008803798122f543118ad8805f004405094b5001e0bb45904023981248b44ca400f800a004c0248003002e34ec0118021036200440508199034252d41a88005002601240078003002e015426684bb001607bc24c80b88047001400980490022175c02a8eaf26cd008600880a1115a1d4c00280130092003c2eb8003002e03d40918669262e007c099856a800b0044002401d953a19cc49c83451535004e008809f00d24f7c0508017296a015405380c9099a33b400981b101aa4c3c28980650e8e2a74049936726ca067c082401380aa13340648011014252d403084e501ea50341a880330266025a002c0a100560092001c00300b2000c008867d2359000e02a801d01fa004c00e8005000607547cf81b0803b004c00e800505ca133400181d500420c84008801700020e3c194800b1d6e4d44991802309ca12fc25b802f006e330c236844d0f5a42ac6f9403780ea186c16a924b247247049aa402f802e1222011c011071e00040d8942f00461d4c18682fb2b2e091442581112962035c0f44023aa2a45fa00ec00303aa008400882548007004c06e802f0046000c0109201006e00741ae801300220014086403780220b9406780a702c100be3a9910f1ec2426a011c0dd002600148674021802652d400480dc803b00445e4401580220a72009c0dd22ce017a008c03b0022009400e4011807e004c00880152136039401193f68027004406e8055002203bc2738023002a0c8408a801303aa013c6e7802f0081004e02a84e700ae008c15b8011002a0c8408a85b503da008405180370452075400990df2076019a01bc02100464462010c01100460adc2288577000a433c02a84e700ae0d4417280c7099a00848e0865301c6048c13e87370062170c0aa8b2a804300440fc81ed045200440118021000a005408a81d5009e3c84097808480470044002801500aa0b9426680170086456406e90cf00a6139c04c8dcf12e24e3200ac011002a0e5401180210579008e008801500d6008600180dc802b00dc28780210046) (ReplayFast.packedGroup 2 0x2a8001000a003c008809b08b2015c95d80cf001a01e41a880090006005c69d801c800300043a9875500aa13340078351002200544a3400180aa133400780110002002c0e993711522004400783510012000c00b802f01b2508c94b80068017002c06481150e6a19ac007803300220024001801710d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30739 : (runProg 6 (evenMask 217) (s30739,get4 s30739 0) p30739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h22 h24 h44 h72 h86 h88 h90 h102 h108 h116 h120 h122
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u52 := (R (R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108) u116 116)
  have u58 := (R (R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108) u122 122)
  have u50 := (R u58 (R u52 (R u49 Z2543 49) 52) 58)
  have good : Claims4 f s30739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,Z5008,Z716,Z716⟩,⟨(R Z1733 u50 50),(R Z5800 u102 102),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u113 Z2574 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z950,Z5188,Z950,Z950⟩,⟨Z1925,(R (R Z6795 u24 24) u88 88),Z1925,Z1925⟩,⟨(R u120 (R (R Z2908 u88 88) u116 116) 120),(R (R Z7623 u44 44) u108 108),(R u120 (R (R Z2908 u88 88) u116 116) 120),(R u120 (R (R Z2908 u88 88) u116 116) 120)⟩⟩,⟨⟨Z366,(R (R Z4308 u22 22) u86 86),Z366,Z366⟩,⟨(R u90 Z1267 90),(R (R Z5326 u22 22) u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2116,(R (R Z6932 u24 24) u88 88),Z2116,Z2116⟩,(R u58 Z3194 58)⟩,⟨⟨Z562,(R Z4860 u72 72),Z562,Z562⟩,⟨(R u90 Z1434 90),Z5604,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2353,Z7150,Z2353,Z2353⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3668,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z743 79),Z5056,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1785,Z5849,Z1785,Z1785⟩,⟨(R u52 Z2656 52),(R (R Z7502 u24 24) u88 88),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R Z192 u72 72),Z3881,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z984,Z5214,Z984,Z984⟩,⟨Z1941,Z6831,Z1941,Z1941⟩,⟨(R u58 (R Z2986 u50 50) 58),Z7669,(R u58 (R Z2986 u50 50) 58),(R u58 (R Z2986 u50 50) 58)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4740 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1337 90) u122 122),(R (R (R Z5364 u22 22) u86 86) u102 102),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u58 Z2156 58),(R (R Z6977 u44 44) u108 108),(R u58 Z2156 58),(R u58 Z2156 58)⟩,(R u63 Z3234 63)⟩,⟨⟨Z608,(R Z4883 u72 72),Z608,Z608⟩,⟨(R Z1470 u31 31),Z5671,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2375,(R (R Z7206 u24 24) u88 88),Z2375,Z2375⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R (R Z5081 u22 22) u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1818,Z6727,Z1818,Z1818⟩,⟨(R u113 Z2738 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4034 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),Z5266,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,Z6854,Z2016,Z2016⟩,⟨(R u127 Z3057 127),Z7750,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4776 u72 72),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1381,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2230,Z7018,Z2230,Z2230⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z657 79),Z4926,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5728,Z1516,Z1516⟩,⟨Z2454,Z7244,Z2454,Z2454⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z864,Z5150,Z864,Z864⟩,⟨(R (R Z1869 u108 108) u116 116),Z6755,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u63 Z2824 63),(R (R Z7548 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R (R Z4254 u22 22) u86 86),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1150 u24 24) u31 31),Z5296,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2048,Z6890,Z2048,Z2048⟩,⟨(R u63 Z3128 63),(R (R Z7844 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4797 u22 22) u72 72) u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1412,(R (R Z5411 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2328,Z7100,Z2328,Z2328⟩,Z3322⟩,⟨⟨Z695,(R (R Z4950 u22 22) u86 86),Z695,Z695⟩,⟨(R (R Z1631 u24 24) u31 31),Z5769,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z720,Z5013,Z720,Z720⟩,⟨Z1752,(R Z5812 u102 102),Z1752,Z1752⟩,⟨(R u52 (R u49 Z2595 49) 52),(R (R Z7418 u44 44) u108 108),(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩⟩,⟨⟨Z164,Z3848,Z164,Z164⟩,⟨Z960,(R (R Z5195 u22 22) u86 86),Z960,Z960⟩,⟨Z1929,(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),Z1929,Z1929⟩,⟨Z2912,Z7644,Z2912,Z2912⟩⟩,⟨⟨(R Z377 u24 24),Z4470,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1315 90),(R (R Z5345 u22 22) u86 86),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2133,(R (R Z6949 u24 24) u88 88),Z2133,Z2133⟩,Z3201⟩,⟨⟨Z579,(R Z4866 u72 72),Z579,Z579⟩,⟨Z1438,Z5610,Z1438,Z1438⟩,⟨Z2357,(R (R Z7158 u44 44) u108 108),Z2357,Z2357⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z5063,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5871,Z1797,Z1797⟩,⟨(R u52 (R Z2671 u50 50) 52),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u52 (R Z2671 u50 50) 52),(R u52 (R Z2671 u50 50) 52)⟩⟩,⟨⟨(R u1 Z200 1),Z3885,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z991 u24 24),Z5243,(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1948,Z6835,Z1948,Z1948⟩,⟨Z3018,Z7695,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),(R Z4749 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5368 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2180,(R (R Z6987 u44 44) u108 108),Z2180,Z2180⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z615 u108 108),(R Z4897 u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1482,Z5709,Z1482,Z1482⟩,⟨Z2381,(R (R Z7211 u24 24) u88 88),Z2381,Z2381⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z791 79),(R (R Z5086 u22 22) u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u52 Z1830 52),(R (R Z6734 u24 24) u88 88),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2745 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z249,Z4070,Z249,Z249⟩,⟨Z1065,Z5271,Z1065,Z1065⟩,⟨(R Z2028 u111 111),(R (R Z6864 u44 44) u108 108),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3068,(R (R Z7761 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z497 90),(R Z4783 u72 72),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R Z1389 u95 95),(R (R (R Z5388 u22 22) u86 86) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7048 u44 44) u108 108),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u127 Z3293 127)⟩,⟨⟨Z669,Z4935,Z669,Z669⟩,⟨(R u90 Z1533 90),Z5746,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2478 u47 47),Z7255,(R Z2478 u47 47),(R Z2478 u47 47)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z904 90),Z5156,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1874,(R (R Z6765 u24 24) u88 88),Z1874,Z1874⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4273 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5306,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6894,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z525 15),(R Z4828 u72 72),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1422 90),Z5454,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2339,Z7114,Z2339,Z2339⟩,Z3326⟩,⟨⟨Z704,Z4981,Z704,Z704⟩,⟨(R (R Z1656 u88 88) u95 95),Z5781,(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2529 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z726 15),Z5020,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1759 u102 102),Z5828,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2610 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z177,Z3866,Z177,Z177⟩,⟨Z967,(R (R (R Z5199 u22 22) u86 86) u102 102),Z967,Z967⟩,⟨Z1933,Z6810,Z1933,Z1933⟩,⟨(R u113 Z2952 113),Z7650,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4618 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1320 90),(R (R Z5352 u22 22) u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2141,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z2141,Z2141⟩,Z3218⟩,⟨⟨(R Z590 u44 44),(R (R Z4870 u72 72) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,Z5634,Z1447,Z1447⟩,⟨Z2361,(R (R Z7174 u24 24) u88 88),Z2361,Z2361⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z761 15),Z5072,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1801,(R (R Z6717 u24 24) u88 88),Z1801,Z1801⟩,⟨(R u49 Z2705 49),(R (R Z7513 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z3985 u22 22) u72 72) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1010,Z5248,Z1010,Z1010⟩,⟨(R Z1999 u47 47),Z6841,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u63 Z3035 63),(R (R Z7718 u44 44) u108 108),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z460,(R (R Z4759 u72 72) u102 102),Z460,Z460⟩,⟨(R Z1362 u31 31),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z6996 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z621 15),Z4908,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1495 u95 95),Z5715,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2390,Z7220,Z2390,Z2390⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5117,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1840 u44 44),Z6739,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R (R Z2775 u22 22) u50 50) u56 56),(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),(R (R (R Z2775 u22 22) u50 50) u56 56),(R (R (R Z2775 u22 22) u50 50) u56 56)⟩⟩,⟨⟨Z262,(R (R Z4126 u22 22) u86 86),Z262,Z262⟩,⟨(R Z1072 u86 86),Z5276,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2032,(R (R Z6874 u44 44) u108 108),Z2032,Z2032⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7798 u44 44) u108 108),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1394,(R (R Z5395 u22 22) u86 86),Z1394,Z1394⟩,⟨Z2295,(R (R Z7084 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3297 127)⟩,⟨⟨Z683,(R (R Z4940 u22 22) u86 86),Z683,Z683⟩,⟨Z1542,(R Z5754 u102 102),Z1542,Z1542⟩,⟨(R (R Z2501 u108 108) u111 111),(R (R Z7273 u44 44) u108 108),(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z917,(R Z5163 u102 102),Z917,Z917⟩,⟨Z1912,Z6782,Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z7595,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R (R Z4280 u22 22) u86 86) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,(R (R Z5314 u22 22) u86 86),Z1235,Z1235⟩,⟨Z2104,Z6907,Z2104,Z2104⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z543 79),(R Z4845 u72 72),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1426,(R Z5479 u102 102),Z1426,Z1426⟩,⟨(R Z2344 u111 111),Z7129,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3352⟩,⟨⟨Z708,Z4990,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2533 113),(R (R Z7338 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u15 Z732 15),Z5040,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),Z5843,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2635 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z187,Z3875,Z187,Z187⟩,⟨Z973,(R (R Z5203 u22 22) u86 86),Z973,Z973⟩,⟨Z1937,Z6822,Z1937,Z1937⟩,⟨(R u113 Z2958 113),Z7660,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4733 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1328 90),(R (R Z5359 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2145,Z6971,Z2145,Z2145⟩,(R Z3226 u122 122)⟩,⟨⟨Z599,(R (R Z4875 u72 72) u102 102),Z599,Z599⟩,⟨Z1456,Z5649,Z1456,Z1456⟩,⟨Z2365,(R (R Z7202 u24 24) u88 88),Z2365,Z2365⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3701,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z765 15),(R (R Z5077 u22 22) u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1813,Z6723,Z1813,Z1813⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4006 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1020 u116 116),Z5258,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2006,Z6846,Z2006,Z2006⟩,⟨(R u127 Z3049 127),Z7741,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4768 u22 22) u72 72) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1370,(R (R Z5377 u22 22) u86 86),Z1370,Z1370⟩,⟨(R (R Z2212 u44 44) u47 47),Z7009,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z646 79),Z4919,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5720 u102 102),Z1500,Z1500⟩,⟨Z2397,Z7231,Z2397,Z2397⟩,Z3498⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨(R u113 (R u65 Z847 65) 113),Z5144,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1857,Z6746,Z1857,Z1857⟩,⟨(R u120 Z2781 120),(R (R Z7542 u24 24) u88 88),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4189 u22 22) u86 86),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1141,(R Z5281 u102 102),Z1141,Z1141⟩,⟨Z2039,Z6886,Z2039,Z2039⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7818 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (R Z4792 u22 22) u72 72) u86 86),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1402,(R (R Z5401 u22 22) u86 86),Z1402,Z1402⟩,⟨(R Z2318 u47 47),(R (R Z7091 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3317⟩,⟨⟨Z691,(R (R Z4944 u22 22) u86 86),Z691,Z691⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5760 u102 102),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z7285 u44 44) u108 108),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,Z3559⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z940,Z5176,Z940,Z940⟩,⟨(R Z1919 u102 102),Z6789,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 Z2888 120),Z7608,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4297 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),(R (R Z5319 u22 22) u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2110,Z6915,Z2110,Z2110⟩,Z3177⟩,⟨⟨(R u79 Z551 79),(R Z4852 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1430,Z5505,Z1430,Z1430⟩,⟨Z2349,Z7135,Z2349,Z2349⟩,Z3380⟩,⟨⟨Z712,Z5002,Z712,Z712⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5795 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z717,Z5010,Z717,Z717⟩,⟨(R Z1735 u50 50),(R Z5801 u102 102),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u113 Z2577 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z159,Z3842,Z159,Z159⟩,⟨Z951,Z5189,Z951,Z951⟩,⟨Z1926,(R (R Z6796 u24 24) u88 88),Z1926,Z1926⟩,⟨(R u120 (R Z2909 u88 88) 120),(R (R Z7638 u44 44) u108 108),(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4310 u22 22) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1268 90),(R (R Z5341 u22 22) u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2121,(R (R Z6946 u24 24) u88 88),Z2121,Z2121⟩,(R u58 Z3195 58)⟩,⟨⟨Z565,(R Z4861 u72 72),Z565,Z565⟩,⟨(R u90 Z1435 90),Z5606,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2354,(R (R Z7153 u44 44) u108 108),Z2354,Z2354⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z744 79),(R (R Z5057 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1788,Z5852,Z1788,Z1788⟩,⟨(R u52 Z2667 52),(R (R Z7503 u24 24) u88 88),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R Z193 u72 72),Z3882,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u52 Z985 52),Z5236,(R u52 Z985 52),(R u52 Z985 52)⟩,⟨Z1942,Z6832,Z1942,Z1942⟩,⟨(R u58 (R (R Z2987 u26 26) u50 50) 58),(R (R Z7678 u44 44) u108 108),(R u58 (R (R Z2987 u26 26) u50 50) 58),(R u58 (R (R Z2987 u26 26) u50 50) 58)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4741 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5365 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2167,Z6978,Z2167,Z2167⟩,(R u63 Z3237 63)⟩,⟨⟨Z612,(R Z4884 u72 72),Z612,Z612⟩,⟨(R Z1471 u31 31),(R Z5678 u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2377,(R (R Z7207 u24 24) u88 88),Z2377,Z2377⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3718,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z787 79),(R (R Z5082 u22 22) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u52 Z1821 52),Z6729,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2739 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4046 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),Z5267,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2024 u111 111),(R (R Z6858 u44 44) u108 108),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z3061 127),(R (R Z7754 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,(R Z4777 u72 72),Z492,Z492⟩,⟨Z1382,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1382,Z1382⟩,⟨Z2231,(R (R Z7027 u44 44) u108 108),Z2231,Z2231⟩,(R u63 Z3274 63)⟩,⟨⟨(R u79 Z658 79),Z4927,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5734,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R (R Z2475 u44 44) u47 47),Z7249,(R (R Z2475 u44 44) u47 47),(R (R Z2475 u44 44) u47 47)⟩,Z3517⟩⟩,⟨⟨⟨Z113,Z3765,Z113,Z113⟩,⟨(R (R (R Z886 u22 22) u26 26) u50 50),Z5152,(R (R (R Z886 u22 22) u26 26) u50 50),(R (R (R Z886 u22 22) u26 26) u50 50)⟩,⟨(R (R Z1870 u108 108) u116 116),Z6756,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u63 Z2826 63),(R (R Z7550 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,(R (R Z4262 u22 22) u86 86),Z300,Z300⟩,⟨(R (R Z1154 u24 24) u31 31),Z5297,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u120 Z2062 120),Z6891,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1413,(R (R Z5413 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2329,(R (R Z7102 u44 44) u108 108),Z2329,Z2329⟩,Z3323⟩,⟨⟨Z696,(R (R Z4951 u22 22) u86 86),Z696,Z696⟩,⟨(R (R Z1653 u88 88) u95 95),Z5770,(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2526 113),(R (R Z7309 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z721,Z5016,Z721,Z721⟩,⟨Z1753,(R Z5813 u102 102),Z1753,Z1753⟩,⟨(R u52 (R u49 Z2597 49) 52),(R (R Z7448 u44 44) u108 108),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩⟩,⟨⟨Z165,Z3849,Z165,Z165⟩,⟨Z964,(R (R Z5196 u22 22) u86 86),Z964,Z964⟩,⟨Z1930,(R (R Z6802 u24 24) u88 88),Z1930,Z1930⟩,⟨(R u58 (R u49 Z2920 49) 58),Z7645,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R Z378 u24 24),Z4530,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1316 90),(R (R Z5348 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2134,(R (R Z6950 u24 24) u88 88),Z2134,Z2134⟩,Z3211⟩,⟨⟨Z586,(R Z4867 u72 72),Z586,Z586⟩,⟨Z1439,Z5615,Z1439,Z1439⟩,⟨Z2358,Z7159,Z2358,Z2358⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z5064 u102 102),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1798,Z6713,Z1798,Z1798⟩,⟨(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R Z7508 u24 24) u88 88),(R (R u52 (R Z2673 u50 50) 52) u56 56),(R (R u52 (R Z2673 u50 50) 52) u56 56)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3911 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,Z5245,Z998,Z998⟩,⟨Z1950,Z6837,Z1950,Z1950⟩,⟨(R u63 Z3023 63),(R (R Z7707 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z5369 u22 22) u86 86),Z1343,Z1343⟩,⟨(R (R Z2183 u108 108) u122 122),Z6988,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z616 u108 108),(R Z4899 u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1490,Z5710,Z1490,Z1490⟩,⟨Z2384,(R (R Z7213 u24 24) u88 88),Z2384,Z2384⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z794 79),(R (R Z5087 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1831,Z6735,Z1831,Z1831⟩,⟨Z2750,(R (R Z7531 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨Z251,Z4078,Z251,Z251⟩,⟨Z1069,Z5272,Z1069,Z1069⟩,⟨(R Z2029 u111 111),(R (R Z6869 u44 44) u108 108),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3071,(R (R Z7777 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z498,(R (R (R Z4784 u22 22) u72 72) u86 86),Z498,Z498⟩,⟨(R Z1390 u95 95),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2238 u108 108) u111 111),Z7051,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3294 127)⟩,⟨⟨Z671,Z4936,Z671,Z671⟩,⟨Z1536,Z5748,Z1536,Z1536⟩,⟨(R (R Z2479 u44 44) u47 47),(R (R Z7260 u44 44) u108 108),(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z905 90),(R Z5158 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1879,(R (R Z6774 u44 44) u108 108),Z1879,Z1879⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z7562 u24 24) u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4274 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5308,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2083,(R (R Z6896 u44 44) u108 108),Z2083,Z2083⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z530 15),(R Z4831 u72 72),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 Z1423 90),Z5465,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2341,Z7121,Z2341,Z2341⟩,Z3328⟩,⟨⟨Z705,(R Z4982 u102 102),Z705,Z705⟩,⟨(R (R Z1657 u88 88) u95 95),Z5782,(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2530 113),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z727 15),(R Z5022 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1760 u102 102),Z5831,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2632 113),(R (R Z7490 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨Z969,(R (R Z5200 u22 22) u86 86),Z969,Z969⟩,⟨Z1934,(R (R Z6813 u44 44) u108 108),Z1934,Z1934⟩,⟨(R u113 Z2953 113),Z7653,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4646,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1322 90),(R (R Z5353 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u58 Z2142 58),(R (R Z6955 u24 24) u88 88),(R u58 Z2142 58),(R u58 Z2142 58)⟩,Z3223⟩,⟨⟨(R Z591 u44 44),(R (R Z4871 u72 72) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1452,Z5636,Z1452,Z1452⟩,⟨Z2362,Z7177,Z2362,Z2362⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R (R Z5073 u22 22) u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1808,Z6720,Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7514 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z3986 u22 22) u72 72) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1017 u88 88),(R Z5249 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z2001 u47 47),Z6842,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u63 Z3036 63),(R (R Z7723 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z472,(R Z4761 u72 72),Z472,Z472⟩,⟨(R Z1364 u31 31),(R (R Z5374 u22 22) u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2187 u122 122),Z6997,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z622 15),Z4909,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1496 u95 95),Z5716,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2393,(R (R Z7222 u44 44) u108 108),Z2393,Z2393⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5120,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1845,Z6740,Z1845,Z1845⟩,⟨(R (R (R Z2776 u22 22) u50 50) u56 56),(R (R Z7535 u24 24) u88 88),(R (R (R Z2776 u22 22) u50 50) u56 56),(R (R (R Z2776 u22 22) u50 50) u56 56)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4127 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1074 u86 86),(R Z5277 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2034,(R (R Z6876 u44 44) u108 108),Z2034,Z2034⟩,⟨(R (R Z3119 u116 116) u122 122),Z7799,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z502 90),(R (R (R Z4789 u22 22) u72 72) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1399,(R (R Z5396 u22 22) u86 86),Z1399,Z1399⟩,⟨Z2300,(R (R Z7085 u24 24) u88 88),Z2300,Z2300⟩,(R u127 (R u120 Z3298 120) 127)⟩,⟨⟨Z688,(R (R Z4941 u22 22) u86 86),Z688,Z688⟩,⟨(R u90 Z1545 90),(R Z5756 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R (R Z2502 u108 108) u111 111),Z7274,(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z922,(R Z5164 u102 102),Z922,Z922⟩,⟨Z1913,Z6783,Z1913,Z1913⟩,⟨(R u127 Z2849 127),(R (R Z7600 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4282 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1247,(R (R Z5316 u22 22) u86 86),Z1247,Z1247⟩,⟨Z2107,Z6909,Z2107,Z2107⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z544 79),(R Z4849 u72 72),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1427,Z5484,Z1427,Z1427⟩,⟨(R Z2345 u111 111),Z7131,(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3357⟩,⟨⟨Z709,Z4991,Z709,Z709⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5791 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2534 113),(R (R Z7357 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z735 15),Z5047,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z5845,Z1765,Z1765⟩,⟨(R u113 Z2636 113),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u52 Z974 52),(R (R Z5204 u22 22) u86 86),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1938,(R (R Z6824 u44 44) u108 108),Z1938,Z1938⟩,⟨(R Z2961 u122 122),(R (R Z7662 u44 44) u108 108),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4734 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1331 90),(R (R Z5361 u22 22) u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u58 Z2146 58),Z6972,(R u58 Z2146 58),(R u58 Z2146 58)⟩,Z3227⟩,⟨⟨Z602,(R Z4876 u72 72),Z602,Z602⟩,⟨Z1464,(R Z5663 u102 102),Z1464,Z1464⟩,⟨Z2366,(R (R Z7203 u24 24) u88 88),Z2366,Z2366⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R (R Z5078 u22 22) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,Z6724,Z1814,Z1814⟩,⟨(R u113 Z2731 113),(R (R Z7518 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4014 u72 72) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z5259 u102 102),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2007,Z6848,Z2007,Z2007⟩,⟨(R u127 Z3050 127),(R (R Z7743 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R Z4771 u72 72),Z486,Z486⟩,⟨Z1371,(R (R Z5378 u22 22) u86 86),Z1371,Z1371⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z7011 u44 44) u108 108),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z647 79),Z4920,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5721 u102 102),Z1503,Z1503⟩,⟨(R Z2398 u102 102),Z7234,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5146,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6749,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u120 Z2790 120),(R (R Z7544 u24 24) u88 88),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z4190 u22 22) u86 86),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1142,(R Z5283 u102 102),Z1142,Z1142⟩,⟨Z2041,(R (R Z6887 u24 24) u88 88),Z2041,Z2041⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7823 u44 44) u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z507,(R (R (R Z4793 u22 22) u72 72) u86 86),Z507,Z507⟩,⟨Z1403,(R (R Z5402 u22 22) u86 86),Z1403,Z1403⟩,⟨(R Z2319 u47 47),(R (R Z7093 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3318⟩,⟨⟨Z692,(R (R Z4945 u22 22) u86 86),Z692,Z692⟩,⟨(R (R Z1628 u24 24) u31 31),Z5763,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2515 49),(R (R Z7293 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3560⟩⟩,⟨⟨⟨Z148,Z3817,Z148,Z148⟩,⟨Z941,Z5177,Z941,Z941⟩,⟨(R Z1920 u102 102),Z6791,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u120 Z2899 120),(R (R Z7613 u44 44) u108 108),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4298 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R (R Z5320 u22 22) u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2112,(R (R Z6918 u24 24) u88 88),Z2112,Z2112⟩,(R u58 Z3182 58)⟩,⟨⟨(R u79 Z555 79),(R Z4855 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1431 90),Z5598,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2350,(R (R Z7140 u44 44) u108 108),Z2350,Z2350⟩,Z3392⟩,⟨⟨Z713,(R Z5003 u102 102),Z713,Z713⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5796 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2538 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z718,Z5011,Z718,Z718⟩,⟨(R Z1736 u50 50),(R Z5807 u102 102),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R (R Z2593 u116 116) u122 122),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩⟩,⟨⟨Z160,Z3845,Z160,Z160⟩,⟨Z952,Z5192,Z952,Z952⟩,⟨Z1927,(R (R Z6798 u24 24) u88 88),Z1927,Z1927⟩,⟨(R u120 (R (R Z2910 u88 88) u116 116) 120),Z7639,(R u120 (R (R Z2910 u88 88) u116 116) 120),(R u120 (R (R Z2910 u88 88) u116 116) 120)⟩⟩,⟨⟨Z375,Z4426,Z375,Z375⟩,⟨Z1280,(R (R Z5342 u22 22) u86 86),Z1280,Z1280⟩,⟨Z2130,(R (R Z6947 u24 24) u88 88),Z2130,Z2130⟩,(R u58 Z3196 58)⟩,⟨⟨Z567,(R Z4863 u72 72),Z567,Z567⟩,⟨(R u90 Z1436 90),Z5607,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2355,Z7154,Z2355,Z2355⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z747 79),Z5061,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,⟨(R (R u52 (R Z2668 u50 50) 52) u56 56),(R (R Z7504 u24 24) u88 88),(R (R u52 (R Z2668 u50 50) 52) u56 56),(R (R u52 (R Z2668 u50 50) 52) u56 56)⟩⟩,⟨⟨Z194,Z3883,Z194,Z194⟩,⟨(R u52 Z986 52),(R Z5238 u102 102),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1943,Z6833,Z1943,Z1943⟩,⟨(R u58 (R (R Z2989 u26 26) u50 50) 58),(R (R Z7680 u44 44) u108 108),(R u58 (R (R Z2989 u26 26) u50 50) 58),(R u58 (R (R Z2989 u26 26) u50 50) 58)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4742 u72 72) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u90 Z1339 90) u122 122),(R (R Z5366 u22 22) u86 86),(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2169,Z6980,Z2169,Z2169⟩,(R u63 Z3241 63)⟩,⟨⟨(R Z613 u108 108),(R Z4885 u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1478,Z5698,Z1478,Z1478⟩,⟨Z2378,(R (R Z7208 u24 24) u88 88),Z2378,Z2378⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z788 79),(R (R Z5083 u22 22) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u52 Z1824 52),Z6731,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2743 113),(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z244,(R (R Z4058 u22 22) u86 86),Z244,Z244⟩,⟨Z1063,(R Z5268 u102 102),Z1063,Z1063⟩,⟨(R Z2025 u111 111),Z6859,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z3062 127),Z7755,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4780 u72 72),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1383,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1383,Z1383⟩,⟨Z2235,(R (R Z7029 u44 44) u108 108),Z2235,Z2235⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z659 79),(R Z4928 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z5736,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2476 u44 44) u47 47),(R (R Z7252 u44 44) u108 108),(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3771,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z887 u22 22) u50 50),Z5153,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1871,(R (R Z6759 u44 44) u108 108),Z1871,Z1871⟩,⟨(R Z2829 u56 56),(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4266 u22 22) u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R u120 Z2064 120),Z6892,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u15 Z519 15),(R Z4803 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1414,(R (R Z5414 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2330,Z7107,Z2330,Z2330⟩,Z3324⟩,⟨⟨Z697,Z4955,Z697,Z697⟩,⟨(R (R Z1654 u88 88) u95 95),Z5772,(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2527 113),(R (R Z7310 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z722,Z5017,Z722,Z722⟩,⟨Z1754,(R Z5816 u102 102),Z1754,Z1754⟩,⟨(R u52 (R u49 Z2598 49) 52),(R (R Z7469 u44 44) u108 108),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩⟩,⟨⟨Z175,Z3854,Z175,Z175⟩,⟨Z965,(R (R Z5197 u22 22) u86 86),Z965,Z965⟩,⟨Z1931,(R (R Z6804 u24 24) u88 88),Z1931,Z1931⟩,⟨(R u58 (R u49 Z2921 49) 58),(R (R Z7647 u44 44) u108 108),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R Z379 u24 24),Z4546,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1317 90),(R (R Z5350 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2135,(R (R Z6951 u24 24) u88 88),Z2135,Z2135⟩,Z3212⟩,⟨⟨(R Z588 u44 44),(R (R Z4868 u72 72) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1440,(R Z5618 u102 102),Z1440,Z1440⟩,⟨Z2359,(R (R Z7163 u44 44) u108 108),Z2359,Z2359⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3683,Z35,Z35⟩,⟨(R u15 Z759 15),Z5066,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,Z6714,Z1799,Z1799⟩,⟨Z2700,(R (R Z7510 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),(R Z3978 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z999,Z5246,Z999,Z999⟩,⟨Z1977,Z6839,Z1977,Z1977⟩,⟨(R u63 Z3024 63),(R (R Z7713 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4757 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z5371 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2184 u108 108),Z6993,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z617 u108 108),(R Z4900 u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1491,Z5712,Z1491,Z1491⟩,⟨Z2386,Z7218,Z2386,Z2386⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z810 u72 72),Z5095,(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u52 Z1834 52),Z6736,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2753,(R (R Z7532 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z256,Z4114,Z256,Z256⟩,⟨(R Z1070 u86 86),Z5273,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6870,Z2030,Z2030⟩,⟨(R u58 (R u52 Z3073 52) 58),(R (R Z7782 u44 44) u108 108),(R u58 (R u52 Z3073 52) 58),(R u58 (R u52 Z3073 52) 58)⟩⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4786 u22 22) u72 72) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1392 u95 95),(R (R Z5390 u22 22) u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7054 u24 24) u88 88),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 (R u120 Z3295 120) 127)⟩,⟨⟨Z676,(R (R Z4937 u22 22) u86 86),Z676,Z676⟩,⟨(R u90 Z1538 90),Z5749,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2494,(R (R Z7267 u44 44) u108 108),Z2494,Z2494⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z910 90),(R Z5160 u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1894,(R (R Z6779 u24 24) u88 88),Z1894,Z1894⟩,⟨(R u127 (R u120 Z2841 120) 127),Z7586,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4276 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5309,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2084,Z6899,Z2084,Z2084⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z531 15),(R Z4836 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1424 90),Z5469,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2342 u111 111),(R (R Z7123 u44 44) u108 108),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3342⟩,⟨⟨Z706,Z4987,Z706,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5784,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2531 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z728 15),(R Z5025 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1761 u102 102),Z5833,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨Z970,(R (R Z5201 u22 22) u86 86),Z970,Z970⟩,⟨Z1935,Z6814,Z1935,Z1935⟩,⟨(R u113 Z2955 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4706,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1325 90),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2143,(R (R Z6957 u24 24) u88 88),Z2143,Z2143⟩,(R Z3224 u122 122)⟩,⟨⟨Z593,(R (R Z4872 u72 72) u102 102),Z593,Z593⟩,⟨Z1453,Z5643,Z1453,Z1453⟩,⟨Z2363,Z7194,Z2363,Z2363⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R (R Z5075 u22 22) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,Z6721,Z1810,Z1810⟩,⟨(R u49 Z2707 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z3987 u22 22) u72 72) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5251,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R Z2002 u47 47),(R (R Z6843 u44 44) u108 108),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u63 Z3037 63),Z7734,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4764 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1366 u31 31),(R (R Z5375 u22 22) u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6999,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u15 Z634 15),Z4910,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1497 u95 95),(R Z5717 u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2395 u102 102),Z7225,(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5125,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1848,(R (R Z6743 u44 44) u108 108),Z1848,Z1848⟩,⟨(R (R Z2778 u22 22) u50 50),(R (R Z7539 u24 24) u88 88),(R (R Z2778 u22 22) u50 50),(R (R Z2778 u22 22) u50 50)⟩⟩,⟨⟨(R Z272 u22 22),Z4146,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1075,(R Z5278 u102 102),Z1075,Z1075⟩,⟨Z2035,Z6879,Z2035,Z2035⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7808 u44 44) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z503,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z503,Z503⟩,⟨Z1400,(R (R Z5397 u22 22) u86 86),Z1400,Z1400⟩,⟨(R Z2316 u47 47),(R (R Z7088 u24 24) u88 88),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 (R u120 Z3299 120) 127)⟩,⟨⟨Z689,(R (R Z4942 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1550 u86 86),(R Z5757 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R Z7278 u44 44) u108 108),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z936,Z5173,Z936,Z936⟩,⟨Z1917,Z6785,Z1917,Z1917⟩,⟨(R u127 Z2850 127),Z7601,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4290 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1257 u26 26),(R (R Z5317 u22 22) u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2108,(R (R Z6912 u44 44) u108 108),Z2108,Z2108⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z4850 u72 72) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1428,Z5486,Z1428,Z1428⟩,⟨(R Z2347 u111 111),(R (R Z7132 u44 44) u108 108),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3372⟩,⟨⟨Z710,Z4992,Z710,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5792 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2535 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z5052,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1770,Z5846,Z1770,Z1770⟩,⟨(R Z2645 u116 116),(R (R Z7499 u24 24) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u52 Z979 52),(R (R Z5206 u22 22) u86 86),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z1939,Z6829,Z1939,Z1939⟩,⟨(R u58 Z2966 58),Z7665,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4735 u22 22) u72 72) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1335 90),(R (R Z5362 u22 22) u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u58 Z2153 58),Z6974,(R u58 Z2153 58),(R u58 Z2153 58)⟩,(R Z3229 u122 122)⟩,⟨⟨Z603,(R Z4879 u72 72),Z603,Z603⟩,⟨Z1465,Z5665,Z1465,Z1465⟩,⟨Z2367,(R (R Z7204 u24 24) u88 88),Z2367,Z2367⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3704,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5079 u22 22) u86 86) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,Z6725,Z1815,Z1815⟩,⟨(R u113 Z2732 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4018 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5261,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2009,Z6849,Z2009,Z2009⟩,⟨(R u127 Z3051 127),Z7744,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4774 u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1375,(R (R Z5380 u22 22) u86 86),Z1375,Z1375⟩,⟨(R Z2215 u47 47),Z7012,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z4921 u22 22) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,(R Z5723 u102 102),Z1504,Z1504⟩,⟨(R Z2399 u102 102),Z7239,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5148 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1867 u116 116),(R (R Z6750 u24 24) u88 88),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z7546 u24 24) u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z4191 u22 22) u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1145,(R Z5284 u102 102),Z1145,Z1145⟩,⟨Z2043,Z6888,Z2043,Z2043⟩,⟨Z3124,(R (R Z7833 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z512,(R (R (R Z4794 u22 22) u72 72) u86 86),Z512,Z512⟩,⟨Z1404,(R (R Z5407 u22 22) u86 86),Z1404,Z1404⟩,⟨Z2326,Z7098,Z2326,Z2326⟩,Z3319⟩,⟨⟨Z693,(R (R Z4946 u22 22) u86 86),Z693,Z693⟩,⟨(R Z1629 u31 31),Z5766,(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2518 49),Z7296,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3572⟩⟩,⟨⟨⟨Z150,Z3820,Z150,Z150⟩,⟨Z948,Z5183,Z948,Z948⟩,⟨(R Z1922 u102 102),(R (R Z6793 u24 24) u88 88),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u120 (R Z2906 u116 116) 120),Z7614,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4300 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R (R Z5323 u22 22) u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2113,Z6921,Z2113,Z2113⟩,(R u58 Z3188 58)⟩,⟨⟨(R u79 Z556 79),(R Z4857 u72 72),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1432 90),(R Z5599 u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2351,Z7143,Z2351,Z2351⟩,Z3394⟩,⟨⟨Z714,Z5004,Z714,Z714⟩,⟨Z1712,(R Z5797 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z719,(R Z5012 u102 102),Z719,Z719⟩,⟨(R Z1737 u50 50),(R Z5810 u102 102),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2594,(R (R Z7407 u24 24) u88 88),Z2594,Z2594⟩⟩,⟨⟨Z161,Z3847,Z161,Z161⟩,⟨Z953,(R (R Z5193 u22 22) u86 86),Z953,Z953⟩,⟨Z1928,(R (R Z6799 u24 24) u88 88),Z1928,Z1928⟩,⟨(R u120 (R (R Z2911 u88 88) u116 116) 120),Z7643,(R u120 (R (R Z2911 u88 88) u116 116) 120),(R u120 (R (R Z2911 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z376 u24 24),Z4466,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,(R (R (R Z5343 u22 22) u86 86) u102 102),Z1287,Z1287⟩,⟨Z2131,(R (R Z6948 u24 24) u88 88),Z2131,Z2131⟩,Z3197⟩,⟨⟨Z576,(R Z4864 u72 72),Z576,Z576⟩,⟨Z1437,(R Z5608 u102 102),Z1437,Z1437⟩,⟨Z2356,Z7156,Z2356,Z2356⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3679,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z748 79),Z5062,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R Z7505 u24 24) u88 88),(R (R u52 (R Z2670 u50 50) 52) u56 56),(R (R u52 (R Z2670 u50 50) 52) u56 56)⟩⟩,⟨⟨(R u1 Z195 1),Z3884,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u52 Z990 52),Z5240,(R u52 Z990 52),(R u52 Z990 52)⟩,⟨Z1944,(R (R Z6834 u44 44) u108 108),Z1944,Z1944⟩,⟨(R u58 (R (R Z2990 u26 26) u50 50) 58),(R (R Z7692 u44 44) u108 108),(R u58 (R (R Z2990 u26 26) u50 50) 58),(R u58 (R (R Z2990 u26 26) u50 50) 58)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4747 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u90 Z1340 90) u122 122),(R (R Z5367 u22 22) u86 86),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨Z2171,Z6985,Z2171,Z2171⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R Z614 u108 108),(R Z4894 u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1480,(R Z5708 u102 102),Z1480,Z1480⟩,⟨Z2380,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z2380,Z2380⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u79 Z790 79),(R (R Z5084 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u52 Z1828 52),Z6733,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2744 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z247,(R (R Z4060 u22 22) u86 86),Z247,Z247⟩,⟨Z1064,Z5269,Z1064,Z1064⟩,⟨(R Z2027 u111 111),Z6861,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z3063 127),(R (R Z7759 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R Z4782 u72 72),Z496,Z496⟩,⟨(R Z1388 u95 95),(R (R (R Z5386 u22 22) u86 86) u102 102),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7039 u24 24) u88 88),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u127 (R u120 Z3292 120) 127)⟩,⟨⟨(R u79 Z660 79),Z4930,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1532 90),Z5743,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R (R Z2477 u44 44) u47 47),Z7253,(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z889 u22 22) u26 26) u50 50),Z5155,(R (R (R Z889 u22 22) u26 26) u50 50),(R (R (R Z889 u22 22) u26 26) u50 50)⟩,⟨Z1873,Z6762,Z1873,Z1873⟩,⟨(R u127 (R u120 Z2834 120) 127),(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4270 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5303,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u120 Z2073 120),Z6893,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z524 15),(R Z4827 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1421 90),(R (R Z5417 u22 22) u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2338,(R (R Z7113 u44 44) u108 108),Z2338,Z2338⟩,Z3325⟩,⟨⟨Z702,Z4980,Z702,Z702⟩,⟨(R Z1655 u95 95),Z5773,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2528 113),(R (R Z7311 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,Z5019,Z723,Z723⟩,⟨Z1758,Z5821,Z1758,Z1758⟩,⟨(R u49 Z2607 49),Z7470,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z176,Z3861,Z176,Z176⟩,⟨Z966,(R (R Z5198 u22 22) u86 86),Z966,Z966⟩,⟨Z1932,Z6807,Z1932,Z1932⟩,⟨(R u49 Z2932 49),Z7648,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,Z4550,Z406,Z406⟩,⟨(R u90 Z1319 90),(R (R Z5351 u22 22) u86 86),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2136,(R (R Z6952 u24 24) u88 88),Z2136,Z2136⟩,Z3217⟩,⟨⟨(R Z589 u44 44),(R (R Z4869 u72 72) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1445,(R Z5623 u102 102),Z1445,Z1445⟩,⟨Z2360,(R (R Z7165 u44 44) u108 108),Z2360,Z2360⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z760 15),Z5069,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,Z6716,Z1800,Z1800⟩,⟨(R u49 Z2701 49),(R (R Z7512 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z212 1),(R Z3982 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1004,Z5247,Z1004,Z1004⟩,⟨Z1978,Z6840,Z1978,Z1978⟩,⟨(R u63 Z3025 63),Z7714,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R Z4758 u72 72),Z459,Z459⟩,⟨Z1356,(R (R Z5372 u22 22) u86 86),Z1356,Z1356⟩,⟨(R (R Z2185 u108 108) u122 122),Z6994,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,(R u127 Z3253 127)⟩,⟨⟨Z618,(R (R Z4905 u22 22) u86 86),Z618,Z618⟩,⟨(R Z1494 u95 95),Z5713,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2387,Z7219,Z2387,Z2387⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,Z5116,Z811,Z811⟩,⟨(R u52 Z1837 52),Z6737,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2761,(R (R Z7533 u24 24) u88 88),Z2761,Z2761⟩⟩,⟨⟨Z258,(R (R Z4125 u22 22) u86 86),Z258,Z258⟩,⟨(R Z1071 u86 86),Z5275,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2031,Z6872,Z2031,Z2031⟩,⟨(R u58 (R u52 Z3086 52) 58),(R (R Z7787 u44 44) u108 108),(R u58 (R u52 Z3086 52) 58),(R u58 (R u52 Z3086 52) 58)⟩⟩,⟨⟨Z500,(R (R (R Z4787 u22 22) u72 72) u86 86),Z500,Z500⟩,⟨(R Z1393 u95 95),(R (R Z5393 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2241 u111 111),(R (R Z7083 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3296 127)⟩,⟨⟨Z682,(R (R Z4939 u22 22) u86 86),Z682,Z682⟩,⟨(R u90 Z1539 90),(R Z5753 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2495,Z7270,Z2495,Z2495⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z913 u86 86),(R Z5161 u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1896,Z6780,Z1896,Z1896⟩,⟨(R u127 Z2846 127),(R (R Z7592 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z4278 u22 22) u86 86) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1181 u95 95),Z5312,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2087,(R (R Z6903 u24 24) u88 88),Z2087,Z2087⟩,(R u127 Z3163 127)⟩,⟨⟨(R u79 Z539 79),(R Z4839 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1425,Z5471,Z1425,Z1425⟩,⟨(R Z2343 u111 111),Z7126,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3345⟩,⟨⟨Z707,Z4989,Z707,Z707⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2532 113),(R (R Z7327 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u15 Z731 15),(R Z5027 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1762,Z5834,Z1762,Z1762⟩,⟨(R u113 Z2634 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z183,Z3874,Z183,Z183⟩,⟨Z972,(R (R Z5202 u22 22) u86 86),Z972,Z972⟩,⟨Z1936,Z6819,Z1936,Z1936⟩,⟨(R u113 Z2956 113),Z7656,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4718,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1326 90),(R (R Z5356 u22 22) u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u58 Z2144 58),Z6960,(R u58 Z2144 58),(R u58 Z2144 58)⟩,(R Z3225 u122 122)⟩,⟨⟨Z594,(R (R Z4874 u72 72) u102 102),Z594,Z594⟩,⟨Z1455,Z5648,Z1455,Z1455⟩,⟨Z2364,(R (R Z7197 u44 44) u108 108),Z2364,Z2364⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z764 15),(R (R Z5076 u22 22) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1812,Z6722,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4002 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5257,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2004,Z6844,Z2004,Z2004⟩,⟨(R u127 Z3045 127),(R (R Z7736 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4767 u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1369,(R (R Z5376 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2189,(R (R Z7004 u44 44) u108 108),Z2189,Z2189⟩,Z3264⟩,⟨⟨(R u79 Z645 79),Z4911,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1499 u95 95),(R Z5718 u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2396 u102 102),Z7229,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨(R u49 (R u1 Z831 1) 49),Z5138,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1851,Z6744,Z1851,Z1851⟩,⟨(R (R (R Z2779 u22 22) u50 50) u56 56),(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),(R (R (R Z2779 u22 22) u50 50) u56 56),(R (R (R Z2779 u22 22) u50 50) u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4186,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1129,(R Z5280 u102 102),Z1129,Z1129⟩,⟨Z2037,Z6884,Z2037,Z2037⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R Z7810 u44 44) u108 108),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u90 Z504 90),(R (R (R Z4791 u22 22) u72 72) u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1401,(R (R Z5399 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2317 u47 47),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3300 127)⟩,⟨⟨Z690,(R (R (R Z4943 u22 22) u86 86) u102 102),Z690,Z690⟩,⟨Z1606,(R Z5759 u102 102),Z1606,Z1606⟩,⟨(R Z2504 u111 111),(R (R Z7283 u44 44) u108 108),(R Z2504 u111 111),(R Z2504 u111 111)⟩,Z3557⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,⟨Z937,Z5174,Z937,Z937⟩,⟨(R Z1918 u102 102),(R (R Z6788 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2852 127),(R (R Z7607 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4294 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R (R (R Z5318 u22 22) u86 86) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2109,Z6913,Z2109,Z2109⟩,Z3175⟩,⟨⟨(R u79 Z550 79),(R Z4851 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1429,Z5492,Z1429,Z1429⟩,⟨Z2348,Z7133,Z2348,Z2348⟩,Z3378⟩,⟨⟨Z711,Z5001,Z711,Z711⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5794 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2536 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z742 79),Z5053,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1773,Z5848,Z1773,Z1773⟩,⟨(R u52 Z2655 52),(R (R Z7501 u24 24) u88 88),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u52 Z980 52),(R (R Z5207 u22 22) u86 86),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1940,Z6830,Z1940,Z1940⟩,⟨(R u58 Z2977 58),(R (R Z7668 u44 44) u108 108),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4738 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5363 u22 22) u86 86),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u58 Z2155 58),Z6975,(R u58 Z2155 58),(R u58 Z2155 58)⟩,(R u63 Z3232 63)⟩,⟨⟨Z605,(R Z4881 u72 72),Z605,Z605⟩,⟨(R Z1468 u31 31),Z5667,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2368,(R (R Z7205 u24 24) u88 88),Z2368,Z2368⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z768 15),(R (R Z5080 u22 22) u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R (R Z6726 u44 44) u108 108),Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4030 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1023,Z5264,Z1023,Z1023⟩,⟨Z2010,(R (R Z6851 u44 44) u108 108),Z2010,Z2010⟩,⟨(R u127 Z3056 127),(R (R Z7749 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z489,(R (R Z4775 u72 72) u102 102),Z489,Z489⟩,⟨Z1376,(R (R Z5381 u22 22) u86 86),Z1376,Z1376⟩,⟨Z2229,(R (R Z7017 u44 44) u108 108),Z2229,Z2229⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z656 79),Z4924,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,(R Z5724 u102 102),Z1510,Z1510⟩,⟨(R Z2400 u102 102),(R (R Z7243 u44 44) u108 108),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5149,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6754,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2806,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4250,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1148,Z5294,Z1148,Z1148⟩,⟨Z2045,Z6889,Z2045,Z2045⟩,⟨(R u63 Z3127 63),(R (R Z7835 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4795 u22 22) u72 72) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1411,(R (R Z5408 u22 22) u86 86),Z1411,Z1411⟩,⟨Z2327,Z7099,Z2327,Z2327⟩,Z3320⟩,⟨⟨Z694,(R (R Z4948 u22 22) u86 86),Z694,Z694⟩,⟨(R (R Z1630 u24 24) u31 31),Z5767,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R (R u49 Z2524 49) u50 50),(R (R Z7307 u24 24) u88 88),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,Z3574⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,⟨Z949,Z5186,Z949,Z949⟩,⟨Z1923,(R (R Z6794 u24 24) u88 88),Z1923,Z1923⟩,⟨(R u120 (R (R Z2907 u88 88) u116 116) 120),(R (R Z7618 u44 44) u108 108),(R u120 (R (R Z2907 u88 88) u116 116) 120),(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z349 u72 72),(R (R Z4306 u22 22) u86 86),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1265 90),(R (R Z5325 u22 22) u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2115,Z6922,Z2115,Z2115⟩,(R u58 Z3190 58)⟩,⟨⟨(R u79 Z557 79),(R (R Z4859 u72 72) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1433 90),Z5601,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2352,(R (R Z7147 u44 44) u108 108),Z2352,Z2352⟩,Z3395⟩,⟨⟨Z715,Z5007,Z715,Z715⟩,⟨Z1723,(R Z5798 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2573 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30739 ok30739)
