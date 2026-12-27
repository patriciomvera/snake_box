import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s25293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 14362001432) (lf 90117) (lf 90117)) (node (lf 138001260109979) (lf 1080969471202066496) (lf 138001260109979) (lf 138001260109979)) (lf 139103322218715) (lf 3187075)) (node (node (lf 1140973579) (lf 105564793733166) (lf 1140973579) (lf 1140973579)) (node (lf 127007083520135) (lf 9298167937122211463254) (lf 127007083520135) (lf 127007083520135)) (lf 15906726059) (lf 3211591)) (node (node (lf 3959644179) (lf 13825114190) (lf 3959644179) (lf 3959644179)) (node (lf 8707854107422429315212) (lf 118757188632596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643) (lf 3539321)) (node (node (lf 1974447) (lf 9298023803242437673012) (lf 1974447) (lf 1974447)) (node (lf 1108004270019068054) (lf 9002893916859104002108) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16846119099) (lf 1135024764781297750))) (node (node (node (lf 106501) (lf 1008905279020367896) (lf 106501) (lf 106501)) (node (lf 8389140541) (lf 9150503904843137646664) (lf 8389140541) (lf 8389140541)) (lf 141302345441441) (lf 3490065)) (node (node (lf 1224996691971784716) (lf 123157382692916) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 598085) (lf 120955675049996) (lf 598085) (lf 598085)) (lf 139104127639757) (lf 3539279)) (node (node (lf 1319055) (lf 138553095848026) (lf 1319055) (lf 1319055)) (node (lf 63227623530515) (lf 115460130095146) (lf 63227623530515) (lf 63227623530515)) (lf 1135043461982863588) (lf 131952334995480)) (node (node (lf 133603213631667) (lf 1008905279020630068) (lf 133603213631667) (lf 133603213631667)) (node (lf 53332287332377) (lf 118760409858116) (lf 53332287332377) (lf 53332287332377)) (lf 141304224719037) (lf 112159850332176))) (node (node (node (lf 145140366835716) (lf 1135012667535654936) (lf 145140366835716) (lf 145140366835716)) (node (lf 1581217) (lf 9298239987019668127816) (lf 1581217) (lf 1581217)) (lf 1990891) (lf 3375405)) (node (node (lf 12013756563) (lf 113262180548666) (lf 12013756563) (lf 12013756563)) (node (lf 8634058124478226456770) (lf 120955675049996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16175194343) (lf 3473761)) (node (node (lf 1466531) (lf 9297969756748374245422) (lf 1466531) (lf 1466531)) (node (lf 51132995625029) (lf 129754989428796) (lf 51132995625029) (lf 51132995625029)) (lf 16577880279) (lf 15033720928)) (node (node (lf 134702859460787) (lf 981884780365381686) (lf 134702859460787) (lf 134702859460787)) (node (lf 1117015867454570696) (lf 120959835799626) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007727) (lf 819734302656217104))) (node (node (node (lf 13624369291) (lf 1117005965339246616) (lf 13624369291) (lf 13624369291)) (node (lf 112713432342661) (lf 9150593980134220103758) (lf 112713432342661) (lf 112713432342661)) (lf 134156258156740) (lf 3391803)) (node (node (lf 98966046916740) (lf 112163608428616) (lf 98966046916740) (lf 98966046916740)) (node (lf 12249124504285601153036) (lf 129752305074196) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 8255348851) (lf 3375473)) (node (node (lf 7315365931) (lf 819754093865517108) (lf 7315365931) (lf 7315365931)) (node (lf 1761367) (lf 1802332) (lf 1761367) (lf 1761367)) (lf 1153058410315284696) (lf 1135009371618508858)) (node (node (lf 2039991) (lf 9150485886046581620800) (lf 2039991) (lf 2039991)) (node (lf 1126020867820241050) (lf 9003074076237361938520) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8658034785) (lf 8265105194513416765456)))) (node (node (node (node (lf 1106053) (lf 16643981336) (lf 1106053) (lf 1106053)) (node (lf 1126003273486450842) (lf 9298122889031309770816) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 123160135155916) (lf 3293443)) (node (node (lf 9731956875) (lf 11677630510) (lf 9731956875) (lf 9731956875)) (node (lf 7896134315035445444742) (lf 9298240000213807661152) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846250155) (lf 3162443)) (node (node (lf 12550627467) (lf 14362001492) (lf 12550627467) (lf 12550627467)) (node (lf 1504262753983479822) (lf 7969939277134040809492) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 68727597867061) (lf 3416479)) (node (node (lf 1974465) (lf 7896107282434980642868) (lf 1974465) (lf 1974465)) (node (lf 53332287348821) (lf 118759872987196) (lf 53332287348821) (lf 53332287348821)) (lf 68726792364093) (lf 1117024659922944112))) (node (node (node (lf 4630683653) (lf 100061195714584) (lf 4630683653) (lf 4630683653)) (node (lf 139101174472885) (lf 1008916274136907848) (lf 139101174472885) (lf 139101174472885)) (lf 140752589652128) (lf 3293461)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (node (lf 13490503876) (lf 103363488743436) (lf 13490503876) (lf 13490503876)) (lf 139104127590605) (lf 3359063)) (node (node (lf 87971266216078) (lf 136355548954736) (lf 87971266216078) (lf 87971266216078)) (node (lf 102158438020455122562727954) (lf 103366038880306) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1135041812513980596) (lf 12080930868)) (node (node (lf 8929043885775664726162) (lf 8855401024664405458996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 7969939303522319876164) (lf 66526963769417) (lf 66526963769417)) (lf 139104664527069) (lf 119856431841296))) (node (node (node (lf 2885787659) (lf 963880277192015896) (lf 2885787659) (lf 2885787659)) (node (lf 614467) (lf 1117004865827668044) (lf 614467) (lf 614467)) (lf 1990819) (lf 3359023)) (node (node (lf 1220629) (lf 136351925076026) (lf 1220629) (lf 1220629)) (node (lf 8634058124478159274122) (lf 8117513225325939146764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040943791) (lf 3162467)) (node (node (lf 3959808043) (lf 9298059828740921819182) (lf 3959808043) (lf 3959808043)) (node (lf 46734814781461) (lf 118760409858116) (lf 46734814781461) (lf 46734814781461)) (lf 16577650871) (lf 16912769148)) (node (node (lf 16443154581) (lf 8265105215404137693238) (lf 16443154581) (lf 16443154581)) (node (lf 67626206978123) (lf 129756465823826) (lf 67626206978123) (lf 67626206978123)) (lf 2105591) (lf 8265006115321614434320))) (node (node (node (lf 1140957195) (lf 136347495596056) (lf 1140957195) (lf 1140957195)) (node (lf 918844288368394372) (lf 1080981565829988436) (lf 918844288368394372) (lf 918844288368394372)) (lf 8121098341) (lf 3440961)) (node (node (lf 3691192343) (lf 123158724870216) (lf 3691192343) (lf 3691192343)) (node (lf 112713566560397) (lf 103364025614356) (lf 112713566560397) (lf 112713566560397)) (lf 8255332435) (lf 3482023)) (node (node (lf 164933992267788) (lf 7084387492795500675124) (lf 164933992267788) (lf 164933992267788)) (node (lf 12618104419557713690646) (lf 129756465823826) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8255332443) (lf 918844286085726280)) (node (node (lf 136352328237236) (lf 8265060184905422045248) (lf 136352328237236) (lf 136352328237236)) (lf 53332555817045) (lf 8657838145) (lf 9150666003643397701648)))) (node (node (node (node (lf 1138823) (lf 95663149137944) (lf 1138823) (lf 1138823)) (node (lf 35738222026805) (lf 9150593972437638709312) (lf 35738222026805) (lf 35738222026805)) (lf 1843297) (lf 3178761)) (node (node (lf 13892706443) (lf 102266661453876) (lf 13892706443) (lf 13892706443)) (node (lf 1646665) (lf 8117234002149041668108) (lf 1646665) (lf 1646665)) (lf 62129722712141) (lf 3293515)) (node (node (lf 270363) (lf 16643981396) (lf 270363) (lf 270363)) (node (lf 130855776895174) (lf 8707836061681529323540) (lf 130855776895174) (lf 130855776895174)) (lf 112434676543674628493180980) (lf 3441023)) (node (node (lf 32439284441139) (lf 918833285667848244) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348809) (lf 9002956967253887303740) (lf 53332287348809) (lf 53332287348809)) (lf 139105067245805) (lf 810727101253746704))) (node (node (node (lf 107762072780933) (lf 918839882200645656) (lf 107762072780933) (lf 107762072780933)) (node (lf 138551351550132) (lf 8265105225299742343240) (lf 138551351550132) (lf 138551351550132)) (lf 1892581) (lf 3490073)) (node (node (lf 5570453523) (lf 117659958689846) (lf 5570453523) (lf 5570453523)) (node (lf 50033081294923) (lf 7969876222341210996748) (lf 50033081294923) (lf 50033081294923)) (lf 1135037413930598604) (lf 3359067)) (node (node (lf 6509830169) (lf 7084360467899201519662) (lf 6509830169) (lf 6509830169)) (node (lf 1089990970954113218) (lf 118759201898546) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 8121147447) (lf 12885450816)) (node (node (lf 33538661834773) (lf 8855446060660679245876) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709622509769) (lf 9002983993249698086980) (lf 123709622509769) (lf 123709622509769)) (lf 9445872513900345131228) (lf 138548129792016))) (node (node (node (lf 5033385995) (lf 1135017065582231576) (lf 5033385995) (lf 5033385995)) (node (lf 1663171) (lf 9298167931624653324364) (lf 1663171) (lf 1663171)) (lf 958565) (lf 3506479)) (node (node (lf 10182981044251920580612) (lf 113262583201856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 42336231399437) (lf 9003001976861882023948) (lf 42336231399437) (lf 42336231399437)) (lf 8855513644349823500462) (lf 3178857)) (node (node (lf 129204361715851) (lf 1080959575597416494) (lf 129204361715851) (lf 129204361715851)) (node (lf 51133264076821) (lf 118760544075846) (lf 51133264076821) (lf 51133264076821)) (lf 13872528070710259515480) (lf 1135006073083625524)) (node (node (lf 1396180759362289686) (lf 900822185693216826) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765696388745191309338) (lf 134154915053656) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 2023663) (lf 900799095949033488))) (node (node (node (lf 112709673787531) (lf 1117010363385823256) (lf 112709673787531) (lf 112709673787531)) (node (lf 1630279) (lf 1080987063388209236) (lf 1630279) (lf 1630279)) (lf 197920146980936) (lf 3547567)) (node (node (lf 14429642899) (lf 113263388508236) (lf 14429642899) (lf 14429642899)) (node (lf 130306960629957) (lf 107762072190996) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691) (lf 3178869)) (node (node (lf 1360147563759878158) (lf 7379562419573154644020) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 135804250415303) (lf 134154915053656) (lf 135804250415303) (lf 135804250415303)) (lf 16980599027) (lf 1008919577168183374)) (node (node (lf 11585104750433446215706) (lf 927847081992372288) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 68725718605909) (lf 17249050817) (lf 12080021528)))) (node (node (node (node (lf 1335435) (lf 900818886352863256) (lf 1335435) (lf 1335435)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (lf 1585337444088905760) (lf 3326217)) (node (node (lf 7600842263877932630150) (lf 113261777895476) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 5973286983) (lf 108861046964236) (lf 5973286983) (lf 5973286983)) (lf 8389501005) (lf 3359055)) (node (node (lf 188431) (lf 138552827412566) (lf 188431) (lf 188431)) (node (lf 1728595) (lf 103365502009386) (lf 1728595) (lf 1728595)) (lf 139104933028069) (lf 1008895936393117712)) (node (node (lf 102816619602099) (lf 9298077846437966217268) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106505241) (lf 7969885260326791331908) (lf 48934106505241) (lf 48934106505241)) (lf 139105067180221) (lf 95667175669776))) (node (node (node (lf 1677860869) (lf 981890277923356696) (lf 1677860869) (lf 1677860869)) (node (lf 1441222253865304096) (lf 8855446071655795523656) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1925351) (lf 3211559)) (node (node (lf 12013707411) (lf 136351656640566) (lf 12013707411) (lf 12013707411)) (node (lf 120410416455883) (lf 111060070252556) (lf 120410416455883) (lf 120410416455883)) (lf 7584211023) (lf 3318163)) (node (node (lf 15100813457) (lf 810743596075876398) (lf 15100813457) (lf 15100813457)) (node (lf 51133264076883) (lf 108864268189756) (lf 51133264076883) (lf 51133264076883)) (lf 16712130803) (lf 13690830915)) (node (node (lf 11363716799950764785684) (lf 7527136373262611120182) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117015867454570696) (lf 118760544075846) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 9335178535360133824700) (lf 810727103401459728))) (node (node (node (lf 11476770955) (lf 1117004865827602456) (lf 11476770955) (lf 11476770955)) (node (lf 97926681079912863791333380) (lf 1080977167783460942) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564549) (lf 3424565)) (node (node (lf 98966046916740) (lf 123158187999296) (lf 98966046916740) (lf 98966046916740)) (node (lf 59929625468997) (lf 108861583835156) (lf 59929625468997) (lf 59929625468997)) (lf 16175194349) (lf 3178861)) (node (node (lf 1053937981793255562) (lf 9150593962542034059310) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327672045637) (lf 118760812511306) (lf 64327672045637) (lf 64327672045637)) (lf 141303956283609) (lf 927843788759089210)) (node (node (lf 135252212596886) (lf 7527172407557188288576) (lf 135252212596886) (lf 135252212596886)) (node (lf 138003542139083) (lf 8117540285406610391122) (lf 138003542139083) (lf 138003542139083)) (lf 8658067569) (lf 963849490866536464))) (node (node (node (lf 112159850864778) (lf 1117024657037197336) (lf 112159850864778) (lf 112159850864778)) (node (lf 127007486189767) (lf 1135039055815114836) (lf 127007486189767) (lf 127007486189767)) (lf 7181262891) (lf 3260741)) (node (node (lf 963870385950048390) (lf 123158993305676) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1062970472097464516) (lf 9002893894868871446548) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577880275) (lf 3252619)) (node (node (lf 131403384971407) (lf 7896071253637961613364) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 129753781469226) (lf 118211661586583) (lf 118211661586583)) (lf 16846315739) (lf 131952334995540)) (node (node (lf 103916399583387) (lf 9298086860234290741312) (lf 103916399583387) (lf 103916399583387)) (lf 68725987057741) (lf 17248952513) (lf 13422362648))))) (node (node (node (node (node (lf 155653) (lf 14630469656) (lf 155653) (lf 155653)) (node (lf 138001260044443) (lf 1116998268757901376) (lf 138001260044443) (lf 138001260044443)) (lf 139103053766861) (lf 3195139)) (node (node (lf 3154255887) (lf 109962840309806) (lf 3154255887) (lf 3154255887)) (node (lf 127008023109831) (lf 9150666042126304673878) (lf 127008023109831) (lf 127008023109831)) (lf 16040943819) (lf 3227975)) (node (node (lf 6107389979) (lf 123159127523406) (lf 6107389979) (lf 6107389979)) (node (lf 1062970472097415308) (lf 120956211920916) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 9224480056519836713138) (lf 3187075)) (node (node (lf 12953444497) (lf 7527172400960118521908) (lf 12953444497) (lf 12953444497)) (node (lf 1108004270018969750) (lf 108864268189756) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 2072701) (lf 1080987066810892384))) (node (node (node (lf 172037) (lf 1080962874132037656) (lf 172037) (lf 172037)) (node (lf 8389107765) (lf 9298077857433082495048) (lf 8389107765) (lf 8389107765)) (lf 140752589652184) (lf 3522833)) (node (node (lf 9731956877) (lf 131953475846196) (lf 9731956877) (lf 9731956877)) (node (lf 729161) (lf 129751768203276) (lf 729161) (lf 729161)) (lf 139104396091621) (lf 3162451)) (node (node (lf 1269911) (lf 131956428636256) (lf 1269911) (lf 1269911)) (node (lf 63228026216531) (lf 118758665027626) (lf 63228026216531) (lf 63228026216531)) (lf 9298276040563618513076) (lf 138549404860440)) (node (node (lf 133603213598867) (lf 1080962874132299828) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426865737) (lf 120959433146436) (lf 66526426865737) (lf 66526426865737)) (lf 141304224653533) (lf 113259361976336))) (node (node (node (lf 145140366901252) (lf 918844280247222296) (lf 145140366901252) (lf 145140366901252)) (node (lf 2105537) (lf 9298276015816687157320) (lf 2105537) (lf 2105537)) (lf 1925315) (lf 3391789)) (node (node (lf 14161240211) (lf 12482936890) (lf 14161240211) (lf 14161240211)) (node (lf 8043708269824413548682) (lf 129751768203276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194319) (lf 3490145)) (node (node (lf 2408494) (lf 7379562416274619760686) (lf 2408494) (lf 2408494)) (node (lf 64327672045651) (lf 134153036005436) (lf 64327672045651) (lf 64327672045651)) (lf 16577880247) (lf 15033172035)) (node (node (lf 134702322573461) (lf 1008906378532257846) (lf 134702322573461) (lf 134702322573461)) (node (lf 136354476007624) (lf 129755928952906) (lf 136354476007624) (lf 136354476007624)) (lf 974959) (lf 8264961079325340647440))) (node (node (node (lf 13624500363) (lf 117653516222488) (lf 13624500363) (lf 13624500363)) (node (lf 125907571875973) (lf 9150666037728258162766) (lf 125907571875973) (lf 125907571875973)) (lf 16040911047) (lf 3350935)) (node (node (lf 12080816260) (lf 113263120072776) (lf 12080816260) (lf 12080816260)) (node (lf 12249124504285601103884) (lf 134150351650836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 7852679251) (lf 3408241)) (node (node (lf 7315218445) (lf 8264961099116549947444) (lf 7315218445) (lf 7315218445)) (node (lf 65426915254343) (lf 1933420) (lf 65426915254343) (lf 65426915254343)) (lf 2056315) (lf 105564055699520)) (node (node (lf 1581237) (lf 9298059838636526469184) (lf 1581237) (lf 1581237)) (lf 1126020867820175514) (lf 8658034753) (lf 8855401004873196158992)))) (node (node (node (node (lf 1138821) (lf 16912449560) (lf 1138821) (lf 1138821)) (node (lf 1126003273486385306) (lf 8265123235300205346880) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 138553499295962) (lf 3318163)) (node (node (lf 9731956871) (lf 123156980039726) (lf 9731956871) (lf 9731956871)) (node (lf 8486430125394151096454) (lf 9298276037806919712880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 3195211)) (node (node (lf 14698111115) (lf 14630469716) (lf 14698111115) (lf 14698111115)) (node (lf 1504262753983447054) (lf 8117513229723985657876) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 66528305913909) (lf 3359103)) (node (node (lf 1974417) (lf 8265042163909842763828) (lf 1974417) (lf 1974417)) (node (lf 48934106603593) (lf 120958896275516) (lf 48934106603593) (lf 48934106603593)) (lf 114852675792889672658419772) (lf 1135039058432458864))) (node (node (node (lf 10000375941) (lf 864793387331960856) (lf 10000375941) (lf 10000375941)) (node (lf 105565801365684) (lf 1080973869248577608) (lf 105565801365684) (lf 105565801365684)) (lf 140752589619360) (lf 3326229)) (node (node (lf 1812111379) (lf 109963377180726) (lf 1812111379) (lf 1812111379)) (node (lf 14497161414) (lf 7453367388276404027404) (lf 14497161414) (lf 14497161414)) (lf 1135039063399416036) (lf 3408215)) (node (node (lf 1318945) (lf 138554572243056) (lf 1318945) (lf 1318945)) (node (lf 133605361377491) (lf 107764085456946) (lf 133605361377491) (lf 133605361377491)) (lf 1135043461982748852) (lf 12215148598)) (node (node (lf 8929061900174174208146) (lf 9298122882434240004148) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332287234073) (lf 8117513256112264724548) (lf 53332287234073) (lf 53332287234073)) (lf 139104664527037) (lf 123154966773776))) (node (node (node (lf 5033271307) (lf 981894675969933336) (lf 5033271307) (lf 5033271307)) (node (lf 680003) (lf 1135019264605585484) (lf 680003) (lf 680003)) (lf 8929278100447367282850) (lf 3408175)) (node (node (lf 29138736029715) (lf 138550948364346) (lf 29138736029715) (lf 29138736029715)) (node (lf 1679437) (lf 9002956940865608237068) (lf 1679437) (lf 1679437)) (lf 16040911055) (lf 3195235)) (node (node (lf 10994736881380318601226) (lf 918829987132964910) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 64327135158293) (lf 129755526299716) (lf 64327135158293) (lf 64327135158293)) (lf 9150697582724241866934) (lf 864790095440904244)) (node (node (lf 1098981675319574676) (lf 864793388674187322) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 51133398212635) (lf 134154512400466) (lf 51133398212635) (lf 51133398212635)) (lf 2105583) (lf 8855301925681393827856))) (node (node (node (lf 1140957189) (lf 138546787287064) (lf 1140957189) (lf 1140957189)) (node (lf 8412634141899923931268) (lf 1117010363385823316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8121098313) (lf 3473729)) (node (node (lf 5838675991) (lf 131954818023496) (lf 5838675991) (lf 5838675991)) (node (lf 130306960629963) (lf 7969840197942238478356) (lf 130306960629963) (lf 130306960629963)) (lf 8255332403) (lf 3506545)) (node (node (lf 1351139265865924620) (lf 7379535397975390371892) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 119311441748167) (lf 134154512400466) (lf 119311441748167) (lf 119311441748167)) (lf 8255332411) (lf 109962102210632)) (node (node (lf 1531963) (lf 8855355995265201438784) (lf 1531963) (lf 1531963)) (lf 53332555817037) (lf 17249050873) (lf 9298239956233342550032)))) (node (node (node (node (lf 1204359) (lf 1008901980485435416) (lf 1204359) (lf 1204359)) (node (lf 4362575931) (lf 9298167925027583557696) (lf 4362575931) (lf 4362575931)) (lf 1585337444088905816) (lf 3211529)) (node (node (lf 11745222791) (lf 105565196386356) (lf 11745222791) (lf 11745222791)) (node (lf 48933166964805) (lf 93467883945996) (lf 48933166964805) (lf 48933166964805)) (lf 7584194667) (lf 3342667)) (node (node (lf 270359) (lf 16912449620) (lf 270359) (lf 270359)) (node (lf 113813011087502) (lf 9002983966861419020308) (lf 113813011087502) (lf 113813011087502)) (lf 139104933028083) (lf 3506559)) (node (node (lf 30240126951443) (lf 8043699249423435006004) (lf 30240126951443) (lf 30240126951443)) (node (lf 66526963769431) (lf 8117540273311982485564) (lf 66526963769431) (lf 66526963769431)) (lf 139105067245789) (lf 864770297587499024))) (node (node (node (lf 13355835527) (lf 927847081589604376) (lf 13355835527) (lf 13355835527)) (node (lf 1581121) (lf 8855401035659521736776) (lf 1581121) (lf 1581121)) (lf 1925349) (lf 3473695)) (node (node (lf 82814444134824463330082835) (lf 119858981978166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 99740291179273090748661770) (lf 8117450174931155845132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1135039063399366860) (lf 3391835)) (node (node (lf 4362346513) (lf 7379508373079091216430) (lf 4362346513) (lf 4362346513)) (node (lf 981902380672499858) (lf 129754318340146) (lf 981902380672499858) (lf 981902380672499858)) (lf 7986896983) (lf 13423108168)) (node (node (lf 64325524299827) (lf 9298167918430513791028) (lf 64325524299827) (lf 64325524299827)) (node (lf 136904298930391) (lf 8707854102468317904964) (lf 136904298930391) (lf 136904298930391)) (lf 9445872513900345131196) (lf 6641611572038928285712))) (node (node (node (lf 5033517067) (lf 112155823800344) (lf 5033517067) (lf 5033517067)) (node (lf 1728707) (lf 9150666036628746534988) (lf 1728707) (lf 1728707)) (lf 827461) (lf 3522863)) (node (node (lf 10182981059645284720658) (lf 12885590080) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 59929625469003) (lf 97866467393556) (lf 59929625469003) (lf 59929625469003)) (lf 1974385) (lf 3211625)) (node (node (lf 129205167022219) (lf 1116988373153251374) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327403610181) (lf 129755660517446) (lf 64327403610181) (lf 64327403610181)) (lf 136905775554777) (lf 963870386754863158)) (node (node (lf 12282388631) (lf 918836584202731578) (lf 12282388631) (lf 12282388631)) (node (lf 121510733439179) (lf 129757136912476) (lf 121510733439179) (lf 121510733439179)) (lf 140754267586798) (lf 8265042144118633463824))) (node (node (node (lf 112709673787525) (lf 1080987063388209176) (lf 112709673787525) (lf 112709673787525)) (node (lf 1468216364308684866) (lf 1117015860944044116) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1925227) (lf 3178821)) (node (node (lf 12282159239) (lf 13690896460) (lf 12282159239) (lf 12282159239)) (node (lf 121509793800333) (lf 7748515297854340235284) (lf 121509793800333) (lf 121509793800333)) (lf 16846332147) (lf 3277173)) (node (node (lf 11745452175) (lf 7527136372163099492404) (lf 11745452175) (lf 11745452175)) (node (lf 119311441649815) (lf 129757136912476) (lf 119311441649815) (lf 119311441649815)) (lf 16980599019) (lf 1008919572671742019)) (node (node (lf 103916399648939) (lf 8043708263219759530048) (lf 103916399648939) (lf 103916399648939)) (lf 68725718605901) (lf 17249018097) (lf 12214255640)))) (node (node (node (node (lf 1335443) (lf 927840484519739416) (lf 1335443) (lf 1335443)) (node (lf 8389107771) (lf 918844280784126024) (lf 8389107771) (lf 8389107771)) (lf 1585337444088872992) (lf 3293453)) (node (node (lf 1187857) (lf 12080283700) (lf 1187857) (lf 1187857)) (node (lf 598087) (lf 1146892) (lf 598087) (lf 598087)) (lf 110016824881924623630630988) (lf 3408207)) (node (node (lf 1288047087359016974) (lf 123159932829786) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 50033618231379) (lf 107763548586026) (lf 50033618231379) (lf 50033618231379)) (lf 139104933028021) (lf 1008885487811190800)) (node (node (lf 102816485367955) (lf 9298086853637220974644) (lf 102816485367955) (lf 102816485367955)) (node (lf 66526426882073) (lf 111063828348996) (lf 66526426882073) (lf 66526426882073)) (lf 139105067049149) (lf 98965710602256))) (node (node (node (lf 4899086341) (lf 1008911876090232856) (lf 4899086341) (lf 4899086341)) (node (lf 1441222253865304096) (lf 9150593976835685220424) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 1990887) (lf 3309863)) (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (node (lf 129206509478091) (lf 8117477196528920117260) (lf 129206509478091) (lf 129206509478091)) (lf 7584210991) (lf 3375457)) (node (node (lf 15101075617) (lf 7896017207143898185774) (lf 15101075617) (lf 15101075617)) (node (lf 48933972369477) (lf 1540156) (lf 48933972369477) (lf 48933972369477)) (lf 16712130791) (lf 13825761358)) (node (node (lf 12685058227) (lf 864791189650931766) (lf 12685058227) (lf 12685058227)) (node (lf 123159866687688) (lf 120959567364166) (lf 123159866687688) (lf 123159866687688)) (lf 9445872510601273245884) (lf 8264952072126085890064))) (node (node (node (lf 13624254603) (lf 1135019264605519896) (lf 13624254603) (lf 13624254603)) (node (lf 97926681115941660810297348) (lf 1117005965339295822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443613413) (lf 3424567)) (node (node (lf 10000416900) (lf 131954281152576) (lf 10000416900) (lf 10000416900)) (node (lf 51132458639373) (lf 1212436) (lf 51132458639373) (lf 51132458639373)) (lf 17248952557) (lf 3195245)) (node (node (lf 1053944578863022218) (lf 9150666020136072118318) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995510293) (lf 129755928952906) (lf 51132995510293) (lf 51132995510293)) (lf 17249018101) (lf 102265520816186)) (node (node (lf 12953510069) (lf 900825484228100160) (lf 12953510069) (lf 12953510069)) (node (lf 138003407855819) (lf 9002984000946279481426) (lf 138003407855819) (lf 138003407855819)) (lf 8658067553) (lf 981863889644453904))) (node (node (node (lf 112159649513604) (lf 1135039055815114776) (lf 112159649513604) (lf 112159649513604)) (node (lf 113812943986823) (lf 1135043453861691476) (lf 113812943986823) (lf 113812943986823)) (lf 16040960235) (lf 3293509)) (node (node (lf 5972893717) (lf 131955086458956) (lf 5972893717) (lf 5972893717)) (node (lf 990904631520952460) (lf 108861583835156) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880243) (lf 3424633)) (node (node (lf 130853629149326) (lf 8043645206227906461748) (lf 130853629149326) (lf 130853629149326)) (node (lf 135804116066455) (lf 107764756545596) (lf 135804116066455) (lf 135804116066455)) (lf 16846315707) (lf 136347495596099)) (node (node (lf 138001394393259) (lf 963875879145603136) (lf 138001394393259) (lf 138001394393259)) (lf 68725718556749) (lf 17248821441) (lf 13690830872))))) (node (node (node (node (node (lf 548869) (lf 15033171992) (lf 548869) (lf 548869)) (node (lf 846779546229620890) (lf 1135012667535818816) (lf 846779546229620890) (lf 846779546229620890)) (lf 139103322218701) (lf 3219847)) (node (node (lf 5301739535) (lf 112161863598126) (lf 5301739535) (lf 5301739535)) (node (lf 118211393151111) (lf 9150593986731289870426) (lf 118211393151111) (lf 118211393151111)) (lf 16040943787) (lf 3293511)) (node (node (lf 12550627475) (lf 131955220676686) (lf 12550627475) (lf 12550627475)) (node (lf 1695823) (lf 129752305074196) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 3219847)) (node (node (lf 16174817455) (lf 7600959377255090946100) (lf 16174817455) (lf 16174817455)) (node (lf 1108003719927611542) (lf 111063291478076) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 68727329366109) (lf 1117015863829921888))) (node (node (node (lf 565253) (lf 1135006070465789976) (lf 565253) (lf 565253)) (node (lf 139101174472891) (lf 927851480038883400) (lf 139101174472891) (lf 139101174472891)) (lf 123709823844512) (lf 3522835)) (node (node (lf 10805715085) (lf 136351522422836) (lf 10805715085) (lf 10805715085)) (node (lf 119310502125765) (lf 134149814779916) (lf 119310502125765) (lf 119310502125765)) (lf 132507057823949) (lf 3227987)) (node (node (lf 1269903) (lf 136354475212896) (lf 1269903) (lf 1269903)) (node (lf 63228026183699) (lf 120957688315946) (lf 63228026183699) (lf 63228026183699)) (lf 1135043461982863540) (lf 138546787147800)) (node (node (lf 6863008549520194945170) (lf 1135006070466052148) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972287513) (lf 129755526299716) (lf 48933972287513) (lf 48933972287513)) (lf 141304224653501) (lf 9664364560))) (node (node (node (lf 145140366901264) (lf 927851479636181016) (lf 145140366901264) (lf 145140366901264)) (node (lf 565315) (lf 8265069198701746569292) (lf 565315) (lf 565315)) (lf 1925283) (lf 3440941)) (node (node (lf 14161436819) (lf 123157785346106) (lf 14161436819) (lf 14161436819)) (node (lf 8634004080183119200394) (lf 134149814779916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194287) (lf 3514795)) (node (node (lf 2408502) (lf 864786791604420654) (lf 2408502) (lf 2408502)) (node (lf 51132995624981) (lf 1605700) (lf 51132995624981) (lf 51132995624981)) (lf 16577781975) (lf 16107462768)) (node (node (lf 12685058197) (lf 1116992771199762486) (lf 12685058197) (lf 12685058197)) (node (lf 1794139) (lf 8707854105766852788298) (lf 1794139) (lf 1794139)) (lf 1720445434587955310) (lf 8855256889685120040976))) (node (node (node (lf 7453250302387237781643) (lf 123151745450008) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125907840311429) (lf 981902372551442516) (lf 125907840311429) (lf 125907840311429)) (lf 16577781959) (lf 3375425)) (node (node (lf 1237015) (lf 13422461000) (lf 1237015) (lf 1237015)) (node (lf 121509793849541) (lf 93468420816916) (lf 121509793849541) (lf 121509793849541)) (lf 7852679219) (lf 3441009)) (node (node (lf 7315365901) (lf 8855256909476329340980) (lf 7315365901) (lf 7315365901)) (node (lf 48934106488855) (lf 1998964) (lf 48934106488855) (lf 48934106488855)) (lf 8389615707) (lf 1008911880586788928)) (node (node (lf 2039989) (lf 7600977398250670227520) (lf 2039989) (lf 2039989)) (lf 1126020317460381850) (lf 8657969249) (lf 8855446040869469945872)))) (node (node (node (node (lf 1204357) (lf 810743593928343576) (lf 1204357) (lf 1204357)) (node (lf 1126002723126591642) (lf 9150566950839874437184) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 138553297944780) (lf 3326211)) (node (node (lf 13892722831) (lf 131953073193006) (lf 13892722831) (lf 13892722831)) (node (lf 8486466154191170060422) (lf 81373255860236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9224444023324234301610) (lf 3244363)) (node (node (lf 14698373275) (lf 15033172052) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 9002956945263654748180) (lf 131405532717255) (lf 131405532717255)) (lf 68727329169461) (lf 3383707)) (node (node (lf 131954281660560) (lf 8855337974269622157364) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882133) (lf 129754989428796) (lf 66526426882133) (lf 66526426882133)) (lf 114852675792889672658288700) (lf 1135043456478969976))) (node (node (node (lf 13221601413) (lf 1008908577555300376) (lf 13221601413) (lf 13221601413)) (node (lf 1135012671898730676) (lf 1117002666804412488) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 942187) (lf 3375385)) (node (node (lf 3422724115) (lf 112162400469046) (lf 3422724115) (lf 3422724115)) (node (lf 14497161412) (lf 107761535320076) (lf 14497161412) (lf 14497161412)) (lf 1080994218402152652) (lf 3424599)) (node (node (lf 2214797329) (lf 138555109113976) (lf 2214797329) (lf 2214797329)) (node (lf 120410953375891) (lf 108863597101106) (lf 120410953375891) (lf 120410953375891)) (lf 2023543) (lf 12483584058)) (node (node (lf 8929061901273685835922) (lf 8265123228703135580212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526963769369) (lf 9002956971651933814852) (lf 66526963769369) (lf 66526963769369)) (lf 139104664395965) (lf 131951059927056))) (node (node (node (lf 5033287691) (lf 1008916274136809496) (lf 5033287691) (lf 5033287691)) (node (lf 1614019) (lf 8855446073854818779212) (lf 1614019) (lf 1614019)) (lf 1876069) (lf 3440943)) (node (node (lf 46730922074131) (lf 109964048269376) (lf 46730922074131) (lf 46730922074131)) (node (lf 51132458688581) (lf 9002983962463372509196) (lf 51132458688581) (lf 51132458688581)) (lf 16040911023) (lf 3309923)) (node (node (lf 102816082649227) (lf 8265069182209072152622) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 134153572876356) (lf 51133264076869) (lf 51133264076869)) (lf 2039929) (lf 963869287243235380)) (node (node (lf 1499191) (lf 8265006138411358617658) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 120960775323736) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 2056439) (lf 9150449830861283524624))) (node (node (node (lf 5167521805) (lf 1008923970718318616) (lf 5167521805) (lf 5167521805)) (node (lf 1026930679425286276) (lf 1135024762163740756) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 197919610011720) (lf 3506497)) (node (node (lf 5838921751) (lf 136352864600136) (lf 5838921751) (lf 5838921751)) (node (lf 121509793849485) (lf 9002857866071852417044) (lf 121509793849485) (lf 121509793849485)) (lf 7718199347) (lf 3539313)) (node (node (lf 164933992415244) (lf 837768492375031860) (lf 164933992415244) (lf 164933992415244)) (node (lf 135804250415315) (lf 120960775323736) (lf 135804250415315) (lf 135804250415315)) (lf 8255266875) (lf 1008916278633300040)) (node (node (lf 33539064487979) (lf 9150503900445091135552) (lf 33539064487979) (lf 33539064487979)) (lf 68725987057755) (lf 17249050865) (lf 9298275985030361579536)))) (node (node (node (node (lf 1335431) (lf 1116988373152940056) (lf 1335431) (lf 1335431)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (lf 1585320401323098144) (lf 3260681)) (node (node (lf 13892706439) (lf 109963242962996) (lf 13892706439) (lf 13892706439)) (node (lf 4899528773) (lf 103363488743436) (lf 4899528773) (lf 4899528773)) (lf 8389533805) (lf 3391821)) (node (node (lf 270351) (lf 131955757547606) (lf 270351) (lf 270351)) (node (lf 130855776895118) (lf 9003001981259928535060) (lf 130855776895118) (lf 130855776895118)) (lf 136905641320629) (lf 3539327)) (node (node (lf 63225878437907) (lf 8265060178308352278580) (lf 63225878437907) (lf 63225878437907)) (node (lf 53332287348761) (lf 9002983988851651575868) (lf 53332287348761) (lf 53332287348761)) (lf 139105067245757) (lf 79170474541072))) (node (node (node (lf 13355901063) (lf 105558753935384) (lf 13355901063) (lf 13355901063)) (node (lf 175926223011872) (lf 9150548940839411433544) (lf 175926223011872) (lf 175926223011872)) (lf 1990885) (lf 3490079)) (node (node (lf 10134659219) (lf 123157516910646) (lf 10134659219) (lf 10134659219)) (node (lf 99740291233316286277107722) (lf 8707745985290935238668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1957999) (lf 3178845)) (node (node (lf 6509830161) (lf 7527082325669036064814) (lf 6509830161) (lf 6509830161)) (node (lf 1089988771729391762) (lf 134152364916786) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 7986896951) (lf 13423370312)) (node (node (lf 64324987412501) (lf 9298239976024551850036) (lf 64324987412501) (lf 64324987412501)) (node (lf 136903762043081) (lf 9003002007648207601732) (lf 136903762043081) (lf 136903762043081)) (lf 9445872513900345000124) (lf 7084360451406527102992))) (node (node (node (lf 9597722763) (lf 1008918473160097816) (lf 9597722763) (lf 9597722763)) (node (lf 46734412161093) (lf 981897974504915022) (lf 46734412161093) (lf 46734412161093)) (lf 7852630117) (lf 3162419)) (node (node (lf 10182981059645083369476) (lf 117660629778496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 51132458688525) (lf 103364025614356) (lf 51132458688525) (lf 51132458688525)) (lf 7584211053) (lf 3309929)) (node (node (lf 837765199679471754) (lf 1135002771931168814) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972254741) (lf 134153707094086) (lf 48933972254741) (lf 48933972254741)) (lf 16712130805) (lf 1135007172595253302)) (node (node (lf 16577388723) (lf 963872580610719802) (lf 16577388723) (lf 16577388723)) (node (lf 138003542139091) (lf 134155183489116) (lf 138003542139091) (lf 138003542139091)) (lf 2105473) (lf 9298059812248247402512))) (node (node (node (lf 79174300680324) (lf 1117015860944044056) (lf 79174300680324) (lf 79174300680324)) (node (lf 1468220762355195970) (lf 1135030259721961556) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 7315742795) (lf 3195205)) (node (node (lf 14429642887) (lf 117661435084876) (lf 14429642887) (lf 14429642887)) (node (lf 130305886822541) (lf 7969876226739257507860) (lf 130305886822541) (lf 130305886822541)) (lf 16443662547) (lf 3309941)) (node (node (lf 16040452267) (lf 7600923348458071916596) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415255) (lf 134155183489116) (lf 135804250415255) (lf 135804250415255)) (lf 16980599003) (lf 119857706909780)) (node (node (lf 103916399648923) (lf 8265069192104676802624) (lf 103916399648923) (lf 103916399648923)) (lf 53332555767885) (lf 17249018081) (lf 12482723864)))) (node (node (node (node (lf 7158066364012550996100) (lf 98961684070424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362575925) (lf 8265060189303468556360) (lf 4362575925) (lf 4362575925)) (lf 141302345474265) (lf 3375377)) (node (node (lf 1140973581) (lf 117659824472116) (lf 1140973581) (lf 1140973581)) (node (lf 5973286981) (lf 115458116829196) (lf 5973286981) (lf 5973286981)) (lf 139104396091627) (lf 3457359)) (node (node (lf 1319067) (lf 131956025983066) (lf 1319067) (lf 1319067)) (node (lf 63228026200147) (lf 108863060230186) (lf 63228026200147) (lf 63228026200147)) (lf 136905641205941) (lf 1134996725959720976)) (node (node (lf 133603213615283) (lf 963869282075836468) (lf 133603213615283) (lf 133603213615283)) (node (lf 53332287332425) (lf 8117477227315245695044) (lf 53332287332425) (lf 53332287332425)) (lf 141304224719085) (lf 105562780467216))) (node (node (node (lf 4899151889) (lf 1080969471201902616) (lf 4899151889) (lf 4899151889)) (node (lf 175930450911264) (lf 9298167929425630068808) (lf 175930450911264) (lf 175930450911264)) (lf 1892547) (lf 3326247)) (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (node (lf 113813212455051) (lf 8707773006888699510796) (lf 113813212455051) (lf 113813212455051)) (lf 7449731119) (lf 3408225)) (node (node (lf 123158188531856) (lf 8264952088618760306734) (lf 123158188531856) (lf 123158188531856)) (node (lf 64327403610195) (lf 118759872987196) (lf 64327403610195) (lf 64327403610195)) (lf 16712130775) (lf 1335380)) (node (node (lf 12148170901) (lf 9150449851752004452406) (lf 12148170901) (lf 12148170901)) (node (lf 136354476007638) (lf 129755660517446) (lf 136354476007638) (lf 136354476007638)) (lf 1056879) (lf 8855247882485865283600))) (node (node (node (lf 11476787339) (lf 113255335444504) (lf 11476787339) (lf 11476787339)) (node (lf 97926681115943859833552900) (lf 1135020364117213262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906676933) (lf 3506487)) (node (node (lf 12080816274) (lf 136352327729216) (lf 12080816274) (lf 12080816274)) (node (lf 59928551661581) (lf 115458653700116) (lf 59928551661581) (lf 59928551661581)) (lf 140753663541484) (lf 3244397)) (node (node (lf 8633913991695749628042) (lf 9298276001523035996206) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045589) (lf 1720402) (lf 64327672045589) (lf 64327672045589)) (lf 16712114393) (lf 981886984287633466)) (node (node (lf 1499317) (lf 8265042170506912530496) (lf 1499317) (lf 1499317)) (node (lf 1126020867820241098) (lf 9003002015344788996178) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8658067521) (lf 1008885487811330064))) (node (node (node (lf 112159850864772) (lf 1135043453861691416) (lf 112159850864772) (lf 112159850864772)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (lf 16846266603) (lf 3342661)) (node (node (lf 10330573015638421454868) (lf 136353133035596) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1062962225558880396) (lf 111060607123476) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16846315731) (lf 3449251)) (node (node (lf 1581231) (lf 8265006135112823734324) (lf 1581231) (lf 1581231)) (node (lf 1108004270019068102) (lf 7748515319844572790844) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16846250203) (lf 1008923970718318659)) (node (node (lf 102816351084699) (lf 981890277923520576) (lf 102816351084699) (lf 102816351084699)) (lf 12839492372788973043788) (lf 9482761497348356702400) (lf 13825064984))))) (node (node (node (node (node (lf 1161964988953346052) (lf 16107044888) (lf 1161964988953346052) (lf 1161964988953346052)) (node (lf 1126003273486450858) (lf 9150548936441364922432) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1135030266232520908) (lf 3285391)) (node (node (lf 5301985295) (lf 113261375242286) (lf 5301985295) (lf 5301985295)) (node (lf 8486466157489772093634) (lf 9150666047623862812768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16846250187) (lf 3342663)) (node (node (lf 14698111123) (lf 138552290541646) (lf 14698111123) (lf 14698111123)) (node (lf 1504262753983479878) (lf 134150351650836) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 68727597867093) (lf 3391869)) (node (node (lf 1581201) (lf 900818887158333492) (lf 1581201) (lf 1581201)) (node (lf 1777753) (lf 115461338054716) (lf 1777753) (lf 1777753)) (lf 68727329235005) (lf 1117015860944044099))) (node (node (node (lf 4630618117) (lf 864791188308672536) (lf 4630618117) (lf 4630618117)) (node (lf 139100906021045) (lf 963880277192114248) (lf 139100906021045) (lf 139100906021045)) (lf 1153045214430691488) (lf 3195157)) (node (node (lf 87970662170764) (lf 138550545711156) (lf 87970662170764) (lf 87970662170764)) (node (lf 118760746303684) (lf 93467883945996) (lf 118760746303684) (lf 118760746303684)) (lf 139104396091597) (lf 3342675)) (node (node (lf 1237135) (lf 138553498501216) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 129753781469226) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 1117027414004498612) (lf 11678277678)) (node (node (lf 8929061901273753084066) (lf 8265105214304626065460) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426865689) (lf 134153572876356) (lf 66526426865689) (lf 66526426865689)) (lf 141304224522429) (lf 117657408552976))) (node (node (node (lf 1138699) (lf 109956800512024) (lf 1138699) (lf 1138699)) (node (lf 581699) (lf 1008918473160163404) (lf 581699) (lf 581699)) (lf 1990851) (lf 3457325)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8634058123378647646346) (lf 7969939272735994298380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943823) (lf 3539297)) (node (node (lf 1400875) (lf 9150449847353957941294) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 115461874925636) (lf 64327135158341) (lf 64327135158341)) (lf 16577781943) (lf 16644333688)) (node (node (lf 16443220149) (lf 1135007169977679926) (lf 16443220149) (lf 16443220149)) (node (lf 51133398278219) (lf 120960372670546) (lf 51133398278219) (lf 51133398278219)) (lf 2105595) (lf 864770298930003984))) (node (node (node (lf 1155085) (lf 131948912214040) (lf 1155085) (lf 1155085)) (node (lf 1026932878649893058) (lf 1008923970718318676) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 135255904018630) (lf 3408193)) (node (node (lf 1677910035) (lf 119860189937736) (lf 1677910035) (lf 1677910035)) (node (lf 130305886871749) (lf 7231970434992514236436) (lf 130305886871749) (lf 130305886871749)) (lf 7986896979) (lf 3457393)) (node (node (lf 164930771042316) (lf 9297978767246163886132) (lf 164930771042316) (lf 164930771042316)) (node (lf 12618104419557713788950) (lf 118761349382226) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389615675) (lf 1135012670153392192)) (node (node (lf 2040001) (lf 918839882737614912) (lf 2040001) (lf 2040001)) (lf 1810525) (lf 8657969217) (lf 9150593946049359642640)))) (node (node (node (node (lf 1335429) (lf 864786790262095896) (lf 1335429) (lf 1335429)) (node (lf 1548349) (lf 8855446067257749012544) (lf 1548349) (lf 1548349)) (lf 138553499295948) (lf 3350935)) (node (node (lf 11745222795) (lf 136351119769646) (lf 11745222795) (lf 11745222795)) (node (lf 8486466157489704943750) (lf 81373255860236) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941613) (lf 3260747)) (node (node (lf 981886983751221386) (lf 16107044948) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 131405532717199) (lf 8117540251321749930004) (lf 131405532717199) (lf 131405532717199)) (lf 112434528969722038816768052) (lf 3408255)) (node (node (lf 1466419) (lf 9298059832039456702516) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 134153036005436) (lf 48934106603545) (lf 48934106603545)) (lf 114852675792889672121417788) (lf 9663873040))) (node (node (node (lf 13221666949) (lf 900825483422728216) (lf 13221666949) (lf 13221666949)) (node (lf 138551351550138) (lf 1135017065582329928) (lf 138551351550138) (lf 138551351550138)) (lf 1594336947366297666) (lf 3424537)) (node (node (lf 5570207763) (lf 12214501430) (lf 5570207763) (lf 5570207763)) (node (lf 1663051) (lf 7748515293456293724172) (lf 1663051) (lf 1663051)) (lf 1135039063399416012) (lf 3490135)) (node (node (lf 4362346521) (lf 6715425586424339398702) (lf 4362346521) (lf 4362346521)) (node (lf 133605092909203) (lf 1458226) (lf 133605092909203) (lf 133605092909203)) (lf 8121147479) (lf 12886237248)) (node (node (lf 1482805) (lf 9298140896832749518900) (lf 1482805) (lf 1482805)) (node (lf 66526426767385) (lf 8117540277710028996676) (lf 66526426767385) (lf 66526426767385)) (lf 139104127525053) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 1117002666804314136) (lf 2885902347) (lf 2885902347)) (node (lf 1630403) (lf 9150593979034708475980) (lf 1630403) (lf 1630403)) (lf 893029) (lf 3457327)) (node (node (lf 46732801155093) (lf 112163071557696) (lf 46732801155093) (lf 46732801155093)) (node (lf 59928551710789) (lf 8707854071681992327180) (lf 59928551710789) (lf 59928551710789)) (lf 16040714415) (lf 3342691)) (node (node (lf 129205167055019) (lf 963865983540953134) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672078421) (lf 1622086) (lf 64327672078421) (lf 64327672078421)) (lf 8121131097) (lf 1008905283517022260)) (node (node (lf 7986405399) (lf 9150449853951027707962) (lf 7986405399) (lf 7986405399)) (node (lf 12765696388745191374874) (lf 129756868477016) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2056431) (lf 7600959357463881646096))) (node (node (node (lf 9887797105876965343236) (lf 1080981565829988376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1026932878448541828) (lf 1080983764853276756) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 197920146882632) (lf 3522881)) (node (node (lf 12282159251) (lf 138551887888456) (lf 12282159251) (lf 12282159251)) (node (lf 130305886871693) (lf 7305793440084505690132) (lf 130305886871693) (lf 130305886871693)) (lf 111830139851395719213236274) (lf 3424627)) (node (node (lf 1433647) (lf 8264979113515059462196) (lf 1433647) (lf 1433647)) (node (lf 119311441748119) (lf 129756868477016) (lf 119311441748119) (lf 119311441748119)) (lf 8255135803) (lf 1008916274136809539)) (node (node (lf 11585104750433446281242) (lf 9298077853035035983936) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 51133398294605) (lf 17249050849) (lf 11677319192)))) (node (node (node (node (lf 1204363) (lf 864790088797028376) (lf 1204363) (lf 1204363)) (node (lf 4094124085) (lf 9298239982621621616704) (lf 4094124085) (lf 4094124085)) (lf 12987084341976316444704) (lf 3293449)) (node (node (lf 13892968591) (lf 112162266251316) (lf 13892968591) (lf 13892968591)) (node (lf 5973286983) (lf 107761535320076) (lf 5973286983) (lf 5973286983)) (lf 7584194637) (lf 3490125)) (node (node (lf 221199) (lf 136353804124246) (lf 221199) (lf 221199)) (node (lf 130855776862350) (lf 9003074038853966594068) (lf 130855776862350) (lf 130855776862350)) (lf 139104664576181) (lf 10939924496)) (node (node (lf 11289920815357093109778) (lf 8855355988668131672116) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 66526426882121) (lf 108864805060676) (lf 66526426882121) (lf 66526426882121)) (lf 139105067180253) (lf 1008885487810838544))) (node (node (node (lf 108861718642823) (lf 963875879145439256) (lf 108861718642823) (lf 108861718642823)) (node (lf 175930450911292) (lf 8265123239698251857992) (lf 175930450911292) (lf 175930450911292)) (lf 1876131) (lf 3162407)) (node (node (lf 10403094675) (lf 131953610063926) (lf 10403094675) (lf 10403094675)) (node (lf 99740291233317385788735498) (lf 9002893890470824935436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7584211051) (lf 3277149)) (node (node (lf 6510092321) (lf 7600869301964008489006) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970752647314) (lf 107764756545596) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 7986667575) (lf 13691543628)) (node (node (lf 64325524299797) (lf 7379562420672666271798) (lf 64325524299797) (lf 64325524299797)) (node (lf 136904298930377) (lf 115462009143366) (lf 136904298930377) (lf 136904298930377)) (lf 9445872513899808129212) (lf 7379508356586416799760))) (node (node (node (lf 10403029131) (lf 1080976068271767576) (lf 10403029131) (lf 10403029131)) (node (lf 97926681115943860034904130) (lf 1008919572671791182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 7315693637) (lf 3326259)) (node (node (lf 10182981059645284720644) (lf 119859653066816) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 59928551710733) (lf 107762072190996) (lf 59928551710733) (lf 59928551710733)) (lf 1657395039200723052) (lf 3342697)) (node (node (lf 1053944579064422562) (lf 8855446057362144362542) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610133) (lf 1654858) (lf 64327403610133) (lf 64327403610133)) (lf 16712130777) (lf 864793393975787578)) (node (node (lf 16577388695) (lf 9150593969139103825978) (lf 16577388695) (lf 16577388695)) (node (lf 121510733439131) (lf 134156257230956) (lf 121510733439131) (lf 121510733439131)) (lf 8658067577) (lf 918813494458548240))) (node (node (node (lf 918813498284261508) (lf 1135030259721961496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 118211393167559) (lf 1117024657037197396) (lf 118211393167559) (lf 118211393167559)) (lf 7315742763) (lf 3227973)) (node (node (lf 14429905047) (lf 119860458373196) (lf 14429905047) (lf 14429905047)) (node (lf 130306960629901) (lf 8117450179329202356244) (lf 130306960629901) (lf 130306960629901)) (lf 16443662515) (lf 3342709)) (node (node (lf 16040452239) (lf 864790090139303988) (lf 16040452239) (lf 16040452239)) (node (lf 135804116164807) (lf 134156257230956) (lf 135804116164807) (lf 135804116164807)) (lf 16980598971) (lf 123156241842260)) (node (node (lf 138001394393267) (lf 9150512907644345892928) (lf 138001394393267) (lf 138001394393267)) (lf 68725987057749) (lf 17248952545) (lf 12885426200)))) (node (node (node (node (lf 1089541) (lf 963869282075574296) (lf 1089541) (lf 1089541)) (node (lf 68723839311925) (lf 8855355999663247949896) (lf 68723839311925) (lf 68723839311925)) (lf 123709890961569) (lf 3457297)) (node (node (lf 2214731789) (lf 119858847760436) (lf 2214731789) (lf 2214731789)) (node (lf 5973286981) (lf 118756651761676) (lf 5973286981) (lf 5973286981)) (lf 132507057873101) (lf 3490127)) (node (node (lf 1319063) (lf 136354072559706) (lf 1319063) (lf 1319063)) (node (lf 50033483997203) (lf 1392682) (lf 50033483997203) (lf 50033483997203)) (lf 139104664461493) (lf 123151745310744)) (node (node (lf 102816619585683) (lf 981883680853753908) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526963769429) (lf 8707773037675025088580) (lf 66526963769429) (lf 66526963769429)) (lf 141304224719069) (lf 109960827043856))) (node (node (node (lf 145137145610244) (lf 1116998268757737496) (lf 145137145610244) (lf 145137145610244)) (node (lf 1581245) (lf 9150666034429723279432) (lf 1581245) (lf 1581245)) (lf 1892515) (lf 3326251)) (node (node (lf 14161207443) (lf 112162668904506) (lf 14161207443) (lf 14161207443)) (node (lf 120410282221707) (lf 118756651761676) (lf 120410282221707) (lf 120410282221707)) (lf 16175194347) (lf 3440993)) (node (node (lf 1400995) (lf 8855247898978539700270) (lf 1400995) (lf 1400995)) (node (lf 48933972369429) (lf 120958896275516) (lf 48933972369429) (lf 48933972369429)) (lf 16712130743) (lf 14631067738)) (node (node (lf 16443154611) (lf 9298023804341949300790) (lf 16443154611) (lf 16443154611)) (node (lf 136354006221000) (lf 118760812511306) (lf 136354006221000) (lf 136354006221000)) (lf 1007735) (lf 9297969740255699828752))) (node (node (node (lf 11476885643) (lf 1008919572671741976) (lf 11476885643) (lf 11476885643)) (node (lf 125907840344261) (lf 8855446074954330406990) (lf 125907840344261) (lf 125907840344261)) (lf 16443547845) (lf 3359035)) (node (node (lf 98966046916740) (lf 138551351017536) (lf 98966046916740) (lf 98966046916740)) (node (lf 59929625468941) (lf 118757188632596) (lf 59929625468941) (lf 59929625468941)) (lf 1990771) (lf 3285391)) (node (node (lf 4093992973) (lf 7084369478396991160372) (lf 4093992973) (lf 4093992973)) (node (lf 64327135043605) (lf 1769560) (lf 64327135043605) (lf 64327135043605)) (lf 17249018073) (lf 1008908582051905594)) (node (node (lf 1581239) (lf 8855337980866691924032) (lf 1581239) (lf 1581239)) (node (lf 990912328639266970) (lf 9003002018643323879512) (lf 990912328639266970) (lf 990912328639266970)) (lf 8658034801) (lf 1134986279256752144))) (node (node (node (lf 1171471) (lf 98967723868206) (lf 1171471) (lf 1171471)) (node (lf 118210990497927) (lf 9150593984532266614870) (lf 118210990497927) (lf 118210990497927)) (lf 15906726091) (lf 3162439)) (node (node (lf 1269787) (lf 138552156323916) (lf 1269787) (lf 1269787)) (node (lf 1062970472097464460) (lf 115458653700116) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16846315699) (lf 3506553)) (node (node (lf 1433745) (lf 8855301945472603127860) (lf 1433745) (lf 1433745)) (node (lf 972895731106496662) (lf 7969876248729490063420) (lf 972895731106496662) (lf 972895731106496662)) (lf 16846250171) (lf 1080981569252753494)) (node (node (lf 138001260109995) (lf 1008911876090396736) (lf 138001260109995) (lf 138001260109995)) (lf 123709890977997) (lf 3162371) (lf 688152))))))
set_option maxRecDepth 524288 in
private def p25293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102a388c28f05511c3e02e806306291c3630486248d9b046c366470b8142135c31186ec8e13130c26e4707818a14040d540e18012004c07047038282316a31cc02b0c711bf614d8c528df32c2463546f38bb230fa374c45518111b166118c208d730b5c5d9469f848a3122338c24518650ade12482b6856709241594259848a096212bc24504ad0976122825c864f092c1934273848e09ca059c671016519be338866e8ca719c432946238ce2188a08dc6c502351a5e36286968cc71b1434f46218d8a1882318c6c50c61001e33180068c33198c30c46578cc6195a304c6b90c11186e35c861a8dcf1ba4373469d8dd21a72327c6e90c9d191e374864689df1bf427746598dfa1962356c6fd0d591bbe38487068d671c2435946958e121a52330c7090cc1190e38486428d931c3436446b18e1a1ac2354c70d0d511a6638686988cbf1c3432f46df8dbe1bca35bc6df0d6d1a3637c868c8c6b1c0c31a45ff8e0617fa351c7030d45171638a85c48d9f1c3c2e246cd8e261712365c7110b891b2638585c489df1bbc277442f8d9610ba31ac6c9085d18ce367842e8c4b1b34217411b8c6a046a306c633023502ce31280b2800f183400346098c12001a301c603000d17fe2ff800699270c0c1634c91805e19fa15ac24905690ca6125832897c70d545f14c83827e320a63dc13718f509be126826e98bf04fc62f4c5d84a6317261ec1351879305e2f48c16985f09446174c2584a23092613c251184d09d61238274980f00b46034bfb849a2fea0aac13f02a9056609f815882af04fc0ab426b849a09aa133c24d04cd0b2612882c88587094416142c184a20b02295c1410a550cc6129833082b704fc0ad41a5828206920d4c14103510cce1298332851b093c14641ad828206b20d3c141034d06ae0a081aa82bb04fc0ae428f849e0a3a145c24f05150a1e12782868513093c14442c584a20b12163c251058d0cde1298336989b04fc6264c0f8282303a647c02f17ed323617884b0991703f4644c6bf0c5f1bf43174c878052096a642c65d0d5f1b14357465b8dfa196a641c17300ba0562640c49d0946112a63fc10b01c531f60a085770ae206b2049c093011e007212dc24504b531ee2f4841698f331bc26e4b0996120cf41ab835315e52c26584834b068e2bd2584cb0906be2ea219ac253066931de1a58baa98c304dc6304c75820615bc18d83ce98e715dc1034c71874e0e7c1c6886c98df130425f844a98db1afc37dc6fd0df531ae57c8bb1067e2eb2634cb15176a0d245ee4c678b9217342d843358a020cd2632c8dd04262322631c54504fa0e0a5c8caed17220d245c04335818a0cd2630c5e9082e306411d4c5f84a2122c225426f805a09ba31fc6630c7d317605d833698b706b400e814d0212082a62cc25301760cd262bc57704113156129833498a711bc628c043180b1b5430bc6b90c2d19266028648989f15dc1054c4d8916018c0ad4b9988a611ba567c4cd0992112a55ec5f708552aee150829b17312ad61d78a3095670e6c1ca839914752aae5558ab515660b3c5674ab595562aec1668ab495770b4c555cabd15760b645554c4b89e613dc1064bb385aa0b445d94c4988ae097233dc6b90cf518a635c8628988f16b4292462b8cc618aa622c08d0629310e2fd8428988312ec0418170987f12ec24a84d68473177411c4c3d8bca106261dcc290bd6174a61cc5fb18711956381865494a3125424b8a50987304ec2154c37811a029a61ac6130ce930ce01282589863093c0198097051d30be02d82c2985b1994615c70d0c9130a62b98571089501f624184d080f301e4005807c984f016c1624bc397862e946138b9a97872f0c16882cf15852f0e5e182dd1571309e16b82cf15592f9e04b8be6984b016c1634c2398462e9416d8ac298470b6416f8aac98432b045e982dd1745307e23f84ac983b04dc60b8c1b8832306633686c38d8a1b0a60bc137047930562b7810303dd304e2bf84bf0ba530462c085d2981f140406281a88e0b13c4225853b0a4d184e3828612981b02e45f24c0b8aee174a316c6a90e1a18b2604c58506ba144236ec1f9025119de33b86f90db9181e30386f30a21301e223843504df0bcc13740d5869602bc06a4c038a9203dc1c04bfb805a09aa37fc6310d8a1bfa071c57507c10376071800d01b92fd602c80748c7b09442458063058918e606c80170c6e029403a4637816e02d4094400180022fd45fd8c01049a007c137845d16c518162378005980618da000c083010a026c5fa8bfb000a000431e82cb05d22d5c23a82b30d16181431c814297cf133c18a463d803e01f22ddcb1f02c22cea134c24d04d116e62dc85c70b75070e0a081c317cd183e307863c8d0b1ae43424c058e1a1b82344c7030d1119fe126826e8c03180433f4c038e061b42600c2f516c52fde1268bf697ff005c0704bfd8d021a2a369c6050da51a06302868084db09341364bfb804a2d125fcc7050c712fde22f826e97eb008454d469181720382305c60b0d212fce11f822a97e3177c2a84bef8e0618da5f6c0bb01c12fae360861f8dd2187a259c0f101ea0072257c4b3086612ba079c0f301de0072295c1bd017206a2292c52b086a14925f4c3a1073e0e2443849cb842e272a5f3c0b909ee06a25f2c02b01c12f8e19d834d16152a3601180211519) (q (ReplayFast.packedGroup 6 0x2d92248c3c3065217cc2e94329878614f41dd432795b6007c006800b00122d9454d8327086611342188b2f036a369c37a84e30a1d0c9e218844d09c602bc21a8433049618ac0d781b7035206ac5a886870d4e1b5c193832906c20f1414682c716720a6c139846d14360ac4319849116b52ce659c8b5303e62c760b18b1c96a3073430781448c5718ac6d386f48c5710c422684e30866143e6c1850f0a9a18ac27180af064e0ca41b083c5051a0b1c1df8b6f16b22d4416b829b143537562bb85b29ba7183c319462b8d4e18ac06a4dd197f2180a6e7c51f0b6535362a48d4c9b9b178c11d8dbf0aa1372e2ae81c70a49311e0e3855d188d372605884ed0651371e22d85289b8b03ec0214dc388fe12c26e0c55d0a4d36fe33787009b7b07a42a6846e9b77065c32b86329b73178c6dbc5510e0219bc11e4db58bc608f26d9c0bb01b536c62198daf888214826d6c3c7065119f6307867c9b57004403b4da9801a005c03d4da78c5203526cbc4351b2d36960208c0508d9368e27a8c5482bb11040ae4da1804a096c61a80409b3f10e42584d9d816217fa6cdc431087212b26ccc0eb178a1bfe37f80fc9b2f11042584d958882148a0f7c1ef08dd364e23c82b29b2331546c7c00d0cfd3636043811a9b171a043014d8981f6213a6c3c45d0cfd361602984790569360e2a783570a1d360622f826e9aff0bd433f4d7d89ea14826bdc0c50a0206b26bcc02d0cfd35de17a826a9aeb13dc0d34d738aba07a26b8c05902a935be22e82f104cd35b614d82749ad70dac62c4c85990a0da26b4c4bb09ad354e1cd8d52996b179c0998cb49acf19bc2e244ff865e0e1227dc4ff09f5359622f8bfa99cf021c6734d638a5e03ac1b44d1f826a021468f841a9ac309c41544d5f821a16041f04d5d8112022c00e4cff8bde33fa64acc950479310e09d8c429ab7151c0ec4d59827210aa6abc66f182d33f609a8cfc9aab04d420d4d5381d614bc1b34d518cc21b3a6a7c18f0a0a072a6a5c0bf00392a2625c84d694a32944544849914992ad61cd83a714cd2ace5598875109a0e5c4364ab395662ad453f4d419a8221a41ce884e9a93352c1d58d489a9b03dc1c24d4b9a9628d41d688489a970e4c1ca884e9a930ea41c88870978b14bc2a84b9d95561ae45ce82dd178902fe06180bf0251351e1fc83eb124121ee24b887a9a8b202c1fc87fa9a870eac1d08a2c9a830ea41cf88469a7f0fe41fa89129a7b04bc10f823884f70254261827a9a770fdc1d08c60999303b429b8cc90cd1342e0ac84c71a1531ae09b866518d534e62678097062d345e0768d169957084c0a48caa9a6f00bc06f4d3592b2275c54288750bce0524109856f020604bc698c1f11a6208ea699c1370292084c2b7810318d607c4698c6610ccd34be02c8641890205620b5c4bb042605240b586410c8e30ac3358171022a326a696c13718d534ae0a4821302d619043238c2b0cd605c42de823a9a5304cc62085e71856199411e4d21857e0434656820a9a1f15bc6874ce38d92338a5f5cbeb01411c2e2f281350e1533e667c80a0834b348408381a49a4f116c2914d21981e34840d34d258912056a2c7c5650b1d348e49283f911f9348627f83e09a3f0c2434ec69d0d8130560c88c149a3b02e40d24d1b81ee0e0a68cc3f71931343e0a48c411a1e07c268bc53703a10afe15f810b07c533ee25c861d0d3233ea689c2b91a25345608381289a27171c2e58d1187c6049418a4d0f8cc2192a64cc49519313436015807483df1b4c2174101820207ba5cac6d30ce92bae5ca8aeb06be2dfa685c48b0629328e2ba8ca29a1304341044d07886611042934cad82b205542458cac9a0b062c2574d038d5a1afa13dc27b062d2e965828bd706be0d2c5d28bc9005a301c13483b1066134062e784dc99ff10142144cdb97d6336a67ec08501411c2e25c80850e151aa635486bb0835192632484d699f70a5c1854cf98c3e183267bc6b30d35338e37084d68ca7117c29346238976020c35086990c46194c3708ce299eb12ec04186bb0d8230ac30f86e719c7310467180a099e717242e685b699e317741108ccc99df17bc2bb85b699db1a641844ceb8a82174a674c2b119cf12f418444fb89f6174a672c4bd02e1338e0b184d699c319b4361841a99bf15d420085b699bb020c25d870a97672ecc0504cdb8106028266cc5f70851335e240815699ab117c1364cd38bba334611d858f199f1bbc3334ccd826601b465a4ccb829207c2664c6ad06d1331e09b8c1a986730cc26b4cc5855e0c22661c02d04d133062f78405194132fe5f5841a87a315bc15883d0997b021c1854cbb8b020f9265cc53701da0da262dc4b918b532de042829b061532d611d8c95014132ce2bd810503460832658cc3f09ad32be31780fc995b04341f14cab820615bc0f84ca988ba099a653c4b90611329609280a699470ae41f14ca1827210a264fc2b917cd32662ec8c991879308e2b386f3097605243708c2b0cbe308c0b84c9d821a16041f14c998d7a1b0437786e71931326e2f3823a9933163c2e084d6992f05240b84c958c4219b2635c5e90475306e2f48c1b0475316e042830898a7016c03d4c498aea0f8a61fc66f0dd930ce604841a8c6318c43364c23822e07c2610c41918131b0c3754bb38d32187238ac2d116891c4e18182fd0572) (ReplayFast.packedGroup 6 0x10f621e84429e47120c162405580ae01540944f21805a01d278fcf0f1dbe1b7278ec03305153c6e24281589507017c0944a3394662a0c1c88a3e94670ea41c98a329e330e4c4314d438012004403d4a3b9a8629cc1d28a3a9e2f03dc77581d8805700ac03d801701b53c561d683a713fd3c4e2538e789e2300441454f0f890a055a786c6af0cd93c2e075852f0dff0e9c37f4f098b9e172c2d982f70b693c1e28b85029cf703a42988e7a9e0b05040ec4f038cc619b200ac01505153c0619585028d9f10ec22084d087a30f442b786ce9a1306746844e39840e38e41044eff8212056277ec5cf0ba2068477ccef903b1110e22184d09df70edc6ac4ef98246083277bc47b09553bd62428e168d9f1acc3674ef388f612b271dc4cb1c753bc62eb85070aa1333e667823a8dff033c28586fe9ddf00ac06d4eed87020df407a828a9dd70504129850108953ba60db8b709dcf06d45984ee589ea149a2c6c5070b193b8e20183e29dc307cc7624ebb87063aec1be4edf80ba056276ecc5507c9290e5218a2f0a16263a76dca1d075e293a67bc3d119ee33a276cc0cf10fd105609880e9082924e649c89530a1b143445249398a12141c49c4ed7844208e2761c6fb0dde14247614ed584aa0b8a37fc6ff0aa13b4e1d68ed18bc2106a645c3b11579105664584149d9f04ec67f4ecd85362b62765c0ed06cd3b2645180cf121d3b1e49283a112213b165b28adb036a2cba343cd6d0d0e0102761c58b0b7e1542760c68502853afe2ed83f7082d39f673e8a39075e2a1a75ec3b11a353aee07883368c2703a434e46038c26180a75cc3e307ba041c62a4eb7843a39ca75ac6311c853ace29783689d6317942094eaf88020f8a756c2a116893aae2e881d903fa04a2754c3ab075a2782753c27709a13a9606081289d47023402b805b1c8a3a041894ea1821a041419b4e9f866e0e025dec29b177939fe0608e7e9d3b386c0a14e9b817e0cda6e7c5cf0b96373a74cca8710f20e545414b55872e0e8c4314b2d85e609a256ccb5515b206d45964e9780ae01d274ac49513dd288e24a849714453a4e20185b09d233a0c43c8a7707422a1a747c83f14220e845014e8d821a0832745c143000b00142364e89876e07a2743ca0114e339cc5384e8592fe31844d84e839d0621cc1cf88669d070eb41d38a709d0300d41b9828c9cff07d40d54e7d87560eb451f4d419a86350273dc62f0cb61bec34e80fd036a154273cc5cf0b9610142d846cd8a6203a43664e778aba118273ac5e102620eb420d4df3801237ca734c02b1cd11a1631d868504e90c2616b83089ce704dc7364e7180ae01ea737c0cf01f915a62b482b49cdb17a46708d2c9cd730140204e6981b2399e00b80749ccb15741e14e63804a010461acc350ce131b6636841a9cc30bb46134e5f8cf6382a72ec0bd0351396e105810900f5396601282a10286386c0204e57815a065a6d3cda704b138e602f81588163092c0584d9987363662649c4831925111e2a084469a4316046904c238436308a53fcc7114fd36b609a8e3884bb0d146d64027804e09726a1c3ad1a8533a60438ce887a3040c1e84c1b826a306a27fc54109fd328e2018ca29c17114c7054c53805a0ba46294e5587a60b1a223c449088e12cc00e827f07050af615e80910625346e2a48d1a9ca713dc0df85268d3b14c40e8430b88321a741854e5189060b22727c4630515393601981289c972b7c0d88b309c930a6c1508b969c8f13ec0d54e45811a04a2721c12f01f93906099812f0f1d38ae1c98e2a9c7f202406789109c7b1fdc44980cf11a52fa610888a094ff2fa443a8be9071e29fa65bc4b90cda198c65b4e3b898e112a689c3ff0572344c214811d02420f8c2e783149c73020c5f58c3c983b17a460e4e37892a176426b4e35810a12e41854e33827617ec2134e3180b2056a717c5cb0b9e16c2716c5eb0ac138ae2f08bc49c530ccc21a8d8e9c4f071c11f85ab046135e622f8d789b5b02bc6d64e25837e06a2711c4f70a45376e6ed890c9c43116c2408e2087770aa41dd4e218b5612aa70fc1c901b938760de86909c372fbc3084e1988de00140a14e1780b20562343c6190d0d378670b8de11041385e1c983ad103d385622d85269aef11740168d769c2700b41364e118a9e28fa707c0fd0c6208ea058c0b109da36ea5ccc0170016036a5cacb9517311bf601086fc9c1b05ec0c64e0b854219c2704c1c501b9381e2d7823f038a08c2702c48102b5380e09b8e018bd237fe11e8c1918f50c962ff83250c69292e2c28a4a9bfb02e40d54dc9890212aa604cc0909ad35fe1e38dc8956b00b422e8d7e8cf30eb455a46078c0e19e26cfc4311b3d37ee1788c9188ba32426fcc23f045d37de031848b059137d627b81aa9be7004403a4df183e608b26f7c011059137b60f9822a9bd707640f4425d85b609726f4c5b7038e16c26f3c4f70a5137960438ce49bc702bc271870c9bc30e6c4d34ddf847e07a26eec47f0581376e48983ed121537662c0810d041533462ee856519a1375e1138c56981717b46054da7972a11b2652c11d1949360e220815a96b317cc2b08b518ba2137259cc3b71579214e24084b08deb1204256462b88fe0b12193c853075a291a132c48b058d098e016802f08be117413282630c560c9a353c1e5078518ae56d850f8696))) (q (ReplayFast.packedGroup 6 0x10a42008d590b9e16cc10782271616298c5fd8e4f1c9200ac76389d913b6277c24b8ba49d8f3b1c769c12f0ff13b1e11a8d418cca197c7b44b0b898e132c6128ea3062601ec740800d1e591e16585834715ed1db6739876d0f0928ee2e785d11e0d0e8e6a08a3b109a21941d188749d53179c11e4835906a20ea670ca03074220fa642cec7101131ee6708c1694d73c9450849bd844e3bfc4dc81411c7526e6113819d1dfd20d61cf8834907b20fc50a8a1102623aa432e4827907a1a5e34b87f68d3b04c432ec5e51865044e089818b02fe061c0f281dd08f61974660869d104e0e1c1558b9d106f29fc5018f151069209e46e88370bc23cd424784b5104d22a63978e3b11a120de66088d88d3b20dc34e883d907e3aa4508469d8d2e1a7241bc8dd091e1a7425a8f2702621784413cc3311b5197623d848f096a12b422e865d18e21abe46e869d1e4e04c42f08ed30d821b9c26b88da8d2f0eb41d789dc8cbb11ec2568a63011a147c24785cb096a04e46ac8429186e0e1c1f385af0802019c612802b0626072c138818f0d2e0ec432e883f137a281c07485370d5d197632e8827106e14c407686af990a345a32ec8a90a6203a4309865d0d5e0da446a469791ba1a5c34ec83d08d620ba34bc8db0bbe135c37286eb0cb61a5c30989b913763b544db44e184262312089cc7b09c2061c089869d02fe062c21e847b03ca3ddc63289251e320e1c1558b9d14fe21a6535839510d13c66739892498f731ec270818702263a9c0c5848f096a07947b0866b0dce35047b54e7d8bd2338263dc4e1030e044c753818b03ca3d8433686c31ee22492459c5e3047a19a433686fb0d86154463d8531116536de45a85e30a6236da638c2a9055a2e741de44e19cfa061c0898ea70d3a062c0bf847b03ba13841c382ab173a19e463886159e322192270c47b087a3ddc2f1823d0cca197c33686c30cd21bec31782910952160c0d7809b0b9e172c25a8615055a0aac17882f505ce118c5ce8ca509a20f8c7b285b5038a2a347bf84e118f53d9628285170aa22f1471d85310ea5185621e8f770bc608f4332865f0cda1b0c33486fb0c5e160c0d78f7d0b5e07147c08c7b0cbe0a442f1854d08f6026c2e784b5077a2e7415482f505ce329454683e309c322cc29885510d9211442708f6501d203f41ae80410a221b7c30a4f818a9a11ec2e783bd173a0aa417a82e7194a0f8c7bfc8c5123632ac4454f7d8bc615342e78f7d0a0a16a42a883bd0a6222d463d88b31efe32941f183e105ce3d1a7bfc2f505de0aa41b583dc916722bc1f488b29efb11ec2e785cb0b6a0bc41de8f7b973a0aa27bbc4a908f6173c2e582271dfe05040ce81bf089616d423182f1055139f62f1818702263a9c11e854d0316044c73e8f769ef301c403980f29eef19b4361818b0bc6061c0898ea7083622e277fcc731dfe315a7a5c5d10966094c094838108c6030c2688f4b00391db67b9876c9eeb047c09380a69ee711ac3c1469d831607940898187091e12d434e8f6f1ed93dc62f4841a9edf19ac3738f6b0bd2135c4944f6d9d4e3d827b5cf63150d3d8611e85e712511a76089817f031611ec2568a6308ba07947b08113031611ec256848f03ca062c34e8e7d9d06350451d846b10991a760c5869d041e39f27b4c8e7117a32ac441469d8a3e07942f181871d4e08f433586e70b9e172c2da83e7031612d434e8f678cda1b0c6b14843875a210a7b2c8030fea32ac3f74f6185523d0c1564e7d9ce622e26b1c5e3082e22e6474846b12451a7626b869c91570eb43fc469d9cfa201a089c18b02fe11ec2e58139198212b453181e50a3e02346ac8429070e0f9c2d78401186e309401588ab0626072c0ee83b104e2063c0898c6d1252179c11e86690cb622e468b89168227178c6b18113025e1fcc4008531190a1a726b1c23d0cd2196c6b187f3100203b434e4d638cb61ab43098d63116122ae0c581e5091e12d4033802b039607740c788ab1ec13d8e2f384d69ec331b449485e7047a19b433586970dce3d8a455c5e31ec208f4334865b1eca11ac3fc861311553d964038613116d3d8e26b890f11f63b544754f61825e1fe423588069ebf093c12682a69d4f3cd409788049c57173c0828ea5041931b60978808973f06b40e54b9d88c63a9a555c5e1072631b471546b995562e7435c82df05b62e7a7aecc6308953d6e13b83848433086446f4f59810a020c4a64dbf9b7e2f127abc12f0f393d5609b841a9ea73a9400e4f51818a0cda7a7c4010b613d3608e84289e9702542598285850a00da51dcd4114760ebc1d38a289d4b02f47524f49887e11142684e998bc608ea21ec24f087921ce29385b090df3a647a4886f10e53d261d6839b14f921be1c9886e9e8f0dac1544f4588c60a3a7a1c27707793d0627b81a8887b094421e8f3f811a0c4a79ec5e10bc6283a79dc08b006d3ce614d8bb89e6f0fac48e4f35826e04c43fb4b7f85422dfa5aac3a70736289a427c84710920e34427487190e20e641d783a514d521c65aa8869071621c2799c2a117413cc668d8ab29e5f118c1434d4b8272109a531c4311a95256e531808712b53cb60878e449db73b6c42a4ab39a922aca795c52f07a13ca6108821f119538fe71f88a49e4f283c792c46b13b9352e21984d08887115c73142538ba200dc1c282531a95) (q (ReplayFast.packedGroup 6 0x10f603f807300e2044c1298cc10136061c0bf818b0146029421e84428edb0c3403e44c782823d4a221c2cb03ca077434b840305e621c415683a30886131c36788c6898f1a5c17982ad0746100c2e785cb098e26f445985b3106a14143b68c6511621cba459c3a3041e06ec3b688b288872f3c79c84431741231e7278b0b00260cda3b6c76d0e5d22ce2638f4b1c76223451d425383ca094a454c5011ea11abe18682fc84a701fc0898cc10786094c7ba817f03160ef41b082910ba21abc13082a5070a026c6d98a8d0d0e2d3a357cc7109060bf2129c17f031601fc0898cc1078610f41de818700e2028c052807311520ef47a484b31dea1abc1294603815a180a357c3bd1e9212cc53186cf07860e1c231827f054a01f400e82f91c5634541f388b3041e1abc6b18c610cca197c7bf48b394c61b3c45948b1911e22c2459c5cf0b9616cc28281dd1676223c63286af116322cc6db48a980fe3304051817f0316131c13b831305d231c2438c51f08c115be2b788cc909f21c4427488f9d4e37fa41ac5cf0b9616cc6e785171c7501fe0f2807e8ddb052457246af91ba22a446c88bb1102178420981490d7630ac6f2456f842622f203fc18b02fe10f40c5818700fe354403f86af024a02242e7817f1e3622e4089869707ce15bc74d8b548d2f173c2e58de88adf1abc0c3807f1d4e049404485cf02fe3c6c45c818b096a0f9c2b785e7092e1bb426b456f907a331c491407f8d5e049409081270112022c04680a30d2e173c0bf8f1b1172062c53186cf1e4601fc0c381130b9635641d884291d5e0cc41f3856f118e236c2ef8bc88adf0e1c25a81dd111e083c2b788fb0bce08dc332865f106915be2b785e7046e19ac3738ec6911f173c2e584b50b661414458888f1193084c45f48b193be223e2b785e7046e19a433286fb185622c44478c97119122c62a88bc50a6222c22b7c56f1251277e5bc883c9173089c105469782fe062c5318f23030e044c25a8e4f1172285434b89df07863ce250ac3c30746099c55d88e9174a0f9c35c88e09173393c0bf818b14c61b3c79181870226173c2e585d11ab23abc13383bf1c920e147a88dd711722f0c4ec48b99c9e298c1338e491a8120d645f88f719562212357c8b90d5e071c41a485590aa293a41ac227041e062c0c384b51866236450a883519c128566ff8c8514292dfe2f28b7e990b37fc46d85e116fe233a619c5cb0b9e044c2d883e70316061c6b1866b0dce30cc6638c851d063bb442a4c33830e062c1f38d630cd61b9c6198b551ddb12d4763c4971ec53a3e0978ea88d5f22e40c581870d5e35466a88e019d1e20d678a88349aa337fc25a8d511422285650a8ec70cb9354646d85df119e12d46a88dff9e6a23626a8cb7f11b11abe2e785cb022616cc2db88b9081237fc1f381870d5e321470046af8d5e22e42e785cb022616cc2db84091bfe3bb46a8485590aa0e9c52346ed8dd61bb4361866f0832138464d4eed83163a0c0bf8f0f16f23a6e47c8e7d91e60e843fd4b79892e2b0e5618b8d02be2de26a8c8b90226061c2e585cf0b6e0f9c2d985051d4e35426ffc10d037e375a357c5cf0b96044c2d985b7117210241f385050d5e05fc0c38ef51b0237641568ea7070e37fc700cc6518c224926ffc3871aa12d5647c8b55117d35460ee8c1d1b6d30ce41e8c61124522e6357818b02fe044c2e581391ab20ec405384291a86100476a888d11712f2625a88a91176235c4678f2b11a9231e5018a0d1d8e281c18d8bc8917322e42d688c714c63d1413782a8918f131c6128313054a118471d81bb1475223605f833282d7125c0b5456f8bc624744468915118e15bc655852f1aa122e676a8d430b9e172c2d98dcf0a2e360471d8f45055120f610988c68d5f1abc51a83a311711a5e34b883c91731abc51a818b030e044c2e785cb096a22e44ef8f0718660f9c2db820f1ac639f44744c33896a277c4748ba59e0e38024efc83d13ba276441789df0bc204c45bfc49718652d561098c609173044c2e785cb1bd21abc51a818b02fe22e453183c304ce3cca45cc6af146a062c0c388b9096a3a6c41e48b98226061c0c586af146a3a9c1f384b51172099c6e7820f18c2358c7b38b5491731abc51a8113030e05fc0c583c31d4e131c1f388b90a3e145c2d689bd1c762dfc5d28c649173173c2e584b50b66083c6308d6311722d567b78a4f092e2a1a51ac139014d213e4278b55145a0e3c51a4b0b8ba2118c7768f2e8d5f062c0bf818702262c2c3578dfe9e0f04dc097884c9bff3c941d183c314c62fec77a8d431c9e39246ff89d913be125c5e74dff9c9e39242e785cb1bfe071c2db4dff9d4e0e8c1f385ad081237647838c650bc637fc4744f2594c62fec2e785cb0b6616c46a1820f07ce393c72488cd1e0f331c47446af96161abc28f85171c763b56007801900f52e962f1823d0cda1b0c20b8f728d5f062c0c381130b9e172c25a85b30b62083c5d2883d0d5e236c74d849713b12e961d18ea71ac619b436183e7174920f641e8ec793da125c50a4e9b88d6236a6b2c4090b61358e7538e991ed92e966308d6312492c2e0bf8ef5014a062c0c381130b9617446ac8429077e10046a18ba50b5a147c28b8d651d362c2c7278e49070a048c62788cd1a8323ac2f38ed31a8208f2585c4c7137a2c2a5d2cd430b96) (ReplayFast.packedGroup 6 0x2b4a59ac1b1036e2cd21edc5d307b63e527dac5a30b2e174a7d9cfb3075e0ea44104fb393160eb440c4bd197422f441af8b009f630fac1fa890a95af2b5c5a640878262021a23dc47b08fa174a043c087097a0c2a7d7c27d16ab15245aa4fad89ea14a2764cec9100d3eae5bd82db15513e267c48ade9b2b10cc6ca4fa99f1a03146014fa78806038a7d2c4f5066d3756229844f16952bb6289851908952bae5758ae79baa2b9c1a98aec9bab0d541ab8b8097c3023c0308128962f17c46ea4b1195f20d3c57b4acd959a2c441a98b16959b0d541af8be0958f2b2c563834715993e8e0ac8155091208227d0c28f08720b227cfc53d07010236046808905890cbe127827d01e20cba0cbc4e5032d0cbe1c0832f0895369e2298da69f3b17bc202842284c709a413182669f3717d41d98d589da304d47684b9585422e547054f9984ee3d7a7cbcc0508dd122e031848b02b13e5674183369f270f4c19b4f9180ea2a5a794c433088214a210ccf29043222ea013c359004d331633686630972021466280850cda19ac31086e701422a24033848f05fd3e3e27d81ac9f1b03dc2a481d886f70dec1474ea38272016c62285cb09963a8c6ac4f8b8082386c0a24f899f120d741a88b709f132dd41ab8b6c9f0f114c1508da09507055402e8a829f0b0eac20d4f838bca33d46a04f7f9efe2b127c0c8a91a991c5638a8b569eff2e9c16e8bd69efb11fc1634f77888a10dc2584c9785f6325c1814bbf85ba2d8a565c33b06a62b2a55fcbcf177e0b5c55f4f73892e126453c4ec3827e05ea549ca93169537466e881428f2f04bc09987968bff01242ff4db38bba12546d980d28473177411c86691d86199a60ccd4118323aa27b8c08319f13dbe29e837c8d571acc3554f6d899a174a7b5c4a709b93d9e2f784010845042e20080e2820f042c0834ccf9ece13722c5cccf0b153da62bc825107c53d9e2f985ed0a4132ee1e183bd04ee32ea7b2c139084932ee65d83169ec704342c082089ea3117c1334f4d89960a0c18b425184a2116c7a84107820e0072684cd09089532ee093838494ff043465d457d8bde10047a68a7e8af315e42be844a9ec3130c18a4f5f811a0c5a7aec02f04d93d5e2fa84229ea711f423f83dc9ea311fc2254f4b89b2174a79ec5ef1ab13cd62f784229e5b06bc06e4f2b8be61372793c5f31e4b14f42b04f178026036a78ac02f0d2101de02d80769e0f0ec461c4efb80263152776c2f500f13b1e126825f1eb93ace2fb84229d6317dc3844eaf88ea0ad2753c02100811c3e261870f0c813a6e28985191c7514fe29f85d284cb018c1324d25801e006403b4ad9852e2b62595c1fb1a492b5e56b81b51655290e27d81a6945b290c28689870a1228b2286c5070a193a0e27e84f90ba537fe2a085d309fa0e125a3c343168d37a627984f10ba536fe2f18dbf0479373e2bb820c98f717a409b8c7a9b6f14ec29c844a9b6717042c54daf890238c26c9c0eb0a5e178c11e86690c5e1ab437d8e431aa60d2c2a84d6381d60e6c7594d55876209dc1554c71831a025c2678c708c6318c47544d518aea15c42e683b51c5a146475d827d185135062f28d549a6317ac2d84d1584ee34e2684c019058d33862898e2c997b14f41c14cb18bea0edc2114c9788fe0b2264ac4650ba521ce219844110e5321617f82fb18ff117413648738ae621ca638cbe7189a05ea61fc033051130ce099823a984304cc2f38cb70475302664a80a09793116c6d784aa939713d4198496d887e0874109896c887f272c4bb4015887e00524c7cbc912e208844c74bc9843a088c4f14bc5897228525dbc4b901a519860428cb48c9710c421c84aa83e3121c160411588fa12aa088c2130292179c25d811102e2045408b8d308223192c61586610cca07c40888c9a81af379467386630ca1034e2f38cb1046d000e06b800301a52e961f488d6917315dc45c4b97825a3d5a5bcc5df1e7929fe2ba8eae94e716046844a53897a32f2434c5f51df513fe07884fe864b092c19246798cf2294a20bc5e1082d19de24d867704ad19e652683ad10ad185653f861510d229ca30ac6790c292a5e4388b6295272a5c0b18b1a94432a4c5104b5b89060b02549c16502c22a4a510ca2115292d5678b8c02853b0a7414b8b9696672e8416d8abe964f1be4584835506762c32585cc4d05f52b761668ab88d2f2b7434b8ae295bb0d1c1af8adc8887110c5b74ae585362eda551c5df1b31293e09c8c36947717946048eb0939303a407589c89463179461084d6937326e47544a2182c6059458c44e189c2236250ac9b91935277e5318ef2937b146c1e149b9987e3d8a463c0531b2522ce63f862a91631174779484d85e616c2421c5cf0b9609bc2d846af96c60b3c5ab469786922daa288c4e30a21180e5a38ad706962d3221eca31071e2132153c51f0a2e31ba129ccc31c91044e4218a2080ff0a845bd407d82261a5c03f811304a610f40bf818b0d5e01f412f86031ebe0aac23182a710e32a6c41ac163163d180e03f811304a610f40bf818b0d5e01f4172825f01363d7c14882ab08c60a9c5518b2702be180c0e28b408c070084024815f16b62b845a08249037601043018b32854f04fc24281571372112a03ec2a700fa0bf2357c07f03ca33041d1825316bd110e54f8163164501f623186af00f9)))) (q (q (ReplayFast.packedGroup 6 0x1bbc39f81910b1d040e38c8717040a05bc2698f4901b2083c224801b0a1208942f887410e761cb408181490e7e035c2ba8401055e174c71983dd06da3152284c719040a134c39342058e321c5c04185230e8a142406c820f003204fc00782050e821cbc39685e9198e33347ee86cd0e6e1d242538f908a4714243a0874503121cec06c820f0e3205246f28c2b18d61cba284c7450a12006409f800f00ea148c54b45658d4219bc11a45238032003c03a85f701b20504222813f0b32129c2d782c50852310c2be811d041a1cdc38b80d9041e1c6409f806d154e05243ac87570b7a1d72284c7170f16036400c800f031201d41178fdd0e5e1cec09f887101b2083c38c81330e7e15943a4852319a219b41e585088acb1c6425e80d9041e1d242ee85230aca1994364864d03ba1caa3c5c1890f15340601a8e4c99db171c68045bd810a04cc0368ccd056202842de8ced0c391d8625c87609aaf355c3634b29968606d45944e6f812a0072736c5ad09ea39867508c5686fb0df468d8541035138ee01b801c9bc315d42d94dc59abe398453f4db7819e35761c780eb1d6a08d26a8c071014d2fb60178bec8d0b1a140a24c9580463712576c46319291aae3558fd0849b09345764d33849a3da2684c24d1a1115e61268578820f09340834d0f849a3542673c24d1b6d33861268e9a898f093426342a7849a0a9a66fc24d1ef132061268e3a98eb09346ae4acf849a2b3a637c24d190130ee1268c6e8e0709343814c29849a30ea382c24d0e0930661268c2881e7093407944b3849a12ca00ec24d0039112e126844a978b0e847374bab9bc222923b1c0ad09ca36ea3adc7630eb52c861de82aa963304cc11e4835869e2eaa3cbc1311f0904de09b8c188ed305d43b4478b846203620cfc105033d1e0e2f48f5486f711941bd47798aea3b8a013c459004d1dd609b87968ee30bdc03c45398a7233823b5c0591655024e126816f0e32024a3b4c4851e3d1a1e14d86868ecb112400d8c550df21daa3b1c7190eea1d8c69987768207040c6874761892e2852390c33716411c761d68e7518f21afa06cc141027e0364639872d0e421c740a487188e43050409f80d918e61c840a0813f01b231cc0f18fe70e5d1d562f78cde8ea310a408f81d88e4f05bc0c6471d827e2c62324c4bb0bca192462040d981b22cea366c73f07da1d0206cc74901b20884397464d8cda020c09981cf0235148e2ee8c330e2d14263318ce683230fc439e40d9830e078c39481e303ce10dc22485230282006c007819101b22b4a0c8c19103c6079c21b84490a462d0c2848746840b06243a241918e3a077c3aa81890f161c8c09681e70f1a1c64041820503221d82102c5df0e3212ec0a0813f040e08142b180ff0d99064639181e70f1a1c640a48c410c9a196c309819103c61d42390c729042e1cb238cc7270e3205fc38b47198e321c9c0be872e8e331c6439387690e4231d409a85e90ec91c8610987270e321c843b4c1810e891c862f4813518ea1c843b2ccc71a5a39b41c3873b0cda198c1f3866118422f146628e3505be09c415587688e4331d410787790eb204fc390870b02c22c7a390c13f02be2c7a38cc7210e4e31d43b881810f0605f40bf87650e3220d410782130ef21d7a41ac133097204fc330883514293fd66e7822a9ed717b47b54ab985a60b7c55c4ff3897226e27f6c7410e7e0fa439e47218e4e05fc3904fe98e8a12543a4473582661cd27f3c2130e593b0e0998ea88f133e341df47218e4e3fa40c08019001e3fb40be80750e4206043bfc437088a12ac7f34779828204fc1028207024a173c7614721801e006403a8c750892006c222840519fe3e747df812b023a04841c383b11d86315425a810b05920bfc24787790e421cba3bcc77913721d8a390c9b90e421e246c9877e9fe30ffc1644fed98ea00547f68fef9c921cca7f6c00f086e09b27f5c13317893fa6393817f0e4e34940c08fe898eb025c2678ec28d571aac63a4fe9888a10dc2568fe69eef3ddc54b4fe7827e2a5a7f2c56719a53f8e2ba85b49fbb04347ee4fe1828204fc1138c72899313240bd441b82620e8420d4fdf819e225a0cfc19f041931e629880e90c5e196c37d80fd0c2615440648d4e964f082410285f38912385a2acc24d0be631e22a9c5530ab2174a589c5d10b961582584c53b08cd1be658486f9164e2c4a55dc98b183a25c214ec29d15752eae1a9833d17550ce61a7834d06722eb27eec141027e16041064fdb87ca0f7c2ba840e996f226c10f891297bf390411a4735996e3aa2318c12f0c62390a126cbdf049a1cd27e8c5371fa13f662e785b4986b009461a4fd78a6215427eac5cd0b693f4e0428cf087a3177c25c83d099b704d4768806d19b53f4618d8eca9913123c669436985360da220bcc89082d3e0e09a8f829f9f0cfc5d54fcd86722bca558cac71561095e30382569f97001c34982b6986b30d40214b1396260d245ed424f8b9a16ca126c24f049a0aa25bfc4bb16fd3f261f58cf6964f0e1c5934fc7826a02825f5c13517d61062518c4bb14613f1609a8a309f8712e432e4fc182ca33f27dfc3b71f392f7e127824d1c912f665ec8baf068e2f7a7dec4c306213eee0be81589f7306040ac4fb79bea1c1c06080e289fb13f41984b35876a3c9a571c45b09592b4e59a8ae30366) (q (ReplayFast.packedGroup 6 0x75c7bb81f91f09075e0ab8a830912075a135c15702aa10cc1355015943a331c4ec46eb9eee2bb478881f90dd5404e0ac90118866099a807c43902b1232e109822111953c460ab815508723c42542cde909f6072a530c21d0446237a4ebc49d0946306479244b18b3211f42584959950a29844eb8cf712b140364ec8c7b1439402e0178c7ea01307cc0d384411c61401e1d689a0829f053c0f98ff98a86076227fc2311ff208ba223c447065e13fa76cced90fdd40166f485268aff08342bd857e962b351c58a5003874a2682135c00b04d5400602c807a9fff06ec0e280c69d37174c609cc131d353ff62bd820c9fcf17347f346dd8dba2a0a7fdcce70ac13fe60dd820c9fef11ec2554f7789123dda7f3c48d0a853a362c08e8c9fc303dc0944fdd9946120476f81289f67116c6ca84aa9f5b015403d4f91895212842a14445888a10dc2554ccd802233327c2c12903af075c2e94f799a020a3a7bbc1fb02ad25d67418c54810f25d44988087102d3da61b883bc9eab37a42938f4b8862152a058c44f01613d2675b88da9b1b166c6c64f319d720cc2794c49d0bda128c2cc8f258a86174a78fc4310dd53c0668082889dcf0aa415683b51e893b8e1c38f308323303c0c84ecb86b61caa75ac72b06be31a2757c47d1d3715ec2254e9399d615142254e4d95be3b9c5b84e1b84fa119a021ce1b00851e4e0988792996732cc106857f8afe112a707ccb3041a16041984ce5887233926dec5791e0136ae74180bf817e31526c6c5a70ba521ee24c887a9ad334e46fb4d5783f208ba6a3c35506ae0d445da4d2595da0a2a2a1c5470a86112a67ec57919f7041c1f14cf9890e174a672c4410a95210e126884299c715542ad85d299bb152c2e94ccd802e03e2665c5af0461328e0fc805f1c0932262cc85a50ba5321e0f48c6b8aae157c2e94c41896215c42254c3380da1e7a5c1c29b1705308e2338c1897ff11ec7da84b097fb0aa41b982ac96a70db42a54b298a963ed2586c57716192c9e02c8b2702a92b5656a879c963b11ec2254b0f86de3f6c20442cd859a2dea586c51b15f317ac2d94af7919a08844774407981630442034af391a608844894ad584421ec2166cb8b059a2e12553cce718512a662ce8de8944f0dcc1444a23814a028c0944a1f88be3eb24a9c7a50f1e033c3cd48f7824a049c0634849983216c2423cfb31149205608383e0902315e41ee40bd817a03e22c4c5890b0e2f5a3c5c4fb03511e1624382c88407080c0ad477f96c62d842c48b3a89c715e41f1425d89c609723aeca99163a2d4a3acc3ed11cd0426084810500391d5e03082c6814f31d405347539aae39d23a4cdd911511d1e5948ad48e8307cc38344278bde10142134093812605ea39dc45108dd1cb622c8c868e571cac3968b0d06b22bca396c34106862be2395c78516291ca62bb82250b691c9e5118a1f09322902390c2c50586121c1f0471788b6371c79484f109e61424255458d8bae1632379cbe71a151bae680828a8d3f351c34f46e38bea0ecc79245338902055c1b3c48b19390c8e191853306cd10f621e838987120e8442446e19452289c1ca88468d9b10ec29346b7802e056a35ac00b17fd0d9609783648d431b0430f8fc68d3f23fc1f688f68d1723dc1f488f28ca3110421a84ac8c9b140c2254649801236aa311c90d11f20fbc48d461d866e13d42b885b48c0f322426e45bd8bde15dc576458f84d2099c00484310515148e0428ce48a3b100465045158a6e3b2a284c4db1e95106624f84a508950ff625084a919cd0f2e28e851508950dfe1bf8811075a254a1bfc39f074220521bec3a707422982104c45906b20b642c286070d3d08160d681a9037637620c8c37d01e20dfa072c10d0b023764104848b181e29fa007c717040a1ca438c808301ca0364107800f04523f84397872d0292064461986651856197c0b88cab0b821cfc66580ff1946333439b41918bc607943a3400f8e921c5c007820503c61ca2007c58301b2003c0c8822f1fba1b320c8c00f01b2083c3978cc70e81003e1e580e50032003c03a8d130e5e1cfc09980d9041e0ff40c88cd087fb04fc43843cb8b0604fc6928f76852f0a347244205835e036414b8189046208ac2f68445003203947ee813f0282373c09287090986129c10243c98aea3a4a1e2cbef0da605140e68dbc86cb03ac70743639f1a07a214ccb0f17c62bda14bc71902de036413ac23f0319081616383148207038c16440e58e320814081871701ca073e09a85e50c45039610287170e76316c71a8275078a040c38b8135040a179438c8449003604fc7c18cf508320f241e583c7052e03940b1872081cb0e1c13887190976050426b8ce30dd614b41b18d8d01ca073c0ec83830ea50a5e09a87190106179425d8cfd19f2187467d83650d92073c34242758e2e0814284873b1c6a316c08181350e32179413a86510dd631046b4844f05323614347868b1f0633d435b86d3052e10641fe839f08dd0a6616982d71b5909d638c873b026a020c31080a10bca1b0c20c8d4118b638d402582d5053209d41c483fd0d6a1a247578d850c9109d629186e1185631046c28bfd04e9148e6b48eaf17fa35b2284c717020604d410285e50e32125466e80670b06134c3bf4103820608143a485d901b2083c38c8c23092a1bcc39686e31fba) (ReplayFast.packedGroup 6 0x414c19b46b796762d940db8ada8407017c10141ff891207fc35b8f8e9fa715e41f24edd93b6286c3e88a2f1fa62892464c8c9119d29ce6ec8a730c7a04347b1819b1db9399e0068e66a16b3b7c36e50b39d1a122c53f50b1955242be61988e0859f0b3c3fb50ad876e0ab2855c371212542562b18cd2a09f10148274f438a76425269dc2211a75340e65c8d031d7d0b3e110880a812b03d404a428596f62e141678b8c812b02541424a83950638c2315cf430c5542a654c859115da364a853c5770455429663d88ce96d3119c74d4855826a1e3a1a4cb6906922b82193c32710aa0e841cf8858906327b44f483ad10613146628846c8dc33a0c198443d887a1b82851c8a5073e0e9c4104637813218da850c8f300da1e9284fc383109d42762f785af0845426e1cd8908a1333a940d44f559eaa174a84bcc551abd00de13f803682a305440bd4e5f8286396431d806d1cbd28762678a1ca12b14f41464b2396462dba50ec09702f5044e0898a1ca127174c576854a9e2f002478b485b8242132242bc857092a216a848c49510f902de7778b99016e02d45118d0c9d2b3a544f5508f9d4a06b21c5c38b10c9423625c8a568c73028c31c4bb39c6a02145d94dc7a0ba371a845c0591e3705d478d4b239646058459e4c61843a3182844c3910756207a843c4bb0cb9420675281aa9f9f0e8c4fb4fcd99020c4265bc40d021a086a5f1cea9047a2de4543492187ee248257accb711a52ab65568a2885332f8c14c83511f990a665f18fcf05310d361a68af487b30c0c17e83d90f094176220905c955b380c4ed49f796de420454f458b8a0e162a34bc6970c050b4616882db85b62ab21a7c351069e2c1a4e7c9f7128e283467b89cea10b1254502508386ae2f2a5b3cb6715be0d2c5b84cbd876a32f2840c165167941fe5b18a9b02ca2cea7c2cb5705ae2d8a561cf85165d28865108ac29a1307ec1164483897612e444342c18906342413c82c095a7074c0fa8128955f0cf4557474795a61d1a83ec59d0b223c927a2c4cf1e892b761328be685b70b6c56e507b94da0fb45324107820e0f92659c105196541e62bc83e09fcf17447f34f819f020ef241ec83d11b541de7f284ae98d32d4460c482b88321304233472b98d21cac1ae882aa0eb116c23d8591095526a64d88823072a26a2160c48305813e4e4c58c7b12e1395672a84411f2541ce64e8706a0e33a947a04cf9858e120e2418cf8a0df1e14728853e973726847018976955b2ab416a8b9aa0db06cc597469d8a722b3c34e4c299852322406c506b8912121467150698b523eca830d0610915419e2f585b4a0cb234c3ff890f1f9222220aec1fd02ba06b2831c2bb051d418669c863ca0b31224595905902b5417e1fb88eea0ab173c03e84fe8ac317342e3856099cb33942e94ac195820c0a5edc34117b51a762f590548ab712ec34e43cb8ab60f2a82ec435095540d612882fa9fe3320418b4fe588b616747ebc47b09593f2e03e8c88978b04c45e24fc9825e2fa25d7c12f175d3ebe10e90349d97178c7eb4d5181123542596c02d1659389627b8e248e5317c4394451d8bde147220ccecb08310dee01a837a9d97062c0074db387a60b9421982c7002e10d419b4d93894612740c5800f0895351e1248fca97d312ec4dc4bc1844236ca5d7c38d1b252eb67d78d1a962b30ec2334b1187f6249a41ccd3f12190d361a6883895eb2bd46a38b1095eb2ebc5d8835d15e92b067f882fc90730d4c58a439d971e2dec1af8ae887130e741c44833942627a41fd89fe85a32f0456082d1174520ae1a28ecb175914062808ea10e0d203e41c882b1076203c7e48832918b23645f488c4842b25f441089b312de04bc10a8cd29c9721dc41d8fe510592f367258b3c8b1717742c54ad995b23932599cb331799416e2dc8de1081141660ff81ca9d6b3a0c4084c7789660e024f7c3f713dd0cbe00d832e98d331a475a8c770e5534fe69f88f307ee23fa82bc3f907ea2812637c4a30bda31bc60c8cea9d2730ec2e942399d26174a10fc21f047141566738ffb0b22174a829c4f503954146786823ca09f17b47b584a7209b173c2db4607896a181a825cb8d15520b745bd4b7d86be0d2c5be50498bc608da823c02d05e639c27facff5046141160848a2296b3357c19a8e8c8ab32d6428c8558a08713743848e50a07f329481f82fea08300b47d6503f891608326e1c2e71b8536de0978db6a07b173427f4cfd88a23692592c27d04fe33f21efc10707bd2a86550815f164940ee5d288d2a07329844498221114d40de19a86f8879715541e5503584262242819c20b020a1e2c103503188b6148276ec5811db940be079801d025203040ec502d967a2a7c0af8b22a057116c8115029802e18aa1e5c47b07953de66528c371ef1409e31b80da9f63279c7398a468d173ec434550258e1e1904008828ea04737a42905021877a0ab22a2c54508cd386e2258b518a8a386a38ac7151535095e22982568eb323a43ac88ee92430fa44904005800a0512524c5c916a10c9e1938a48833308bc118819904190426084822ea03f01cc00e501d8816406e118822f03763a3233bc45706b2161433b501996be03ec56d48cb9676086e46588bb0436237a80bc9951c0625ca7c2c4e516c92a0e24485d2944f05546668a8283f33404513812883af))) (q (q (ReplayFast.packedGroup 6 0x3942d184a917d217c42da8c1916a20ef22d1c9970b460ef482e89970d43077c0be82410e8e303c0d481a72132005c00980c101e2190404c820b0b9a3d6a072c0e5132e168e247838702fa1a82072c3bd02f2265c00780e5094212a42d18597047235360be8f7a81cb417420581df02fa1d1c07281a6997712845f485f113d51a8645088a30d4221fa4cbc9970d6e22941de909b1e8e1caa4cbc38707ce0ef435b8b9b05520dac34b4703843a2362315cd4d077905e63818c91055a05e40f1862b0762366c2578fe10e062e647be8f1719221c445f3818c8c5705e40f1888f00f21c0c6488387095e194424782a91ad63f5c5f48fd50c560b4465d899718f623e2315cc910c560aa27ebc6511ad601e42048b990c5629fc702815e8c572e643154add89023bfc66b47039fc60ab40bc81dd1b36194425787030bde0ec42a58add08ba3f5a851c1ff0ba52b76328817903ba366c38183b10a9612bc7f085ef03c606340e582a900f224bc147801318fa174c506c17502bd24be56e8a1c8e0705e4381845d0dea3bcc0f181dd095e19440c6817b024a22e45064703925e05e40e581e303ba1944257818d02e60aa403c813d00623a940d68c7d0e0607f468050878b46165c8558fb49f77431c0c646a18976215432e417981ba12bc0bc86510d4204ec0ef817d1dbf24bc76cc48119ae3b7c84c8efe925f01e40af46a19f7605e424781df114a05f444d88a10a22215487586a1125e0fd48518415210e3b6242ac13110a943be0d481a70182313a86fc8a1075a1fc2851c7bd19b624fa7ddc1790ca212bc3a381df0352069c00b80c1189e12047dd417982f23f8e22e8079061f1bd40af41798ca212bc35b817911360c3c0f44eab9f5e224a187cfe11d560c3a7f0c5ef08023f8a187c8a5061e3e341984eab8bde3aac39585b50aea22a2755c401114a22a4187c6f9076222720bcc1e9114a426c09e8651095e05e47ea872b031a0c3c7c681d9024e02fa187cb6b066a14040b98fe082f3229484d90a3111e04f403c8651091e05e449e8f8d21de434405f8173205905e609e84af0ca207540e984090b463ed486f817916d637640d59081002e03047ed830f058905e60bc8eab210105e60bc8ede82ef05dc0c646ab92de26b44d386ab12c543be86786f893cb10e42a5499385a2264c4c8499793ca27a2288d0a3132e20720afca9b163e057c59d4347868e144286acd15077924f649e893121aa25f285bc5c9216d43b609a87b4a1d7208c843880ca1d322e40d650e788ba0ab24b2ceaf041524be497908712c93ba678b828e967b2cf47748ade973f0d145744b8593fa2bd6452889d15e927f65c58b8f170a2e1c1a183c713f90c4e18883130b9641ca506c67f001a00bc5cf4a07941a0c6c50350e584f2132c1884eb588763ad286fc1d508f53b6e44b83eb113d2f2e18a831309960a325e3cbcb06ba0d0c57f450f95b6143c5ae497b97962f1c1a58b0292d325a44bd895f0d5625e244ec89d0fe22ebc4494bcb960e2f2c1a28bd4969b07a46018ab28f131e240f4485988a611445a641f783aa07dc2e9481f903e22921d4cedb07520eac42c4f81a1be228a584cb0918513c067488f811c0139167228f00a1c717bc65050e1919e1fec47d8fc91109437e43f88931f921fc286ec2a115e1432e8438880a18b229428690c4a0e70484214506da0da1ffa803ceaf21960684106403380ba00cc04c4f818eea26e26a6cd4d20e63e0238ec1310e39265e80388a48d43265c45044138d42104a4f5c9eb0471265e4cb90871269135e2ef84d6a1b717842a843ef91c223941f788e69ffb04747fe4e999c823a6286cc1bd1ec52bae06e8aeaa1af17d47fd50d5a10e25fa311c68b0c45434e82b88ce978b0fac473462d92ee39cc4d040ed81da32e43168bc4a1a30784867c363077936567c38b8094df365452acff903d127f652a87db13fa3fac53750cd9ce6276a865c12303ea0762799c2a31e6508060e981d50402174a0d8c1b115b539be18682a8939f120c32e480f983a273c1d6880e8123024473748bd842222f27ecc2a1174d37f635b8dfd16e12fa62e58fd8927b31ec4d88be912793f562e48fd4916722cc6ee428385061512814c33118aa40a475c50c9a16e0e02863cc3102f52dc65b88b3aa0a33e345b58c029347229440e89a3133a25dc5cb85df20a2358a862c98113562ebc41250c380ca12ca301c2a10c05426e40e89770ea6268240fc38d074e207a4c9c993174531a660c85b497bb25f449e88211f9226c2100c129040242025edc90f11a61e947f5890081e703cc0ec4bd986d61b825dac1a70e8d13f62ba84fc97630fc44734ba991be24b44058919975e24624f5c5cf18d10d065d1834113d50cee7868d6286730ce419d49eb968e2d324cfc9a507da267a19cc33913d60d645d449eb86722f6c5d849af87d20fdc4d74993a136264c1f48994906b25dc60e89a086772f6441a8bb506762f724f2c9eb1f8627925d1cbc717aa0d1c5d149ef87ea27ba860c92707e2246a85fcca501c542f62bb8a42a1773a943c550b9837a1d24395509b87ea0fbc4d64b6b91523764383434186b20d045b546cf86621b3c370506da13624425b8d06d16c92cc659e81b396e206cc59850b78b9a174411c475788fe1d5a5d4c34317511d263a48d7aa0a72bb42254f8f9152) (ReplayFast.packedGroup 6 0x408413e90cf09f610623e0c967197226aa3dac22d09f61d1a10cc22d176908560c0800f09b2136c01584a5055a0aa41de837104fa3a6c66b8419031208540e280b702bd08561178a8480570aa413882ad070e136c26c81810312123c6cf8d97005607840f290ad076a1574812821507ce0fd410c8995082735ac1a0421984323adc20342199066415c4f789e6842b15742ab838708261dd47018215080e25cc701822d034e08643a382351c96032433489c9195d101e4328a6714ea270c6648d3c842b2e6c10a840716b20cc41a044138aae15741c387b508261f044b9c40716b20cc45d147c1845a37f2209c7c113fe2514502841313cd1ed64c0897d12e61ed449884138bb601b4041841290d729ec4358d6314d926563958c0f06621d1c5ac822c8057365c0158d2710b2062414881e9039a134c002402b9b2e0ab41c382a909b613640c0818903ba40c44ca8d6b038a00ac1d883711622291c1a084db09b201e458b4a47961e2c0c03c822118f63eac5234b119b2e40c45888079162e2e8c4f7c9ef10652c5e2038cd702bd00ae6cf90250056057a581c48f0f2a2c3c2848221212926566cb903103ba0ab41c382a903020624581827707620dac1b88b17132a1cac5888c7b0fba29d47ac8cf1148d26561078d972062123c1f38697162214243ba8e030ac6265258bcd972062136c26c81cb081e1cac23d90a3162e309c5888b0f04420b347d84b1196221f1a58bc83910212c464ff8a03128a336c4f34b039b3e40946cb848f16062c44107901b06621cac85088d317be199c321816c962301e40e590b915e6428454a4b039b3e409403c8b02961f1e5453d87df10d6271c2f18c790cd22c623cac12f02661e52581c15f1593406c2064793826a1e4a4f5c22119a51f063e087c693af27ac1de49af88f6414a3ddc7b51c061eea1accb6516c20d641ae8af0935b08fc0bc49a18c4620423ecca850a962c723e0c7dd0f821f644ccccc9182d26566698a749323399c777496f88fa42ac23d491b9d06424a2a3c5471ed90e564d583951365159e72087f6842b08544d9856712dd1a7e1268ce71ed90fce76d88a087c30fc43d443dd9ce6434a162d0ed12f909ee34f88f9124e0fcc48d406187c220541ee806104f60b1241cc8391a7e2c4447c43fb9a4624b21fcc973198e26521fac3f5134226cc1fd899487eb0fd44c883f713310fd61fa83f91349267e5ea8357160517662ef85d9125923de0bd88f70125216e79b892287d723641f588d68ea3312431146378ea24342265cb990c6e036a1bec37d135e26cc1f889ac869b0e1c1a64299870e0a620aec05f02b9006e00d8cb285070cd442d415189960a0a047c08f02a124861128b16908710ec4214861869a2f42223c435088d217e0918b0e8ec717b44eb414f827e053a0dac1b50ec519de22d8d3285b30b6433b485b8186383a394d05d022a17f466e46a19bb6248486040d3a11a034a2c3c4b70c690df64cf89a0833b3c6c85141798b0e03940bc819d08ba0b9c35081e3031a216c0c68be7091e2d7c7008e911e0212e442e837d10c20e7c42f46a182f2067417a845d0b0e03940078ac9187205f439480dd205a18542888cbb20ba1a82394ccd70e523722564c179033a11742c380e5031a07a4564885b9f3a10942558dc910b52b260bc845d05ea03940af8481175a295e30a8b5e90bb217452b875314b52a8664e8575057e3812530c9f114023f0c4ff458782f20bc40cec2ad01cb03940078179095206742f784050b6a30647ea8cff0aee2fa47f081211886161c15284668b0f0634154827902f637dc6d782fa81cb03940ce81e3076205e40c6864b20ba29846e4825f03ba152c5508b6116ca2cec2c38ba912252a860ba83b105d610745f390a305523ba40e54a6182f203940ce83b103c60634325815f05ea0bbc6f98a6095230bdc0af419d9eb60672408caa1167d193609181272185067654881790c9a03940ee83bd04ee09f41b58e671dde0bdc17a872b03960bbc247800f159220444fe8af30942112c469819d15a3084c4614ac985de0bdc2478433086a12a40d68af31b8a27f2548c1790c9a0bd4154464d8c9a0ef41b08179052206340b78b85054a308a1a5ca9115a20d2c5644b85877a345409e82fb05522ff41b58be1192e357c626815e941b1d242408eea8c9b05e417883bd01ca003c50681cb17320aa413e836b06e22e1425084a90b2e19325c2c40b02be3d8c7024a0d82f20ef4072818d05e207741548371170a28347da4b85831a17f45c24f5b83c603925ddcec11775308e7608b4e970b057c315c175214503960bc80e5076218ac62183ff05e2101406e905d06622bd635b88558d2e226a315c0e5076205e4007862b08ba0bc415282e706263a2442a84a117d23f542f78c231e492156247905d022a3ae41988b8501ba1ada315c0e502f2003c7448855080a33fc25084a917d217bc7f0811f1e4a15dc2b88c191ab606ac00b8e670c5529865f3871090ab03941d8885515ea2e3c15490c504e2268a4cbc8a5113a226a42aca611675039606e80e48c57325c13c82a8842f3ebc10b88ba8b4728740c643119e36174a072c38702f2123c07282f1054a0b9c2d18be9062218ac3a388a11146226442a8fc28c5718ac0f485f10e52290a2d1c17901ca0bd422e8dc902bd03960bc800f132e)) (q (ReplayFast.packedGroup 6 0x1d2c3a783931ce51d3656e8dc885271d74221829315251ca60c382308e2305ec50e8f2e8d97329472246b58b9a171c83a4217842e3aaa354c22112590e4e452874d07261d3a324c451089e2dda31bc97f183a26c2313c9e9149a2edc52245db895e194437a90e88a2b117437a41f183e214522ebce9d0089150e5b7854f16ed14ce0948ea502b906c659781b11675145677b864b0e510e5e51c8a7d072e2a1a278c41107d6233a209c6ad1ac2358a203c7750f2508663ba8219025a1f22048c127018e02421f6c465051d08663ba8793107506460968f7081db1a0431340e189822d42030cd1b032100ae247802b01da01840f382ad05520ed42ab855d043206341f68c890b5e3d1426780e106b2083c5ed43ed80c20ab42ab855f005608642ae83b503c203b40f38e890552123c1f68be90b6a15c42bb857509fa31c40d38407095230a414084130d6a3e841a0896d13f9104e395896d1675101e6cd8711116619245b8899287db079c0c68fb502ea3d14548864902bd086603081e701da08c401580ed00c20aa415683b50c9612bc82e855d070e07840f38e89031a0fb410c841306b1086682e821916e214ac35b43ed87ce0bac5f3828f00263c5c62a81a90e8e0c6634b8b9a80c30ab4030802b01da3ecc2ce906908b60c6462185271ca63a24278863686330184076845b077a394c1b1802b00c2116c07683bd0a4e11047d98d4d15310b0684e8c3904610186156806101da00ac00783b102f208fc74482c10bde16642d7822b01ba10a408f82a904e22bb40c6814f06321cac19a8ec5113a229218cc0dd04560c644d1414f8b3212842548f250896053c77e43198b5e166432888f300f20b441668ee114390b3681488b2858b08fc1184061855a0b0401581790b5e083c15489ad031a0e1c076848f077a34541b5806101ba1caa160c0ed058208c40158178858300ac4d64219934a25dc110862c842b2cc42958b3c83e3366c3288ef30a963222069ce7301a503b6015800f03c607740f280ed03e2116c2ce85910a2e063415682a9159e42ac4d741f181da00ac0f281e302f2083c11385af038a31c41ac848f17b503b601581e520ba40c4156802b03ca05e40e280ed03ba078c1c383b1031a0aa40f88271041e12bc325905d1bf2085468983310e56234c4888bdf0cd21ab44a24215851e00440098df3212e325a0f8c64b1862083c257905d091e0bac20f8be7017e1a5c5ed40ed855a00ac0f28179038a083c0f1848f070e0ef40c682a91a2a0dac076872b00c301843ba879313fd03b625782eb1bf2102c7a38a7e80c33a1c5308e7310ba3fac3ee402b801e062426c82ad055200ac03080ed076a09f43b181e881db00ac251849d09b2134c148800f01da073483e853281db03b4030802b055a085406e84d90aba1a5c27e8c6a81db018401584a3093a129c15482ad09b613640c08189091e003c10c81e120fa1d8c79485431e4a3ed41de85bd04f23f840f8842912da0b3409580ed13cd0866030802b055a0e1c26d84d903123a2410a855d0aae302c4b6862d043234746448b70843308ac5218746842b0ab40c480611d1200ac251849d09b6136400789d680c300ac15484d9001e018413e8c6e80c307940ee802b093a129c15482ad09b613640c08189077a01e403090a9042a07140de8b991fc23bfc163871511922cea10ac69709fa246a030c02b094e0ab40f283bd00f2077424e82a909b613640c08189091e42a44698e4100c207140de8b991fc23bfc163871501db1f5c4a589d3010642846954061855242a425382ad077a01e4251849d04e20e1c007803101da083c2cc82270b5e32245ef909309f219a433280610d5a197c10a88291972271210ac94f13aa32ac53240ed80f2003c54287d91fc21194160871511e500ae1548271055a0e1c26d84d9031200ac0f081e5215a0ed40768775042a08641628c7b10ee2a0410e8db6858b26cc3e08f0d182d086653a89c7133229b210ac5570aba0e1c2ee823d0cd219b435686c3042a3afc06e86970bae0c644b18515134d08561c38215080e380c1f682c5182203743da8218858b259c83d4215933a32e44b040ed855a00ac1da90ad03ca07841548271070e062410a8981140a28244df8a1301da210210ac2ad0056155c2ae83b5215a07940f082a904e20e1c26d84d90312085416280dd0baf1a5c6078747045a304437042c592fa257c4bc82c51a0508564fd89ff13761e4c2ed86a9197100ae156818909a60a4410a802b1d120734292853390b20012015c02b042a0ab41d882a9070e06042eb886503ba129413884db09b206040c486cb12e620cc2908697066a0cc40e583ff0a66406a4b9cb0f14f621ac1078f0d1d311b2e720827109b613640c08189091e1b2c21d90251066177411e86690d5a077457984fb150a37e480d857b041a047421483e719a229944b3ccb913811b2e0ee84a50832148423286cb1c82177411e86690d5a09c44888945921220a665c8d631051175e0c085d710cb07145cc8d0d0c82057a2ebc02b042a0ab41d8818910ca175c46f486589b613644698833a0563a0c34b45d7894a0aa413884db09b206040c484190a4209e423285d70d971a5c19a8331039630446fc45d7940627ec4f889450ffe175c2978d63097a142435685630d95085601582a9055a136c26c8189042a) (ReplayFast.packedGroup 6 0x89c2d385af1daa350c6b8826f0653363419489ad055109be03e81e503ba14741378f5f188a0dc48498441184909be0f28c2f091a08e41df83ed055102fe046801502fe072c0f181e503ba02fc137840e86cf07c454b426f806204e420e8ac903e332947ba813f1eee42d43b480a7087211042e98b531ffd02fe207841d045e029405f840d216604341b78a22811b07940468adb16be2d942a783571221023600a817f0396078c0f281dd0136023415281f10b5e089c03e8d8d0b3609bc1de840906c20dd41b6834d151a32941f290610eb90d360168e71144509be09c83b1144e2a5c6038f4b04dd07c620781cb02720ec420e80bf1eea08bc2068e8d2166160485a87691d0627942e940bf81462724564408d83ca026c59682690d4e32a413383bf151a002c527843306c2163c0ac875c802b05fc0f181e503ba023400a80bf03e20ab41c381cb21c6223c107818b13660ef439582771f623a1c24b83ea83e3072c1a68ca5054a438c113820f03160d9c2478fcb08ba07c4296837704ee038c1e84367994a438c5b08623189209ae2458a96817f005487181e5017e09ac3538f3307462ccc470426b817e00540e5822702fe09ac1ee40bf839600540f190e3041e079466186a71e660e8c5e88964802b02340bf81cb03c607940ee818b095e005405f83ef0d8a0ab41fd89b306ce20ca1fdcca51eea04e465083b10b8e3de427f843921690fbe15283ee86cf08bc27883670c450fbe7b2818b095e0fbc5288b6287df2d848698d450ea60fea05fc18b095e02fc1f782ad13661cac41c88f3121e125c5b94035806a03e21f7c0bf039600b480083ee89e3406c31143ef831612bc80d83ef04f629445e943efa0361a2c5b040bf9eca0ec415281cb031612bc1178d431b5203e4511810d06661cac5b18f7316c2292c5b24015811a05fc0e581e3017e0fbc01884f1194a3dd409c8f650d9600541b58ffe87df072c0f180bf011a05fc1f784f1845e062c2578a970916327413d8b6087df293c2c740bf83960234661818b095e05fc0f181e5017e1a9c799872707462f3a05fc0a5014632847b285cb198602fc622848b07de39c4004901b184a10e4146836b09071cac75688e487df288c1b983be817f3d9466181f91aae406c5a28b6105420fba046c17f0396078c0f2808d017e0aa41a6818b0906418454b845d183d120e5b08ca521c61d421a6d0e3005a314c7388c4912cd02fe03e8f5f044e0d3413580bf07bb32a454b434da1c601f47af888f041e39241e1818b069a2f443eb40bfa1c6062c5b0888f1aee00b46298b631ce2312405f89d1092e120a05fc87b09e2251c507408d82fe072c0f181e5035e20c415480bf045e07ac6528f7505560e1c0c584af041e2d845b183dd14a204e45278a3519420ec42e3808d09fe0f8c5ab90b508ea110419880b0817f028c05282ab070e062c2578b6116c602fc5288b6518f6161474a8497142d02fe0c584af16c62d8401682ab19420ec42e5867f1ebe10cc21a8c27017e2d5c1698b65129e292a418c1cb1062216c42b8ca5146a32842e384ff2022320a42dccc31061215e0c584af16c22d8c3938a5110ae2d941d58c7b026216144a38a169063062c2578e490e4e2d8a31bc18b126218da33cc01703363812313cbc511d1120e0c588fd11c211ac33c43eb939e253446c43d1911e062c24189d107d6189c4078959129a27d44e683d11415189e0c58627198e20c21f5c88f07d6062c870448396da27bc42d83eb890628541f549efa14a189a4a6cbb7142a12ec4a644f993be31aa1a6c18b069a380419384f91d2127a64a38a6b026220bc235883e90f731ec491887b08d623a24a3c94708d640344ee8b7f1285251e4f6894716fe28424f3c1d300be04a22d9c5ef18fa16ca4ebc18b12e2260c40c898d130a04bc3b0493183162f7460e8817126204c451849d59d9a01043248f9693a72d2c5668f8693a3062c33c892310b6203a495c3671d1921ee63d8d3482130424094475d8d0e1d7224cc499092e24aa42bc18b10f6062c42b49c99eee1b746668f1b19ca05624e3c53d1c5926c624b901692ff25fc66389b0938b230410988d093871de432584e2938310745ec49bf89663cea4ddc02319f926ce1de8f47078526be1b780be935b166c6c68c6b1ed126ae1e487850b6113e63b0885c86ef0ddc23284f90a95268e79d8385065a0072237ce6b08dd25ae4ed89d104261f5a00acc37002a029a0b5c933131a25ac4b8816b130526762e585cf0b6526663288d9b16510e4e7628392932b421450048359d8a20d24c9c18b0e4e260657b8b4092f315bc57b857712ef17bc2d94973958e2aba4a5caed05191f5e51589db0fae252a4b6cf8d1ab60a3a45ec895117a2332357c6af1689259e3118b60811b02240468721086611046c84965a19a28a2058cb5d01622cba4b1ce17164e110484c496197960a224a7cb6516c20d0c5ae494b976e28924a2d0390e8e31cc75547759e761dd248dcb7316ee0d7457041099e76042244ec5bb1719219622f8f5c90833fb480f8622907703644b24833974623ca3ecc2a115251f5e50d849714551b3621886cc8f8315d475c41fd91d239cc466405f80be07f46c190808f6b117c72940d383162d845e380d28f2742dc1c240d39d0e034c46947759e0a40ba3a7cc0500891d2e10e88cc8727))))) (q (q (q (ReplayFast.packedGroup 6 0x330c147c18b095e41fa0f8c01b1eca07740f281e3002a06ec0c584af081a07c459d828395e627dc137c2cf074e08de35488dc83e335642e381411a8607c415582ad005a314c1a6810706f202f20f8cd590b963d9409c81f1046e095e799826e846f314c5fd9047188a3c7a00dc1dd03c600540bf801b1072103c5b0401b831612bc0dd801b146a293c044808b046e02a421c825382b2288211bca4f031612bc59d823707620cd4579821b14e6103448d816506962a741a18aa4846f28d4044818b095e264c7249013031612bc510401b827206ec0518d430212006c11b83b1054a02f4511853315e632dc85c42378376006c6d48d4302722bdc11b8ea300f600b47564237837602a42c781f908760574102840d21722bca00dcd430272006c0f8c18b095e094c4c9410983762cea054c28b07620a3a00dc3b1055202f4820401583c607940e5820f02fe005400d807d015207c408482ad16be08dc24582e7152d08de6608615055a097c652807d044e1de411b85af03f61d6c7f6899e846f3304700820f05fe0f9c5b28cc715b60d5c48641fb8b4a1664250823883e33304447810905560ab413882e905e631145af8e01046a19b43318e0116c20d3c486885d14a60dfa0a9cba511b1034e79980d282133304061c3a316bd02a600a801b198201f40e581e501520f0c1de80c306520aa418183711f95030e66083bd06c20f0c546809b054a0422058c26b05fd02a60e5801b002a330403e8583059607940d780a913660f0c194872b05222d145b28ac304ad02a60e5801b044e05fc6b88015070e078c66081e505ea0ba417983c3077a0a94633807300e233045b08b6501521de409189a3016231ec39740b18e321ddc3af835d0dd902a67f684b314460e14061810e803700540bf81e303ca0774058801b015102fe1568f330746034a054c2cb0396026c11780a910b20ab479980d3074632947ba8d59149e28d42e485c7011202fc807820c81a7398c5a440a9839608bc7ba81af031602a42fe8b5f0c2a034c1d1901d08160984155827f027e42cc196832b003a054c76340d38c2a062c65280d31eea0bfc81f84870b9a173c1c1838107460f6c12f832e81a7192c22e84451b9215fa054c22f03d632947ba81391eca35645278a3505e20b942e485c7041a04fc85a847308722d7c05f8261014e02a43248b2f16ae2b0c1248dba817f3c7484f401b8396083c0c580a3014a01c4039822f00360ab479980bf0bfa034c399901d06de2722069c92b07461d6421b40bf9eca0f9c3fc88ed086e0e9c472401b839608bc0398071014a028c17a82e905e632742128b5f07461854155825f04fa09fc1e8818b003621041ee801c816300540bf81cb03c607940ee8387017e02c401881f113660f0c1de82a904ee083c11790b308160c0c24780d283e328d40458089149e04e46528f75070e083c0c5822f046e0f9c1ff841d03e2083482a83d9088a00747ff828313820ec472484368163329454681cb013608bc0588e8d0b02122c1f183ff07860ef4152836102131a1c5a740b1839608bc7ba818b016217f420583c3077a097c15281090b9a173c0fd838516a2006c7ca40b1839608bc7ba8a8d0316026c09c8a4f046e0bc420e8413039608bc11b841d05e20f9c09c8387041e02c41b3843791de23944668ed3046a19a433386fb0dde23b42c685bf1de102c65278139039608bc0f58f75035e0a4454b90b50dd611cc0588bbc88271b3c1b0836b06da1d747bb87690ba50d9e1308366846f04e46528f751942171c27f8fdd207d0426652818b09fe372481f40bf802a05fc0e581e303ca01c411780bf02123a348598581195a0ffc4d9410983ca078c0bf8015017e01cc0e58109081626cc1e183bd0e560aa45fe873d04fe4112084c1dd03ca078c0bf8015017e21640e580a501460e1c165820f02120aa41d88271111a08dc17b869707df0a4404d83ef031626542098669046a4124636441383161ab4435849510ce29a42098a76846f09c40338ca10e5617541f5816d0316265411b86690d5a21ac4888495105229a21f5c6450c8e1ab4335823713f620a4501410980e601c405280a3077e0fac084836b0316120c17b8ead11d623bc24a88e506922d2a1fdc4630ed90fbe7318b4a82133924399810887d712cc1b98fee817f072c117807300e2029405181af05ea0ba41798c9d017e0f0c1de82a507d6288c79d810507db21045b043eb831612cc7f683dd9fd22dca1e8c13f06df12cc36e40bf845e0bd40f580bf1c2e1b742398441135e02c45b140bf85d20bcc65085c7045e327417a8073031613fc09180bf054a0ec408487450e7a0f4424a836f16e50f463c687810e462ebc3b3436f87e21cfa05fc07305e608bc1748c9d1942172c18a81230baa083c1368435086e3a840848271017e239447688ef0a0e2ec45ba40bf8316023446982370cda19ac33186e706de11ac05f8a5a86df25445298a58817f12e45298e3712b902365e3897a802b072c0f181e5002a023405f8f33055a09bc2d783e71e660ab41378f3d041e062c04d89d316be40545b284971c2109be0c584af0e4e2b845b785431b1102fe046801502fe072c05f85af00fa11841378031065201f46c685a70b5e07940ee81390a3a293c51a81f101120b0c5e187d911c20aa41d884651ef109be2cd807d1b1a) (q (ReplayFast.packedGroup 6 0x9fc1e140d380fe398c59b40c185ea0bcc2dc408780e207a40e98055014e01ec01686b7010e02f679982ad1129021e0c588a516f20e1c1de80bd021a0fcc75688a1112a380c154827704e2021a05ec70710a9029e87190470a022bd2038c1e91f1a1d1c4cb40358036005410780a7030e07842f5822b0aee05fc05180a5006a05040fa8ea52132288c3c58539017a3304038807301a6131c2598d01077502f629c8387086a11040a0818b1a86194405e884307660ed41b98e4903f900d605280a3045615dc2f581071e7a38b429e803501a63ccc156843d018100d679e822b006a00b479982ad112a10f47264107845615dc2f58c6b1dea3a340838cc101a6066c247888f03163b141c3893c8337330416583870bd615342d883e703360ed44468319172a2b5a0cdcec5070e04267568f92820f08ac2bb8c6b1dea373c02b8e8d1c56155c2f5818b1a8600d467c801f005a041c08485af13be3cfc0cd83b5111a210439588348337350c4a5836b0e560576762889a821317ac6b24107845615dc2f5854d041e026c87186e310d2332c4a58bcb13aa39244eb40d385ea2132053c20f003600540c3817f0146029411581e90aee2b4c7c680a70b5e34bc8718ef9219e034c1c98f90814f07a47c6822b0aee029c06981070b92174463381d705e60bb479982ad08c21d947f3410783b23be409f8cde81a73cf41158035005a3ccc1568ab3018339347c940a783d23e3411580a7219d00d67388034814f3304871851d1b520ccc0538ec510a902fe02c8d0a814f00b4823803580f601646e7401b803600540c390391675006e3948015803600540dd81e503ba00d47ba8ca50336029c79e80bf055a030417382f10ef23f54454838114ad02fe79e80c2814f005400d80350336123c0bf8f7500fa06ec0f181e503ba029c66080bf01a633044d9869703164192069c4a9054a0bc45908545141a3f541c240bf99821a9a053c015003600d40cd817f00fa06ec0f181e503ba062c32880a7017e03041549087077a26cc85f86231f3222cc16888328183062c652845d1b1e176a05fc1dd03ca078c00a81bb003601f401a817f03361a9c053c18b0ca23294871851d146a293c4cc9087115202241d886411ade313c724869712d500d600d80150376078c0f2809b006a0b2c660807100e6029c17a8859017e00540a081e50d4e028c052815c814f01cc0388cc10b720f9c20182f31152029c1568f330df20e8c55640a782820f0c1de82a917fa030201ac01b002a06ec0f181e503ba062c01a8f3d014e36a43288c7d035a05fc6978e5b1bb200b479982ad11d22d7c4138113178a3072053c1e3003600d479e807d002a06ec0a081e503ba16e41f38d431b5231f405382ad18a6411c0168c4500f601641058d7b020e05fc5918b3b1192203c27040a7803600d479e81e5018500d600d807d002a06ec0f281dd0316042401a80a701a605fc6978d431b5219441028c7d035a22e472d8057005a0aa484383ec81a7078c053888f002a006c0848035070e01f40dd81dd031635dc6a18da90ca2366c63e81ad02fe34bc1058dd90eae31141458e49201a23ac0f883e701a623a20f8c62716c1029e00a801b021200d403e81bb03ca0774871851d0bde2ad44548a85210e0aa4724869711c900d61c3807d0376078c0f281dd031616e401a888f03e20ef42048f99014e2ff4511810d1192138441e89c5092e3f0a0f8c1bb03ba00d435340d396fe380c4a140a798a6217c1a64035827216cc0518ea48037006c16580150376078c0f2818b013600d40538b3b05062bcc137902d1b92113422e80d2814f07740f281e3002a06ec00d8035014e07c4579825305ee0bd4430425395e609bc1298af7055a0bcc7c4425395e609bc0388b67031617f479c8377033a2c8a0f8c1e503c600540dd801b006a029c039807102822e241d18615055612cc060c27f003a030451140a782823d946ac83ff0b9222a40538b3b15e609bc37c82f113ed029e1f3807100e60bcc63b82ad1e66213c57b8436806b00540dd81e303ca062c01a80a7194a07c40848af30436094c22e89b30d2d094e3258dc910750426084801483e3029c00a819b837641fa053c0a7006a006c00a814103ca028c052807100e60576752801d077a09fc4df40a78d4e00d60bf801b002a06ec0f181e503ba062c09c8035076235440ae8ca5014e192c3208f790552097c0b6c83b1195029e51a808b149e04e46a880a7054a02a421c8ac0814f05041548261014e066c465415d802a07740f281e3003605fc01a83b1066a0e1c0dd806702ba123c17b82f519421cac15485d515e609c41f5816c82bb0ec419a815d04e20a9434b8af310b20b2c1f7415d85520bcc0f88b3a806b06ec0c58035146a293c044815d1e3a10e4325825282bb28d40448f7502720e1c83f8641077e1d241c285c908520f9c178828f1c922bda01ac13903760504051807100e63a9400e80351a02057412b82f705ea42e4579807f11c9095e0ae838701361d2412b827b07ce0a3c579860312f10a3e03f843684f71cac5798b3f1682365403f8585145d095e179889d03e3023457940359e7603d41df401b83e207740f280150376006c12b82ab055a0a3c207818b095e02946d4802d18a63eb4091803506f23f6c13d8b7316be12641934257802a06ec00d81e504ae) (ReplayFast.packedGroup 6 0xccc5cc8c4d0902055c5f38383091e16d410780c7811a2f6a039c07305ce0e0c0154073880a310c1c1818d020e10141c1807305f60a941308cff0242047c09f814d1c7610140838aa119fe047c08e85ef07620edc25482bd01ba068c06381750dc1068e1c181f30346149c07240739a5e01647908df317ce01cc15443158aee36bc62683bb1c09041e7ce8106857b005c33c8dd71c09041e15e8c390706123c6e490e708ba116c79983c515ee0c54689810704622bac0534107891e041c43080a6862b0af46e490e708ba3ccc22d905d062a317443088e4862b0ce447242bd87a2048408f8c3905e20bac20283ff1b9241748738f3307a60c5437982bd0ba2004400b8e9f06950f4e57b8383091e02f21e8cc390706120424784271b92439c22e8f33084a10ac17585cb19062bdc18a80bc878b36bc5854383870600520acc15909160eee0058c8487272a6427b817515b90e0e0bf8e2108b637241c18e530e990e0e28d813f08b617ac24085910d3e1d340ac801703c23d021c0c5ef07623372127c45d1b8501d609a8cbf049d007e00f807515190dfe2298b4486f338c462689c305fd0a5614a81430cfa19c21b9cd8b1ad90dbe81c807e8183062c00780c086cf15046de4365943a30fc388434f894a2c5420c434d931a1edc4c2870b13150d2e1568960868719cc1e28674853f0a7c22b8c3484bf17242e685d104bd0cbe55a802a865718140a241018ad60654080432992aa29d453c8f830fbd0c9e09186dc863308741b241f189f607c2147c47f051d023e2258acf011d0c462ab83be861317240ea878a84a3179c2988d671d8502262fb818b001e0c2404484a30b5212747fd4089861202246b78d970bee10ac0908c39031610341e98f611e663b746b7825108b61554188425195ee3c9c62c8ae7036b07941184089831617dc3b8842b023a06d46b78f33215e022447241b59b3e365c0c5800f08b609440da43118316003c27a83d51d250c2642785f70316003c18484a3093a165c26c823886130c246cb818b0ee240c4476818b215e153c56243099ade3cca17bc47d1881024e00b800b029a024a161c45f1c250ae61af872c851f117417384ac85171d1c141c6391cd109fe3b882f70b5e341213dc5af05e212ba137c2391295097e2e985531a0e1c1212bc5ed09b9094e62e8380849f02847e38218840b17241274201887210cc683884883fb2b3c0c6410f8ba22fa47f2810e83eb1574729408981122ac20f8c201213106966078d5f034907ae1d5878283b3131477b41d7825e0e6c6df41b59fa610320d6c9b90cda188433183090141066e15c82fb1a22439412f857882d711fc5714131875a04c420b80fc82732cac188410f8b964132083c1c521b103e61b585448123049404840c182a231ba05ec8eb0f3e238c7f588cc814f28ac4ed8a251fd61f42045c5e10e3902265658973156d021e2f78405095231a201acf1701510056043801502fe022401a8b990c8207140af4035802a037401a8089816e0052043c0dd002901ee244815880e30e8c816403582fe329400a81bd038a28845cc8fa2803717ac4ce90bd15f1005601a801b02fe061c00a907f091e1adc043401b802a00d40c380a70116006c00a8035030e08ac03d817f00e2329406080bd01120e1c4238e2d0a7a422421e40c1870e15dc2d284a1095203040a08ffb03d23b8c5598aed16a903061c3820d027e3fec0f48f8d156502f60c380891042400c4c5408b817a005401a818702fe006c038808b091e223c107818b01f2030475b90ca81f3223c0c5892311b2222c069c4bb142902f600d8015006a061c0bf8071045607ac447818b127a123c54b8b65114637b4245845109262d5c1248adb036a2cba03dc015006a061c03d80a785222a3404d8a9b1d4e3e2c30c81cd0dae07a42a6873b16c901ee01a801b014e1664247807b002a061c0bf8071031602f43fc88eb11063f2446640bd911e062c15180c1017a2d7a060cf49124502f6247820f08d602f463584b50cba285446c40bd9e3227a2053c07b002a00d4045c18701133b146f68a9680f700540c3817f00f6123c043c18b1f0101ee00a8035030e05fc00d80711eea061c1158577041e05fc0c5807b108e34c41f383f912fe125c31b407b845615dc447820f031624f454b8ded00f60f9c4d88e8480f7319c6988dea80e332947ba8a8d013604e479e8cc121c6147451a8a4f199608ac045807100e601ec1488e89039a3e2a03dca4f146a022416182671786392447040738b7a02a2038c59b031610cc53190b51b1a31ac7fa81d503d1015e0f98a9680ab213c2214035802a026c00d803500e2061c0f085eb02fe028c052805505963c240608057217621644a280d280af17cc0534055814a028c2f5818b1b52015402b90990f1619444ce4057814a01cc6d480670e8e01ec02b80870aee31cc053cd2f15f1021e0c5810f1d5615d403f906702d60f9c1eb82ad070e0c6203dc7471b52350c05280a31446258c07c894517fa01fc44a40559b52350c05280a30bd6062c79e851d0dc621a42ab80f9144601540878cf90aee2f2c27c8af880e717ac016807b1f5a33343718ab520b501c601a80d9003600540c3817f014602940f4807113ce3a940e981d514460154053808700e600743ba80c1017a041c59e90510c2902f605e8107877a))) (q (ReplayFast.packedGroup 6 0x19c2d685a10b2a083c17c805b0826349472488eb0f3e238c33088cc88270ab427b81c1035239fc2d685a1055207dc20980e31ca1007e27b81c109e2399c0d48df300f207cc73f85ad0b4216540a084d3149211fc61d84c308be2f9417c805b2086007c0718b5906c213e41548413055913e60e682cb1a4a392444a87f911ca033c6d3868515dd13c627b81c11cce06aa270c5a10b2a14fc670906e89af13dc0a08c931ca2117c640415582e605520dcc21d0371131e499898b0f6e3e0c4c644c18316003c61d42a79ebe0a9a25fc16f0e322b3a243c1751e1d11fe2d085950ba50fe605c830887b705e41e143ab91d2417c47241f183e21d1a1c8c2a519a90cce22d859d0942414a198cca500c90cb61d5839110c50c4e7148330854f34e40c6419f9c92098c5724159960e4374516414f82663022085c5390ab1007600e832d102903c6244855281b70ec46ac40bb87f22882031c063090e330400784050bde03c42538429023a042c1308fbf209e1c247b582a71dca02ec0718df701b5042e07880630bde101466a800b094e0b0c17f8429023a121c660800f1ed633b482184c1097e0a9c08581591dc903c67ce80630aba03c41618cd5077e002c006814f0a2e071c03184871982003c20285ef0852047408f8121033e131c18984a105ce1e4c4e18fa4862710142f7875508fe16da0cfc37106d60f6c0718aed1e9a1e1435a82fe829f018c078855d077e121c0fa8ecf06c503c6031848703ea1574660800f1d9e33fc08f80f11a0e3fe474440f1854a018c24381f5080a33040e380f100e60fe406d40f19982121c031851719fe048476780e5801e06345678e0c8177018c76780bb189608aa06dc26117ea0bfa05dc063090e33547df852680c710140a78cc11d9e17bc214812100c60b9c2dc8e2f044e31340cf8e0c80c7101405d85ef0852047408f84870846053c6608063005e26447ae80db05fe067c7df8fff01c902ee2f780f1094e0b9c2be80bb080a108c199836b06260ec430e820f091e3b3c660829b017902ee05d806395b6018c2028b6506ba2d82078c4871982003c20285ef079216c471785730ae213f47ca800d01e209b41d88ec6899b16e4259d0a70b61053e0cf806301ba101476785ef029e15dc2da85b105ce01cc214857d023a12cc7fa44c59e4a1e2a0a7cecf04561312031c19f19823b3c031848f05ce1314107818d17ce2f6a031c5ef080a10a4090819f029e121c660800f1d9e16e42d88849044e15cc0bd815b0ed6018c17f44c7a0e63fc20bdc17b0319067e7898f6a829f330400784051d9e17bc26382e705ea129c2118429023a047c09084cd029e09847df82a501ca01cc2cc822b00ca067c71d414f829e2392266c14f11ca17bc20284231d9e3a22263c405090717bc241414f890e330400784050bde0a44263826d001a053c2d88e2f109215dc7238cff023e356a0a7c5ef080a10a4090811f094e3b3c6608487052201cc70984c7001e057c0c6822b02f6053a1b2c3650319131e20285ef1d9e131411585770b620b9c66084a7031a2f9c2148121023a12841488487001e01cc6e7817b089613ec0f486e31e5e0a6a0bdc4cd02f5131666084051d9e17bc2dc904f17d20634214812100e605ea24cc7b9007a2072243cecf0952101422f85ef0b6215dc7178433198210a467681210932121a259c8a9011912667188e0c890f0bfc6268a96890716c42bb85b91d9e08aa1c2cf95070911fe3c282fe874b16ac815438b887a0e2c1d2839914cd0e2e1c5886c88fb3f641508b47174501d6042807488f343bc63941ad826612e404281ad1d8511ce2e68c128893061c0ef88ad0ff6079c47e847303c623ec224889688e704b43d0446382fa24d2224c53101d2177c37f88f2888f063c7c644458c26353c76543a98a2e147c225435581ba14947ef8b0682270ea4089435386a60d54583429785220a5a03bc2e900ed10de3a58894884f2a945a1816516ed107632982a880a711e40294417972e159a1ecc2e507b1104e1b58da287df0fbc5a5440f8826153c207441385463252207cc050e75014e12480530e1910261508da6880f2df45c843f9989a122c7b18d6887e700941508da5092e398a1f7cb1b02c22cda1f6c02315b50fae23c8dd287bb319c71643db8896306423d85b687b336cc33f800b001a395219cc44106710e4e2d58392811f006404743d784963672193c125064d0af622482bc8347171c0d1407b80f632b2095c5ef02550c262e8830884330864208840687ab1204641438383160e0a1e9ce2314dd0f4621a900687770e1c5a64379982e2f8a1b3c1af1bf90d2e22f900486731124223431588062a8215ec43b06cd07fe2f690a88347173c0ff4159849a34c2095c5751e9d01ce0398405020e04ac0d1815918d5068e08380730952120409f81a3216e0efa14dc29b169d05660ba84811a5e05620d1c383080a310c2f78073025606340ba85d28257101418a40738bde041c1c183b700e6173483a859901c901ce67f811d0256101462185ef020e0ec41db84a90706120409f848f00e6055c626837917ce068c15e8bdb107a27147f988d2857b38842828e05002e0ccc5cc8c4d0902055c5f38c430bde0e1c09f848f057a319441e89c50972085c26b85170dca112c37d8f6d0a5a2fc215ecb8b173e2e1a0d1ce05002e) (q (ReplayFast.packedGroup 6 0x3acc1788abd09b217dc5ff885308ca173408e84ff02d9019661c819b031a01940ec8063116101960cd828f1872063400781ab038609ec2118425156a17242e385ef023a04842578dc90c9608bc271806504c2431c10688a918ed06ae0cd81fd095e372482e81aa83fb17bc2d484228387066c00781790bea435c371856115da1204863419b9e7a0ab47b282f11a0903862f784ae8133136426d802b093e0bd417382f104c2117400781c303363ad422581ab01c23ae42e6834f05020f7c4ba8017013204f46d541c389b2136c015849f05e2117400781c3046208bc0dd81e503aa07f466c8ffd035507f63508615077a2db20eacb51216e3a6a0e9c6e11d06386a0e1c02b036b0bd40af41ab80560bc40ce8cd9023a0bd475982a5001e06ac2e6834e8357310c27f815e83531e941f087b0833b00ac1788c431962117482e8dc9022a2f240bc819981ca049427f419383c6037203bc02d00ed063e5478af105ba2c120c1c2fd17860142077c1f31c62402422081ab1cfe00340778a2317e9053e1138b0c8293155423f85130a322b3a085c1830ff1036e0af838320fd02162c9859f0ba5014606d88cf0ff6014404288f5175e23ca06dc051010a23d43fd81e3112e061c3d0812d031223ec2ef8f0b11e50216042818b01b61e82042c051010a238423588fa81b7064c042c051010a23e406d88cf0ea61fea06dc1890ff623ec028808511f2036c3d083ad0339021678383b1010a322c08f8c63023a17dc46780db1c8201442f187fb047a199461586690cb6355447887a10e6e060415688850a46051c0a488bf021633b422e847282170144106820b031e184c4568c031f5206640d08f67066d021646780db1c8201442f1823d0cd61b9c33686630f423554478808506c21ce447d84b91512329c71a814f08ea11a41388d6d00963af43418681115a1a34217856904a1036e06d88f90ff601443a98187119d036e3fd818b11f601442a683b101b63cf42fd88ff0352233a028c0511cfa014485281870ff601443d0810b00a206d40ce88fa836b062402888cf18f639f4028410b874223ca028c8fd11f2042c028419383862382085c18b0f421fec085803d11c1042e39b83b71d66064c085849d094613646738fb48327062c3d08181110a020c59c813b119e0edc75983e70ff604b42fa88ff1dae0884332840d1856064c0b885c10c0d064e0a38149117e06d46ec405191fa23e43fd88fb03ce233c028886911c207844568f9b11ea0e6407585371d1e19a4356836880a323ec47e88f903ce233c2f387fb0e721e840e188e103c23a3c45686690cda19ac074865b0cc61b9c0288d1703a223d429a8d5511e2316c5448475089e07ba028c8fd11f21fec47d81e7119e3a3c336866303c222b407481e5112e1e840e188e1025e1ce40c981d311e60e3c47a80391aaa23c40428c5b1c6a046c028837283a7079c46787fb0c623f7c47941c3807a1fea0cecf83033906a609788fd1d5219a437d858311e6141c1d383551d960774456419d82fa22120c1c0cf1129050623f8d0919c5038e7b784f51d7503160dd8740811f3e544ba836d0af2174a02fc8a91cd9015e0df89e720e1007e0c381bf0026007c02f81e903a6023c05280a300ae3a945f28e5316d6113422d809b07de3ab41f983491b41023e0df805f09ee3854009907e80bf06fc00984f70aaa17ac0f0805e803f06fc00984f70f6a17ac2aa801f00bf06a487780170339015e05280a300be288a00fc1e10f69004e02b801f055a007c02b84f7038239fc2d685ab0282117c0478527018a39740d48c0f034a3e7c006801700262fdc51182ff09ae11fc673853b20c60aaa062c1c109ee01560f08526803f01540f085ab00ae13dc0e08e7f1cba35d40f980c501c6007c22140e39446110a062c0550a3216b42ca85ab09ee07040d4800d04da35d42d0801300ae303c72e8f9f129607cc73f80c51a9610f45118292818b16b42ca85ab00aa015c0e08c0f09ee39747cf8d750a3206a4006826d03860a642d08013129607cc00f829311c901560e080551aea08940f4405580aa075423f40558b56060c047801f018a015c27b81c11cfe16b40d38433066a038c02a81ab002e135c18086b90456056c7198113088501560f980548307168406280570b5a16ac0c38d4b156613dc0e08e7f03a6288c6f68442818b015c0e085ad0b4216ac2ca84f7028215246018d1b08fe03143838aed04020cdc64e830d0306062c0bf84d08307152423f80571a36070460187070b5a13dc0628337193a0c342ca85a11a4a004479185ab0a4e117c00f830280af16b42d080571942399402b81fd09ee070473f818303a6288a0c1c0570b4216b4650818b03fa13dc0e08141082606ac7db800d002e004c270841d030616b42d085ab077a08042a48b9d08fd060e0c1822a89c316b42d085ab0b2a14fc67084e11dce0bfc5fb441383e616ac54b405783822fcc2d5801f00ad07f60e08d75044a35ca0d3c4f70382149a047c01f038216b427b814108be023c0d581a71f6e003400b852717ee138417f408f88be13dc0e08141011e30ec22f8f2b0a4d023e27b81c108be023c23f85550a4d023e27b822508be05040fe401f838216842ca84f709e2089473381a9003e06342a3841308be023c790441389e2399c112801f03e6063450e8df300f2) (ReplayFast.packedGroup 6 0xa4c6ad842315d222a47648e3d0e563fac053846b14b501f6070854903ba003c06c8151095207ec115800f04ea05d403e415183ba08c2043c0e103ba003c06c81510342038406c820d02a20774043836e841b038406c802b02a207741068087131e0a72106c00f034308c425484a119fe1664115844b023a0684039820c853b00ac06c80e103c207740a88087145a2e3a070c1e103ba00ac1df82c101b2078401583bf020e03841b2829c81c30784015884f077e07740708b31114a261c4b88819175e2622070c1e10056213c1df81dd01ba2cf481b898681b3036422d84af01c23f841b3845d005604ec0c6892f1bba0a9a166c1cb11521a5a153c0790e2a0142070c2a701b212bc2d7859906ce01e422e845b086a09d426780e10dc60b34798846481c3036425785af08ba00ac1b382a704ea133c070820f00f2116c09d848f077e11941b58e490179119645982d100a10a9e06c84af0b5e0384107836708b61174015813b091e32242ab8e09077e0dc41b68e49054e1cac053436781b2116c00a40d981b20d9c25785ef0b5232821b3c01501b10bde03283b702f1036625786f51b36194423480d900560bdc09d85a301ca049478e8367107639242b742f78bde16a423240d988d203646cd82f71de619442578ca900ca0edc0bc82a50702077420e4469895e194437a85ef0b5e438c232cc4308520484072436780f201fc858413b830e077c0f1846906ce04ec0c4823f02fa194476f436783ce119423481e303be061c0c48241047e05f43288ed908f20d9c4238ead098d11a623281e303ce061c2538ecf047e05f41e183a308d23ccc263446981ba2cf2232c23f0be232a417881e317d212846bb845d030e003c0af817d05f9115e46688ef19a2239a226c55d204502660158c91094e0262221cde91b8110ee120813c88631174646442d907a15bc2358c64884b1ad46714423842e15dc81c41b5836a3ab2070ceb301c2108a140c5830501104e60181e884a3164412843cb9ab23284623801487530ecc7ab437b85462e221bccd8700550da647b818c8677128c24e8ce719110936097833b1b69080e10187d5030e0932101c24d147a0eb40c48a411a821b1c3378202849b28f4428875313c5080e74789e302fa3e0c4a4402b803200aa087c4890405006600c801480fb0de425f4019879616ac06c85a921c6062c03e8d9b0ca200640e18ca50cee259a00cc3cb0b56062c03e85a9021e061c22d84ad003215741c1801f0b22081c2ce82a906d20774079c217167501f600c855d079616ac06c85a921c6007c2c8859d08b6128403e83bd030e0d8a00cc3cb0b56036400f85910b3a116c1c1818b05560ab4576828f06f6128417a8261049a0ea43828187003203cc0f4437b855a062c14782ab079616a487185ab021e31142d58187031641dc1bd85a9021e1644671845b095a0e0c00f841303ba2ad41bb8f531341104e647839703d2300c4b68d43205a06c45d5407d80fa08e41de43cb88b6062c20980d9084a192c82e83cb0a4110960c58dc68827062c0e38dc6881f03646344289850e0a2421d8efa881303a476589bb1c850246018809087c30b2c03c82d087bf424443c43d18eaa071c09543af9ea232a4095439980b204e211bcaf7059e0ebc11b429381ba254c574879d043a1e6a104c2d9085a0822128c5eb052503d617981c2806f03d401b4025804a10220aac5e704a1017602e8154872f117c7724327823a0c9a15ec43505790e061db838081130194044437988760f421b9c24706e50da6220896e86ab08cc1bc41fb895207ea043c0d9010d0d3e51983968693423c0e54339847e406a19ac4b10b5e16ac11c897501190cc6162815e8033006400b800b18ea0cc2180c5771e4a40ca17eccd70c822b742bb801709890b762dd8b62853337ec04c42938a321a7a13ec5eb07fa174a12cc7171ff5094e0758630849f0a8401284570c762fbc33d86d104b2125c23641d9894e19fa0cec2bb1f99064e2c2835d134906160e084f7002614a2093c2a3081d037e151873a804f0d0c01340b58c1a193c0b84099816a0a4c16e80df013200ac22e8ef7022a06741558c6b07790266015802f1732093c7de81270302190404c41279e2e061412084ca81bf0a4c01582dd016a0a64017845d001e037c24f84d909b642dc0938dff069d049e08f8127204d037e01580df005e1174127800f1b9206743268cbd03b20bf47fb40b5852600ac16e8299005e1174127800f054a037c05a8b2504fa064c59a853d1b9241743268252832701940c984db03b1064e01580df005e11740078193093e11ec17ec54902f207146ef4193a16e112c5cc833881bf072438b40b585ba064c24f82930056136c1528065005e11740078189016a079452b40b58e2e1a4406f8ffb016a29520c9c293005611746e4864b1dee064c7dd42dd852632440154299865e0a4e0c580150392371a085c10b11c90a06292850d160d09462f185dd151508be43c8a3f007a1fa205cc0b9037a34da100cced09863ac424841f1835e07c20ecc2430bf9070e03c802d17ee00520d5c2a504c6099c218826900120a341b58b5c83372b44469416d895e192c82e903480cb066c873800f05560ab461c80651d6617dc26c82f11bf62ffc232816d093a364c3b185af154e2a140f4416d855630e487382ad00ca)))) (q (q (ReplayFast.packedGroup 6 0x8fc01885a50b56083c25082f108ba003c247803b02ee074c063403b82de039426f8b65163e2d5c0a1845104920faa018c027000600ac22e84af1b920bd41984027800600ac00c845d006a07940f181dd004e12bc325905d1b9212ac77b85fd05322f24130847b02f2152c0dd836906da0ddc1554027800600ac01882a5070e079400c802702f216940e2827b041e00d40f182190522003c247818d02de2d9401d8361177600fc0fd84b500920d747608afa8093234c50a8a70807f117433f8d9b116212b4311800d011e3d4a01dc03103ca00d41de403183ca000c00c802702f2071405e4027806a006400181e303ca00ac22e86b5038e167428b8eed004e18541de8b5e804f003c0c6815f097e120411c4003806a000c22d80271aee00c40f281c702be0e8c6e489bd16bd00c6013828f00061ad46bb845b00e2006400780351b8e16ac2ce818d17ce057c240817504a2110c11c8b5f069e352441b89030f561cd44744027804e000c799855d006a0f0a013c00300e20064013837f00f20b2c0188dc70b56024a018c00303ca00d400c8071031a0dfc0b786b5001e029c5e482cb0a2e0ccc1d18bb9052a2e82013c01900e20634001800f006a009c0f281c9037e00c401d845b0b5235f46e48ef711ed00ee0b689bd0185009e00c80710006371c2d58437155230cc1bf8086800701f401a801900e206340b7802716ca050c31d8bef0c52186c33d86d101be00ec1f68adb00063ab415c8b448007083c6bb828f04f62a6c5ab8b6100960b541ae800300de00f44b2403b806a0064038818d02de009c5b2814317de1b4406f807d038a3e4c8058eac804f00ec038801900fa06340d7802701a205bc024803f163d01266bb8e59168900fe01d801900e20634013816f153639640a1802100922d1431d828f0c2e02e45ab803f15b609240658dd081a307cc0688e05002e0c22068c175191237c201dc01900e200d40c6816f00fa083c5b281430c762fbc31486d101be2d7c01d873b0a16259201dcead007a00ec14d845d051e09ec7ae8be716c22b6c1ae80d1015e2d74079c36b0511037e2a780de804f06bc038807d1d8a0a0c703900b153606bc5a2837f1d5a2d940138b6080fb01c400c807d051e00d40c68be71aee11740af851502ea0f546e482f11faa03cc5af80f718d62c2409e810f03f103de00c803507b503ce03e845d00e200646e48481006a0634079800f070e1a744238f5d0d6d01f603e80f3806a0794070c3c3018503661a98bd0817b2d7c56d812716c9029e01a86a680fb00d400c807d091e029c03382830d6e3ab41a640a7806a0064038807d10b2063405384af02be3ab40ba863d017a2764043821d130502f616882db1f6a2aec5b883f90d6d029e165807110b23ab4049c437010f03845bd407d803200d403e81e107b601f40f08035018501f600c80710b4600d403e80871e662d7c59d843703ca0e8a043c3870d4e042203ec01900e206340ba8035035e2dc460781a3190e1adc5af852b077614e482e4071806a079c1e181e7006a0e8c03e823f00e21174049813b095e37240da407d82fa08fc0f181df03ce006401a807d010e024c09d905d0429024e120817d047e01c46bb81e303be371c81683931db1021e01a81e7074501c60f181df03ce006401a823f02fa3ccc038813b20ba01f41d1821480fb211c263407183ce01c4799817d047e078c0ef801920d201f4177848b02bd01f617d8e67050638940d8889480e300642578449027616a40b583e080330e0c00a8071037e006435a81c7040e07940c3842d167501c600a845b1b8e01c42128a990a4d01c600a80711b8e16ac0c38383003e1ad410382170c722ba401a888f091e12d47648a151c7901ce13e81e880e300546528019030e0e0c01a80730b56007c62b80f303ca26f4038403581b200d4660807380e6005201ac0d900fa018c01584051d9e00d42d5845b03fa33fc2ae811d024207d41df8c57078a021c28b8362810f116c072407d806a01ce22d8dc720ba0794290403581b200d422e806305e2310c08a8dc90c964174039829101ca168c0928f1d09fe082c10d8b8280e701cc17b80d9006a018c1788c4320ba11746e48115033101ce01a845d01b20bc462180631b92168c06c803505e2310c031848f15ee02f201ac03503c6037401580350276078c0f3815902163b242358e3e806b00ac00780d9091e01f401a85ef09521014039809306b203dc04381e907fa0ea42d180a700fe39247978c8881ef036401a84a9080a33fc08e80730056024c1ac88b90b46066c015848f1d5a029a049ccff02423e7420285ef01ba2e6470480b703ca103c7f083bf1e9a325a043c20f084616d201ac0930056123c01a820f1d5a02f201ac0930c9600ac04380d901ee0ffc04b8e491e6601fc01a82cd15e503de04b8e491e6601fc01a828706d61cac579409795ee2cea049c08703ca00ac07b83bf0c96041c724837106d63a0406c818d0b4631c45f38097099e024c175847d15e601fc6518139084204a2083c08703ca00ac07b83bf01b223940c68be71a720bac1b5834081ef036408385a2810f00ac06e823120722ba403f810a80fb00ac06c82cb03ba078403e8087207201fc5168b8108a603861a18670810f01f404380e101ee07840ee802b01b2123c2f784a9080a103c7f085b501ba) (q (ReplayFast.packedGroup 6 0x11b4628802501d205bc0c886d50d5e122c0558609009e2c7a037c02f16c201bc5a2835b0052000c039825b0cea1b4c269846c80df2d84063800308be01bc27a84c1199d01be5b080c1031601dc5ab82d308ea031c017800300e6134c5ae83450186126c2c1877f00de1b44236406f878e000c34486a31b0a0ad46bf8b1f008e2cbc03781c11be1031e01780c1000601cc0c584d316ca03245a28077018e2d5a064cb65019200a416c820908ee06bc35b8ec501de2c7a063c58508ea0b4c24d80c38db61b4c236402f8182000c0398ced0316134c148829b1d5a0a841518077005e2d7c5ab8adb03562cb4161847505962d845b2858509361b64351825d16ba0dac70984351e6103060018b628173093c0a1408b93ba26dc4f0808b105d029e19f833d160d02662038ae8812f2a6c5b182df16c1024e0858ae881230e8c63d402b80562432047c5b708462ba2044c95714be283c6f28c2d06a9021e0e3801480ff137c290402f968a38240178c7f016e41fa03ec00320fd01ce2278b6280e30e54412406f8bf23c6c26e4065a09219a437d8eca80af0a94079403f97a203645d3835715e100ee22084f309ee38e201ac2dd1c2e41fa018c389071500ae40280cf1141009e0ed8348802f412c61282848007000c01380650b5e00fc7038031002e00ac1f38f33006a015c0c4803a806b000c00b80311e66009c03285af07ce083c01581890316123c20b803507fe115a01ac02700ca000c01880171e6609fc015818b011242bc54f4031804e01940018189006207946654031802e00ac1df8017000601940138c471c0e16bc1f3802b0302136426d81890316123c03781bb0062158c7bb80711d1a15ec206841901f23ab401a4071804e01942d78df88063019400b802b0006062426d84d9004e16bc03781bb03ba311c13f8e070316003c2848ceb06ea42ac1b68e4900621a5c76e8091062d01be0f4822d03ee3e32032c065004e000c00b802b09b2136c1d28e091d5a0d644724065804e000c26c81890316003c0f2833b0461015e00180171e66009c01584d90316003c1d1843d067600fc793403b97a22ab201ac69713b628bc3ca89ea804f000c00b802b09b2136c0c4818b001e009c253849d094601e401a90af0076079454a856f0aee302c11c8311109e2a7a01dc003004e129c0c58017005600d48578079031210dc54a40358006009c251849d002e060426c84db0312062c007807f006a0bf41808216806b00d4013800309b2005c72481ff1e66062c25380790056136c0f281dd150a1a9c0e583bf210e3f8445480c108c900d6013800309b2005c72481ff00fe3ccc251849d094e00ac0c084db0312062c00780dd17323c5c0de86a704de3bfc7f0859711923df41f040278006005c01580270312025a013c003002e06240c5802700fd00c600184a5093e062c00790b709b2136c6ff882a802f015c240845d0062000c0c5800f09b2136c01d8853002e10c40c081571a42074c3878147007e0a640c4848f011a105c579803480af000c0c58eed002e057a01fc00309b2136c38b81e5205500ee00b800303163bb424e805700163ee40af40178006062c01d8e27041e00c422e818109b2136c0c4800f091e00fc0a384810e1e19040ab8f7703aa002c00b805710a610c415f841712ea023401ac88911a600d411a86651856148c480405788ba0764001403f8006062c776803b08ba136426d800f007e129c24e867f001a0cd48508a9a807f00c4001818b08ba136426d8189001e37e419c803f16c21a840328429054a047481e8b68807f0bc4206403b8062000c7038098806b06a446987db19a21f7a018c00303163bb422e84d909b606246548d6f04da3d74253849f001600347dc80311d6610a4226811d006a057c6fc833909fe15ec4728337011900d60018ca9093e1174136800b1f7206d465482e70006136c6b78031085204847b0811d094e117426c8eb3089a127c136800b1f7200347ae818b03020624007848f041e37e4118833909fe3abc2bd81e5066e17342b1846704e22d8420b8035011a2224469856514a500d620b803511a627cc1f889f8806b241c48083f10b16247a018c0031952127c22e826d00163ee42538d6f03163bb4018803b006a0e8c81683390d422db201dc003094e06243538231036900c60018ca9093e1174136800b1f72129c6b7818b1dda06241d580310d4e08c44084031800632a425383ab03122bdc24f845d04da002c7dc8d6f0316123c01a80310746406c5c940358006136c0c5800f03ca0962018c4170eb223b45b6882700620eb41018cd1146d00c64288cd11095009e167803d15a900665168b0680070064001802b08ba00d437a84ad007609d42648125006222c4644823f004e3fd4184800d06f100ee0018019065e000c015845d061e00d60188027000600ac00c828f006a0bc417a803b007e057c5b083d5062a012435b81b10876015a024c8a111360fa444f403f804e037201dc003005609840188027003211742d5859904ea08fc01d8bed007e174425f8e1d0a0500fe01885990b4a1284001802b004e117400c800f1e4a01ca01dc019000600ac147802705e200c42cc823f007e09d42d285ab041e128422e800f006a00ec06881751d8a07ec0e9827d17560234316403f993a08aa01dc00300560064147827517ce) (ReplayFast.packedGroup 6 0x326a0cdc1e70aee146c2ca817b0aea07840cd417b81ba05ea0cdc19b033b0844461419b918622bc60a890a833311641a34197800639da0c8c003124101160998044831b000c1e840fd886603f20c5c0030e2505062aa8140830f0a440cf41238006416a07ec441030d03a659682c30b71038e29e8cbd02720ed40918d3107c6038a04ccb71181a1ada020c5bf0b15008e32d86130c5e03a409785e30e0214c407e8e7b0aa21024056802308a2139402086110caa161c31a81970ada171200bc0170132180c45e401780a2005c45e87ff007a036a0bdce3d087e2ba2012c8bd0049005600a817a805300540144075802a01d2007c00f20f1062600a84c6830f003c0ce4181802a08ba0a4c00f029105fe00a8498803b003c00e40e5802a03920bcc015214105de00a841682db003c12f416b802a0ca20afc0151e41056600a8e0c82af00543dd4155802a2f6a0a9c00f2191054600a8e66828b00546f9413f801e3fc209ec00f154d04ee00a89528273003c687412d802a31c2094c015172d049e0078c80824b005474b411b801e306208ac01517e901e600a8078822300540c6410f802a1c6a086c0150f71042600a87be820f00543c84105801e112a07dc0150f3103e600a87b281ef00543f340f5802a1f42079c0150f9d03be00a87d281bf00543f040db802a1e9206cc0150fbd034600a87c6819700543f140c9802a1f92063c0150f95030e00a87bc817f00543e140b5802a1ea2058c0150fb902be00a879a815700543f640a9802a1e72052c0150f59028e00a878e813f00543d7409d802a1eaa04dc0150f3d025e00a87e8812700543e2408b802a1faa044c0150f91021e00a87cc80ff00543d3407b802a1e8a03bc0150f61003e00a800e80df38c42428a8280af125400f404d8a0e14bc1c68dcc808b04b4417402581ba024a00fc00511d5005600a802f003e1534001809b002a15740398b5f054611ba00fc01f0006009404d8b63002a061c24b8495005e01347c581cd03d2011404389e313b23304045404d804a0a4423582a313da28645af8cc11cc900be010802e808b026c0018b6300e60fcc5a2818702fe00540f4808701b60b7401a8d81211601642f9807b00ae2d840a988d2803f000c5b1801f0822009463d8c1d182e05fc15183e70cda19943318c2b092e18541b080450ea60e84037877b0111011604d800316c601cc1f98b45004a125c03b84d5008a175c02886110162180434482e91ada2d5c52988c7056601340b8401f80062d8c0128495000601cc04b817f002a2d8c012809b00fe1c7c43b88130112007c1f984df165e2d1432984ed09d6021c5ae81111cc220b203fc00300e600545b180250136125c1f98051168a330422f872500fe022204bc003004a026c00a8b63012e113c24b83f300de2d14044845f049609245ae8b571afa0f648714097804a000c5b184d5012e022424b806e805f2a6c01783ec812f3a3c3368663048e09243c38b4f049a0c1c235877d0ee609dc3b7406f80062d8c012817f1d1e19a432d866509aa00542f384df00de2d7404b81450c7619ec7058b4508be0e5c6be8e53010e398406d8d7105b9025e07485350d9213ac0e8408980062d8c0bf8077089e005411986330c1e195c0a281cd03d206bc04381c9037e2cec56d8b2f0426395a03bc47508ee2d5c2458b1e80df139c27486c8809f063c1af8f7e804b061c01281e503c200546b98b5f002a000c0bf80250136013c8358e171536008403982a31b49013e00180250a9a026c54b80b705462b6c23880fb0e9d00960c3818b02fe000c00a804f014a028c0178025010e06fc01a82dd164e10e46b880bf021a041403b806f011233fc79e8f8f1a8602a40cf88ea811301dc027818b02fe000c012808705ba00540df8b2701fe028c05f81dd005e23ac0448387046e0dea044c18b100e236c0978155047a19a4336865b0df622dc074844512b6046a03bc04f0006009404382dd02fe17cc01a8485002a077402b806f8316000c012808705ba051c027817f014602fc44780891d2231ec46d4057888210e46d883811e79009600a8057004a0f2c2d082c4804b062c00a81e900ae00940d38f8d10de433c5af4057802a000c0bf8d070069013e00a8003004a026c54d907f152e3dd401081c7034e04fc0398da503d23e341e98291054616b487183c116bd0096001817f0866013c2458e17002a117c5a28bc30049013e54b817f086600d40c58015005e021c7648ada8097000c12b4031871600c4196843c8067000c676402f83920a0a014c00f1be633ea002c0c1000601cc676818b09a600a454d8181004200bc0278b45000a0a4414d82a316be06ac165806f16ae0bfc025847500ee0c9c04b86d90936160c100805700660f940fc841f0815025e0d582cb0d120acc18280571e222d740f983d7165d01de0148003152d01be0148181000609aa002c02f009e382456d8b4500522a6c0108181000601cc2698005012e3e1423683d90da22d7412580af091617fc58f4005805e382456d8029153600840c080c1000601cc269846d0da21b5c3448163163e122c5ab8da5000a3a2c6288249009611d41598007013e027407484bd015602d2027c0291536000c2698bbf004900be03e8029805202dc56d402980de03d45a28029048a00bc033800300e6134c6d280051d16))) (q (q (ReplayFast.packedGroup 6 0x17bc2148121188600cc0a785b109fa15cc02c815b17322a6c046817880b300cc029ce2f02a9011e031840505f20c0c67f81211d9e011c02985170a3e0392029cecf1cf20552023c5ef189a089c030402f800616da016cd0702061492014c029005e011c56d802908be01640c28b2f015a2ad403981c305d22d5c0168391058615746e581c70b4210740b684df0732014c58f4059838630040168b3b02c2045458f40479c3e00a65b280b703860bcc5b08adb03860ba41658c0116ae11d40148b5d04ba0f1c352868d056a011c0af40298386300417482f3005a2ad4037820f036e0b742dc819300b241640e58029115101be0e18c010b0a0d7417482f3005a0e1c033812500de0214621817d02b1021606c817f004a28145f3866114b901be5ab8475049211543bc88a91d8a2b0c37486350de101866798cef00dd015e02b88ee802b033c1c782528023035c0198d070d9a0bb420180150b5a16a403080bb02920214008828d06e23f3a04ac39f01e900462cf859301ae100c0198d0700c202ec00882ed002a16b42d4809507722acc4fb4011859200446924149861a37bc72740bb81ae0b9415680610066005405d81491ed2021205dc5ad01ae100c17282ed002a16a41568033144243546fb406181ae0b9417680150b5a16a401982a907860aa44fb8ab300c202ea06bc0790b5a16a483f4015880a01e406b4005800a00520bfc005121d05ee002818882e300141ef416b800a3b220b1c0050301039600280e482b300140b54155800a05620a4c00507f504e60028354825b00144d44127800a04b2091c00511450446002893e820b001449140cb800a032a064c0050191031e00280c68187001406140a5800a029207fc005104503ee0028806812f001404b4093800a024a045c005011503ce00289b481d3001448a40e3800a24a206bc5a90b5a100420282651441034e08d848d0209034601983dc811f083c0474027950a009a05ac2a31645023e00b903880bf017c23580f280bf00f4471404180823bc202ac017078500c61189039092a2e32012c005022100260f280330522002401289c700622d7a004c025007a0a4401980dd00aa018c1348e2d001200347a1830915b21fc202ac0dd006600fc3ff4025800600f400b8033004a04ac1d98387041e1fdc0bb82350cd21ab440087ff10063f440f087f2809300cc2f584cc804b0a44012402b800a236a012c02511d2027401e8804804b17ac0018033004a06bc26683e7070e318446680a9007a1fda012c387002e083c0f281e7112639cc450401b83ca079c1da8387002e083c0f0802500362e6c0158e73102e10544af402b911e269c4108d5d12f9009600180330bd60f9c2d885750091006e0158e731c79005e01985eb0006079c0f281e11bc22be42dc82050aee0f9c7168387002e3a2409c801b173625a470186aa803700cc0f281e10006006c5b8401783ca00cc00181e100362dc4001801701d241fa00bc1e50066000c2dc8017080a079c57c8577004a0814716838702fe0f9c06e839d118a055c701803d102d005e01985eb024607940198003040a38b406e8af90ae615dc2f58de103ce1b8c02a84fd002d01561d980331fc2018c131831316b900ce0f380328097018c13340338aba03440258055000617ac2db85770066146c10b808f17160d445c4404b80960524088405580aa16b459d4055816a00cc02f80cf00aa146c06e855d1601017e05180d301c6101420080510a26146425f81270b5a0f9c019851b0fde1ff44018cf719d20ac43fa869b01ae017c359814708f2313c07f83cd06361574601880081c70154289851901a6130425f8127096a0f9c2a68805100e1fbc3fe81350bca36b4041865d0616113c37e40b580aa144c28c80d3098212fc09385ad07ce146c451887f113202d445084050802014444f8cf7056222440b180d6816b146c7c180ae80ab00cc28d8055016a038c1d088a081c7015428d87f0816b079c20280550a26146406984c1024e146c05a80af114622640d68050816b015428d889280ab079c28d85130a32034c26084bf0b5a00cc05a80fb00aa08743fb405587422364462809d111601540718d2881f7201c1d08922816b146c28c851301a6049c26081e701ba1014200805116b602d448e89051d920ac457e40b5880a014420085130a32034c25f8177024e055407d80b500f602a46748f031d51055628c851301a6049c25f851b0b5a05544688887042234a44608163828e078423c4155880a014420085ad07ce144c28d81ad11ae22040f082b119ee035c45d80e3828e11e2069c59319c5034628d80dc806700cc67181e711a6036c06885190a26049c00180330bd605ec1f385b7041e130448781e7120205543308c2105be23947df805081a314642898003006617ac0bd83e70b6e083c0f384bf0982243c44484b5111e24342f280d10476034c06d8665010632d4615816302e1034628985190982243c486817b07ce079c25f8889024e000c068903b13e2073c62d8e35055e09c43e080e30ffe00f44ed417b82f6079c28985190982243c09380db11a624040aa81331836179c11d86611842243433688e50cc63efc62d82d700a105ee0bd81e7043a234a0bdc51b1135012e28985190982012a019c51b1136066c32f86650aee16540f3851b006605dc0bd890f033a) (ReplayFast.packedGroup 6 0x1c00b80011756350435f86ad1f06229401e87531126003c6b1827102fa0044003801717562c840bd400f82fa24ea000c011000e005c4528001092e22840168d411f061b0430f800f007a1d4c4498463005e00d47e08b3a806b05f449b402f82fa0044001817b04ee03f401a400f9f062294406800f103634542358818801f3e0c4068d410d82187c7e08e73001d00b60088007002e144200ec0291689001e017801d02110006450802f000e042409a8001005a3e0c7e1894113360fd464f837c805b001c017882511420e844d240078022005c288801100020f9c00185b90a0a228400b88a5000e00b44498753020d00b60be80f90ab6041a003c017114a04d4768865d0d7e170c37d90da800300bc45085e50022001c09a8c3d19ea000400b803f1281000600088a1000e04d42f28c3d19ea2294235893302fa2aea000c8a1000e30f409a85e519ea0004016803708c6405a01bc8a1000e30f409a85e519ea3f1425c8037126e00fe0be8c1d112500de4508007026a179461e8cf5005a000c5e98bcf10fe34e45f382a505da2d1472f8a9a805b22840038fc5097204d42f28c3d19ea00bc008802d114a005c4a0899b1a2a01c2016c8a1000e30f4363866f1f8a12d42a6854f182e224c121838700062f5c6f486530559001e0178011000e2282000c02f0022228400080078212005c452802d147612ec07c817d02ad00062f28135187a3f1403686bf0d761af43638cf50b86170425c84b717d6197c35886430d2a045c08c808100020b8417182490542114c01f83cf056e351c349860b006e18940ca8101000e13ba01fc249007e0adc6a386890c1619cc312832104b500fe192867304b60c7c18e870c800f114c1508249007e00dc0b481ed000e010c15b868f0d121b7c3398199057202ca021c3cf064a1bc40cc403f8d261bdc15b8199079d00de31f814b02d100be24a85830022000c5c68221112602bc0f380031142004424a8b8d0bca04d4292858917ae30f467a817d1271007645088a7003a0fdc44d401d914e179409a8c3d193233d400e9038805b0e7c086400d81ba0032008c23f002100760be887e8023083c45088931a5a19b4361802f041e22844498d2d0cda1b0c3c1820f1142224c696866d0d8617a40018cc707ce437c45280d1005a004440e8797130d00464508893041e34b40128cc721be22941f3800301a2199c377816f0522004409680711782114470c401183c20f9c00180d1002208b4012803f029a34240ba817302822d4401b837d193a0af400e8c5f07ea0984230403f87ce000c068822d1d1a0df2017c3870f0500b61fb841b104900461f381a506f9003e0be8892801b05ac14080f28017010c0a140098ba205d477c40058012018c202800305f2002c67f811d1f3a3b3c00285ef001a0ea41d88873001e12cc2ca80111c922392008c36b06e23e9c0a485d2801f001400480dd00c61014001830305f2016c67f81211f3a17bc0078e2f079226ac3958bd9062d003e0048f9d001a0ec420283a9000a002c76780130f1100360048063080a000c18182f900b6002c67f811d1f3a0e1c7678177000a17bc2418151028a141401986cd0b2a37546d18297077e3e9c0168e6f0ba63d5429681cd001e00340bf80111c7a1ffc5018aa313f500466dc8910801f22946dc8892801b003c06e8177001a38f40678db91011003e0bb80e31b7200aa006c17715fe00346dc832a801b05dc3fb8a070bbe366446a400b8012101400580030b71002e00484050016000c677400b8bde00140048063080a005c0058ecf19fe047c00684a919e637ac0a88df4801b005c366811b005d002e0018302801300142f7800300163cd421580dd023e002400680331a0e35e422f83970b5a0044293815309ee014455f81b1103e0162006c05100162d7c005800f000a30e400680dd1ece41b420988a902b90036007800b0012001406e8f351ece000c00688a907b2011c01f8abf1b52301c19b404781ba3b1201fc8a5074e1fc2007c061000a002c7b385ef138e2c4c37080dd001b2d9c06e80a721062bfa004c0050006002c006805100f2037401f800900de0ab40294009855a0022006c00500163cd4001801100f2060a005c00b00a2000c006807901ae1b12006c00b000a03740308051000601e40278b448017003400280dd008e000c007800b11520e5c1898ec507622252005c00501ba0184005845f0a1d002e00280dd00c2143c33f800b0006011c0078029153600140288d07058e3e12007c0050bde100409584290d9a117c1cb811d001d00360308051052209545a2804b04d206ac21a800d030e0ebc19b406f82fe11ac488406180f201660bc8a9a808f01440018005076e011c03c800983ce037402980090276063a029c0dd0216063a023c00501ba000c019812b07660edc13181ab0626061c0858afe800b000c023800500b216b40294059808e01644bb820f044e08a4028817700f2049c54d806d015201ec3b080a480b300142cd804700a701e483f40058bde10a408f8f35008e063403c80050762014c362805080a73d4413481ab18ce38bc0068384800b3cd402c83bf188617bc214812100c2011c08e8f35031a014c03c85170a3e272c02886c517ee0a940128005001604fc25f872101a501860238079031a09940288b6115722d8a02cc04700f2)) (q (ReplayFast.packedGroup 6 0x94118822b006616542d0801303d200241a540018002078c00e800103c62d7c00080250016004405b81c90c9207141488015084d002e80c802500220a440b783ed0015008661c83a2803f117c72980171bcd0076003800c80370e5c0198a1e802b153c01b400f800e008c006c0110049001e00e800f00f2051401480050046000c00385eb002e00cc0f28557006213347738d8c800f00740118005001a0e1c00a80fb000e201200ac29100460074007806700f2006c1078005001a223c012816f070e0054381800103ba0ef40188361020a007c09c85e70cd2249463c88b4803f27d47608bb28037001400d8387003d006e0028015020a006c46c400f804600b40078a9a803b0304001802f006a00e400e80208073372c3244021805e2d1401a8023004a05bc14882a51b96050c745863b17f2124c30b8a9b10e22d3c7048b651d4e00841238adb00d210bc6f18ac3018a2d7201ac02f003a01f2017c023004a05bc05c402d841e01f2015c88f007208743818aab11a9009e001823f1681003600680a2804708fc001817d05ba00bc83f401b9d1e199c3218025001e006c50e814702cd006e0068015001e19844814015801a0e1c00a81370036009400890d511a1006e0068387002a179444780751f8605940074015804e00aa006c0250022003406480c7002a1d4c04b4015819217a41c383b502fe032c69d808b0036033c18c400d804a00440168089002a0ed4486800d01bd005601680890bce043c012801105220e1c07b8e8f0cd219bc00a83bd006a00040ee8023017d00d632c808901ee223c067850b1cf606e422380be802b00b4058400d802a0032016c0a9004f0e1c63d400f801e009c40280250022003c00283b70762202c40481770ffe1fdc0268800804f003c1c38e730fed007e3fb8e731009003e007801f121a007c1c38e7311a5007e007802700da014403580690252019c0128011070e000c00f8031005a31ec01588d11a82179425c8fc31a3e1afc35d844f09260abc35686991c6a0bfc14883e70806235c01a8361076a0dcc46e80e7019a04c201ac731070e0ef446a854d01d60c8c0f74031804a00442678be71a2a34e413c82bb077a0a940cb813c805b003c0138743004a05bc035806900ce000c83f8e091ba2033456d401f801e009c03680510252019c0128011070e007c0168c7b020a249c48184951fe500b669c82a50315007e01588df003e2362007c027025200940088387000600141db83b1001e00c4015802d11bd00c60188919125900c611a86690df600c448b80e9092a0102018c003175e038c016c49516c5003e094802500220a440bf89111226234c48485d9092a087c7f5800e804f00940088027000a0edc1d880db025202a403b809f009a01fa013c387004d007e7398d1911a500460088b5f0546007a008c0110a9a00b40188b65005a00d4000801f002211ac285817e806b007c008846b0a9a05f4107838703ba03ec01a83c302fe0014283803d00ed00d601e80c700ca024a018c03b1b95007e0be80c100ae233400f81650022001447488ab1ce5007e4668057000a007c24b80110a9a00d401883e7183a23a201ac113201900c64668057000a004400f85df006200d40228ec3198a017c4224035802203bc04a8c7a806323345f3809b003e015c002801111d2125c09b87531536314c14f8b44805b01f4008854d078600140be8003005a015c4c0402d80523ab2008c02d006a0094008803f03ca011c0ba8140805b00b41c3803f00620794000804700860374024402d807e079406e802c808700d46f68010805b00c4021803f006a00440128175028200040258df11a1200b2025c03f006a004401281750282000400185eb099a166c6f6802d98d63932013c0a91ce60272008c03f006200441bd81e703ca023a008c07d007e00c40258029000602dc008802d1c62121c02e80f1004d012e0128029007e00c4001855d0abe155c0f281e1005a18ac145800080930a8c726403f806a00c4025803f009200f404382210155012641f822110f900fe00180490062058c025803f1719012e00280e0809300d40b1820f0062012c01e883f0092024443a404b8006021c051812f046a19b436181eb01ee001401f8b628093001401f80c0808f00c4021c003152e0a841518b4500522d7a01fc49502e200f4055403b800a0f0a01cc21d11b900d611f803102fa00e40088034807308fc03e4035800635c40168029016900c601a88ed03ce0794476808f006208c42d680030c9200de012816f1c3100d6476800303ce07940478031009208c2018c003002e015c5a0402f802235c2016c2a107dd009e121824103e2009c0004011847e079c00881e30a4a02640004011832205f4112803b03be078c23c8d071c2d00360f28000800f04dc3fb40019136000c0008005000e224c0f388a5001a141c453400d8002001c44981e7000a00342928bd7092a229a003c0010246000c1198005000d003e099823d0cd21ab41cd80eb03ae09346a98631007209cc07680d4800f00c40008005114d000645080110002001c449800f0ea6229400b80f31a7605fa007c00101fd001e00080ff03ce2294450817d0002030c0888083026a39d4360861f0142019c008807c800302bc0088007002e22840008bab1f06003c406817d18f6224a007c8a10022) (ReplayFast.packedGroup 3 0x18009001a08fc00380010022001400b800f00160f0c00781af1e66007c0108bcc8017005c00283c30015004600681e7000206bc2928001000e0024006823f001e1ada004c00d047e001c004801300aa0042009c009001a08fc0038001035e004400b80dd02160e8c56f4011801a001c477800100ae088c0134009801a001c0f38001035e037400281af02160022006c0070019003e59d81af001e3ccc4328f15054606ca005c2a3167900262928018800f001c01180091e5a0002004c2ad000206bc05e801b0a0a002459d808f207207a40028c030055002605e8001035e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25293 : (runProg 6 (evenMask 217) (s25293,get4 s25293 0) p25293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h14 h18 h22 h40 h76 h78 h84 h86 h88 h92 h104 h106
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u82 := (R u92 (R u88 (R u84 Z1007 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u4 := (R (R (R (R (R Z6757 u18 18) u40 40) u68 68) u82 82) u104 104)
  have u19 := (R (R (R (R (R Z7181 u18 18) u40 40) u82 82) u83 83) u104 104)
  have u52 := (R (R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104) u116 116)
  have u3 := (R u19 (R u4 (R u1 Z91 1) 4) 19)
  have u17 := (R u49 (R u19 (R u1 Z827 1) 19) 49)
  have u51 := (R u52 (R u49 (R u19 Z2598 19) 49) 52)
  have good : Claims4 f s25293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4915 u14 14) u76 76) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1492,(R Z5735 u106 106),Z1492,Z1492⟩,Z2377,Z3318⟩,⟨⟨(R u15 Z302 15),(R (R Z5091 u14 14) u78 78),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1801,Z5859,Z1801,Z1801⟩,(R u113 Z2733 113),Z3644⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5165 u14 14) u78 78) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1975,(R (R Z7153 u40 40) u104 104),Z1975,Z1975⟩,(R u113 Z2958 113),Z3864⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5541,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2238 u111 111),Z7696,(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u127 Z3166 127),Z4690⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4975 u76 76),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u22 Z1515 22),Z5759,(R u22 Z1515 22),(R u22 Z1515 22)⟩,Z2499,Z3397⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5111 u14 14) u78 78),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u52 (R u4 Z1834 4) 52),(R (R Z6913 u18 18) u82 82),(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,Z2787,Z3688⟩,⟨⟨(R u79 Z744 79),(R (R Z5186 u14 14) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2093,(R (R Z7196 u18 18) u82 82),Z2093,Z2093⟩,(R Z3012 u106 106),(R Z4110 u76 76)⟩,⟨⟨Z1274,(R Z5568 u106 106),Z1274,Z1274⟩,⟨Z2255,(R (R Z7749 u40 40) u104 104),Z2255,Z2255⟩,Z3216,(R (R Z4759 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u20 20),(R Z5011 u76 76),(R (R u4 (R Z164 u3 3) 4) u20 20),(R (R u4 (R Z164 u3 3) 4) u20 20)⟩,⟨(R u92 (R u88 Z1649 88) 92),Z5787,(R u92 (R u88 Z1649 88) 92),(R u92 (R u88 Z1649 88) 92)⟩,(R u113 Z2534 113),Z3527⟩,⟨⟨(R u65 Z449 65),(R (R Z5130 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1918,(R (R Z7018 u40 40) u104 104),Z1918,Z1918⟩,(R u127 Z2837 127),Z3761⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5430,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2141,(R (R Z7246 u18 18) u82 82),Z2141,Z2141⟩,(R u127 Z3056 127),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z1321,(R Z5633 u106 106),Z1321,Z1321⟩,⟨(R Z2293 u76 76),(R (R Z7799 u40 40) u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u63 Z3238 63),(R Z4831 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5034 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1751,Z5833,Z1751,Z1751⟩,(R (R Z2593 u82 82) u116 116),Z3591⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z5148 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1948 u40 40),(R (R Z7051 u18 18) u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u49 Z2917 49),Z3826⟩,⟨⟨(R u22 Z1085 22),(R Z5514 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2189,(R (R (R (R Z7274 u18 18) u40 40) u82 82) u104 104),Z2189,Z2189⟩,(R Z3118 u116 116),Z4510⟩,⟨⟨(R u92 (R u84 Z1429 84) 92),Z5715,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2344 u111 111),Z7848,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u63 Z3270 63),Z4890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4919 u14 14) u76 76) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1496 u95 95),Z5742,(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R (R Z2396 u78 78) u106 106),Z3325⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,(R u113 Z2744 113),Z3661⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5172 u14 14) u78 78) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z2001 u40 40) u47 47),Z7158,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z2978,Z3875⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5545,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2243,(R (R Z7713 u40 40) u104 104),Z2243,Z2243⟩,Z3197,Z4722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4984 u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1539,(R Z5770 u106 106),Z1539,Z1539⟩,(R (R Z2504 u104 104) u111 111),Z3418⟩,⟨⟨Z406,(R (R Z5116 u14 14) u78 78),Z406,Z406⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z6985 u40 40) u104 104),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z2796,Z3716⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5190 u14 14) u78 78),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z2108,(R (R Z7216 u18 18) u82 82),Z2108,Z2108⟩,(R Z3016 u106 106),(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1285,Z5574,Z1285,Z1285⟩,⟨Z2259,Z7754,Z2259,Z2259⟩,Z3220,(R (R Z4763 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5015 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5800 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2538 113),Z3536⟩,⟨⟨Z459,(R (R Z5136 u14 14) u78 78),Z459,Z459⟩,⟨Z1923,Z7023,Z1923,Z1923⟩,(R u127 Z2847 127),Z3765⟩,⟨⟨(R u22 Z1025 22),Z5472,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2145,(R (R Z7252 u18 18) u82 82),Z2145,Z2145⟩,(R u127 Z3063 127),(R (R Z4186 u14 14) u78 78)⟩,⟨⟨(R u92 Z1330 92),Z5639,(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2303,(R (R Z7821 u40 40) u104 104),Z2303,Z2303⟩,(R u127 Z3249 127),Z4855⟩⟩,⟨⟨⟨(R u22 Z250 22),(R (R Z5040 u76 76) u106 106),(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1760 u106 106),(R Z5840 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u52 Z2658 52),Z3616⟩,⟨⟨(R u15 Z518 15),(R (R Z5153 u14 14) u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1957,(R (R Z7121 u40 40) u104 104),Z1957,Z1957⟩,(R u49 Z2929 49),Z3830⟩,⟨⟨(R (R u22 (R Z1099 u18 18) 22) u24 24),Z5521,(R (R u22 (R Z1099 u18 18) 22) u24 24),(R (R u22 (R Z1099 u18 18) 22) u24 24)⟩,⟨(R Z2214 u47 47),(R (R Z7281 u18 18) u82 82),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u63 Z3136 63),Z4554⟩,⟨⟨(R u92 (R Z1443 u76 76) 92),Z5721,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,Z2349,(R u63 Z3274 63),Z4901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4959 u76 76) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1501,Z5748,Z1501,Z1501⟩,Z2454,Z3351⟩,⟨⟨(R u79 Z341 79),(R (R Z5103 u14 14) u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1818,Z6897,Z1818,Z1818⟩,Z2756,Z3668⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5176 u14 14) u78 78) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z2024 u104 104) u111 111),Z7165,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z2990,Z3883⟩,⟨⟨Z1236,(R Z5552 u106 106),Z1236,Z1236⟩,⟨Z2247,Z7722,Z2247,Z2247⟩,Z3208,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z5003 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R Z1552 u78 78) u86 86),Z5775,(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,(R u113 Z2525 113),Z3437⟩,⟨⟨(R u1 Z426 1),(R (R Z5121 u14 14) u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1873,Z6996,Z1873,Z1873⟩,(R Z2804 u86 86),Z3733⟩,⟨⟨(R u15 Z765 15),Z5420,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2130 u106 106),(R (R Z7222 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u63 Z3025 63),(R (R Z4147 u14 14) u78 78)⟩,⟨⟨Z1294,Z5581,Z1294,Z1294⟩,⟨Z2273,Z7762,Z2273,Z2273⟩,Z3224,(R (R Z4767 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z5020 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5813,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u52 (R u49 Z2543 49) 52),Z3542⟩,⟨⟨(R Z481 u14 14),(R (R Z5140 u14 14) u78 78),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1931,Z7033,Z1931,Z1931⟩,Z2855,Z3793⟩,⟨⟨Z1065,(R Z5491 u106 106),Z1065,Z1065⟩,⟨Z2149,(R (R Z7260 u18 18) u82 82),Z2149,Z2149⟩,(R Z3094 u28 28),Z4418⟩,⟨⟨(R (R Z1364 u28 28) u31 31),(R Z5665 u106 106),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2319 u47 47),(R (R Z7826 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u127 Z3257 127),(R Z4861 u106 106)⟩⟩,⟨⟨⟨Z277,(R Z5045 u76 76),Z277,Z277⟩,⟨Z1765,(R Z5847 u106 106),Z1765,Z1765⟩,(R u52 (R (R Z2672 u20 20) u51 51) 52),Z3620⟩,⟨⟨(R u79 Z551 79),(R (R Z5157 u14 14) u78 78),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1967,(R (R Z7130 u40 40) u104 104),Z1967,Z1967⟩,(R u113 Z2940 113),Z3842⟩,⟨⟨(R (R Z1153 u24 24) u31 31),Z5532,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2223,(R (R Z7286 u18 18) u82 82),Z2223,Z2223⟩,(R u127 Z3151 127),Z4634⟩,⟨⟨(R Z1471 u31 31),(R Z5725 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,Z2354,(R u127 Z3294 127),(R (R (R Z4907 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4969 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1507,Z5752,Z1507,Z1507⟩,(R (R Z2478 u40 40) u47 47),Z3359⟩,⟨⟨Z349,(R (R Z5107 u14 14) u78 78),Z349,Z349⟩,⟨(R u4 Z1827 4),(R (R Z6908 u18 18) u82 82),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u22 Z2773 22),Z3680⟩,⟨⟨(R u15 Z735 15),(R (R Z5182 u14 14) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2083,(R (R Z7191 u18 18) u82 82),Z2083,Z2083⟩,Z3002,Z4034⟩,⟨⟨Z1262,Z5558,Z1262,Z1262⟩,⟨Z2251,Z7736,Z2251,Z2251⟩,Z3212,(R (R Z4753 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5007 u76 76),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1629 u28 28) u31 31),Z5783,(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,(R u113 Z2530 113),Z3500⟩,⟨⟨(R u65 Z440 65),(R (R Z5125 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1899,(R (R Z7009 u40 40) u104 104),Z1899,Z1899⟩,(R u63 Z2814 63),Z3756⟩,⟨⟨(R u79 Z793 79),(R Z5424 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2137,(R (R Z7239 u18 18) u82 82),Z2137,Z2137⟩,(R u127 Z3045 127),(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R Z1311 u28 28),Z5599,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2289 u106 106),(R (R Z7777 u40 40) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3228,(R Z4819 u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5027 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1735,(R Z5820 u106 106),Z1735,Z1735⟩,(R u49 Z2549 49),Z3566⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5144 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1941,(R (R Z7044 u18 18) u82 82),Z1941,Z1941⟩,(R u88 Z2889 88),Z3810⟩,⟨⟨(R Z1072 u86 86),Z5504,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2153,(R (R Z7267 u18 18) u82 82),Z2153,Z2153⟩,Z3109,Z4482⟩,⟨⟨(R (R Z1393 u83 83) u95 95),Z5708,(R (R Z1393 u83 83) u95 95),(R (R Z1393 u83 83) u95 95)⟩,⟨Z2329,Z7833,Z2329,Z2329⟩,(R u63 Z3266 63),(R Z4883 u106 106)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z5054 u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1797,(R Z5851 u106 106),Z1797,Z1797⟩,(R u49 Z2719 49),Z3637⟩,⟨⟨(R Z562 u76 76),(R (R Z5161 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1971 u104 104),Z7136,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2952 113),Z3854⟩,⟨⟨Z1171,Z5536,Z1171,Z1171⟩,⟨Z2230,(R (R Z7472 u40 40) u104 104),Z2230,Z2230⟩,(R u127 Z3162 127),(R Z4662 u106 106)⟩,⟨⟨Z1481,Z5731,Z1481,Z1481⟩,Z2362,(R u127 Z3299 127),(R (R (R Z4911 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4916 u14 14) u76 76) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1493,(R Z5736 u106 106),Z1493,Z1493⟩,Z2382,Z3319⟩,⟨⟨(R u15 Z308 15),(R (R Z5092 u14 14) u78 78),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1808,Z5860,Z1808,Z1808⟩,(R u113 Z2738 113),Z3645⟩,⟨⟨(R u15 Z634 15),(R (R Z5168 u14 14) u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1976 u104 104),(R (R Z7154 u40 40) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2961,Z3866⟩,⟨⟨(R u88 Z1216 88),Z5542,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2240 u111 111),(R (R Z7698 u40 40) u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3177,Z4710⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4976 u76 76),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u22 Z1518 22),Z5760,(R u22 Z1518 22),(R u22 Z1518 22)⟩,(R (R Z2501 u104 104) u111 111),Z3399⟩,⟨⟨(R u88 Z382 88),(R (R Z5112 u14 14) u78 78),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u52 (R u4 Z1838 4) 52),(R (R Z6915 u18 18) u82 82),(R u52 (R u4 Z1838 4) 52),(R u52 (R u4 Z1838 4) 52)⟩,Z2790,Z3697⟩,⟨⟨(R u79 Z747 79),(R (R Z5187 u14 14) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2095,(R (R Z7197 u18 18) u82 82),Z2095,Z2095⟩,Z3013,(R Z4118 u76 76)⟩,⟨⟨Z1280,(R Z5569 u106 106),Z1280,Z1280⟩,⟨Z2256,(R (R Z7750 u40 40) u104 104),Z2256,Z2256⟩,Z3217,(R (R Z4760 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u20 20),(R Z5012 u76 76),(R (R u4 (R Z165 u3 3) 4) u20 20),(R (R u4 (R Z165 u3 3) 4) u20 20)⟩,⟨(R u92 (R u88 Z1650 88) 92),Z5788,(R u92 (R u88 Z1650 88) 92),(R u92 (R u88 Z1650 88) 92)⟩,(R u113 Z2535 113),Z3528⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1919,(R (R Z7020 u40 40) u104 104),Z1919,Z1919⟩,(R u127 Z2840 127),Z3762⟩,⟨⟨(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),Z5454,(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z940 u3 3) u17 17) 19) u20 20) u51 51)⟩,⟨Z2142,(R (R Z7247 u18 18) u82 82),Z2142,Z2142⟩,(R u127 Z3057 127),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z1324,(R Z5634 u106 106),Z1324,Z1324⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7801 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u63 Z3241 63),Z4834⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5036 u76 76) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1754,Z5835,Z1754,Z1754⟩,(R u113 Z2632 113),Z3613⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5149 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1950 u40 40),(R (R Z7052 u18 18) u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u49 Z2920 49),Z3827⟩,⟨⟨(R u22 Z1086 22),Z5517,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2197,(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),Z2197,Z2197⟩,Z3124,(R Z4526 u106 106)⟩,⟨⟨(R u92 (R u84 Z1431 84) 92),Z5716,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,(R Z2345 u111 111),(R u63 Z3271 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4920 u14 14) u76 76) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1497 u95 95),Z5743,(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R (R Z2397 u78 78) u106 106),Z3326⟩,⟨⟨(R u79 Z331 79),(R (R Z5098 u14 14) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1814,Z5872,Z1814,Z1814⟩,(R u113 Z2745 113),Z3663⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5173 u14 14) u78 78) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z7159,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,Z2981,Z3880⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z5547,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2244,(R (R Z7714 u40 40) u104 104),Z2244,Z2244⟩,Z3199,Z4726⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4991 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5771 u106 106),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,(R (R Z2505 u104 104) u111 111),Z3420⟩,⟨⟨(R u1 Z411 1),(R (R Z5117 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6993,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R Z2801 u86 86),Z3718⟩,⟨⟨Z758,(R (R Z5191 u14 14) u78 78),Z758,Z758⟩,⟨Z2121,(R (R Z7217 u18 18) u82 82),Z2121,Z2121⟩,(R Z3017 u106 106),(R (R Z4138 u14 14) u78 78)⟩,⟨⟨Z1286,Z5576,Z1286,Z1286⟩,⟨Z2260,Z7755,Z2260,Z2260⟩,Z3221,(R (R Z4764 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5016 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5801 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2540 113),Z3538⟩,⟨⟨Z462,(R (R Z5137 u14 14) u78 78),Z462,Z462⟩,⟨Z1924,Z7026,Z1924,Z1924⟩,(R u127 Z2849 127),Z3767⟩,⟨⟨(R Z1049 u17 17),(R Z5474 u106 106),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2146,(R (R Z7255 u18 18) u82 82),Z2146,Z2146⟩,Z3068,Z4378⟩,⟨⟨(R Z1339 u82 82),(R Z5656 u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2304,(R (R Z7822 u40 40) u104 104),Z2304,Z2304⟩,(R u127 Z3250 127),Z4856⟩⟩,⟨⟨⟨(R u22 Z259 22),(R (R Z5041 u76 76) u106 106),(R u22 Z259 22),(R u22 Z259 22)⟩,⟨Z1761,(R Z5841 u106 106),Z1761,Z1761⟩,(R u52 Z2664 52),Z3617⟩,⟨⟨(R u15 Z519 15),(R (R Z5154 u14 14) u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1958,Z7123,Z1958,Z1958⟩,(R u49 Z2930 49),Z3831⟩,⟨⟨(R (R u22 Z1100 22) u24 24),Z5522,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2217,(R (R Z7282 u18 18) u82 82),Z2217,Z2217⟩,(R u63 Z3137 63),(R Z4562 u106 106)⟩,⟨⟨Z1447,Z5722,Z1447,Z1447⟩,Z2350,(R u127 Z3291 127),Z4902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4962 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1502 22),Z5749,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R (R Z2475 u40 40) u47 47),Z3352⟩,⟨⟨(R u79 Z343 79),(R (R Z5104 u14 14) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1820,(R (R Z6902 u18 18) u82 82),Z1820,Z1820⟩,(R u22 Z2757 22),Z3670⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7166,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,Z2992,Z3885⟩,⟨⟨Z1238,Z5554,Z1238,Z1238⟩,⟨Z2248,Z7723,Z2248,Z2248⟩,Z3209,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5004 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,(R u113 Z2526 113),Z3464⟩,⟨⟨Z429,(R (R Z5122 u14 14) u78 78),Z429,Z429⟩,⟨Z1894,Z6997,Z1894,Z1894⟩,(R Z2805 u86 86),Z3735⟩,⟨⟨(R u15 Z766 15),Z5421,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2131 u106 106),(R (R Z7225 u18 18) u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u63 Z3030 63),(R (R Z4150 u14 14) u78 78)⟩,⟨⟨Z1295,Z5583,Z1295,Z1295⟩,⟨Z2274,Z7764,Z2274,Z2274⟩,Z3225,Z4799⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5022 u76 76) u106 106),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5814,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u52 (R u49 Z2544 49) 52),Z3543⟩,⟨⟨(R Z482 u14 14),(R (R (R Z5141 u14 14) u78 78) u106 106),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1932,(R (R Z7040 u18 18) u82 82),Z1932,Z1932⟩,Z2859,Z3794⟩,⟨⟨Z1069,(R Z5492 u106 106),Z1069,Z1069⟩,⟨Z2150,(R (R Z7263 u18 18) u82 82),Z2150,Z2150⟩,Z3100,Z4446⟩,⟨⟨(R u92 Z1370 92),(R Z5673 u106 106),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2326,(R (R Z7828 u40 40) u104 104),Z2326,Z2326⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127),Z4864⟩⟩,⟨⟨⟨Z286,(R Z5051 u76 76),Z286,Z286⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z5848 u106 106),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2700,Z3632⟩,⟨⟨(R u79 Z555 79),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1968,Z7131,Z1968,Z1968⟩,(R u113 Z2943 113),Z3847⟩,⟨⟨(R u88 Z1158 88),Z5533,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2224,(R (R Z7288 u18 18) u82 82),Z2224,Z2224⟩,(R u127 Z3152 127),Z4635⟩,⟨⟨Z1478,Z5727,Z1478,Z1478⟩,Z2356,(R u127 Z3295 127),(R (R (R Z4908 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4971 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u22 Z1509 22),(R Z5754 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R (R Z2479 u40 40) u47 47),Z3378⟩,⟨⟨Z353,(R (R (R Z5108 u14 14) u78 78) u106 106),Z353,Z353⟩,⟨(R u52 (R u4 Z1828 4) 52),(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,Z2774,Z3682⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5183 u14 14) u78 78),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z2084,(R (R Z7192 u18 18) u82 82),Z2084,Z2084⟩,Z3004,Z4035⟩,⟨⟨Z1267,Z5565,Z1267,Z1267⟩,⟨Z2252,(R (R Z7741 u40 40) u104 104),Z2252,Z2252⟩,Z3213,(R (R Z4754 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5008 u76 76),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1630 u24 24) u31 31),Z5784,(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u113 Z2531 113),Z3505⟩,⟨⟨(R u65 Z441 65),(R (R Z5127 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1900,Z7012,Z1900,Z1900⟩,(R u63 Z2815 63),Z3758⟩,⟨⟨(R u79 Z794 79),Z5425,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2138,(R (R (R (R Z7241 u18 18) u40 40) u82 82) u104 104),Z2138,Z2138⟩,(R u127 Z3049 127),(R (R Z4158 u14 14) u78 78)⟩,⟨⟨(R u92 Z1315 92),(R Z5601 u106 106),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7778 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3229,Z4822⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5028 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1736,(R Z5821 u106 106),Z1736,Z1736⟩,(R u113 Z2572 113),Z3575⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5145 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1942,(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),Z1942,Z1942⟩,(R u88 Z2900 88),Z3811⟩,⟨⟨(R Z1074 u86 86),Z5506,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2154,(R (R Z7270 u18 18) u82 82),Z2154,Z2154⟩,(R u92 Z3110 92),(R Z4486 u106 106)⟩,⟨⟨(R u92 Z1421 92),(R Z5710 u106 106),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2338,Z7836,Z2338,Z2338⟩,(R u63 Z3267 63),(R Z4884 u106 106)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R Z5055 u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1798,(R Z5852 u106 106),Z1798,Z1798⟩,(R u113 Z2727 113),Z3639⟩,⟨⟨(R u4 Z580 4),(R (R Z5162 u14 14) u78 78),(R u4 Z580 4),(R u4 Z580 4)⟩,⟨(R Z1972 u104 104),(R (R Z7138 u40 40) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2953 113),Z3860⟩,⟨⟨(R (R Z1181 u83 83) u95 95),Z5537,(R (R Z1181 u83 83) u95 95),(R (R Z1181 u83 83) u95 95)⟩,⟨Z2235,(R (R Z7690 u40 40) u104 104),Z2235,Z2235⟩,(R u127 Z3163 127),(R Z4667 u106 106)⟩,⟨⟨Z1482,(R Z5732 u106 106),Z1482,Z1482⟩,Z2365,(R u127 Z3300 127),(R (R (R Z4912 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4917 u14 14) u76 76) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1494 u95 95),(R Z5737 u106 106),(R Z1494 u95 95),(R Z1494 u95 95)⟩,Z2388,Z3320⟩,⟨⟨(R u15 Z309 15),(R (R Z5093 u14 14) u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1809,Z5864,Z1809,Z1809⟩,(R u113 Z2739 113),Z3649⟩,⟨⟨(R u79 Z656 79),(R (R Z5169 u14 14) u78 78),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1977,(R (R Z7156 u40 40) u104 104),Z1977,Z1977⟩,Z2965,Z3868⟩,⟨⟨(R u88 Z1217 88),Z5543,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2241 u111 111),(R (R Z7705 u40 40) u104 104),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3194,Z4714⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4978 u76 76),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1530,(R Z5761 u106 106),Z1530,Z1530⟩,(R (R Z2502 u104 104) u111 111),Z3410⟩,⟨⟨(R u88 Z393 88),(R (R Z5113 u14 14) u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1846,(R (R Z6916 u18 18) u82 82),Z1846,Z1846⟩,Z2791,Z3701⟩,⟨⟨(R u79 Z748 79),(R (R Z5188 u14 14) u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2102,(R (R Z7198 u18 18) u82 82),Z2102,Z2102⟩,(R Z3014 u106 106),(R Z4119 u76 76)⟩,⟨⟨Z1282,(R Z5571 u106 106),Z1282,Z1282⟩,⟨Z2257,(R (R Z7752 u40 40) u104 104),Z2257,Z2257⟩,Z3218,(R (R (R Z4761 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u20 20),(R Z5013 u76 76),(R (R u4 (R Z166 u3 3) 4) u20 20),(R (R u4 (R Z166 u3 3) 4) u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5792,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2536 113),Z3530⟩,⟨⟨(R u65 Z452 65),(R (R Z5134 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1920,(R (R Z7021 u40 40) u104 104),Z1920,Z1920⟩,(R u127 Z2841 127),Z3763⟩,⟨⟨(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R Z5457 u106 106),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51),(R (R (R u19 (R (R Z941 u3 3) u17 17) 19) u20 20) u51 51)⟩,⟨Z2143,(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),Z2143,Z2143⟩,(R u127 Z3061 127),(R (R Z4178 u14 14) u78 78)⟩,⟨⟨(R u92 Z1326 92),(R Z5636 u106 106),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2295,Z7813,Z2295,Z2295⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63),Z4835⟩⟩,⟨⟨⟨Z244,(R (R Z5038 u76 76) u106 106),Z244,Z244⟩,⟨Z1757,(R Z5838 u106 106),Z1757,Z1757⟩,(R u113 Z2634 113),Z3614⟩,⟨⟨Z512,(R (R (R Z5150 u14 14) u78 78) u106 106),Z512,Z512⟩,⟨Z1955,(R (R Z7075 u40 40) u104 104),Z1955,Z1955⟩,(R u49 Z2921 49),Z3828⟩,⟨⟨(R u22 Z1096 22),Z5518,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2198,(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),Z2198,Z2198⟩,(R u63 Z3127 63),Z4538⟩,⟨⟨(R u92 (R u84 Z1435 84) 92),Z5717,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,(R Z2347 u111 111),(R u63 Z3272 63),Z4898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4952 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1499 u95 95),Z5745,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R (R Z2399 u78 78) u106 106),Z3327⟩,⟨⟨(R u79 Z335 79),(R (R Z5099 u14 14) u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1815,(R (R Z6884 u18 18) u82 82),Z1815,Z1815⟩,Z2750,Z3665⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5174 u14 14) u78 78) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,Z7162,Z2015,Z2015⟩,Z2984,Z3881⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z5548,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,(R (R Z7716 u40 40) u104 104),Z2245,Z2245⟩,Z3200,Z4730⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4998 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1548 u86 86),(R Z5772 u106 106),(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u49 Z2518 49),Z3432⟩,⟨⟨(R u1 Z414 1),(R (R Z5118 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R Z6994 u40 40) u104 104),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R Z2802 u86 86),Z3719⟩,⟨⟨(R u15 Z763 15),(R (R Z5192 u14 14) u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2122,(R (R Z7218 u18 18) u82 82),Z2122,Z2122⟩,Z3018,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨Z1287,Z5577,Z1287,Z1287⟩,⟨Z2261,Z7758,Z2261,Z2261⟩,Z3222,(R (R Z4765 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5017 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5811,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2541,Z3539⟩,⟨⟨Z463,(R (R Z5138 u14 14) u78 78),Z463,Z463⟩,⟨Z1929,Z7030,Z1929,Z1929⟩,(R u127 Z2850 127),Z3773⟩,⟨⟨Z1063,Z5484,Z1063,Z1063⟩,⟨Z2147,(R (R Z7256 u18 18) u82 82),Z2147,Z2147⟩,Z3071,Z4398⟩,⟨⟨Z1341,Z5659,Z1341,Z1341⟩,⟨(R Z2317 u47 47),(R (R Z7823 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u127 Z3253 127),Z4857⟩⟩,⟨⟨⟨(R u22 Z263 22),(R Z5043 u76 76),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R Z1762 u106 106),(R Z5842 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u52 (R (R Z2670 u20 20) u51 51) 52),Z3618⟩,⟨⟨(R u15 Z531 15),(R (R Z5155 u14 14) u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1959,Z7127,Z1959,Z1959⟩,(R u49 Z2932 49),Z3832⟩,⟨⟨(R (R u22 (R Z1102 u18 18) 22) u24 24),(R Z5525 u106 106),(R (R u22 (R Z1102 u18 18) 22) u24 24),(R (R u22 (R Z1102 u18 18) 22) u24 24)⟩,⟨Z2218,(R (R Z7283 u18 18) u82 82),Z2218,Z2218⟩,(R u63 Z3139 63),Z4574⟩,⟨⟨Z1452,Z5723,Z1452,Z1452⟩,Z2351,(R u127 Z3292 127),Z4903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4964 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1504,Z5750,Z1504,Z1504⟩,(R (R Z2476 u40 40) u47 47),Z3355⟩,⟨⟨(R u79 Z344 79),(R (R Z5105 u14 14) u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u4 Z1822 4),(R (R Z6906 u18 18) u82 82),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u22 Z2768 22),Z3672⟩,⟨⟨(R u15 Z728 15),(R (R Z5180 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z2027 u104 104) u111 111),Z7169,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,Z2995,Z3886⟩,⟨⟨Z1254,Z5555,Z1254,Z1254⟩,⟨Z2249,Z7726,Z2249,Z2249⟩,Z3210,(R (R Z4744 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5005 u76 76) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),Z5777,(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,(R u113 Z2527 113),Z3465⟩,⟨⟨(R u65 Z434 65),(R (R Z5123 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1896,Z6999,Z1896,Z1896⟩,Z2806,Z3742⟩,⟨⟨(R u15 Z767 15),Z5422,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2133 u106 106),(R (R Z7226 u18 18) u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u63 Z3031 63),(R (R Z4152 u14 14) u78 78)⟩,⟨⟨Z1298,Z5585,Z1298,Z1298⟩,⟨Z2276,Z7765,Z2276,Z2276⟩,Z3226,Z4815⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5025 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1723,(R Z5818 u106 106),Z1723,Z1723⟩,(R u49 Z2546 49),Z3553⟩,⟨⟨(R Z484 u14 14),(R (R Z5142 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1933,(R (R Z7042 u18 18) u82 82),Z1933,Z1933⟩,(R u52 Z2860 52),Z3799⟩,⟨⟨(R Z1070 u86 86),(R Z5493 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2151,(R (R Z7264 u18 18) u82 82),Z2151,Z2151⟩,(R u92 Z3101 92),Z4466⟩,⟨⟨(R u92 Z1371 92),(R Z5687 u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨Z2327,(R (R Z7829 u40 40) u104 104),Z2327,Z2327⟩,Z3264,Z4867⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z5052 u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z5849 u106 106),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u49 Z2706 49),Z3633⟩,⟨⟨(R u79 Z556 79),(R (R Z5159 u14 14) u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1969,Z7132,Z1969,Z1969⟩,(R u113 Z2946 113),Z3848⟩,⟨⟨(R u88 Z1159 88),Z5534,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2225,(R (R Z7289 u18 18) u82 82),Z2225,Z2225⟩,(R u127 Z3153 127),(R Z4654 u106 106)⟩,⟨⟨Z1479,Z5728,Z1479,Z1479⟩,Z2359,(R u127 Z3296 127),(R (R (R Z4909 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4972 u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1511 22),Z5757,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2492,Z3392⟩,⟨⟨(R u4 Z354 4),(R (R Z5109 u14 14) u78 78),(R u4 Z354 4),(R u4 Z354 4)⟩,⟨(R u52 Z1832 52),(R (R Z6911 u18 18) u82 82),(R u52 Z1832 52),(R u52 Z1832 52)⟩,Z2781,Z3684⟩,⟨⟨(R u79 Z742 79),(R (R Z5184 u14 14) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2089,(R (R Z7193 u18 18) u82 82),Z2089,Z2089⟩,Z3006,Z4046⟩,⟨⟨Z1268,(R Z5566 u106 106),Z1268,Z1268⟩,⟨Z2253,Z7744,Z2253,Z2253⟩,Z3214,(R (R Z4757 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z5009 u76 76),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),Z5785,(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,(R u113 Z2532 113),Z3506⟩,⟨⟨(R u65 Z446 65),(R (R Z5128 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1901,Z7014,Z1901,Z1901⟩,(R u63 Z2826 63),Z3759⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5427,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z2139,(R (R Z7243 u18 18) u82 82),Z2139,Z2139⟩,(R u127 Z3050 127),(R (R (R Z4162 u14 14) u78 78) u106 106)⟩,⟨⟨(R u92 Z1317 92),Z5606,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z7780 u40 40) u104 104),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3234 63),Z4823⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5029 u76 76) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1737,(R Z5822 u106 106),Z1737,Z1737⟩,(R u113 Z2573 113),Z3578⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5146 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1943,(R (R Z7047 u18 18) u82 82),Z1943,Z1943⟩,(R (R Z2906 u104 104) u116 116),Z3813⟩,⟨⟨Z1075,Z5508,Z1075,Z1075⟩,⟨Z2155,(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),Z2155,Z2155⟩,(R u92 Z3113 92),Z4494⟩,⟨⟨(R u92 (R u84 Z1422 84) 92),Z5713,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2342 u111 111),Z7839,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u63 Z3268 63),(R Z4885 u106 106)⟩⟩,⟨⟨⟨(R (R Z299 u78 78) u86 86),(R Z5056 u76 76),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1799,Z5857,Z1799,Z1799⟩,(R u113 Z2731 113),Z3641⟩,⟨⟨(R Z588 u28 28),(R (R Z5163 u14 14) u78 78),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R Z1973 u104 104),(R (R Z7145 u40 40) u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u113 Z2955 113),Z3861⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5538,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2236 u111 111),Z7691,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u127 Z3164 127),Z4679⟩,⟨⟨Z1490,(R Z5733 u106 106),Z1490,Z1490⟩,(R Z2373 u14 14),Z3316,(R (R (R Z4913 u14 14) u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u17 17),(R (R (R Z4918 u14 14) u76 76) u78 78),(R (R (R u1 Z18 1) u3 3) u17 17),(R (R (R u1 Z18 1) u3 3) u17 17)⟩,⟨(R Z1495 u95 95),Z5741,(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R Z2395 u106 106),Z3324⟩,⟨⟨(R u15 Z320 15),(R (R Z5094 u14 14) u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1812,Z5869,Z1812,Z1812⟩,(R u113 Z2743 113),Z3651⟩,⟨⟨(R u79 Z657 79),(R (R Z5171 u14 14) u78 78),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z7157 u40 40) u104 104),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z2977,Z3874⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),(R Z5544 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2242,(R (R Z7712 u40 40) u104 104),Z2242,Z2242⟩,Z3196,Z4715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4980 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1533,(R Z5768 u106 106),Z1533,Z1533⟩,(R Z2503 u111 111),Z3413⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R Z5114 u14 14) u78 78),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6939 u40 40) u104 104),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2793,Z3706⟩,⟨⟨(R u79 Z751 79),(R (R Z5189 u14 14) u78 78),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R (R Z7200 u18 18) u82 82),Z2107,Z2107⟩,(R Z3015 u106 106),(R (R Z4130 u14 14) u78 78)⟩,⟨⟨Z1283,Z5573,Z1283,Z1283⟩,⟨Z2258,(R (R Z7753 u40 40) u104 104),Z2258,Z2258⟩,Z3219,(R (R Z4762 u14 14) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z5014 u76 76) u106 106),Z194,Z194⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5798 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2537 113),Z3531⟩,⟨⟨Z455,(R (R Z5135 u14 14) u78 78),Z455,Z455⟩,⟨Z1922,Z7022,Z1922,Z1922⟩,(R u127 Z2846 127),Z3764⟩,⟨⟨Z1023,Z5462,Z1023,Z1023⟩,⟨Z2144,(R (R Z7251 u18 18) u82 82),Z2144,Z2144⟩,(R u127 Z3062 127),(R (R Z4182 u14 14) u78 78)⟩,⟨⟨(R u92 Z1327 92),(R Z5637 u106 106),(R u92 Z1327 92),(R u92 Z1327 92)⟩,⟨Z2300,(R (R Z7819 u40 40) u104 104),Z2300,Z2300⟩,(R u127 Z3248 127),(R Z4852 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5039 u76 76) u106 106),Z247,Z247⟩,⟨(R Z1759 u106 106),(R Z5839 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2645 u83 83) u116 116),Z3615⟩,⟨⟨(R u15 Z513 15),(R (R Z5152 u14 14) u78 78),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1956,Z7118,Z1956,Z1956⟩,(R u49 Z2926 49),Z3829⟩,⟨⟨(R (R u22 (R Z1097 u18 18) 22) u24 24),Z5520,(R (R u22 (R Z1097 u18 18) 22) u24 24),(R (R u22 (R Z1097 u18 18) 22) u24 24)⟩,⟨(R Z2212 u47 47),(R (R Z7278 u18 18) u82 82),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u63 Z3128 63),Z4550⟩,⟨⟨(R u92 (R u84 Z1438 84) 92),(R Z5718 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,Z2348,(R u63 Z3273 63),Z4899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4955 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1500,Z5747,Z1500,Z1500⟩,(R (R Z2400 u78 78) u106 106),Z3328⟩,⟨⟨(R u79 Z340 79),(R (R Z5100 u14 14) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1817,(R (R Z6894 u40 40) u104 104),Z1817,Z1817⟩,Z2753,Z3666⟩,⟨⟨(R Z669 u78 78),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z2019,Z7163,Z2019,Z2019⟩,Z2989,Z3882⟩,⟨⟨Z1235,Z5550,Z1235,Z1235⟩,⟨Z2246,(R (R Z7717 u40 40) u104 104),Z2246,Z2246⟩,Z3201,(R (R (R Z4733 u14 14) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5002 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5773 u106 106),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,(R (R u49 (R Z2524 u17 17) 49) u51 51),Z3434⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1871,Z6995,Z1871,Z1871⟩,(R Z2803 u86 86),Z3722⟩,⟨⟨(R u15 Z764 15),Z5418,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2125,(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),Z2125,Z2125⟩,(R u63 Z3024 63),(R (R Z4146 u14 14) u78 78)⟩,⟨⟨Z1288,Z5580,Z1288,Z1288⟩,⟨Z2262,Z7759,Z2262,Z2262⟩,Z3223,(R (R Z4766 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5019 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5812,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u52 (R u49 Z2542 49) 52),Z3540⟩,⟨⟨Z475,(R (R Z5139 u14 14) u78 78),Z475,Z475⟩,⟨Z1930,Z7032,Z1930,Z1930⟩,(R u127 Z2852 127),Z3774⟩,⟨⟨Z1064,(R Z5488 u106 106),Z1064,Z1064⟩,⟨Z2148,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z2148,Z2148⟩,(R u52 Z3085 52),Z4406⟩,⟨⟨(R u19 Z1361 19),Z5661,(R u19 Z1361 19),(R u19 Z1361 19)⟩,⟨(R Z2318 u47 47),(R (R Z7825 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3254 127),Z4860⟩⟩,⟨⟨⟨(R Z269 u14 14),(R Z5044 u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1763 u106 106),(R Z5844 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u52 (R (R Z2671 u20 20) u51 51) 52),Z3619⟩,⟨⟨(R u79 Z550 79),(R (R Z5156 u14 14) u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1960,Z7128,Z1960,Z1960⟩,Z2935,Z3837⟩,⟨⟨Z1129,Z5528,Z1129,Z1129⟩,⟨Z2219,(R (R Z7285 u18 18) u82 82),Z2219,Z2219⟩,(R u63 Z3140 63),Z4575⟩,⟨⟨(R Z1470 u31 31),Z5724,(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2353,(R u127 Z3293 127),(R (R (R Z4906 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4968 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1505 22),Z5751,(R u22 Z1505 22),(R u22 Z1505 22)⟩,(R Z2477 u47 47),Z3357⟩,⟨⟨(R u79 Z346 79),(R (R Z5106 u14 14) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u52 Z1826 52),(R (R Z6907 u18 18) u82 82),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u22 Z2769 22),Z3677⟩,⟨⟨(R u15 Z732 15),(R (R Z5181 u14 14) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7172,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,Z2998,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R Z1260 u17 17),Z5556,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2250,(R (R Z7734 u40 40) u104 104),Z2250,Z2250⟩,Z3211,(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5006 u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),Z5779,(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,(R u113 Z2529 113),Z3498⟩,⟨⟨(R u65 Z437 65),(R (R Z5124 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1897,Z7000,Z1897,Z1897⟩,(R u63 Z2808 63),Z3746⟩,⟨⟨(R u15 Z768 15),Z5423,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2134 u106 106),(R (R Z7238 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3037 63),(R (R Z4154 u14 14) u78 78)⟩,⟨⟨Z1307,Z5598,Z1307,Z1307⟩,⟨Z2285,(R (R Z7776 u40 40) u104 104),Z2285,Z2285⟩,Z3227,Z4816⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5026 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1733,(R Z5819 u106 106),Z1733,Z1733⟩,(R u49 Z2547 49),Z3561⟩,⟨⟨(R Z485 u14 14),(R (R Z5143 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1934,(R (R Z7043 u18 18) u82 82),Z1934,Z1934⟩,(R (R Z2883 u24 24) u40 40),Z3800⟩,⟨⟨(R Z1071 u86 86),Z5503,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2152,(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),Z2152,Z2152⟩,(R u92 Z3107 92),Z4470⟩,⟨⟨(R u92 Z1377 92),Z5703,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2328,(R (R Z7832 u40 40) u104 104),Z2328,Z2328⟩,(R u63 Z3265 63),(R Z4869 u106 106)⟩⟩,⟨⟨⟨(R Z296 u86 86),(R Z5053 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1796,(R Z5850 u106 106),Z1796,Z1796⟩,(R u49 Z2707 49),Z3635⟩,⟨⟨(R u79 Z557 79),(R (R Z5160 u14 14) u78 78),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1970,Z7133,Z1970,Z1970⟩,(R u113 Z2947 113),Z3849⟩,⟨⟨(R u88 Z1165 88),(R Z5535 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2229,(R (R Z7292 u18 18) u82 82),Z2229,Z2229⟩,(R u127 Z3154 127),(R Z4658 u106 106)⟩,⟨⟨Z1480,Z5730,Z1480,Z1480⟩,Z2360,(R u127 Z3298 127),(R (R (R Z4910 u14 14) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4973 u76 76),Z35,Z35⟩,⟨Z1513,Z5758,Z1513,Z1513⟩,Z2493,Z3395⟩,⟨⟨(R u4 Z364 4),(R (R Z5110 u14 14) u78 78),(R u4 Z364 4),(R u4 Z364 4)⟩,⟨(R u4 Z1833 4),(R (R Z6912 u18 18) u82 82),(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2782,Z3686⟩,⟨⟨(R u79 Z743 79),(R (R Z5185 u14 14) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2090,(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),Z2090,Z2090⟩,Z3009,(R Z4107 u76 76)⟩,⟨⟨Z1273,(R Z5567 u106 106),Z1273,Z1273⟩,⟨Z2254,Z7746,Z2254,Z2254⟩,Z3215,(R (R Z4758 u14 14) u78 78)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u20 20),(R Z5010 u76 76),(R (R u4 (R Z162 u3 3) 4) u20 20),(R (R u4 (R Z162 u3 3) 4) u20 20)⟩,⟨(R u92 (R u88 Z1643 88) 92),Z5786,(R u92 (R u88 Z1643 88) 92),(R u92 (R u88 Z1643 88) 92)⟩,(R u113 Z2533 113),Z3525⟩,⟨⟨(R u65 Z447 65),(R (R Z5129 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1906,(R (R Z7017 u40 40) u104 104),Z1906,Z1906⟩,(R u127 Z2834 127),Z3760⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5428,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2140,(R (R Z7244 u18 18) u82 82),Z2140,Z2140⟩,(R u127 Z3051 127),(R (R Z4170 u14 14) u78 78)⟩,⟨⟨(R u92 Z1318 92),Z5607,(R u92 Z1318 92),(R u92 Z1318 92)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7798 u40 40) u104 104),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3237 63),Z4825⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5032 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1750,Z5832,Z1750,Z1750⟩,(R u113 Z2575 113),Z3589⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5147 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1944,(R (R Z7048 u18 18) u82 82),Z1944,Z1944⟩,Z2912,Z3823⟩,⟨⟨(R u22 Z1084 22),Z5510,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2156,(R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104),Z2156,Z2156⟩,(R u92 Z3116 92),Z4498⟩,⟨⟨(R u92 (R u84 Z1425 84) 92),Z5714,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2343 u111 111),Z7845,(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u63 Z3269 63),(R Z4888 u106 106)⟩⟩,⟨⟨⟨Z300,(R (R Z5088 u14 14) u78 78),Z300,Z300⟩,⟨Z1800,Z5858,Z1800,Z1800⟩,(R u113 Z2732 113),Z3642⟩,⟨⟨Z618,(R (R Z5164 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1974 u104 104),(R (R Z7152 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u113 Z2956 113),Z3863⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5539,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2237 u111 111),Z7692,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u127 Z3165 127),Z4682⟩,⟨⟨Z1491,(R Z5734 u106 106),Z1491,Z1491⟩,Z2376,Z3317,(R (R (R (R Z4914 u14 14) u76 76) u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25293 ok25293)
