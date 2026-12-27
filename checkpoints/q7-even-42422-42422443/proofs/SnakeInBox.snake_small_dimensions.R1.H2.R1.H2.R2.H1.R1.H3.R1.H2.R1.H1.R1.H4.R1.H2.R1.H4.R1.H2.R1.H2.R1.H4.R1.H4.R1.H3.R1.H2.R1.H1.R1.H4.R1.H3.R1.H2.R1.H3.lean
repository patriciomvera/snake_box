import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s21249 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449835259330035736) (lf 57349) (lf 57349)) (node (lf 1035927981531660455) (lf 860285396368900132) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1117015867253227672) (lf 801731996492890150) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980484317)) (node (node (lf 1206980094371930122) (lf 102266258800686) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 122609640030256) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 1062964968028782640) (lf 942183) (lf 942183)) (lf 3440925)) (node (node (lf 1677910023) (lf 131956025983066) (lf 1677910023) (lf 1677910023)) (node (lf 2072763) (lf 1062972121162809418) (lf 2072763) (lf 2072763)) (lf 16980484331) (lf 3490135)) (node (node (lf 10537312397) (lf 12818571332) (lf 10537312397) (lf 10537312397)) (node (lf 1513271052884099088) (lf 945837291111579668) (lf 1513271052884099088) (lf 1513271052884099088)) (lf 139104933028069) (lf 95667175669776))) (node (node (node (lf 4630618117) (lf 1277980) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 105014367158308) (lf 11342766245) (lf 11342766245)) (node (lf 9224371956933029675162) (lf 990883183661203494) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958079)) (node (node (lf 9731956875) (lf 138550143057966) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 990896933328093234) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 1062950674377605176) (lf 7315693637) (lf 7315693637)) (lf 3309863)) (node (node (lf 1261038683667218452) (lf 8855401031261475225664) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1581121) (lf 1098999268176199772) (lf 1581121) (lf 1581121)) (lf 16040943823) (lf 3228003)) (node (node (lf 1269903) (lf 860285394758287372) (lf 1269903) (lf 1269903)) (node (lf 133604958691475) (lf 81370840432660) (lf 133604958691475) (lf 133604958691475)) (lf 16577880279) (lf 7822284257551779889168))) (node (node (node (lf 1237127) (lf 7896134290838605381660) (lf 1237127) (lf 1237127)) (node (lf 1400973) (lf 1004423674323501094) (lf 1400973) (lf 1400973)) (node (lf 123709890977949) (lf 101159633616944) (lf 123709890977949) (lf 123709890977949)) (lf 17249050849)) (node (node (lf 87970662170764) (lf 113262180548666) (lf 87970662170764) (lf 87970662170764)) (node (lf 35737953558569) (lf 1004423675531460664) (lf 35737953558569) (lf 35737953558569)) (node (lf 16040911015) (lf 134148204068932) (lf 16040911015) (lf 16040911015)) (lf 3440955)) (node (node (lf 6107144219) (lf 119861129461846) (lf 6107144219) (lf 6107144219)) (node (lf 1468229559387799623) (lf 738667309266403340) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 111225898279995991998988336) (lf 3277173)) (node (node (lf 4362346513) (lf 860277698713649172) (lf 4362346513) (lf 4362346513)) (node (lf 51132995510293) (lf 747687705076613156) (lf 51132995510293) (lf 51132995510293)) (lf 16712114361) (lf 8855446040869469945872))) (node (node (node (lf 2885787659) (lf 9150404808059149271080) (lf 2885787659) (lf 2885787659)) (node (lf 131403384938639) (lf 122606955855914) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827031) (lf 134148203774000) (lf 1827031) (lf 1827031)) (lf 3244301)) (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (node (lf 864792845495894168) (lf 134153237332036) (lf 864792845495894168) (lf 864792845495894168)) (lf 16040960235) (lf 3211591)) (node (node (lf 51129237020685) (lf 8265096221399022469198) (lf 51129237020685) (lf 51129237020685)) (node (lf 1695823) (lf 76971183210508) (lf 1695823) (lf 1695823)) (lf 16443662515) (lf 3506559)) (node (node (lf 1315106069458231300) (lf 945860935041040404) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 47834326425623) (lf 828752498369429540) (lf 47834326425623) (lf 47834326425623)) (lf 68727732019293) (lf 102264782405656)))) (node (node (node (node (lf 155655) (lf 123155503644696) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 105014366863396) (lf 1384489) (lf 1384489)) (node (lf 51133398278171) (lf 990883183661023270) (lf 51133398278171) (lf 51133398278171)) (lf 2105591)) (node (node (lf 9731940491) (lf 123156980039726) (lf 9731940491) (lf 9731940491)) (node (lf 102816619585683) (lf 129749620351024) (lf 102816619585683) (lf 102816619585683)) (node (lf 1925349) (lf 134148204068912) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 12282175639) (lf 105565330604086) (lf 12282175639) (lf 12282175639)) (node (lf 16980123805) (lf 14966128720) (lf 16980123805) (lf 16980123805)) (lf 1135039063399416036) (lf 3539291)) (node (node (lf 8117288054694580748428) (lf 122609640030271) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 63227757764691) (lf 1098959680723877908) (lf 63227757764691) (lf 63227757764691)) (lf 1135043461982863588) (lf 8855220860888101011472))) (node (node (node (lf 1155205) (lf 123155772080156) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1098983323445657636) (lf 1400875) (lf 1400875)) (node (lf 53332555817045) (lf 1062940778773151782) (lf 53332555817045) (lf 53332555817045)) (lf 8658067577)) (node (node (lf 11745222795) (lf 8855446057362144362542) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1062972119552196658) (lf 101717107957911) (lf 101717107957911)) (node (lf 6778560549) (lf 9003002001051137835064) (lf 6778560549) (lf 6778560549)) (lf 3309867)) (node (node (lf 10268893333) (lf 116562057658446) (lf 10268893333) (lf 10268893333)) (node (lf 96718788228421268019740704) (lf 134153237332072) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16040714415) (lf 3178857)) (node (node (lf 1826967) (lf 105012756250636) (lf 1826967) (lf 1826967)) (node (lf 981902380739747986) (lf 9002956945263654748180) (lf 981902380739747986) (lf 981902380739747986)) (lf 16577650871) (lf 9150449830861283524624))) (node (node (node (lf 1384583) (lf 8855220874082240544808) (lf 1384583) (lf 1384583)) (node (lf 1941669) (lf 1062972118746890278) (lf 1941669) (lf 1941669)) (node (lf 1008927827197329564) (lf 945857082320945200) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 17248952545)) (node (node (lf 3422773267) (lf 123157785346106) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136297) (lf 12818366532) (lf 66524279136297) (lf 66524279136297)) (node (lf 66527500754985) (lf 115455700910160) (lf 66527500754985) (lf 66527500754985)) (lf 3375425)) (node (node (lf 10537361547) (lf 138552827412566) (lf 10537361547) (lf 10537361547)) (node (lf 58829979639883) (lf 9002749775282748817420) (lf 58829979639883) (lf 58829979639883)) (lf 140753663541484) (lf 3424633)) (node (node (lf 10805813393) (lf 105013292957716) (lf 10805813393) (lf 10805813393)) (node (lf 16443416787) (lf 9002776810074652622884) (lf 16443416787) (lf 16443416787)) (lf 8389615723) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 9150449844055423057960) (lf 5033385995) (lf 5033385995)) (node (lf 1071961176664227982) (lf 105015306240048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555735073) (lf 129749620408368) (lf 53332555735073) (lf 53332555735073)) (lf 3490065)) (node (node (lf 83418980732527781374738436) (lf 116562057658446) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1116998273120665752) (lf 122609640030278) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040943819) (lf 3244363)) (node (node (lf 10478164980977407000588) (lf 8265123242996786741326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 43435743043599) (lf 738671705970737172) (lf 43435743043599) (lf 43435743043599)) (lf 16846315699) (lf 7084234350616960499728)) (node (node (lf 125355601207428) (lf 105013293416468) (lf 125355601207428) (lf 125355601207428)) (node (lf 12618104422856248573974) (lf 1062939679261229092) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 68727329366109) (lf 119856968712216)))) (node (node (node (node (lf 1138821) (lf 92369446043676) (lf 1138821) (lf 1138821)) (node (lf 31339370061863) (lf 909832139095752740) (lf 31339370061863) (lf 31339370061863)) (node (lf 50033349713947) (lf 828753595465138214) (lf 50033349713947) (lf 50033349713947)) (lf 2056439)) (node (node (lf 702640716170477700) (lf 7822284274044454305838) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 102266796662930) (lf 134155384815664) (lf 102266796662930) (lf 102266796662930)) (node (lf 1990891) (lf 990893079265837112) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 14429642887) (lf 116561118134336) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 122609640210514) (lf 532543) (lf 532543)) (lf 7584210991) (lf 3408225)) (node (node (lf 188431) (lf 1004384090159480844) (lf 188431) (lf 188431)) (node (lf 63228026183699) (lf 9002839851673342902292) (lf 63228026183699) (lf 63228026183699)) (lf 1135043461982748884) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 8265006121918684200988) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966965346314) (lf 860288695038050342) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 68725718605853) (lf 990885382684278826) (lf 68725718605853) (lf 68725718605853)) (lf 8658034801)) (node (node (lf 13892968591) (lf 1490998) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 122607895085112) (lf 100617327796375) (lf 100617327796375)) (node (lf 134156258156708) (lf 1098989367538040900) (lf 134156258156708) (lf 134156258156708)) (lf 3162419)) (node (node (lf 10805780629) (lf 131955220676686) (lf 10805780629) (lf 10805780629)) (node (lf 178127595274309) (lf 6051198665889813790732) (lf 178127595274309) (lf 178127595274309)) (lf 62129856946257) (lf 3342697)) (node (node (lf 1318945) (lf 1004418175020449804) (lf 1318945) (lf 1318945)) (node (lf 1744981) (lf 1062930883168501780) (lf 1744981) (lf 1744981)) (lf 70926621122665) (lf 123154966773776))) (node (node (node (lf 11342651537) (lf 1376296) (lf 11342651537) (lf 11342651537)) (node (lf 1433647) (lf 105014769516586) (lf 1433647) (lf 1433647)) (node (lf 1135030266232471708) (lf 1098979471933243440) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162371)) (node (node (lf 12013707411) (lf 116561118134336) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 14965932100) (lf 66524816023577) (lf 66524816023577)) (node (lf 13282160193960349040680) (lf 1099008059235991656) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3547567)) (node (node (lf 12550627467) (lf 138553095848026) (lf 12550627467) (lf 12550627467)) (node (lf 1486246156383641610) (lf 76970377740300) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 7852679251) (lf 3219847)) (node (node (lf 15100813465) (lf 860288693830090772) (lf 15100813465) (lf 15100813465)) (node (lf 134704470319253) (lf 909817289648767012) (lf 134704470319253) (lf 134704470319253)) (lf 16980599027) (lf 7084306412609045069848))) (node (node (node (lf 13624254603) (lf 123156577386536) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622097) (lf 12818350128) (lf 35737416622097) (lf 35737416622097)) (node (lf 12987084341976450596896) (lf 111057654333488) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326229)) (node (node (lf 117108525670533) (lf 117661971955796) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 129757338239046) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15772246187) (lf 3539279)) (node (node (lf 10537361549) (lf 8265123247394833252438) (lf 10537361549) (lf 10537361549)) (node (lf 122059683872910) (lf 747678905225494548) (lf 122059683872910) (lf 122059683872910)) (lf 68727597867109) (lf 85771570872336)) (node (node (lf 56628540203047) (lf 1098983322371915796) (lf 56628540203047) (lf 56628540203047)) (node (lf 2040023) (lf 909817291662245924) (lf 2040023) (lf 2040023)) (lf 14020102025498824900700) (lf 138548666662936)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 122606553006116) (lf 57727649128485) (lf 57727649128485)) (node (lf 138003542139091) (lf 91264834371622) (lf 138003542139091) (lf 138003542139091)) (lf 2023663)) (node (node (lf 5301739535) (lf 9150449847353957941294) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376620322962) (lf 105015306403890) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7852597349) (lf 909828285167910968) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 31337759301653) (lf 131954281152576) (lf 31337759301653) (lf 31337759301653)) (node (lf 1581247) (lf 120959097700444) (lf 1581247) (lf 1581247)) (lf 16175194347) (lf 3514795)) (node (node (lf 1319055) (lf 860280996711710732) (lf 1319055) (lf 1319055)) (node (lf 12470512453668838203410) (lf 1098959680724041748) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 7986798647) (lf 131951059927056))) (node (node (node (lf 4764852231) (lf 123155772080156) (lf 4764852231) (lf 4764852231)) (node (lf 1053944579064422538) (lf 105014501097510) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 68725718556701) (lf 828760191729549360) (lf 68725718556701) (lf 68725718556701)) (lf 8657969217)) (node (node (lf 44533509398541) (lf 131953610063926) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651925142) (lf 105015709139000) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274535) (lf 990907372917112900) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 1319065) (lf 123159530176596) (lf 1319065) (lf 1319065)) (node (lf 1459221260487139332) (lf 9002677717688710758412) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 70926084186193) (lf 3285391)) (node (node (lf 6509830173) (lf 122604942589964) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158341) (lf 6789149506826970382372) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710259417144) (lf 8855364976076177129488))) (node (node (node (lf 756688309946728580) (lf 138549740404776) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 61026184060967) (lf 1004418177033715754) (lf 61026184060967) (lf 61026184060967)) (node (lf 778327) (lf 115454224400432) (lf 778327) (lf 778327)) (lf 3293443)) (node (node (lf 12013756563) (lf 1687630) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 12818645060) (lf 136902151184567) (lf 136902151184567)) (lf 7315742763) (lf 3260741)) (node (node (lf 1286173) (lf 136355548954736) (lf 1286173) (lf 1286173)) (node (lf 119860593516682) (lf 828739301813977100) (lf 119860593516682) (lf 119860593516682)) (lf 7718199347) (lf 3441021)) (node (node (lf 8265006124671490523280) (lf 122605479182356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 134705007206549) (lf 1062939679261065252) (lf 134705007206549) (lf 134705007206549)) (lf 16846315707) (lf 95667712540696))) (node (node (node (lf 7453250302387237781643) (lf 7822347321140702724136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446953) (lf 122609103093808) (lf 62126769446953) (lf 62126769446953)) (node (lf 843877) (lf 6979977264) (lf 843877) (lf 843877)) (lf 3522841)) (node (node (lf 954846693886673028) (lf 138552693194836) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856947) (lf 1004418179181199434) (lf 16845856947) (lf 16845856947)) (lf 13429788193594314408036) (lf 3227987)) (node (node (lf 10805813397) (lf 122605479125012) (lf 10805813397) (lf 10805813397)) (node (lf 62127843434513) (lf 828743699055116308) (lf 62127843434513) (lf 62127843434513)) (lf 13724936101522781798484) (lf 92368640737296)) (node (node (lf 10847144912193109417990) (lf 860280998322323492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1745049) (lf 1062939679261524004) (lf 1745049) (lf 1745049)) (lf 17249050861) (lf 9150404799263056248856))))) (node (node (node (node (node (lf 90117) (lf 113259898847256) (lf 90117) (lf 90117)) (node (lf 1035923583082487942) (lf 1004400584444756004) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1794139) (lf 828753594659766310) (lf 1794139) (lf 1794139)) (lf 9445872513900345131228)) (node (node (lf 1206980094170578948) (lf 105564793733166) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 63225878470707) (lf 120959097602096) (lf 63225878470707) (lf 63225878470707)) (node (lf 942187) (lf 1098993765584617520) (lf 942187) (lf 942187)) (lf 3473693)) (node (node (lf 3691192343) (lf 131956428636256) (lf 3691192343) (lf 3691192343)) (node (lf 16980074653) (lf 1099000918181838922) (lf 16980074653) (lf 16980074653)) (lf 16175177957) (lf 3539287)) (node (node (lf 121506572181645) (lf 14965850175) (lf 121506572181645) (lf 121506572181645)) (node (lf 1513271053890756624) (lf 990873288056373268) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 139104933028053) (lf 7822203192758487072784))) (node (node (node (lf 2483200005) (lf 113260167282716) (lf 2483200005) (lf 2483200005)) (node (lf 12416524455) (lf 122606553202724) (lf 12416524455) (lf 12416524455)) (node (lf 9224371956933029609626) (lf 909818391173873702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1827007)) (node (node (lf 9731956871) (lf 8265069182209072152622) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 105015306682418) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315693605) (lf 1098979471933440056) (lf 7315693605) (lf 7315693605)) (lf 3326247)) (node (node (lf 1261038684137005078) (lf 8855446067257749012544) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 11806208975238511067168) (lf 1099000919389798492) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 16040943791) (lf 3260771)) (node (node (lf 1564827) (lf 1004400582834143244) (lf 1564827) (lf 1564827)) (node (lf 133605092909203) (lf 1062930883168305172) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247) (lf 7896071233846752313360))) (node (node (node (lf 1368199) (lf 95668786282536) (lf 1368199) (lf 1368199)) (node (lf 1941675) (lf 105014501376038) (lf 1941675) (lf 1941675)) (node (lf 121510733455517) (lf 101159767834672) (lf 121510733455517) (lf 121510733455517)) (lf 17249050817)) (node (node (lf 1204243) (lf 116560715481146) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 105015709335608) (lf 35737953558553) (lf 35737953558553)) (node (lf 16577781927) (lf 1099008059235991620) (lf 16577781927) (lf 16577781927)) (lf 3506491)) (node (node (lf 6107127819) (lf 123159664394326) (lf 6107127819) (lf 6107127819)) (node (lf 1468229558850871302) (lf 738667310071709708) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 140753663541484) (lf 3309941)) (node (node (lf 6509830161) (lf 1004392886789505044) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045589) (lf 765702099828031524) (lf 64327672045589) (lf 64327672045589)) (lf 17249018041) (lf 9150666003643397701648))) (node (node (node (lf 5033271307) (lf 105564391079976) (lf 5033271307) (lf 5033271307)) (node (lf 855780147877691534) (lf 1062972119015325738) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827023) (lf 5369282608) (lf 1827023) (lf 1827023)) (lf 3293453)) (node (node (lf 46730922074131) (lf 1966192) (lf 46730922074131) (lf 46730922074131)) (node (lf 1116998273120780456) (lf 134155384815684) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 16846266603) (lf 3342663)) (node (node (lf 10477894764999764770828) (lf 9150539936938691559502) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 44535523139655) (lf 990868890010025996) (lf 44535523139655) (lf 44535523139655)) (lf 16577880275) (lf 3539327)) (node (node (lf 1315106069458231300) (lf 1004418175557320724) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 65426780905495) (lf 9002839860469435924516) (lf 65426780905495) (lf 65426780905495)) (lf 70926889558125) (lf 105563317338136)))) (node (node (node (node (lf 155659) (lf 131951596797976) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 122606552907812) (lf 26940786663461) (lf 26940786663461)) (node (lf 67626206978123) (lf 91266444820518) (lf 67626206978123) (lf 67626206978123)) (lf 2105583)) (node (node (lf 10537246859) (lf 131953073193006) (lf 10537246859) (lf 10537246859)) (node (lf 133603213631667) (lf 129755190755376) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990885) (lf 1099008059235991600) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 12282159251) (lf 7822284278442500816950) (lf 12282159251) (lf 12282159251)) (node (lf 2072733) (lf 134155384815696) (lf 2072733) (lf 2072733)) (lf 1957999) (lf 3277149)) (node (node (lf 270363) (lf 122610311200831) (lf 270363) (lf 270363)) (node (lf 63228026200147) (lf 828743699860488212) (lf 63228026200147) (lf 63228026200147)) (lf 1135043461982863572) (lf 9150368766067990708240))) (node (node (node (lf 1220741) (lf 131951865233436) (lf 1220741) (lf 1220741)) (node (lf 32438747488267) (lf 1099000915631702052) (lf 32438747488267) (lf 32438747488267)) (node (lf 68725987057755) (lf 828755793683021866) (lf 68725987057755) (lf 68725987057755)) (lf 8658067569)) (node (node (lf 13892706443) (lf 9150666020136072118318) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1098983324385181746) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443613413) (lf 1062950674377801784) (lf 16443613413) (lf 16443613413)) (lf 3326251)) (node (node (lf 1253527) (lf 117661569302606) (lf 1253527) (lf 1253527)) (node (lf 12953526433) (lf 134155384815720) (lf 12953526433) (lf 12953526433)) (lf 8855513644349823500462) (lf 3211625)) (node (node (lf 1564815) (lf 122604942295052) (lf 1564815) (lf 1564815)) (node (lf 1089988771796639890) (lf 990873288862040084) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 9150697582724241866934) (lf 113259361976336))) (node (node (node (lf 1187973) (lf 100066832859176) (lf 1187973) (lf 1187973)) (node (lf 15906152589) (lf 1099000915765919782) (lf 15906152589) (lf 15906152589)) (node (lf 9298167940976811344028) (lf 990893079265738800) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 17248952513)) (node (node (lf 5570453523) (lf 131953878499386) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136281) (lf 14965850180) (lf 66524279136281) (lf 66524279136281)) (node (lf 66528037642281) (lf 1098999263142838352) (lf 66528037642281) (lf 66528037642281)) (lf 3440961)) (node (node (lf 14698127515) (lf 123159932829786) (lf 14698127515) (lf 14698127515)) (node (lf 50033081278475) (lf 6789149493632830849036) (lf 50033081278475) (lf 50033081278475)) (lf 17181843694) (lf 3449251)) (node (node (lf 12953329821) (lf 122605479002132) (lf 12953329821) (lf 12953329821)) (node (lf 14295916693) (lf 828752495148138532) (lf 14295916693) (lf 14295916693)) (lf 8389615707) (lf 8264843990133075312664))) (node (node (node (lf 5033517067) (lf 113260972589096) (lf 5033517067) (lf 5033517067)) (node (lf 35737416622121) (lf 122607492284464) (lf 35737416622121) (lf 35737416622121)) (node (lf 12986944728738600452128) (lf 134148203790384) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178773)) (node (node (lf 10182981044251920580612) (lf 123159127523406) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 122610311200838) (lf 1531963) (lf 1531963)) (lf 16040943787) (lf 3342667)) (node (node (lf 10478164982626875768844) (lf 8855419053356566134862) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 100949364644900102929465358) (lf 738671707312914452) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16309182643) (lf 83572547584016)) (node (node (lf 1368103) (lf 122605479460884) (lf 1368103) (lf 1368103)) (node (lf 1108007568553951382) (lf 1098968476817063972) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 114852675792889672658419804) (lf 123155503644696)))) (node (node (node (node (lf 1204357) (lf 92369446043676) (lf 1204357) (lf 1204357)) (node (lf 57727649128487) (lf 1004413778584485924) (lf 57727649128487) (lf 57727649128487)) (node (lf 104576584825608357357961242) (lf 828753596270444582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056431)) (node (node (lf 1140973579) (lf 7896071250339426730030) (lf 1140973579) (lf 1140973579)) (node (lf 133053390700723) (lf 1004403883919212594) (lf 133053390700723) (lf 133053390700723)) (node (lf 133056612319460) (lf 101162049634360) (lf 133056612319460) (lf 133056612319460)) (lf 3195173)) (node (node (lf 14429905047) (lf 117660629778496) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 1062972121699680338) (lf 516155) (lf 516155)) (lf 7449960527) (lf 3440993)) (node (node (lf 86441664369572614215221262) (lf 860277698176778252) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12470512453668972429395) (lf 81369229721620) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 8121147507) (lf 1179664))) (node (node (node (lf 11074183301) (lf 116558702215196) (lf 11074183301) (lf 11074183301)) (node (lf 12550791339) (lf 1004403883113906214) (lf 12550791339) (lf 12550791339)) (node (lf 68725987057749) (lf 828755795293700138) (lf 68725987057749) (lf 68725987057749)) (lf 8658034785)) (node (node (lf 7600842263877932630150) (lf 116560447045686) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 105015709057080) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 120952453726276) (lf 1892455) (lf 1892455)) (lf 3195187)) (node (node (lf 12416393365) (lf 136353267253326) (lf 12416393365) (lf 12416393365)) (node (lf 178126521409540) (lf 666609713886167052) (lf 178126521409540) (lf 178126521409540)) (lf 62129856913457) (lf 3178861)) (node (node (lf 2214830105) (lf 990896930777956364) (lf 2214830105) (lf 2214830105)) (node (lf 51132995625029) (lf 1098959680724336660) (lf 51132995625029) (lf 51132995625029)) (lf 66528306077753) (lf 131951059927056))) (node (node (node (lf 1253521) (lf 116559507521576) (lf 1253521) (lf 1253521)) (node (lf 26941189349415) (lf 122606955561002) (lf 26941189349415) (lf 26941189349415)) (node (lf 1826911) (lf 4698177584) (lf 1826911) (lf 1826911)) (lf 3187075)) (node (node (lf 14161191059) (lf 123158187999296) (lf 14161191059) (lf 14161191059)) (node (lf 66524279021593) (lf 115461539381316) (lf 66524279021593) (lf 66524279021593)) (lf 13282196222757368004648) (lf 3178821)) (node (node (lf 14698111115) (lf 131956428636256) (lf 14698111115) (lf 14698111115)) (node (lf 1486246157188947978) (lf 76971183046668) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 7852679219) (lf 3375485)) (node (node (lf 12953329809) (lf 105013293121556) (lf 12953329809) (lf 12953329809)) (node (lf 16443482325) (lf 90165322580004) (lf 16443482325) (lf 16443482325)) (lf 16980599019) (lf 92369177608216))) (node (node (node (lf 13624270987) (lf 131952670539816) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446959) (lf 14965833776) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101304993) (lf 1098989367538040880) (lf 15101304993) (lf 15101304993)) (lf 3375385)) (node (node (lf 702645114753925252) (lf 119860995244116) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11585104751532957843482) (lf 134153237332038) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9224444023324234301610) (lf 3211601)) (node (node (lf 121506572230797) (lf 8855446081551400173658) (lf 121506572230797) (lf 121506572230797)) (node (lf 130856783569038) (lf 747678907372978196) (lf 130856783569038) (lf 130856783569038)) (lf 68727597867093) (lf 6420223621556246741008)) (node (node (lf 10847144912193109426215) (lf 1099000914557960212) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1761433) (lf 990882084149657636) (lf 1761433) (lf 1761433)) (lf 16980599029) (lf 7084369463003828371480)))) (node (node (node (node (lf 80273610948740) (lf 95667980976156) (lf 80273610948740) (lf 80273610948740)) (node (lf 57728185999397) (lf 945860936114782244) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003542139083) (lf 91266444984358) (lf 138003542139083) (lf 138003542139083)) (lf 2023647)) (node (node (lf 5301723147) (lf 113261375242286) (lf 5301723147) (lf 5301723147)) (node (lf 1499191) (lf 122607492448306) (lf 1499191) (lf 1499191)) (node (lf 7047258181) (lf 945857082321141816) (lf 7047258181) (lf 7047258181)) (lf 3326245)) (node (node (lf 31338296188949) (lf 136352327729216) (lf 31338296188949) (lf 31338296188949)) (node (lf 1564859) (lf 122610311299164) (lf 1564859) (lf 1564859)) (lf 16175194343) (lf 3539297)) (node (node (lf 1564833) (lf 1004396184787566604) (lf 1564833) (lf 1564833)) (node (lf 133605092925651) (lf 1098959680724058132) (lf 133605092925651) (lf 133605092925651)) (lf 16712130803) (lf 138548129792016))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (node (lf 1400997) (lf 122606687141926) (lf 1400997) (lf 1400997)) (node (lf 12839492374438441861204) (lf 97861903990832) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8657838145)) (node (node (lf 10035244966473436872716) (lf 136351656640566) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 9076653869361651826838) (lf 122607895183416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7449927751) (lf 1098993765584617540) (lf 7449927751) (lf 7449927751)) (lf 3424567)) (node (node (lf 12416458905) (lf 131955623329876) (lf 12416458905) (lf 12416458905)) (node (lf 56630687948871) (lf 6125057699778824273932) (lf 56630687948871) (lf 56630687948871)) (lf 62129722499121) (lf 3482023)) (node (node (lf 2214797329) (lf 1062972117002059788) (lf 2214797329) (lf 2214797329)) (node (lf 46734814781461) (lf 747687702660694052) (lf 46734814781461) (lf 46734814781461)) (lf 16712130805) (lf 8855391997673941401616))) (node (node (node (lf 1138699) (lf 7084369471799921393704) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 990896932791222314) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778319) (lf 120952453627952) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 14161240211) (lf 1736788) (lf 14161240211) (lf 14161240211)) (node (lf 101717107875993) (lf 14966128708) (lf 101717107875993) (lf 101717107875993)) (lf 7449960523) (lf 3293509)) (node (node (lf 15944730714125) (lf 138554572243056) (lf 15944730714125) (lf 15944730714125)) (node (lf 128656686538890) (lf 828739302619283468) (lf 128656686538890) (lf 128656686538890)) (lf 16577896691) (lf 3506557)) (node (node (lf 1351717) (lf 909832138022010900) (lf 1351717) (lf 1351717)) (node (lf 1098999269653364884) (lf 1098968476816900132) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16846250203) (lf 7084333434206809341976))) (node (node (node (lf 1155085) (lf 8855364989270316662824) (lf 1155085) (lf 1155085)) (node (lf 62125695639569) (lf 12818448432) (lf 62125695639569) (lf 62125695639569)) (node (lf 876645) (lf 129749620490288) (lf 876645) (lf 876645)) (lf 3326235)) (node (node (lf 954848892909928580) (lf 119861129461846) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1004423676739420234) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1639371844329750628) (lf 3277139)) (node (node (lf 10805813389) (lf 122606552866852) (lf 10805813389) (lf 10805813389)) (node (lf 62128917192721) (lf 81368424251412) (lf 62128917192721) (lf 62128917192721)) (lf 13724936103172250566740) (lf 8855193839290336739344)) (node (node (lf 100617059377319) (lf 1004396186398179364) (lf 100617059377319) (lf 100617059377319)) (node (lf 2040033) (lf 1098968476817358884) (lf 2040033) (lf 2040033)) (lf 139104664527069) (lf 105563317338136))))) (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (node (lf 1035927981128999046) (lf 860288694903832612) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51133398278219) (lf 91264028901414) (lf 51133398278219) (lf 51133398278219)) (lf 115457138689183988937637950)) (node (node (lf 1206980094371930116) (lf 1425454) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1378164161762451474) (lf 122610311200816) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1594336947366314084) (lf 1098999263142838320) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3490077)) (node (node (lf 5838675991) (lf 138553498501216) (lf 5838675991) (lf 5838675991)) (node (lf 1581213) (lf 122609640030288) (lf 1581213) (lf 1581213)) (lf 16980517101) (lf 3359067)) (node (node (lf 14832345237) (lf 122609103093823) (lf 14832345237) (lf 14832345237)) (node (lf 1728595) (lf 81370840170516) (lf 1728595) (lf 1728595)) (lf 139104664461525) (lf 7895990169053459496976))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (node (lf 12416524453) (lf 1062954526426628132) (lf 12416524453) (lf 12416524453)) (node (lf 9224371956382669815962) (lf 91266445082662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445859000902036996286)) (node (node (lf 11745239183) (lf 8855392014166615818286) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 122607492726834) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 9002956965054864048184) (lf 7852564549) (lf 7852564549)) (lf 3162411)) (node (node (lf 1261038684137005076) (lf 9298167925027583557696) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 11806492703664705568800) (lf 129755190755432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040911055) (lf 3309923)) (node (node (lf 1826971) (lf 860288693293219852) (lf 1826971) (lf 1826971)) (node (lf 133605361344659) (lf 1098959680724140052) (lf 133605361344659) (lf 133605361344659)) (lf 16577781975) (lf 8265006115321614434320))) (node (node (node (lf 1187975) (lf 7084333443002902364200) (lf 1187975) (lf 1187975)) (node (lf 15906201741) (lf 122606687420454) (lf 15906201741) (lf 15906201741)) (node (lf 139103322218653) (lf 909828284765110320) (lf 139103322218653) (lf 139103322218653)) (lf 17249018097)) (node (node (lf 3422724115) (lf 117660227125306) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 1062954527768805432) (lf 66524816023607) (lf 66524816023607)) (node (lf 135255904018598) (lf 120953259130950) (lf 135255904018598) (lf 135255904018598)) (lf 3522875)) (node (node (lf 85232590957988797898440714) (lf 131955757547606) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1468229559387742214) (lf 8117306059743079727116) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 140753663541484) (lf 3252619)) (node (node (lf 6510092321) (lf 860280997248581652) (lf 6510092321) (lf 6510092321)) (node (lf 64327135043605) (lf 6789167521225479897124) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410315284664) (lf 85772107743256))) (node (node (node (lf 2885804043) (lf 7822284270745919422504) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1098983323848310826) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1843297) (lf 120952453644336) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 46731190542357) (lf 2031736) (lf 46731190542357) (lf 46731190542357)) (node (lf 1116998273120780440) (lf 122609103093830) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15906726091) (lf 3162443)) (node (node (lf 10478164982626875818004) (lf 9298113889528636407886) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 61028331806791) (lf 1098955282677530636) (lf 61028331806791) (lf 61028331806791)) (lf 16577880243) (lf 6420151563962208682000)) (node (node (lf 160535408844804) (lf 990896931314827284) (lf 160535408844804) (lf 160535408844804)) (node (lf 12618104422856248672326) (lf 90165322743844) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 70926889558109) (lf 1245208)))) (node (node (node (node (lf 1161938600137375748) (lf 136349643374616) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833174565) (lf 105014366879780) (lf 31338833174565) (lf 31338833174565)) (node (lf 51133398212635) (lf 1062940778772693030) (lf 51133398212635) (lf 51133398212635)) (lf 2105567)) (node (node (lf 9731940485) (lf 138550143057966) (lf 9731940485) (lf 9731940485)) (node (lf 133602945163411) (lf 129757338239024) (lf 133602945163411) (lf 133602945163411)) (node (lf 1925351) (lf 101160439021624) (lf 1925351) (lf 1925351)) (lf 3490079)) (node (node (lf 14429642899) (lf 9150449851752004452406) (lf 14429642899) (lf 14429642899)) (node (lf 138551351525532) (lf 1004423677276291154) (lf 138551351525532) (lf 138551351525532)) (lf 7584211047) (lf 3318163)) (node (node (lf 270359) (lf 14966128703) (lf 270359) (lf 270359)) (node (lf 63228026216531) (lf 828743700665794580) (lf 63228026216531) (lf 63228026216531)) (lf 1117027414004498644) (lf 100065222246416))) (node (node (node (lf 1351813) (lf 138548935098396) (lf 1351813) (lf 1351813)) (node (lf 1342130966965370923) (lf 105014500917286) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 53332555816989) (lf 93463052156970) (lf 53332555816989) (lf 53332555816989)) (lf 8658067553)) (node (node (lf 11745222791) (lf 102266795671606) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 1099000916571226162) (lf 101717107859607) (lf 101717107859607)) (node (lf 15906676901) (lf 5369282628) (lf 15906676901) (lf 15906676901)) (lf 3506479)) (node (node (lf 12416393367) (lf 119860592590926) (lf 12416393367) (lf 12416393367)) (node (lf 17248559289) (lf 1099008064269221996) (lf 17248559289) (lf 17248559289)) (lf 1974385) (lf 3228009)) (node (node (lf 1826959) (lf 105012756267020) (lf 1826959) (lf 1826959)) (node (lf 1089990970819895442) (lf 8707854076080038838292) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 2039929) (lf 117657408552976))) (node (node (node (lf 1253509) (lf 102265856147496) (lf 1253509) (lf 1253509)) (node (lf 1941645) (lf 122606955397162) (lf 1941645) (lf 1941645)) (node (lf 1135030266232520860) (lf 101162049536048) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 17248821441)) (node (node (lf 10134659219) (lf 138550948364346) (lf 10134659219) (lf 10134659219)) (node (lf 35737953443865) (lf 111063492804676) (lf 35737953443865) (lf 35737953443865)) (node (lf 13282196226605860044900) (lf 134148204068944) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506497)) (node (node (lf 12550627475) (lf 131956025983066) (lf 12550627475) (lf 12550627475)) (node (lf 1486246157188972619) (lf 747674510937079820) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 17181843692) (lf 3506553)) (node (node (lf 15100813469) (lf 860285395295158292) (lf 15100813469) (lf 15100813469)) (node (lf 134705007206611) (lf 90164517273636) (lf 134705007206611) (lf 134705007206611)) (lf 8389615675) (lf 92369177608216))) (node (node (node (lf 9597722763) (lf 116559507521576) (lf 9597722763) (lf 9597722763)) (node (lf 26941189333009) (lf 105015708942384) (lf 26941189333009) (lf 26941189333009)) (node (lf 12987084341976450695200) (lf 111056043720752) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3277077)) (node (node (lf 10182981046450943836164) (lf 131955220676686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 32439015923739) (lf 12818645062) (lf 32439015923739) (lf 32439015923739)) (lf 16846250187) (lf 3457359)) (node (node (lf 86322065875085) (lf 9150566958536455831630) (lf 86322065875085) (lf 86322065875085)) (node (lf 131405532717199) (lf 738671708118220820) (lf 131405532717199) (lf 131405532717199)) (lf 9224480056519836713138) (lf 8855121781696298680336)) (node (node (lf 30239724216359) (lf 1062954525352886292) (lf 30239724216359) (lf 30239724216359)) (node (lf 1761493) (lf 90165322760228) (lf 1761493) (lf 1761493)) (lf 14020102025499227619420) (lf 131951596797976)))) (node (node (node (node (lf 1138823) (lf 7600815248872875294748) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 90165322702884) (lf 57728185999399) (lf 57728185999399)) (node (lf 104576584825608357357895706) (lf 828753597881057318) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056415)) (node (node (lf 1140973575) (lf 8265006131814288850990) (lf 1140973575) (lf 1140973575)) (node (lf 133053122240658) (lf 105015306387506) (lf 133053122240658) (lf 133053122240658)) (node (lf 1876069) (lf 1098979471933341752) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 7896026202252887867526) (lf 119859653066816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516151) (lf 1098993770618060882) (lf 516151) (lf 516151)) (lf 7449927727) (lf 3473761)) (node (node (lf 1319067) (lf 1004392886252634124) (lf 1319067) (lf 1319067)) (node (lf 12470404365078758055954) (lf 945837291111743508) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 8121147479) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 105014501081126) (lf 11745452171) (lf 11745452171)) (node (lf 53332555767837) (lf 828755796904312874) (lf 53332555767837) (lf 53332555767837)) (lf 8658034753)) (node (node (lf 1187857) (lf 117659958689846) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 122607895101496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7986815079) (lf 6979977284) (lf 7986815079) (lf 7986815079)) (lf 3277107)) (node (node (lf 1253525) (lf 117661971955796) (lf 1253525) (lf 1253525)) (node (lf 178127595151364) (lf 666609715228344332) (lf 178127595151364) (lf 178127595151364)) (lf 62129722695761) (lf 3244397)) (node (node (lf 2214830097) (lf 1004423672578670604) (lf 2214830097) (lf 2214830097)) (node (lf 64327672045651) (lf 9003074038853966594068) (lf 64327672045651) (lf 64327672045651)) (lf 13872528070710259515496) (lf 136349106503696))) (node (node (node (lf 1384593) (lf 123156577386536) (lf 1384593) (lf 1384593)) (node (lf 26941189349391) (lf 122606955577386) (lf 26941189349391) (lf 26941189349391)) (node (lf 794719) (lf 111055641018416) (lf 794719) (lf 794719)) (lf 3219847)) (node (node (lf 12013723795) (lf 131954281152576) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719529) (lf 122609640030276) (lf 106115288719529) (lf 106115288719529)) (lf 1925227) (lf 3195205)) (node (node (lf 14698373275) (lf 136354475212896) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 76972793659404) (lf 120410416439435) (lf 120410416439435)) (lf 8255332435) (lf 3391869)) (node (node (lf 15100813457) (lf 122605479165972) (lf 15100813457) (lf 15100813457)) (node (lf 14832803989) (lf 990882084149395492) (lf 14832803989) (lf 14832803989)) (lf 16980599003) (lf 7822176175558769311768))) (node (node (node (lf 13624369291) (lf 136350717116456) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 14965850160) (lf 62125695688721) (lf 62125695688721)) (node (lf 17248821409) (lf 115454224498736) (lf 17248821409) (lf 17248821409)) (lf 3424537)) (node (node (lf 7822122132367603810436) (lf 123159530176596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824107) (lf 134155384815686) (lf 12550824107) (lf 12550824107)) (lf 1941613) (lf 3244369)) (node (node (lf 14832345243) (lf 9150666044325327929434) (lf 14832345243) (lf 14832345243)) (node (lf 62128917192783) (lf 765693305882492948) (lf 62128917192783) (lf 62128917192783)) (lf 112434676557187077582389332) (lf 92368640737296)) (node (node (lf 10847144907794660253702) (lf 860278799299035172) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1843413) (lf 90166933454884) (lf 1843413) (lf 1843413)) (lf 16980599021) (lf 100065759117336)))) (node (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 57728186064937) (lf 1004418176631062564) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510733373595) (lf 1098969576328691750) (lf 121510733373595) (lf 121510733373595)) (lf 2023615)) (node (node (lf 5301723143) (lf 123156980039726) (lf 5301723143) (lf 5301723143)) (node (lf 31339772796967) (lf 122607492530226) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047258149) (lf 990893079265935416) (lf 7047258149) (lf 7047258149)) (lf 3162407)) (node (node (lf 1261025489527685140) (lf 138551351017536) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564855) (lf 1062970471157170268) (lf 1564855) (lf 1564855)) (lf 16175194319) (lf 3162467)) (node (node (lf 1826977) (lf 105012756086796) (lf 1826977) (lf 1826977)) (node (lf 133605361361107) (lf 909808493958610964) (lf 133605361361107) (lf 133605361361107)) (lf 16712130791) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 136349911810076) (lf 4765048839) (lf 4765048839)) (node (lf 11476967565) (lf 1004413778718703654) (lf 11476967565) (lf 11476967565)) (node (lf 12839366271999406669852) (lf 97863514603568) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249050873)) (node (node (lf 9731956877) (lf 138550679928886) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1004418177973239864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927719) (lf 1098999263142838340) (lf 7449927719) (lf 7449927719)) (lf 3522871)) (node (node (lf 1515673) (lf 136353669906516) (lf 1515673) (lf 1515673)) (node (lf 47834057990151) (lf 738667307924226060) (lf 47834057990151) (lf 47834057990151)) (lf 70926084153393) (lf 3539313)) (node (node (lf 4362346521) (lf 1098983321835044876) (lf 4362346521) (lf 4362346521)) (node (lf 64327135158293) (lf 7453232293481722200100) (lf 64327135158293) (lf 64327135158293)) (lf 16712130745) (lf 9150539902853831098384))) (node (node (node (lf 1006739467) (lf 100066832859176) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 1004423674591936554) (lf 131403384971431) (lf 131403384971431)) (node (lf 1843423) (lf 6979878960) (lf 1843423) (lf 1843423)) (lf 3350935)) (node (node (lf 14161436819) (lf 1753174) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297257) (lf 129755190755396) (lf 136901614297257) (lf 136901614297257)) (lf 7449960491) (lf 3342661)) (node (node (lf 51129237069845) (lf 7896161339924160348238) (lf 51129237069845) (lf 51129237069845)) (node (lf 128657491845258) (lf 8117396131735627300876) (lf 128657491845258) (lf 128657491845258)) (lf 16846332147) (lf 3359103)) (node (node (lf 160531382312964) (lf 1004413777510744084) (lf 160531382312964) (lf 160531382312964)) (node (lf 1761367) (lf 828752495953510436) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 8855220865286147522584))) (node (node (node (lf 9887580933094851559428) (lf 8265096200508301541416) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62126769446929) (lf 14965932080) (lf 62126769446929) (lf 62126769446929)) (node (lf 942181) (lf 134148203872304) (lf 942181) (lf 942181)) (lf 3375389)) (node (node (lf 954848893111279748) (lf 123159664394326) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1581243) (lf 111063493050442) (lf 1581243) (lf 1581243)) (lf 1639378441399517284) (lf 3293523)) (node (node (lf 121506840682637) (lf 122606687084582) (lf 121506840682637) (lf 121506840682637)) (node (lf 1513271053890756686) (lf 909808493555744788) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 139104933028083) (lf 95667175669776)) (node (node (lf 127005875314855) (lf 105014366699556) (lf 127005875314855) (lf 127005875314855)) (node (lf 1843353) (lf 6789167522324991524902) (lf 1843353) (lf 1843353)) (lf 16980549869) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 90119) (lf 119856968712216) (lf 90119) (lf 90119)) (node (lf 1035927981531652230) (lf 1004403882979688484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 67626206978131) (lf 91264834207782) (lf 67626206978131) (lf 67626206978131)) (lf 2105595)) (node (node (lf 86321394720907) (lf 116559910174766) (lf 86321394720907) (lf 86321394720907)) (node (lf 1378164162030886930) (lf 12818645040) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1892581) (lf 129749620686896) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 5838921751) (lf 138554572243056) (lf 5838921751) (lf 5838921751)) (node (lf 2072769) (lf 122610311200848) (lf 2072769) (lf 2072769)) (lf 16980484325) (lf 3440987)) (node (node (lf 14832345229) (lf 14965932095) (lf 14832345229) (lf 14832345229)) (node (lf 50033618231379) (lf 1062930883168043028) (lf 50033618231379) (lf 50033618231379)) (lf 9298276040563618513108) (lf 8264925050528321617936))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513444) (lf 1062972118612672548) (lf 101166412513444) (lf 101166412513444)) (node (lf 1810525) (lf 1098969576328790054) (lf 1810525) (lf 1810525)) (lf 2105473)) (node (node (lf 13892722831) (lf 8855401021365870575662) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1062954527366152242) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564517) (lf 990893080071340088) (lf 7852564517) (lf 7852564517)) (lf 3195179)) (node (node (lf 101715094462613) (lf 9150666030031676768320) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705503264) (lf 129757338239080) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 16040911023) (lf 3342691)) (node (node (lf 1237135) (lf 1004403881369075724) (lf 1237135) (lf 1237135)) (node (lf 1089990970954121427) (lf 8117513229723985657876) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 16577781943) (lf 8855301925681393827856))) (node (node (node (lf 1253511) (lf 95668786282536) (lf 1253511) (lf 1253511)) (node (lf 1351821) (lf 1062954526560845862) (lf 1351821) (lf 1351821)) (node (lf 1135030266232520916) (lf 101160438923312) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 17249018049)) (node (node (lf 5570207763) (lf 119859250413626) (lf 5570207763) (lf 5570207763)) (node (lf 31339772715033) (lf 1062972119954849848) (lf 31339772715033) (lf 31339772715033)) (node (lf 66528037642343) (lf 990907372917112912) (lf 66528037642343) (lf 66528037642343)) (lf 3350935)) (node (node (lf 10537361555) (lf 136353804124246) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 738667311682322444) (lf 1663051) (lf 1663051)) (lf 16175186156) (lf 3375481)) (node (node (lf 10805813401) (lf 1004396185324437524) (lf 10805813401) (lf 10805813401)) (node (lf 14832804051) (lf 765702101975515172) (lf 14832804051) (lf 14832804051)) (lf 2056315) (lf 7084252369413516525592))) (node (node (node (lf 5033287691) (lf 8855301938875533361192) (lf 5033287691) (lf 5033287691)) (node (lf 1071961176664260750) (lf 1099000916034355242) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 70925010313297) (lf 6979895344) (lf 70925010313297) (lf 70925010313297)) (lf 3457297)) (node (node (lf 10182728842672787832836) (lf 2064508) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1116994424628641944) (lf 14965932102) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 15906726059) (lf 3195211)) (node (node (lf 10478164982626875817996) (lf 8265105228598277226574) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 61028197556295) (lf 990868890815528972) (lf 61028197556295) (lf 61028197556295)) (lf 16846315731) (lf 83572547584016)) (node (node (lf 11342749829) (lf 1004423673115541524) (lf 11342749829) (lf 11342749829)) (node (lf 12618104422856248672278) (lf 90166933356580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70926889492573) (lf 116558433779736)))) (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 122606552924196) (lf 57727112241189) (lf 57727112241189)) (node (lf 67626072694859) (lf 1098969576328527910) (lf 67626072694859) (lf 67626072694859)) (lf 2105535)) (node (node (lf 10537279629) (lf 105564793733166) (lf 10537279629) (lf 10537279629)) (node (lf 133603213598867) (lf 134153237332016) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990887) (lf 945857082321043512) (lf 1990887) (lf 1990887)) (lf 3522847)) (node (node (lf 12282159239) (lf 113262583201856) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 115461539561554) (lf 1564735) (lf 1564735)) (lf 7584211023) (lf 3375457)) (node (node (lf 221207) (lf 860268902083624972) (lf 221207) (lf 221207)) (node (lf 50033618214931) (lf 7748461254658811691028) (lf 50033618214931) (lf 50033618214931)) (lf 1135041812513980628) (lf 102264245534736))) (node (node (node (lf 10000375941) (lf 105563585773596) (lf 10000375941) (lf 10000375941)) (node (lf 1342130966160039946) (lf 1004400584578973734) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51133398294557) (lf 93463857463338) (lf 51133398294557) (lf 51133398294557)) (lf 8658067521)) (node (node (lf 13892706439) (lf 105565330604086) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 105015709040696) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443547813) (lf 134148203790404) (lf 16443547813) (lf 16443547813)) (lf 3244337)) (node (node (lf 101715631349909) (lf 123159127523406) (lf 101715631349909) (lf 101715631349909)) (node (lf 1153027620231119008) (lf 1099008066416705644) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 62129856946281) (lf 3309929)) (node (node (lf 8191210140627507527822) (lf 122604942311436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1089990970954113170) (lf 9003001981259928535060) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 66528440393833) (lf 119856431841296))) (node (node (node (lf 1384581) (lf 105564391079976) (lf 1384581) (lf 1384581)) (node (lf 129753781928076) (lf 1004403883382341674) (lf 129753781928076) (lf 129753781928076)) (node (lf 1135028616763703452) (lf 1062950674377408560) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 9482761497348356702400)) (node (node (lf 10403094675) (lf 1572928) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023593) (lf 122609103093828) (lf 66524816023593) (lf 66524816023593)) (node (lf 108807751488355205487820840) (lf 9003002015344788996178) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522881)) (node (node (lf 14698111123) (lf 136354072559706) (lf 14698111123) (lf 14698111123)) (node (lf 1486237360290619402) (lf 828739301008605196) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 1990771) (lf 3187075)) (node (node (lf 12953329817) (lf 1004400583371014164) (lf 12953329817) (lf 12953329817)) (node (lf 121510330785941) (lf 90164651491364) (lf 121510330785941) (lf 121510330785941)) (lf 8255266907) (lf 6715371531134182948888))) (node (node (node (lf 10403029131) (lf 117659019165736) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688745) (lf 122607894986800) (lf 62125695688745) (lf 62125695688745)) (node (lf 106390194929471084095471648) (lf 990902974870536240) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293461)) (node (node (lf 117108525670547) (lf 138552290541646) (lf 117108525670547) (lf 117108525670547)) (node (lf 67623924949035) (lf 14966128710) (lf 67623924949035) (lf 67623924949035)) (lf 16846250155) (lf 3490127)) (node (node (lf 10537361557) (lf 8265123246295321624660) (lf 10537361557) (lf 10537361557)) (node (lf 130856783569098) (lf 9002749779680795328532) (lf 130856783569098) (lf 130856783569098)) (lf 2007157) (lf 85771570872336)) (node (node (lf 30239724199943) (lf 1062972117538930708) (lf 30239724199943) (lf 30239724199943)) (node (lf 1843415) (lf 990882084149575716) (lf 1843415) (lf 1843415)) (lf 14020102025499227553884) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 8264898035527627112476) (lf 1204359) (lf 1204359)) (node (lf 31339370061861) (lf 105014366961700) (lf 31339370061861) (lf 31339370061861)) (node (lf 121510733439179) (lf 8707691956389057855526) (lf 121510733439179) (lf 121510733439179)) (lf 2056383)) (node (node (lf 3154255887) (lf 8855301942174068244526) (lf 3154255887) (lf 3154255887)) (node (lf 133053390676114) (lf 122607492431922) (lf 133053390676114) (lf 133053390676114)) (node (lf 7315726437) (lf 990893079265853496) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (node (lf 516143) (lf 1099000918718709842) (lf 516143) (lf 516143)) (lf 7449731119) (lf 3490145)) (node (node (lf 1319063) (lf 1004393985764278284) (lf 1319063) (lf 1319063)) (node (lf 12470512451469814947858) (lf 990873288056537108) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 8121147447) (lf 123154966773776))) (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 122606687125542) (lf 15772016811) (lf 15772016811)) (node (lf 68725987057693) (lf 1098971775351947306) (lf 68725987057693) (lf 68725987057693)) (lf 8657969249)) (node (node (lf 26939175854093) (lf 123157516910646) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 1004413779926663224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047274567) (lf 134148203872324) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 12416393365) (lf 119860995244116) (lf 12416393365) (lf 12416393365)) (node (lf 1459221260487139332) (lf 666609716033650700) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 62129722695729) (lf 3342701)) (node (node (lf 4362346525) (lf 105012756545548) (lf 4362346525) (lf 4362346525)) (node (lf 51132995624981) (lf 747687701318516772) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259515448) (lf 138548129792016))) (node (node (node (lf 1384601) (lf 131952670539816) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 1004413778987139114) (lf 26941189316623) (lf 26941189316623)) (node (lf 778331) (lf 5369266224) (lf 778331) (lf 778331)) (lf 3285391)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 122610311200836) (lf 106115288719513) (lf 106115288719513)) (lf 7315742795) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 138553498501216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128657491869899) (lf 1062926485121531916) (lf 128657491869899) (lf 128657491869899)) (lf 8255332403) (lf 3416479)) (node (node (lf 15101075617) (lf 105013293137940) (lf 15101075617) (lf 15101075617)) (node (lf 16443416725) (lf 90166933192740) (lf 16443416725) (lf 16443416725)) (lf 16846315739) (lf 9150341748868272947224))) (node (node (node (lf 13624500363) (lf 138549740404776) (lf 13624500363) (lf 13624500363)) (node (lf 35737416572945) (lf 111063492804656) (lf 35737416572945) (lf 35737416572945)) (node (lf 1153045214564941984) (lf 120952453726256) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490073)) (node (node (lf 954848893111279762) (lf 131955623329876) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550824091) (lf 122609103142986) (lf 12550824091) (lf 12550824091)) (lf 13429788193594314408036) (lf 3162451)) (node (node (lf 88521223348365) (lf 9298240000213807661152) (lf 88521223348365) (lf 88521223348365)) (node (lf 53331750412305) (lf 9002776801278559600660) (lf 53331750412305) (lf 53331750412305)) (lf 13724918087124272316500) (lf 7084306408210998558736)) (node (node (lf 10847144912192706764806) (lf 1004393987374891044) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 2040021) (lf 1098968476817162276) (lf 2040021) (lf 2040021)) (lf 17249050869) (lf 7822239225953552613400)))) (node (node (node (node (lf 2483134469) (lf 102265050841116) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 1004423674189283364) (lf 101716168335525) (lf 101716168335525)) (node (lf 9224371956933029675210) (lf 91264834388006) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1958111)) (node (node (lf 5301985295) (lf 131953073193006) (lf 5301985295) (lf 5301985295)) (node (lf 30239992635415) (lf 1004418177570586674) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 101162049732664) (lf 7852630117) (lf 7852630117)) (lf 3211559)) (node (node (lf 10330428900450345598996) (lf 8855392024062220468288) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564847) (lf 1062972122370768988) (lf 1564847) (lf 1564847)) (lf 16175194287) (lf 3195235)) (node (node (lf 1269911) (lf 122604942131212) (lf 1269911) (lf 1269911)) (node (lf 120410819158163) (lf 945837291111841812) (lf 120410819158163) (lf 120410819158163)) (lf 16712130743) (lf 105562780467216))) (node (node (node (lf 1171591) (lf 138548935098396) (lf 1171591) (lf 1171591)) (node (lf 15906201765) (lf 1004418176765280294) (lf 15906201765) (lf 15906201765)) (node (lf 139103322218715) (lf 1062947375842476080) (lf 139103322218715) (lf 139103322218715)) (lf 17249050865)) (node (node (lf 10805715085) (lf 1523770) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 990896933730746424) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 129749620686916) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 3959660571) (lf 138552693194836) (lf 3959660571) (lf 3959660571)) (node (lf 56630687883271) (lf 6789140486433576091660) (lf 56630687883271) (lf 56630687883271)) (lf 62129454063665) (lf 3178869)) (node (node (lf 6509830169) (lf 1099000914021089292) (lf 6509830169) (lf 6509830169)) (node (lf 64327672045637) (lf 747687703466000420) (lf 64327672045637) (lf 64327672045637)) (lf 17249018101) (lf 8855401004873196158992))) (node (node (node (lf 1812045835) (lf 7822239234749645635624) (lf 1812045835) (lf 1812045835)) (node (lf 131403384971407) (lf 105014769811498) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827035) (lf 129749620391984) (lf 1827035) (lf 1827035)) (lf 3178765)) (node (node (lf 7748434236364146507923) (lf 1785946) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184553) (lf 129757338239044) (lf 136902151184553) (lf 136902151184553)) (lf 7181262891) (lf 3162439)) (node (node (lf 51129505521685) (lf 8043735292514105196622) (lf 51129505521685) (lf 51129505521685)) (node (lf 1053962173398212746) (lf 828739304229896204) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16443662547) (lf 3383707)) (node (node (lf 160535408869413) (lf 122605479264276) (lf 160535408869413) (lf 160535408869413)) (node (lf 65426781003847) (lf 828752496758816804) (lf 65426781003847) (lf 65426781003847)) (lf 2072701) (lf 100065759117336))) (node (node (node (lf 1206973497100812292) (lf 100067235512366) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124835161333678120) (lf 115461539381296) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 876647) (lf 990907372917112880) (lf 876647) (lf 876647)) (lf 3391773)) (node (node (lf 1677910035) (lf 123159932829786) (lf 1677910035) (lf 1677910035)) (node (lf 1532061) (lf 122609103339594) (lf 1532061) (lf 1532061)) (lf 16175177963) (lf 3424599)) (node (node (lf 14832378013) (lf 14965792816) (lf 14832378013) (lf 14832378013)) (node (lf 1513262256791076880) (lf 81369229557780) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 139104664576213) (lf 7084333429808762830864)) (node (node (lf 819750800968704134) (lf 122606552743972) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 2039961) (lf 765703203097755686) (lf 2039961) (lf 2039961)) (lf 16980549853) (lf 8855301930079440338968))))))
set_option maxRecDepth 524288 in
private def p21249 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x334e1dc8b7a98e702a413148bb8a3e09923ebc2f30f9f1b1438d477f81ba15ac14b47638bda127c2f74261863e09823b0c8bb04051d7e18e8d428ebb12ac6a3475788aa33e23aac31f1ac91d4624f8d168e9f127c690474b88be35d23a2c5d318e51d063e787d68e7709ec3bf43118622353a39cc4df1a95152632585488a9b066c2a647198c9234ba386c02319f51bbe0128d2a8da3127468e432986220ca212dc31704b511be22a846e854b0c5415244578622334a192c31106490c8e1888322882b115c20a436b88b60daa343c6d10d0d1b3e36886ce8d8b1b4436246bd8da21af233cc6d10cf1064e38c81928d0b1c6434246c78e321bba334c7190cd119de38c8676828b1b1c0a2400d8d8e003234dc6c70d35199636386648cb31c3432c46638e1a198a37ec70d0df91bb639d86ec8dff1d2c37f47278eae1d52390c75f0e41196e3af865a8e0b1d7c38246bf8ebe1afa35cc75f0d711c9639c87408e171ce438546f58e8a1bd2374c7450dd11abe3a286ae8cc31d1433046f38ea21bca347c74f0d1d19463a786508def1d3c37b46058ec61812391c7610c091c863ae8604890b1c8c242471f8e42121238ec71f09091a3e38e84848d1b1c9c242468b8e4a12120c9c68d03251a1e34781928cf71a2c0c9465b8d0e064a0a2c67b0289003632d800c8cb3196400646518ca20032178c31305e10bce18982f28827115c20943e588b20f921f3c45907cd0fa622c83e888db1154236446b88aa11aa6bdc45f1af535e60e28d7881fb117c07e480184422002197c1d7065d34ce31d8d329b2b074c6a84d458ad6351268ac4a31a29099618f8264883f117c20f437188c60dc21b7c46306dd0dce2318372856f0c7415b42bb863a0aea15ec31d05790bee18d82fa87d711841f542b5863a0ad215cc31d0571109622f84248843117c210442388be108a23bc45d08ed364e2578d489a170c746854d91823e363e38986758e9619d2133c1ff040a13041334d8d8e26362e3a5867502451a2634481929b13009419b4d87891e1622380c7190e011aee3a586ba9b0b15dc6c1c3370db61d0a6c0c0c510d135fe33787429afb130c2e24d7b82a603f2130c62504c206ba056c0ad0152006a6bcc4550c7611b26bbc13f02c932e61de8cb89aeb054c05081ae90c30714430447188aa11c242dc51b0a32124a3f9c7130e931d2c3a447d188aa06e421a846c8f9f1fcc42d87d1058a1f3a42dc2d10596216a3f9c2d305920b3c3f94ccf808600ac02c4cbd975e32f41dd8cce90d300940758d53066d1fe62b588688faf1fe43eb4c8393e62c5c1dd8ae2921b31845c483bb190521a606e83aa90c3115431d846d1a6a0c9a400c02d00860162355c6c70d551fe63fc82cd058621823fcc869058e24323ebc7f90fae0b044004d7381a60eb26b8c01700b135be230845d080135b602182049ad7117c23083a69a63130c2608624913309d444c4c738c7e34c2635cc6b18e60d8c63e4d698392023c0604269863e09a26b3c49b09a5359613288d78a4e148c249423180c208c2197c64d065d22ee10f82b9040d1fbe3f788d7115e0b4445d48d785860b2c46b47ef8fde1f7c16287e29ac700cc0794d61929a256c21589528abb0c6c2ae856105f5357e0108d5d89420ce2352c4a109b2018401082310d4a0ce236dc70d0db5356e25785888cdf1c343374d5985a615da6abc4ab0bfa16226aac5ff07a6162a6a9c6dd0ce31b1c3384d51814a03026a7c62f0649353625083349a9701ac11746b18e9e1ac26a4c03303d11dfe13782790efd351e249857d0a11351606e83ae85470c541514d33862234ca6a1c01b0ea60a3415c4d4180e20d623d5c37b06ea1eaa69fc7110cff1d5c33f45d18ba617442494d3d80e20d6a69dc3190c8e0b641974d3986320cba69bc07106b934d636687178e321c5a699c1c5065134c628c86249a5f075c1974d2d8ad6037414a455b8ab6124c2ce858c9a33121468c84fc9a570f1406280ec92130b34163890883c712740f14d29897e00f41a24d278a3e1522692c69103c5348e39a86949a4317a427e4d1f8ca61b4a68ec21903c1346e2428d198e661d3c38e4d178bd20f0c2bc4d15803e0792689c4d709f5344626c84fa9a1f0cd4686c4fd1a131b5c39ac7450e691a9668486a49a1716a408982b88dcb1b94684c74f0da5341e0b080829a0b1294681c0251a030f1419c4cff8ad2177414b4cfd877a031c0764cfb894e079267cc1b9032611b4343875f0e1d33de076866d8d2e1ce43364cf5820a165409185b919e719dc38c874c99e30f5c07b454d8332065c1348619057503f62ea842081ef03f400980f68a8f151c305854c99df135c27e4ced89e201dc1ad4ceb819e03340d74ce98d621d3c39f4ce7863e099a351c0030d65197632e86a28dbf1d3c37246538ca61b7a672c001097207d237dc6df0e9e1ca2373c74f0d491b8637086e68caf195c37d4ce380021cae25b83428cab195439546b58cae1ad2370c6550dc11ace26b83508d3f1a7c3a886b299c31d4434f4263863e098a66fc69f0ea21a9a34ec74f0d39337625c84d28ccf1cec3334111821a044400d4753821e042c00d45918d7e1d7c3a9432786220c9a2c5c5910916162a66dc53f0a7632aa66cc0d10ac20a5266bc4990b6615d266ac48f0516081a3c5c27304fa1e2a669c1c50649) (ReplayFast.packedGroup 6 0x19b60ff866d1cc62832336ce6f0cda28940138e230446082456281e10b662a8e34986551c7d19b67378e6d0ade1884307861d063e0c6471182230a8a27f450285c50a6e16cc455892700aa09c43e141ff8cda07fc5514149877605220ffc31d063e39c47398e7514022a9c013804303fe08240f08209096e1a4c32a84d10a6e29a273ac31b063a0c7c1498291091e005c1034e7386360c745708e4f152939c618d831d1532393c5794aa386360c745948e4f154519b63368ad91cdf28840138b251c4608240f086990db63532508c06100fd19b618e831f1422399c7368ae115ba388c1118043041229c455782070a6e121c24781df0d221a4c3588655099e16b42c683b107920f5c56989d30ab2032c011866d05960a12736ce691cd708247114e69804e344e68981e09ccf0c7418f84b31ccb010c1034e63804e0794689c6990db60cd2508ca0d144a388c25b820913fa14dc268872d0e6a398c6898a109cc7398468889f89cc30c6c18f8e5f89e201dc11c4e5d8d36078a72dcdcb09a1396626c868e9caf137c1a84d49843e3522692c6511a49395624e8dcd03c5394e22d809f032519b6062866c9ca3139469b4e47802a0242714c0630d32198c0414d5982920792523c4171a6d290e29b84f8946b0c6c18e829981ba15ac14c4a31858a0b0c518473f8aa6031451a82850d6e1ac4337873f1ab203aa51ac2c7059228c60758d7f0aed28b629b84fa80a328b47238a470c42183c18f831900a2290c2a2853713eb2354138888a80a3391c4fa8a31145a291c71486210c1e0c7418c8a430a8a14dc45c88d50f320b0c02887ec93eb28d44fa82251c51393e2b082929c9b01840414e4b826a03da724c4a11a1d391e51a824913e938ee18e8319026e28e62e082e4946b38ec7148209148628d401381e30d26195451a8e29063a0c6451c8e4580ae0b92721c5fb0b1528e65218e29041216b471f8a389c830584076466d81d619b40f14e3f896e359a71ec0d301f138ee0ed82271c5138e62ef8159061938de18d831d05260a4471ac48b002607a2716ce2b05c538a6716831d063e0c64457884b1c5221fa719c5530aed38b618e83191c5a04f41704e2d863228c471883ff1c5938c671882c1058e1f8a718c7cd0586213a717c60f0c3a1712716c31d063223941718a31058a0b244274e2b8c1e0c7430e83190b8a04dc1704e2984d628b2713c02d1c4b12bc0f44e23863a0c7c710c04303fd1b2618985cd0e411ae635c86c89c3f009c70ecdbf06610e8e1d183ea8ad319142a245658ad2159270dc5cd0bdd386632481d508ed385e2bf858511ad385604f85169c27182430c85448ddb070c04c86ed08e138460aa85dd084117b631685ec81470284051801a8cd319a41944e0f827e17341784df183ae37c2706c1d31c130b7c7044e0b820a16541f34e098c8e34e235ec471054a1af438d473d83720504216873d08d9036e16580da8faf04fc0dc846f0b9a1f5a152c2cb0206165c1524e0782260faa702c1bf0245380e2ca85b681b7040c6f040d781b6035c0d74e01820a37826ffc80f086e1f226f0c6331b1b06fc6c64db1863a0b5438c4d4b815e34ba058c52901620dca4accde106691a063da895506f625620b1c455020a352c23840b7827e0c4c0da868102c602dc6d8867a9bf312ac2c44cff8a5237e238ac61119fe0ae2376c36b0dda1c526fec0d1052117b62368d970bd937ee35e86049bf302c41344df7802e03ca6facdef02451bc634386f09be7053c0d74df18c9a11da6f4c2d51a7218243058de89bdf19d433d4ded826e03da6f5c49b0669379e0fd826504c618646f34de983f609a46f3c1a7057536660588d989bcb01fc6f1c6650db937862698ddf8caa1b526eec2451a4d37160e68dc49b7336e41944ddb826600ac6eccd4700b1375e6cb846c9bab19d436583289b1f06e40728d8f0fa1374e24484910b19374634286cc829336f419b4147828e052400d4dcf88e2363e6c781248e6f020c27e86650e6d145e28b836a8acb1594312425b8a2e096a6e6c4d31b97195434944ef89de08e26e4c1b50a2a11be21b862d08dd371e09f85cd05e5371632484769b87192c2a54dc18d8e1c8a222c641088936366c684709b7f07846dec69b0db913ce2828546846f08dc2794dbb864a36e66ce81229b6f1d4c15d47638bba10922ccc503092502360468089003514562e6813f062610dc31681b908aa1c3c38886bf0cfe1c9c17982f102ca059c2f785ed0ec6018426c8553018a13ec39986e70d621a3c11782850b321454390410982120ae2286c6b10d1e0a142cc850d0e4136d601780909b67216c2a5428f8bb2053414782fa8d031a046d8c675023d36be0528d689b5b042415d4dab8086080a6d4c14b0845369e287836a9b4b050421885cb0829368e05383729b4319e43844d9f8d9a1c5c2384445888a073423b43278c720c9a334c6690d9934fe0528ce68e7b34fc0b346cf814a366a341c13f02cd199e367873c83231a0434186750cce02ec0c8811c9b3b19dc3664233814a08cc6cdc51f19cd36662948ce69b2f1c9c388432f86320cba6bac6cd0e2e35e26b2c6db0d15353e355868c9a97196c3874d47807e01040d741cf839e34e26a1c1930e4534be28e83729a57005402c4d21894a361268ec51d0a95345e01681e899f718b467cc43708d9)) (q (ReplayFast.packedGroup 6 0x1b9c34e822f000e07d425f8ac883df01444d481ed848239aa073c9f90292014401384a901ce26844c780c503da08b44d241ed83da0f041e289b3137a17fc12c41ed829226840f78999018a12a4013805106360c7418f88b31186221c14181ed03c21a4434d81f083df03144e2805106360c7418f88b3118607bc44349c5818a12a401383c1078a26cc4de89c5134a27362e08d54938b0144116c29d041a0784348869d0d620a1424081f7007a26b2073ce7b01ce27341e083c5154239b455540e79cf62714073822d078227a2116ce7b138a039c4f48b19078a39b459440e780a2083c25c80e7045a27944e88e6d13e1274625480270aa60ee40f089e10d221a3c26a84df148e276a116c0510972083c2548027077e0ecc4f889e10abe08b44e8829d03c21a4434e8a3103e508b625480270b82162c6ab85df13da136468740e780a2083c2548027063a0c6406283c1078a078434886990d3a19bc1168159030e039c59081171472014425c8abf053a38dc0f9422d80a2083c254802703c21a5439a86910d3a1b9c34d8051097209345218b2d151e1364129868d045a0a0c0f94a4386360c64736830d163a2a0c2ef84d91485271612089c507820f1452d8e6d14c908ae1428287053a0bb40b38dd1062107be11584a9004e07b40f78d249cf712a473ac0271ab137f60658dfc9ce712a401381e49cdb0c6c18c81871ca717fc1864e3784a62a0a6fec55907312b4e729872283e3014418d831f03e207bc346865109aa016c11c4a3184a6272212cc5c10b15095e028830f04ae09646a148f3880a23ca514c3d51bd927e64c98051048227e44fe8253063e221201bc065006e0032512c5ff0b15283618e88b28cbb197436e429183e61204142414982922b4c51882911325270622783f508991a2e01280ec8523282418d831d063e0a446fe8293003227042a784910ac208e451489f9049a289426c8e3700a21a2c25f8a0c9c6f1b6c6824a319ce228c412389bc94630c6c18e82910526124418f80190472153c0618da115a6014471b8e6d048e26a44cc899d04a60f14012831d063e0c6443f8a31110539b6123898e9c6f38dc123822513492c3e34e81f495a7052456984a5093e28244d4824b15b92b4e0a48e6d094239c451489bd04962cb20a4c281029212a42538e7282932b4c6d08149146a014473a8b0f1cf6082c5434e7b8776387a73cc0130032024273bc3391a1213ea73aca3513c239c44f883b91392009c028820b1c3939c618d831d1c9d2b4e6d089a915a6274a737c20b14e12b4e569824114a12b4e0288a710416008c51a8ad303c21a4437b86e7018e18840d582530e722b3473683bd0aa20e6420183731a8139b61408e729b430c6c18e8dfc82930c6c18e8dfd029134062d98576829339b451a831b063a05244f08d010772393c4f84d01804e0cdc36e869b0da227220a4ce6d004e014410781e30d321b6c6808148962b36840914149804e014410781e3146a0c6c18e81491c9e2c52736ca3515a626a402884b9041e0a0418d831d063e0a446fe82931ce6030c00c89d30a9e124401183bd0472078c52886910dee1a3c1cc84d909be100c56e8e51159939ae5288e6784a629c2718c4d90e9d380e20283529a47348c27d4cf3896e14d42684ce3810610c46774afd896e2bce29f84d08dc3136426b8a5f1cc22bf2351c3630d461b846714ab3896e13423dcc54b018214fc05c87b88fb71b841a844e784ea09f43ed41df89ce08e2028c0511566077a576c3c907552ae62d98e3e9567088471141df83be2acc24e849b14112ace56c84a91441077e0ef805095331884307854a942f123428449d7820a380c336ccf3023d161e13e82751121133e25585fb0b0d077e0ef84cf141219b44eb83ff03be133c504866d13ae17042678a210c42183c18e8319140a27f450b854b0a7e233c3f682c311712806718884a93af0c7418c89d70fde0b9450249d78956282473a8a01022e275c4e08a1b87ae17f42c549d7818a21a41d883bb0b1a157c50d466d944239d4500831d063228a473688e50b6628141728117026e36044e044cf8c1e18742678ab915da2b24579866d1cea2a6418e831911ca16cc55982e5026e045c6c089d69573399c55c8b291cda39bc735802703c21a6436d8337078a04d44f44e6f863a0c643f782e5158539b6307861d0cdb19b42e24d81878a360255cc66d15712a8e0138aa303c12ae625b860f0c3a17140138e2304120784349865509a239b4536853f157139b618e831900ae1fba733c60f0c3a2b64570866d155e398e2e28e2d8b662392267c1df063a0c7c71680231cc62b2456c84b71c46010c104820703c2123424786930caa17f425584ce9cc738b40ef8e6315da008c255831d063e399c71180430412081c0f0848d091e1a4c32a85fd099f14242c4852d0b5a133a731ce6d004612ac18e831f1c46010c104820703c2123c34c86db066e0ec41e0858f0bf62c62716c1df095639bc7318e2d13ad39be25589e91c5b17f47164e639cc639b6735802709560c7418f81e10d321a4c36d8655066e38fc1d885ad0b1a123c7324e6393a617f42558e2d863a0c7c0218207091e0f5c2c74ac58a122a9e24885888cdb088c71141ff863a0c6471641df83fe19b456c8a0915ba2b2425b8e23044608245388aaf0a6e16cc0ef8dcb099d) (q (ReplayFast.packedGroup 6 0x3a425283390db21c94002811713d60e4c2d6857904b60a7c58d4393965608b42a880e9094a0ce436c87250aea096c4f585df1636117422f83d5088d096e20285e904b62bfa116c0e91656129419c86d90e4a1b4c35886dd000a2634230845308be2c446a28aa5006e29944f540378aa619c425286ef018a15e42bb81b30282155c14382850862104c08187070e121aec3628687054a00dc6e340e99656129419c86d90e4a1b7433886d30d6200144c6846108be03a45888d45154a154c1168b1b14ca27ac37780c50aee06cc0ae8285020e10dc2bc410788ba1184229845f08c625c44b481071c16026c37f867a845b2cac36c87250dba19c4252822d0bbe0f1c230845f1a8a2a9422e89d1089627ac0ac86ee845b2cac230845f1a8a2a942a9857881d32cac25283390db21c9436986f7000a045c2a883930732031c4f580e91636179411685750b5a0a7a2f2c005022e183430d82bf0b8a0a7e1ea8d6e845b2c6c4f5800508ba117c11683d512dd08b608281bf0c5a364423640e99656129419c86d90e4a154436986f7072603a459386dd0d36001422e845f0af215dc2f28249144623fc0f081bf05a633d2074c4a50bd215e2002c0e915fe257c26b8adb0e6e2c6c6868b11080a0ecc32b822d165615441cc800b000a0d4c3728d5c845b34345888737163603a457f840515b60ecc4af86571bfa2a9411689eb19b223cc14f8a228caf135c37c86570dd21b641a980031ab923ce11689eb1b261f940d4861b044223ca14fc22d13d62b6c39b8b1b1a1a2c441d980e915fe10144af84d7004e357436986df0dee0d4c6fe806b154a29842b080d1053d08b656d87371636343458883b312be0094063822c9a1b1cdc58d895f15b6118422f8d45154a29944f5802507820314116c22d1ab929961e589d08e6f343439b4a5b878a0ee453289ea8e6f117422f844914b6117c22e8449088e257c56d84a101d22bfc26b84f500c6008439b418788ba117c0c384489a370d8c496495f9a1a257a590c8e1104210b446f495f88c2117c4af8b111a8a27441d48d6b13a62a944f580c30a9e2cac5908b1b07862b6c25288689643117422f8b21088e112456d85df02b212942bc8d7f0ddd257e593895f131e2c6a4afcd1b165603a457f8405076a257a68dcb2713c2346c58d49e188ba117c4f04d1b81d22bfc202895f07662b6a4afc0e915fe117c231895f16120d8c5774d0d87f21f92570c5fb07a62b82596c5df13652c861e28ada963b092451140e981d22c44576c46108be118c1ac8357003212441d7422d845a1b72074c45f08c603a46a089b88e6f177c59381590e6d2b8622e845f088d03a63f280e9026a27aa55fc45f08c601dc278835e955f17fc2254aab8ac20a5a074c0e904b7269459340e984b62b6c00e80c7077603a46af425b88ba117c0ac81611636096c5958aa18bfe113212dc161163605641de8aa104b62b6a550c45d08be2a562ef844c86cf0f841ef836906ce350a532c9d11621296e0c389b8813b0dd4405409b813602743284a478a1e02646a14a439a822bfa51cc46108be3512518c0f70c2a06a4306861b0492358c30180d1095e160c1838d49057a0b9212dc45f08c635041ab89a51372135459384a11a1a357a04fc09f04b527c622f845d030a1122074cd5301d127b61ab8afe93cb0f141dd8b2b13a62c424d6c9ad137127862fd844693a3118422f89d093b70ee44d849d38abe35aa4e8c0d3075127162568d16935b26b412489950432267a4d9c185089526b64d6849b066a1b7434d824903c226524d6c027049226524d2c45f08c626662728356931f117422f8601088d260626b84a11ced155e2ab85cd050d23ce16d82ba9187377c268475181ae2bb237ec0631c051bae24183988d67031c0b084051c9a0e6437b865e8d5f1bf435b46ab872e00241a2469f9a360a8234bc53f0da2086472d467d89be01841a986eb0d56199434d822f00fe09b40f045e3870a109c20f88f28a1b13941ad44bd89e20d72187c49719e6372c0f0413b822e1002096c13b025a06ba177c14b08490bb626b82a18a6a13ea14fc2f5052d0a4603186b284ff13641184257854e0812116c67101d508ae2d48e0683df07bc4d041f1841607820f7c4a9004e014471d89a5135a0a7410684bf007a07840fb8ce10d2507b61d988f283cb0c6c18c81851ca5059e20b8d7281cf27e40b380e70952009c1d88d5882cf039c1d889f90292014418d831d06322a544d489d3004603140f6829d053e0a8455781ef049a2b740f286990cde03b40758159022e059c570830d0b060b920b3c02302922a5406289a9048229440f286990cde03b407581b30d2a1abc34b87250d221ac426c898100a20c3c2a982870af21d4417682ef0bc608ac0b38a7104ae19f4105850d04fd07be251824d15b907b60288e6f0046031402881ed03e1039e4fc814900a2039c54a89a913a6090401180c514a207bc1168e6703e10a0e253855303c20a143588690845b39bc02841f183e21a440f0847d08f20a1434f81f283e31a74358829083df27e44d4824114a2052454a80231302014418d830f063a0c7c18c829d05422abc0f781f115c2170444088830b160b8c47282ef050617f4104863515ba16dc25184d90e8e07843908691097a1a3a0f8c05104822944126870d15ba29c434884d90416) (ReplayFast.packedGroup 6 0xdfc010800509360ecc19c86d90e4a1b4c37b8653090611fc22981350016173c2048ae500fa144c08e838f07be0f8404d8341085615d42d88723032611a457b434188ba114c49c880907ee25542d985b1024219e4302411d890611fc355407d95ca04d44c2845d08a6118c1a0834307c200e457b892f100611a46f7811c8017008424d83b306721b7433286d30dee117c23183990016030c49681350056117422f8af701e6252c0ac837700f90e4e19e840508be237a1bfca65159e2b54202837e870f12dc565437f959e117c2318acb1a362b421b2c21914e50cf619e8a6516190cf6033833d07ee019c19e8afb000a2c8c1b28ad709320ec419c86d30ca603a44c5845d08c2114c22f846306fe16cc5608137160e2bac1b18803125624b44978343020a06fc08f8411007237ba1bfcafb08c62c1c575836312650cf619e836580422b5a19ecb2313a22c34002849915f6018c56b83b908c2117c2318935126e24a419c838f06920cf436940e9896e2baa033c00500ce0dfc074836515ad0cf636f833d06a10d9601080050936274c586806308c2117c2318365126a24dc4948339071e1b4c19ec651067a2baa1b2c021000a126c4e98b0d00c6187c306846106ca2c7c1c98387080e15144a244078a6a2c1a1c9c4d709360d4c36f838d8da60cd21b2c9d3161a15bc27a836507260e341248a1e87271174230840f070e250c4a4862d0bd61d6c38b87d11af220d41828912871b090c52e867d15090d964e98b0d08ba117c2318505071a0e1c4a5892d06ca25321c6c45d08c2118c4a1892b128a0d961ba8b0681d30dfc03186150726126c010840701d20cd436e86650106117422f842f06c903a64e980e9071a2c4a203c3b30bc50e4e4e9861508ba117c56a84050bc6252c219843512a20c2c41b438d88ba117c49b8939085617f449f437f93a62be457d8acf0766117422f8937127210ac216893f061620ca1b2c4351295019e00283b107ae279c4ee806713de275424d802106721b7434d824913961b444e1434d8432272a1a5c4051bf9019e03183b1000a125c26b89d500420ce436986dd0dae1b7c332873500cd03a601083390da61b7436b86df0cca1cd4074433b8ac2050e068829681d3018c26b806786a6018c671400580ce03a41a5833b15b60d3451184a9000a26e4010806707620d940a1833886cb019c1e980e8869b019c07483d3069a0d944f58adb000a26e40108067076203a458d83c91622050c6af8339164e11f44d2823f15fe1acc5304143800a0d9458d89eb15b626e401086dd0cca050c0418a6100c60e4a1b2c06707ae03a21a6c06701d20cec1a5c3d713d50cee00289b900ce03a40b0833a867f089468b433b87a62c6a0a1c00513722b6c01081611c9901967268de31ab900160028b08801b117c2318d40800b2b6c074806707ae27ac01283d316360ec419986d30dee1b7c1e48b11018e2bbc0028aff080a0d8c1cc84830699001656d80e900ce0f5c4f5802507a62c6c1d8833315de1b5437986d30dee1b74002834b020a0f2458880c7131a114c55f8a6102860d94240833f06760e64006840900ca1a1c0df81bb06fd0d960a18adb08be394459384a1157e298426c861f0c1a150c03380e907922c441a583d713d600941e98b1b07620ccc57783df0db21c2c3698005020a031c2b7898d08ba114c231838d0d1e15541b28407087a25a40d9815d01361a1a203c45308be118c23387210e8e16d4203837507ee25b2203c3f712e90d9622f846306ca10ea0a1cadb08be394459384a1157e298426c861f0c1a150c03380e907922c441a583d713d600941e98b1b07620ccc57783df0daa1bcc36c870b0da61bdc063898d08a6118c203838d0d1e155420a84670286181421dc53112d5105622e845308be10ec4b985e70a621812203c3df090212ec19d8399080e1814233853906f90e361a5806701d20f4c58d83c916222b6c22f8405071a2bfc55f8e5114c22c9c26c84a10d1d0d2e22f8463148603a403383d316360f24588846108be10144a0422d88ba117c2fd844c80cf2b6c07489d31622117422f806713ca0ecc4f58b1b0bfe26ca033c34b045a019a1a5c4a109522c74593406781d2274c5888005022e019c06180c713d600ac07c406780ce0d2a1c9cabf15fd0d2e22f893682870d94233860480cf0cdc3698aef00ce03a44e98b11028611844784143871a0d2a033c3370da60e4c577800501d2118436b87350ca61b744e98b1108be118c4ae810507be2c2420a86510686016c23f84bb00ce0d6457f4067828600140df80e913a62c444c68453081e10140338b1b0d0e27843028b270c6e18b427b441581d2274c588846308c225741ef838d000a04140df898d08a600e419f868f09aa179434381930e361c2420a840509ae2c6c2368b270c5a17ec4b244158b9e26342298aff082a2afc2338a6109ba1c8a2f2c45f08c610444f64557807a12fc1a1439388ba23d21a5c45f08c60cf419d86510d1e016c1a584d506be2bfa074cadb165603a41d88a5a81d303a4116c0271446008412389b881d32cac25283390db21c9411685510aee0014595822d01d203841c281170b5a35bc1c983da882706fc319846d0fe616e21c9c45d0aa2129419c86d90e4a1b74338825b88be33f42bc81591529019e0338039001903a6595822d0aa2)))) (q (q (ReplayFast.packedGroup 6 0xfa40a087030d0e026c074446d84360782074c45d08c623a447583d3085a03a2234c3bb070d119e0128386887712e425b84b30352186c15c843d023a28ec21d802308cd10ee25c84b7147606a430d82b9096610ec233c349089708846b6443b896e2ad410d843a887b12dc55a80e101f60d2410d843b004e0e1a21dc47903c21a6436d838708f20cd2122c45f1ca210ec20a8411048a001457a849907ca283c5728a9b14aa154c26f871d0caa29d41f38ae68877002c00284b7049a26ba217c2231ad910561a68137069a034420a802f030203ca20ac00b010510362e0840c88230d34005808308220ffc0c08cf08823286c1a6440f804e1274689440d826e0f5c6b743d187a22742205c2a705250f9e24e821915e501c622f846300e20d7a1a6c3e5138600144ea849d004e0cd436e869b069a07821f2c24707c903ee07d83e50306117422f844907aa03ea1f2c0fb001626441ea89f0879b06146f6438d8ca634a219ec135053d07ce24b8e5881f7002c00286150c1a092407d833d0bbe180c6c9823b048e0824180830b133626ec4cf833b09b2125c29b89a309f21ccc34e838d134e07cc110899683e712e4129829d03e50e3609b8a30867b092400580050c3e18342a2833d048e26d219ec33d071a14dc12389ba871b117422f8d60867b091c4cf40fb8016091c4c84083935a26aa019c3c913a5002e00589a500162afc002838d092e00cc08e89c709b2020c07d83b1078e0f4c4f189f3081e275207dcabf138e125c4ea80210679020e019800b157e271c1c689e701060f344f94083800a0e34019800b157e271c1f389c307ca279c4ea84af09b2047424b8021010603ea1f2c4d9092e0ec44ea8d5f0dae1cd451689ca879b10444ea427f879a274a041cd0f0a9e177c2c74033871a0f9c0058033000a2afc4fd827f143e282c26c8061092e00842088a2b14ca28741d98d5f0d4a1b4c36e86d705d61bdc33287350676020c27e8a03086237f213fcabf13f60f945054033800a0e34005803306d62afc13f840b081a0f9452c440d957e15441bf83e514cd102e1b58ad50aa20dfc571427f892e2afc13f8a53070e136434f8ad084ff2afc1f2827f080f0f542d681351add0f96010849707aa0cf619a84d900c2008419e427f892e0f5413f837f14cd09fe1b58a5908ba117c1dc8d5f0db21c9459685748067001424b8abf04fe00cc52e8a5314ca29641d98d5f0db21b543928655080e15441f24407957e001453384151b2608246b343e58bd215d2019c005092e2afc532840d082a00cc56a84070e660f945394033800a2994206841509b2125c010803301f6153c2058b17076615643528aad05d6050a205c4af07ae102c2c74415957e0014311861f035a06a430d845f08c612cc25c84b715ea12bc1eb840b0b1e12442b0835f002a28ec673876081f7008426c871f0d1e346433086d31c9a10e46af40338066001422f846301d22c8c25783d70816163c2a784910e3e0d7c33080191c9a056407d440d89b2125c206841101d22c341dc840f8aa235946af440d89b2125c56a8387081e2b5a13fc005092e2afc2d68a65081a09fc5298ad5070e2b5c57184d9081f17a42a88d1884ff125c55f834700420cd436e86d70cca1cd413f8a5d14ce16cc527813708be118c3a784d506be016c00c808302b2358a206c3d70816162a13fc021082a103c26c80610042125c22e845308be118c687840d066a179c2f085930da61b7436b86e70cca1cd413f822f1c9a284415084fb062610c421b80970a5e25a46e08516881f103c5914415804229942088b0d0aa21032208c3bf1c6234246af440f89b216b424b8d0f081a177c2a78d5a881b136424b83350da61b5c3478735098e13ea1c6c005071a126c56f440b8616392a1c6c005001627bc5768b13157e298c206845f08c60d5c26a8adf0042102c1c6440d896e2bc2205c6e70d1e08c42ac855105d62aa419d8b2e88131b743328a10880f1364373868f04fe15642a882eb152e0cec57143e7801626940058abf03b601ec12743e595be294c26c8a2c87bf034407943d9803e1b421c9c3630aad0e466f18082867b117422f86dd0dae19941c8400b87260cf44f8800a8727002c1ea833c87231cd404184fd02b2177c225438f805635c407c437f830a117422f83d9155d0dae1e789d0869312dc5074341838a18ec6ba8328867b27744ec89df06c6277c03d80050c3e06b4306819d08c61ee44e540678ca20e44347400b800a019c00589dd13b227cc4f389d5077e126401083390da61b7c031807b033a06940c4833d069e0d8c4ef433d823a0efc24c802106721b6439286d30ca625e4230845308be101420589e31a8a273c2a98e330b5e16c434784db06921c8c380833d07ca0f9c01d8342867b1174230846312ce10b4420411d896e2762005c33d00ce0014532837f09360084005811d15f22c0c1d9855106721b4c34784b715c9047601080050936018c08e802107661bf43728338823b001424d8a65162e0efc19c8ae90da61b7c08e835080170cf4033837f0042001424d8a6508ba114c22f84630906002c4c48af9162e0efc19c86d30db21c9409a8ae9068200e401d8b0506c624b44978803081a10ac234865b19ae19cc091434194ca2ba43298af90e5604761b18b0480fb1bc41b5400b80ce0e4c5818985067a) (q (ReplayFast.packedGroup 6 0x46412280250936041c19b86dd0ce21b4c37b80c7006e086410d80ed02b208b453c8a8514de0d2c12b8a6a848b093424d8025020e0cdc36e869b03c2289a10fc49b08ba11841a6841107ae289c09bcaa30b5a04d4200411b84322a3208cc349006d01c6257811a806300dc0388119095e00c408dc21f03d10466038840d069a009424d8107066e1b5432a86dd0d3619c406385c100f613d430f860d0a8a117422f80ed023223942658901120618cc39e41198136046a038c03700e204dc10d821d023104de01b8a6f043204761a48a0682330d244ff407181d2126c04d807107ca041c01283370daa19542688cf30a6e29f2038c0e900e2046208dc4d10a6e07844ff41198936387c24d83310daa19546798a1880e303a408383b3069a01c40138a1f026a060c678407187660ec424d809b00e20464347846108be0e241c588fa8233117422f869103c2046450f40718936135426b807114262bec2038aa2806f026c0d4861b006e002c1f2834d132e27dc532849d147e047409b840d14660aec10d8cd9145e156451b82f508220784524869102361a3a09bca4b077228da08ec037069a002c4cb83e513ee299451f849d01360914525811d0aa2045c09b8a3705ea361419b85ad0da60a7c37b868f1482135408d8071149228f420a834b145d04de1228a4b006e0f944fb849d026e03a2122c037069a0f944fb849d081a28cc10d8a3705ea387208ec037069a002c4cb83e513ee12740748a4b023a04de519821b0b662a8c51b411d826e1f9c09b83d5023a290201bc10707a228dc24d8869006e292c12d810701d228dc17a849b066e1b5432a81a90c36045c6b785ad0b8238fc51982bb058e22ca01bc25b020e28dc17a849b066e1b643928037147e0f442a888690aee045c122425b820e28dc17a849b066e1b6439286dd0ce200dc51f838514820f4c525855108ba096a1c2c10701d228dc17a849b066e1b7433286d30dee1b7c01b8a3f07a225f422f846306ce28f41ac8d4100b6341c4cb436788ba114c22f8463080a0e544a58399125a120c2aa83f907ee0d4c403894f00d206fc31983668277101437586fc806f28dc23083d1020e117424d82f5006e274c6b58a4b0a9e361443485ad027500de19b86d90e4a1b7433886d30d62118422f8d45145e0e141e8897d08a60f1c1e48a411496154c01b43d188c2117c06380c5147e351451742f5804a009c1f289f684af010c11182a704ae123c149815d854e188c0d682f4820f0ec40ae89d3020e008c24e83d10776057c55e821b1a250f461d8815d13a6041c011849d013606a430d8a3715aa0edc56b815f1562086c0f086930caa103c2d683e90572134456885610a6a0f42207c6930caa127404d84d287d3010c04d845d08c2100402b84d115a2081429a848f07a3133c56f415f88ba11842e0813d0801057608380230762118422f815d146e2b8c1de8ad51a8a0ea46b58a970186123c0af842f05360d94141415f95c6183430d85c51c5a2ac20aec107093a0ec407080e901361174230845f08c60f141e08c831646292c6a283a91ad62ab40618019002e123c2a7849106be2c0c0ae8285053608141048aa30b5a015c200415d8d6a121426b898f165d041e083815d02be282c1e28a2a82bf0ec4070846108be057c1f483c519060f4452543e98762118422f8a3715aa0f4610f83a91c6a35aa0afc3b10352118430d845f07a228dc0af8ad487a30ec407081a908c2186c22f83c51906292c0afcd451ad60ae4247844a82bb041c1d889d3143a0d2451f410787760ef45058a3706922b8a01bc6ef1b0a21a42bc828502ba057c01b8437020d09162d68d6e8237135426b8071147903a65738a750a7e183430f854b023603a4246845f048a002c1a689af07a20dfc0388ae915d62b942028900848b046c51d8349141e29d4011824485eb0bd4133424581360e1a08dcaf50236118422f85510aa62ba46a28a9a8237046c5078af5093203a4246809b048a0fa400589af00e22b9434784df048229521f4c11b0876283a122c691093210f40f080271595046e51d80e9090e088468b40e98c1a186c51d82451536046c55a83e9141e0d2407443e99596091454d811b156a086c20742459476010c04d861f035a06a430d8281048a0ae41028207041208845078ce7093a2afc57283e915ea119c01181e10d2200cc57485590d1e135c1218af088cf002c12089ae87d32ad4306861b0ade398a122ca3b085e088c6d5824508ce283c51d834915ea126451d855307d21adc36d8d031595119e122843b8046026c21d443d843229d221dcae714ea0e1e24e8696848b026c30f81ad00160f944d78a0f093a29d46738ae7048a2afc1f38af115ca1cb439a82ec86930884713409b870e12dc1a4809b07620f141dd8af513a62ba204dc349004a11e404d84b709720cdc36986b1090212cc51d842f07d30a6c1538a9b018a0a121a4c4b7013611e424083e5069a0d24532840d004e2ba457a83b91b0a0cdc2648dbe823b117422f87eb0fd210b40c087c4823728ec111804304ad04660c1844881d3398c57a409b887628e425b8ab508f21204574843d023a119c234809b15ea16cc6c28386813710ec25b843d023a2ad41c38a39096e2ba42348467018e260c25a84790902114c19b88690da61b7408d81190dee19c41cc839701da) (ReplayFast.packedGroup 6 0x1c2638587190f091c1e38487068e171c6c13a827112411c26384827d0e151c6e449827d114d1c1e38387c08e331e8c13987be8e13248c13888a88e071c0c384892704e222aa384c78b11311c0e38187c289cf1c24273876904e61d92385c27511291c263ff876d04e21f72383c78704e61e92381c78b0f511c0669c819705751bfe0078e468dfb39e414b46f98a06151a378c62912490bde310861f0c320af40d786eb05ed17ae21b85ea8ddb12ac28446eb8c42187c06a83088d8b20a4444890511d622dc36288c88dd3089411082ba8d970ae411182bc8d8b06cc18b813f0b9a165c22d8ad2873f0e7c21246bd895239a2211c0a706e10e7e211839f08a11ae617f81428d6b07140dc81bf0f8d13ae27582388d67050409f88c68a57121c29546ab8ffa06cc41846a59232245c1ba890e8a57122429546a38862252a347c6210c26187c305868e8d3f13a41ad46978ac2356a037c06f00da06ba151c2a30ef11a3e69882068d0f034c0794685851e216a33ec01901e919ee2b988248cf30b2c1ce466d832e19b22c8c5911c3519d621588de8bcb10b40a08756873b18a40d980e50ae61792188c4430739047e07281bd08720c4436586cd0cea1a1408f45e58206165c2f24677827e196a087c2b9056e043c101466d834e0302330c28b0caf0af40cf82fa82cb00bc079411f82ca047a10fc525043d044e0898657045519760eb8e08873b0e740a546578ad60af2311c02f01e9186e2b584928c2b0b546f481fb0a9911ae0df810308d511f623e87588c0b041426d45eb9bae386a2f3c5e717ea082c61245e78432084c5df45e58cda16da2f1c5970d91178644e83771135173e319847088d7364423545b982260af22dac425078e1142151c465054511f63a4847c8b6320ac07288f68b5f07ec11345a1820618c406d8e050a7e19dc3a6808084b7040c12d441f8846107c0a783aa8b2718cc2bac1bf0d79155621f84228a7333ac08a45318c763632184c0d9035d063e184858a831b0f54242418b804e07820b5cb0f0d2105a606c82f6824b05a40c5816a824304940c6812082cb063c0b2452f878a39ea28bc8ed0f32144e1bb890289f308741088bc089ef23943b382cb0f19137666d8ca10a6e327a26dc1bd1b75133e0aa82fa896b18d40de84b485ef0bdc14b44c9899214fc29d8bb089932e8c29b8ba0898f19741e841f599be07d2258c5c1096112ee1fe83fb05c912d615286b9064912ce314851519f1016e02d835a890b061407b447d8b2e16da237c4b909a111a667580f288cf35e469a836688af18ec6cf8366810b074c69c40818b2e16e2001c08500060202225c0a504c510f64618334887700844c0442f89ae392208dc0c5023500ce0198750882b06fc6e74163837e058a208c4991a0107be0a481ee8543125c150440f86ee1bb2206c49b1545101600f81e087d3008c0f043d1893636221d1c02106710e5624b8cf28717128467742ed892e0bb21b2c4a906c90e263258d38870f16841d14385837211ba1bfc3190e310d9e31d845681f7038407d4037806e29121b2c02706690d2e0ca81a101810bd625b84b9183d0b5e25483c11ce90a8e435837710e10a7e03084d9045d0a56015813501f1096e2cb82a28297052c21042578c32184c2b6885a848b067c0cb818883df07bc4d4422d88c6029c0d7421f8a42124a0eac45f1be506a60ea80c0834b276c4d5415f86c624c20aecb03157e299a08dc55305090466215880e806300c408d8adf0232104209bc5610b1104760118cf703c1046601881191416008c04d8ad1070e29ca08dc03115a200c408c8a0b023603a422f8463023a002c4d5830f0d463504567411d8062046450580e90236008c187411b806e0d240188365141501c66a980ec8063046c0188137023201c408d80310936041c01280c7066e1b74338869b03c2047209bc00b069a0f5c1bf89b50766236a038c037069201c410d811b0062126c4ca800b003a041c06383370dba19c408ec0ed08ba117c0ac8aa102bd01c608e85c1026e0824038813d05d101c601b8137041204742e0815d1aaa10341a680250936041c19b86dd0ce21b4c08d80c70062069416b8071035208644cf8e41150906a637b86df041200dc04d81ad033a117c23189951406287c2ac813b0d1e284c02184d501820d7c008805880e30574311861f035a06a430d8071001e08ec1838ce71ab6123c3b041a58b82082409e82e682bf26540b08a1e82bb158415382950526005c0ae411d806e047409b821914dd04de018849b026e009c0af89a70016041c19b86dd0d360f64537415f826e009c24d840d069a041c70e4137806200dc09b8349132904de01b811d0136126c005801d020e0cdc36a865509a200c401b811901c211740ce81a508c6088c0af83d31432287c0c48161102a0dd440b411b8062126c01980371362002c00e8107066e1b7434d811b07b22a0208dc349143900c607480310236009424d8107066e1b5432a8033006e026c09b8349143a0f9c582413780662a0208dc49b08ba11841f2834d14ca10341eb8a1d157a086c09b403181d200c408c811b069a10442068a27158e086c10f411b823200c4122822d0236289a116c02501d2126c08383370da61bdc36f80c7023208b412b8ae1143d095e22f8e51142625ec2028367126d08b622f8e510062))) (q (ReplayFast.packedGroup 6 0x1dbe03a835c8cfb004433e476d8dea0cd21e7c0d101f1059e1e781668ecb086c1f445598ab20a121a9c4d706a507c625481f08ec3345c2438daa8eb70dec1bc88ea8ea312ac562474f863a167c312459989fe166225ec51f0d9101de03b84bc8acb159414947498ae62392054cced01520d6a39ec5670ac61892054c0a919cd1bd637a86d68e6f12bc2c740f181de03c4056471b8d9e19246ee871a8e5b16742cd84928e4314043ad471f83f6379c11f8226832b09f40ca46378c8e02120e1c63703851c7631e86028387070c1bd8470874b0e94212471b814a06a235ac71b10921dec13888668b0f161c3c546b38d661ad410d8215176d1c6e38d827d04e61dca38dc84504ea1dda134c01b015a010c13447198416085c60a470b98ae31dc1e08b7e8de3178c62d8c85078a2e0a363c3c118b11ace62686b317951ab662d8c7f07762e0a0a2c1c50289027e04f8e150d8e1ab2018c03100091b26322854a8d8b097410146c384220874612439d89520e7231ac6330c6915562ea8554822716a4089438789461012188c5d706210436086838680fb116c03e46b5981608345eb46b3841e300a355c2790d1f09cc423467b989e31045a78bcb09421a3c6de8d1488fb11f4355867b12351aae16782d30ff51a3e19a836500422cfa346cd090661102620483348cf70b3440645e789d20d5a2e7c5e70b9d19de5e98e7b18ad199e135889e8647048c6ce83228407010c101457b9aa2080a140c4a5004a0f146c1857a82c70a040b1890c8be3172443945e38bc62e241df8b7a8bc70f0c1e08c608b9f2f4c63c820f180d130626082008b97137c6a787388327064c0ca45c990e20dd44354327864e064e33381928b6f01ac72b45959af614322bac6210c3e035c1d54571877e34822a0c93b12720dd4494452b894a2fea23ec7d310ea0b44431445797162e441dc8b8e881f031c1dd8868877b39cc1cfcdbd06c90e76250849b17f10e1624e84a3095232fa101c4c104050dfe10780271ca90ca625c820f1ca90bc617883c507763292178cc95077a323a140c281121907b65be8b8316f607b45c04281877a0f1462c425b8aa215e20dfc6e506a106ee2908d37084506de01283c51a41032606486b50d5506c65d383b9172d065631c8328832718e42a0416399a62e020a2cd9f1a65032635a81bd036e1f2a05bc14f073d0266295878680d3015c0344097895604da034c069060a233c3b0808184e22212034c06909e606c2034c7e500d206c40408db106fe0afc04b88e5013218a42a383f509ea37c433d84270be211f440e4099905a025e0d8851d010201a404b88e5013218a40dd837f057e36c41f783f511b615cc1ce80e513ae22d204cc37f057e0bf46d888ef119a22f422d810307ea02dc07288f8812f06c4034808106fe0afc6d8805511ca0fd438d408180d206c437c8547061a090c124868f0a361464309860b09260a2c17d819502aa0fd438f406980d21fac03488290362115c0348081120a14743d288e5037623ac22d86290c1618644448317012e0b5469c82fd032e232415c813f0b9a0a043bf82f10d86064c082822b11f9025e28588b702060bf4362408180d201543cb406988ae06c428e806901021fc404b83771005025e29687c5070a145417e87e0810301543b3406988ae06c428e876111ca239c3a881b10a3a02640df85cf0e1e18cc22a850b1032208c18b8097081e020440e82cb00d10206305850b0c320b5469c82fd032e207c15c86c90efe1654115882680d306fc2e787130e921aec387863308aa20742f18597020615d412d808105d61c842db865b0972154c06485cb0b9215c403481450d1902660df85cf0e1e1afc319860b036214b4309850b0c3219dc04c840f068e036c37882d51a720bf40ca81970eda0ae418b82810efe383c1158425118a1acc0b146f18a5a145417e88ac8cef1474296851505fa230227bc77f0455115e02a832508ae1bc2259c03d03ed115e0d8851d00aa0c9447288cf0f0a115a192c7970e9e1ad43c8863b064a1b3438b87b50f6e16843b841b183620c1438e80550e1606c602a860b0c3213dc39682d51a720cbc17e83070362065c15c82810e3212cc40c8275105512ce4728677120e240c25988ca8cef09d444687370cee220238cc76f11ca1e3c3cd87970cef383c3e785a18c5233e227bc0550e5a0bf418384f711ca1cf42d088b904ea21fa2d0c8e304ea206413a82cb111a0e7413a88870b420fd439b45a186f619da27bc7670f1a1e6447284f70e3216841fa87968b2316446e346778386173c38784550eca22e4415888b11960c5408180970ced1ea62208da88de3234c13888888c6b18d437847a58132025c45147a380520242385c3050e151a3e172868e8b0f161c48f827111491e2e3d087bb04e61e0a3c3c4e10a111d461bb88d88bc720742f1881e88af1d4422b478586ee226c138890e8edb20646e488808ed315841e9858c88af070c22b476584ea168443f476180aa1e4a3adc50709251a3e11380430d1d1bae375801a8eb309342a341659cf205923a8c2d104e21f623a7c8e50f220b443b3474d84e217823a3c19508ed1cf63f682750fb11cde444827512051cb602a87238e3a1c2a38fc44f08ed1c2e385877c8e3b27d413e827511051c6e3b387198f1a1dbc3ca839d0f351c2e3cc82730f21) (q (ReplayFast.packedGroup 6 0x2ac400282150ca2196434886a10ec212cc505829d11562a5a0c3c3b1030d1ebe3d781b6830f19d40c3819c91db19d40ce840f160a09fc51c8b0b119a2a72349c6930caa2aca46ac553053a046c6748410919b12946c0458d891e1632463c5150b41131e26384b2918b19d41e9819c918319d44e6819c9173003c6fb48b5830a28a2455c675033a0f4c2b087fc91530f5414a48a78056015c1ef48a594722a4a09dc6df0dee04ea451c29d0195227601580f280e30584038489b8db60f42199c02501da354c1994899959e2afc52948958aa2154c44a8a1c912f118422f8aa91a8a2c4a44aca391405224e109820f13fd1ebe2a785510aa635ac54f467591260c2c33a45598ab2233a215c7b708561eba403c9150856247208cc119100d20de216883f085620da216c42d086e254233ac45d08be19d4473489388ba117c59048918c3e18342a5459d8aa2154c56a8a39152d166e2ce859b0c3216642b446f98df236ca447c0291bb1223615f87630e81222e06383bb072d19d633a88e090d716a4172482788860d72075c147031102be057801a8003000400480ea8527186430585c483f715842578aab0526004c0fd81e88ecb0d2c03c4531820a14c2191c1bd064517ae309854a8acf18bc4134291837217aa0e2c4a1052106560e2819488db127423641f1804e07c20a6c14d10d510662b38418874712941d1452b895214aa3b0c49d0ec917b61108760874b11742f6414f829e0e922f5c62d0bd506ee0dd8da28067157c019475f8b461d7a25ac2c30969221e6fd82a49107008472648818c16066469c432783820c9a2d0c1b90b4121fe072882090d70a2417d48698a521a7a39fc025094a1cfa2dfc5bb0b7e1892433c4b9093a083c26948498952126c5eb484791ea0dec3ca473b8b3a131235ac73b0d69211625283369083191469341458c760512418c6450b8920b62cf82ba904f386c6cb8d788a1f2e941dc8b92864f143c193482597961af46204823849e0bf411c46e582aa11320c5c4a9031517962cf82b685230d8c3f986e5052112fe31685e4896712fc25946b389f21aca157c2af0409207e0e58e089033186413248178a3a0dba07ecaab0efe036407e42d985b2167c15c81971a752056243848f070d1f1e0e98d3a8deb1bd41c047818f02223c136879e84d70bc413543ad8e7a0eb238cc13d09f31c6427c87c68f1320541058788902b2d3410c8b3a8d1f213c3478856901f13842718624901b213c3ba82711085200e2438a168fdb1fb4401458f8956157c2c7480391aa200c3cc47ed8fda1e4413d884e8fdb09e413e87748b6316c43f64087828e07240d780c1010e1d4a1ceccff0d3e0e722c0c489154d0e766768264870b0e141ce8be9092e2f9a2bec57d0b02124a401c27710ad1ffe64680b916b11ff62ff87368fe7008419a47a1844a389a3c1c02b026603e2135c78304da09ac3d04783912209dc3c147e9816e11323eec021017228423ecc7d91776084c5f347d98432082c60d47a78f4e08641058c228f4f2fc41098bbc8f13084c5a3473b8e761e9c3c4478184ee09ac3c047a784da09ac3d347898f1209dc44b47d1804a0cd23e7c0a701420d6a3e5c49b097210f23e3c7191772084c5f0471984321c621c1c02101720e0a33ec2131825022e045867c8f87147c03447c18c1218642a5447b8952387a117c02100c201fc32f86650dce1b74117847b066901c601283c100e20cd23dfc5fb0dd91eee3918c468b730b2445741ad8aa606b22d4c5a90b7110766738daa82af10740ab43d99b9a0f623dcc4ed08360d723d2c0771b320d620c9c2c304e6064a3c5c4f71a151e1624484910b1d1dee3bd805700a61dd23bdc76700aa1f323bbc253053d0e8e1df83a28ee70ec407b86f08ee3122c284432784fa0de4193409d90120274401476d8b461ca23b1c64b01091306260854a88af121c247858e883310641d342f185e2115a3a4c8e505a621423a3c8db0e92239a39cc16311b51ca617482ba8ab3239416887e4824304840de8dd48197032c2ac46d18c32080c15d46ab89ca0d720f7c1ef132514e629c81ae8ccf199c431888f04de2462333c6ab0cce21ca364c4a109361294668452b893614aa1c1c76d07051a9e1b181be8bdb0c7c324851f0c490c2618e810b0612128e2cf82b8870f216c2a2416b94e20e1c2f6816b15ba1884307831f15b2151429b888a870f128c538824113521a9c18f831b1cbe2b340b58add09ae0e1c29b8ad88d4f29c4028820b094708ec50443878946348c1c3416b82d609344d4416b94e2014456c8213048617b4528816b159a1ce435386e7049233843488a0919ca1b420b5ca7100a22b641098e6114a217b41248a09003e05ac01e8ac88bdb01441298a508bb7136427e4479906624fc21b8938835b12e414e821509a61ca434e86b103ee0024142419d88f2287c1238b07000a2a1429f861f0c1a152c0d6819d136a030405c87b288ff0184328447995ae12a401384791a2506fe0df836488f3001410c8a8483eb15441cc416b80c205ac23d847903ea08ba0b5c1e102d61a4423f86e7045d05ae0b581e0838710dc0dc85ec832b070c69a81948aab0c7c293862482a7054c2aa445990b61b2222ac45908aa0fbc4704555829e006a0aac1550ec510fe320843f0e8e15522ebc5d70bb6124a22cc45911b9) (ReplayFast.packedGroup 6 0xa9445e443d8c92152a208c28f05f617741d3440f82fe11cc0ec44078b4e168c24943e789da003208ac01902290f963d5879687c317d42fc800c87a316f42e1800c876b183c3108544875b1cb42e241ad8b6612640d64399852615a2157c4c3055d0e5e00b82688703184430385c486ff211c47b436b822a002a1b4c4b706a10d7e1118daa86a3126c21e434d8936230c3f9413983a60302095c12b0272002a19ec03f06e10cc62e886028277175c09d4309858a23920d1c1530841066e0d1819b031106ae0cd81ab01810a1e24184d50732100c1af427f942211fc32f413b89da0d7a076c0c702c2007409d866b01d905460a8801a82b70034301831b0619037e060834b01be028a01cc4a50042154c06283c51a0a233413f86d30db206cc690815b0d621c9408d82870af2040c2e686290bde1644393847f00721a22176c49919b909fe1e286ef1aa62112130c01901f1097601581a4836306c412e8ba9077e2e5212ec3b3076a2e620d8c1b1175d070e2e681c284b7097427541f590962394162884e800300046ec41f38002223a0dfc0010b7d06be0008564834b0004234419d8002203a0c3c0010759021e000808682bf000429c412d800204b20aec0010aa90506000830880df0004037412380021cf2083c0010e9d035e00080d681f700046ed40e98002351a04dc00104c100ee0008744806f00046984031800233aa006c0010c49002e00081ae800b123c2b182bd0d9636aa000c001001600040f98675033a00340c3899106d606944df833d0b5a00141f2803101360dfc4ca400d81f600ec0f9800d09360012006c00d0002048c0f98675033a00141a683e514260cc436986d90ca61b7c392810701d200c41b18a2b006e101c2bb410783e6048c00083e506621b4c329800d14260e4c50740fb8002264401d80fb132900ee73d81f2806f120c2408351000e0d0a000c27f03e600940028deb0dae1cd40008347157e269401d8215041e041c1e28036820f07cc24d8123020e020c5978ac70f42289a083c15d149e1e844fd403b800226941a3812303e600940028deb0dae1cd424d803100762cbc0ae80838a6a344201dc005020e00dc0f98025000a37ac36c87250b6610442a88082806f00044d28abf03e600940028deb0dae1cd413f8037010600ec08b813d119a229455e40838002269409181f3004a00146f586d50caa126c04d84cd036e14d42a98896807707cc24d8675033a16b42658d6f078e29646888b12806f00041a381f3004a00146f586d90e4a1b7433886d30dee126c0414001824607cc01280051bd61b5432a86d90e4a1b7433886d30dee126c04d8675033a00ec0008b010a6a13342d680370062041c58185b3156e04f46b783c715f2020e063855119fa07d412d840f111606cc6d28105162900de002800106d209fa000c00504fe000401b80e9041e283a01bc03b000200dc30f860d0246150c231815e806f048c0f98025000a37ac36a86550da6194c04d827f0a6a132c513886701d200c41b18b2f068606dc0038483037d000601d8001024607cc01280051bd61b5c39a82ed1519000609181f3004a00146f586d50de61b7433886d30ca6026c13f853f042603a401b810706c60d0c1c08001016a045c400403b84fe082404189c50282001413f889312f6048c0f98025000a37ac36a86f30db21c9436986df0ca6126c04d827f01d200c4083836314560d0c44a8007001200ec01c81b70af20d3c19984cb097e0df20a0c12303e600940028deb0daa195436e86710da61b7c329809b04fe086c1f3820f01d2041c1b18343000e002401d803900020d3c19981b30282114c4bf8df4810707cc01280051bd61b743328083072e284a041c12303e6092c11f8a7901061f7452b4397800a048c0f980251bd61b5432a809b07ce29e21b4c21314f109fe0f9802504fe37ac002427f87a20e5c36a86550da61ac41b4812303e6001404d849b09a214fc4ff8123000a14d429f85ad0cea06741f0822504422a345488a6f006e17ec13f86971502228c53543e188c611742e4812287a31b5432a81f3000a026c6b3439786d21b5432a839703e61294091800515fa0e544ff86d30dbe2a34091845f08c6266453c83630b6e08fc526439783e6129436a86550246001404d84d10a7e29d21b4c6bd03e5048e0f98675033a048c2d683f706d22c1413f836b14722c2c3d789de86d3048c2d6800501362b9c0f98369161623040188abb042a10346b38a190e5e0f9436d83bb07a10da609185ad03e60ee42a881b71a420f940138a18824707cc002849b15ce261c33a819d08ba1184229833d13be0094476811708020ec41e983c7066e2c2c58286d30dba1b642a880c70ca61bdc3388725072e07d4076841104b60f840a081b3024619cc382865b1b4a00e41b4872a854324cc3da837712a907ce5688acb03e62b3c1b1889114e6118c498853f000907ce56884d315c6167455f89a514a62b7c26c8005013607cc39982a089a7134c4608ab1000a00c410a8acb0cb226ac33a819d118a278456f800d159e187c306846300ae2b442a183630a6a21ea269c8c10cb226ac0068acf0cea067455888c513c235bc56f85ad1596001401884970136085456884d30df60e4a32cc8990016007432c489980c6018444c46598cea067413f8ad5018e2b2c018803d1182))))) (q (q (q (ReplayFast.packedGroup 6 0x16865a78c2b1882313424d8021081115ae0e783bd18a631546028c5700d630b22b4c93d10da132c49d42679c46010c71080a504cd03b66248b4f188a312c0768b788a8731041de8bca8a63132c3de837912c5124624887708a33004c6b845118f66132c3da43b5922224e449a8531100904162a188dd020a1f920b7c8cf11ba238429887e481f70ed40b780fa8107125c0414193837a064a002c56b000910d61e2873e80cb0084032420d841a10d2269c63109a5120e0dc8cfa8037013c024801a88bb07ac30f41938a22064a1c1c3b10b610dde05c822e85472de46208bcb0a5e31420f9c79f08ba245a0bec2a310e100de2a3824d006d05ce0be817303e50d9e281859910b6131201bc037021219142a585470a0614742dc83fb1a2e21442e788e111b20ddc3c943519832309c0db8b72806f151c12483671b86151c2dc8305006e141427a852d05fa0e5c2328df107ea27343a3835110a2173c3ec87890a560e0a1dac89d019e03ea1cbc8e7117e2384148882086cf0ba401bc54704920e5c1b3803707690d9e08487c106ce192c6e1832f0a3a16e4359870110aa0a8c2ce4367872e04242a3836708fa109423fc24309e510963c0880c86cf04242a3850505821434697851d1a9606840cc843d0a960164313802b06cd0e5e084851f072e0164015854b0c4e370c2a384ff097e140c23f87c1074a14142128d9b034206641b3c47d09060d9c213818889e72f2c5a78c411886311c6158c4500c215a2212c2430a8d0b060088d2a84672d3c6238c411886313c0e28c44839f2f3c5e88bb717a601ac5e1410f8c96073a084c4f30a8e0934084871b087a146c02a8dab0a8e0ff41f783fb0466043c446832f138a1acc2df42338212151c21e851903521f3c336834b0e36146c02a8dab0a0612fc3e083fd07f6386436882bd05d2186c18284251381050e48482c08213151c12682330212167c322814300aa152c33685b9057904263ac81088afb37f435780ca88f31d4c15c410988f2042428184ff0466050c09e853e821311e411981431c2604f4084427f803a09fa23cc14300aa08cc33687c105720af42dc8dc305d1028e00d80a30ec911a642882cf859e233a22cc3b708d232ea0a1c547049a014c281823309fe101c23c81431062158422c414384861b3c23c87630a0608cc27f84070a0a015418e866d097e0aec368800d1b56189c247814289b7250c48b8605101113065ef847b1919050e0a1847d06cf2384235814f1bfe0fb4467836709b61b3408287171292251c2d088348287012c02281c905fe050c0758427098113be10c8c9e898311f4241c46b11c111e611984790f8e140c282845905160a34025830d014635a223cc23305520a9c28184ff080e0154394864b027236cc02585d888d7119c467430991620c24467403b8a0a00ea119c055046508e61808238846713cc11940d981b2002a161c2c30fa90b063fd82c10fe90836028820d042227f2231c2cd05821fda21ac65900a108ce11989c50a8d08ce231810f046610d2231c547021e1d8c18689c5021e36bc21ace21076910ce64f867d188d0ed63598850821f0154087435199122f6c607835118c1043e087813d07f60b9a190c321090613ba08fc9571072047c49c410f821e23821ccc7e308d622ba1b5c4331239043e02a84f3021d0cfe65e8463197206c20a7c465029d043e09e810f05cd0c862da844c829f11e42198435107d043e1f886450a961474022804b0a3618842a3850309fe12f426084bf0642119415f83f70b3217041b584510732074c19f8243049a0304087814f0f9e20dc2f583b511b221443d38363198a30841078bee876b173c4284399923a1fec41789110c5a363a1b5c30505c1053e3a5814e821f18840d380150b6d00ee31f83b51c2620541cc803b0af900de0f580510c8a13042a384bf0f820dac01b85c50ac2043a32dcdcb03151966536820b14090c8619082e0859f0b3c47245d58baa0032319c1051b7118a6250868d09f5189670887f90229187e02880368c1b045434283a88c0f01d400d40ed876e03b203cc19f00f21d4a0f7c1ef01cd180e18e87530036002c06c82bc829f006c286814e8bf7054c3b745ef803214322f5cc0918ee30c4637806b18c9177643e846710c90dae32287c108b212ac2e242c390ca0b0c42f434192720d0448840e981d20daa2ecc28d014517260128b308b4b124c2d284c48647041419145bf90ee218c43a87d310de18a430245b98a3e080a2dbc6eb0036035c12b45a3827a1aca2cec8750fa6217406d88708b231bc446d45799856311c6018c4500d6310a1a8c0270972083c1a844df8dea3532035c4df00d60d8c3ed83928aef23841a088ce83eb07d447282cf0b7115a626f86a68acb126c24b8c5e8ac700945b445558f820ae22a1c8e50fca3784470453f880e042229cc4070579135625a814c89a718cc3148976899f35f42e2859f040d04562ee84ce802b005408a44c38c120ae225fc6070bd5069616f83ac81e7069407988b90167006405944b58c220be415e44a5880e00321cbc015072d120e228844d078e0552240c63d020d11fe28f831f0c8a1cb40064205806e0812234c3c10361118e0d883c51979118627185d909250e5e007839688bf10dc410445d86ee243a229c7b50ed61e7c25a879c854b1c4c35d88e50fe2) (ReplayFast.packedGroup 6 0xea201cc5b5004a008459940058072028c6ca8037000a07164288187910a09bc471417d90b20a444084063816219f201cc03704f60016002803918f22d4c62b8c6d18c60084031849b066a1b7436a86650d3619540c3806788da2f4c68b8801095e301c63e8215157100e60518005057e00e4197803703be18dc3a4809c80730dc4440836e800b001463c8b5318ae31b424d8021066a018c36e8665030e315c5a9802118f2126c19a86d30dbe194c636806318c612dc28c85b1005a271468b880100b231ec2458c07006a135c1a98d2900ce100c1ee83af18e9001622a80a3006e077c33684231b2a05f411981c506060fec1fa83ef1be20b9c2b48427079a27340b187f9000a00e41d38535087e24c43a38c6a82fb028c4e2833d07f605f21a7c03705990cf60ef8303806e108c166c8d911c60dd447041df88aa028c01b851903be07140b783fb07ea0fbc6f886710ad2109c51281630ff210641d48039087e1ea429a874707062e220e2cc5d16aa31c463381c5190d077e01b81df04f30fec33542178a2e1d6c1f241cb8f2a23a41bc88f681f70c6444e81cb01f5077e4e280a302de05f61fa8df10c02390c3a385b682df00dc33540a382de11f4051803707ee05f4333861f0fda0b343168daf01ee21fc264417d82de028c4e2817d10a206ae10e821717e905be0b780a3006e1fb43338daf0c3e05f40d580f70c5a21fc26488e283570ec41fb82e909ba32345ad8c99087632820b7c9c5014605bc0be819d991a327c5ef82190d7905f601b80a302fa1fb40d480a50ccd05be17483fb07e205bc17483fb02fb00dc05187ed0846034e2f886a504f2238a051c0d308fa16b415f80a3006e0fdc1fd8143063a06743188c7916a6315c631856500420cd436a86551c7e08540be821b180e00ac1c780f717a6010c2f680a5010d05f601b80d3014611f41fd82bf028606743188c5716a6008463c8565066a1b7434d83f702fa2dfc3b08e2717a506761b8836f0162069c368417d88fa0afc149836f0c62315c63e8b7f078a236a069c0a3006e08cc17483f707e20fec2e080d3033a00b468b848b02fa146402c83ab067a058c2ec40d3806e03841c782950846034c2ec85130d4a0274090863b0c72254a0cec3b50cd605f621185d90bc615da051c17d0146067415f85fd05260e042408142833b028c0ce817d069e19b40d589c5008a0fdc14a80f7003203440e48303018202941b181df09e50d8e0e485bd05c20af42bd83e0869f271423f819d084605f41fd83f107ee028c01b85c106c61762051c19d0cda05f405182bf069e0fdc14a80d10946050a1a7c0a302fa271401b83f707f60d3a051c19d016a05f44e2869f05c2028c015866d0b7a06ac01b804507ee0a5407b80d1010e0af40528684814705f41fd89c5033a02d40be869f0b820ed40ce804b02fa0fc402281ab138a02d434f85c30b820dec211866d05c216f41a580370a821bc40b184190ff20f4415e857b040a0724051841106190dee1fb817c833b05f40ce85fd0b5a0fdc1c785df06fa0fec01b837a86fb315c63e828116fd0dee1bf83638c021bc20cec037138a05f41fb83fb071e06741a7c34f0f0a1bb21a7c2bf05260ed41b78630833b05f41fb838f07f60fc428c85ad138a06746208c47189a2d3c6228c4309e61a7c26f8849066a018c25b83630da61b5432986df0caa0e4c1a784cd1806100c1bd86c507520dbc2f58960833b05f41fb838f07f60fc428c80370b861704170819d06f90ed662b8bd318fa14bc5bf437d8a12122c1d5816306fe0ed20bec9c505d211f46208bcb169e311426f806306ca1b74332868d02fa061e05a807e82fb0ba423e8bcb1882311c62683650daa1bcc36986df0ca62d3c622806314da00dc28c8c4309e60d8c1c9834f1806100c66786c506de05f423283f50c820df40c385eb0a6221e20bec2e908fa05f2346c47d05d2271434680b50d3f31045e58b4f188a137c0318de506c91a3617489c50d3e1a341b8836f0162069c368874108fd1a7e17489c507ea19c42c5846905451a3617480370d1311a40be4685900636aa102c0430d8a041c10244ef89de2f7a33ec4cb10ae1dd413a88428997132c3cc826f0ef919d65b68bf7036e2f9213dc8e30f2609ec42846738cd60412338c3f5071d0b2616487de833b0c742cf819c8cd7238c3c9837b11c118160138604894b0c74252465f8f9e04e232cc69f0f72003221ac65918ba32245c284351879144e62b8c7d077231d226fc0270a250b36439880b059a2462041cc4f169e31046238c4d046600846a685350dae137c39a80828687313c5a78c41188e31341198c430cf600846a684b7005a1b4c36b80590ca61cd401a83430107020c1b08ced185505f6623817d1899196610a8c01180a2dc421a8c0e80732a245ab8c5f18d2322c5c38039187d18fe6d18631813a1a9416685f08c5b244443682791275187e40587fb04f21f4a2e4c0210b91181600f80231669118e5bf83c318f904ee1e8873b1b4604ea163cd1f0aad0b0e161846312160b1c3f345eb98822de41dd8c488287050c50042698582146413486b48bb315041da45bf817208bc5e445b9806e1fb22dbcbdb077a31822dacb51003a2dea2d8cbd3077a315a289c02116791446439877906f621c2265c26d04f6227a0bec68102fa144426585131261)) (q (ReplayFast.packedGroup 6 0x30406482bf09860212064c2cd0209031e0018089017a02fc18e802905d202343a9809d056a0ae430c85a7083903061fa844f1be102c65bc8c41188e09041268c2b189e136429a83830c51029e053800300520164054c3050dfd029e001802900b2010c16087530a320ba43b682b5052e0bfc37f40a383020972050c81b04de20ea04fc11107d5027606a80d8810f14d46274001805205b40bb800081071acc23d8bca80ff11ec5e9407d867e06c41e1845880cf21340be885480c70b4c164405f843211ea02ec1cb06ad012e5bd83b3170100d6133844a800f072c1ae400582960c32001c0050146000a002c0070582001401b803510020e7433e4035858200d4001804b0009016e25b834c8097016c116403580060014272865f05820014003803700c61432003c003009600145a98c570042001c05a8d950272029c05081d7185e143463d84a10811001e0258c5716a600840038c47006a31ec25083350dba1b5463c869b0caa019c63140358096001c6238c5716a600844e28bd318f20e7c23640078582012c62b8b53004200140038c7b09420cd4369865318c6027468b88010912301c2ab836106b5001e02580370006318c62b89c517a612a400284e505820d6c1ae836101be02c45bf8157180e173c2ab86e30d360fa2001c0031a2e12bc016800708fa0afc1498035006e09a46d1866d0912012c00280a90bda1b0c4168a00800f001c05a80031a2e12bc2458489006a012c00280370cce187c12880b11b5e0d6c6768019113a017417483f707e218b41d5887f0a1e2e7a02ecb5b191a08bc61940078b7200d2001c0350006001401b805c80070014272800308fa0afc01b8035009606ac003834b0cda020c3e7835b06ae06a406083f707e200640e48a010b3e128c38a87f908421efc228863d0b890176333805b81620d8a003c2c1010e1432001c035009600141a38037033a0ba417085ad063a170c2e087ed016a016c5f28bf5142a2d0c22a8bed0a56008425b83350da61b7436a86530cca195403f8003142238fc266800700be01740ac8bc70b9e14f4299872b068a0cf4064820500fa369c2e383e31b81016e02583bd196a32b45b0849d043212dc1ec4035813e0afc063847d1a2e12bc1498489009631e44e28565006a02d45a98c570042001419a8da30dba199402d807e818f027c0258bd318f2086c428409f806a02d40258c5716a60014623809f138a345c3d08c790aca122c63e80c7078a0efc1dc8b7f18ee059c63a40c780420ce436e8665142208ec617409f8096311c17482e118ae012c5a985c118fa31e45e9829b0b5a00841fb836518c61b4c36a84b70d6219546b385cf054e30ec08d855316fe15c41e68c76806b012c62b803508fa027c5e985ad18f2086c2068c62813f11f415f8519005a345c4008059091612bc1fb83f100820eac63e882d18ea0ee416140358096311c17482e1009631e42cf829b0a320b040258b5318ae0084002834709360cd436986e70ca61a7437b809d005a345c40087a100b21d4c24583f707e2301c15e80350756318c17a87830aae0a5c63a816303f22dfc1b082eb018e0a1c118809e813b012c2d840839b4614943ae8292809702740258083065e00dc07d81430146020a0a1c04b01060cbc1a9409d8096020c04e80a7065e05ba04ec08300960cbc0028037042e33b404e80b50c6e1d242d04083806e020c1a08279000a00dc0a18d1709121f3c0d482cc828700141b18279000a13941ac834e810709e405a804b055e050c4e28d17010612bc23e82931b45050e13c82af009608cc33680b11b461b440a1423384f20abc02583610162368c1018232855f09e405a804b055e27141638082855f0abc163c47d006e0fec31842af84f202d402580051882212426f83350dba199467682c7169d09e6025834306c200dc04380b104f211f46208b4f189a310c010849b066a1b4c3298557180620046678dab055e123c6ab82a2868700dc3f6803706860fec10b4343809611f41ba89c506850dd602582c1000a143415740fb814e03ea1b1cced049d0d663e781a8858f284461542af88fa19ea119cc411796310c60182c706c908b612784f11045055e18c8043055e36ac10188030c861752043c0b10d69012e0438319000a012c0ab82330271075e17e8e5e839713a41f3415780960fec0b7404b810e012c051c0050272028c68b84890f9d028e00283190cda0d2c0e9822d027202841ba404b809600dc03180a281f702c4265851081470b04043800506a637c40eb8ced02ae0d8a025c0870096028c053c0a70271028e04380050a32037c0b78df107de0fd405189cd0e71037e28c80fa80970b9c0438319000a0dec6f8864d03ae0fbc1fa89cd079a072c0258139014219b41ac8659082e0aac06f41cb810e37c41e68005006e146405181630395055e28c82c1063200b4000830505fa055a1bdc087000a0d4c09c80a106f6345c244835a86f70d4c0438139014200141bacced06c714341274353806e085a0efc1df0de1034e14682bc810f021c01b80d3068302c433340d3810e0ba41fd803701a50cf60d4823386061f3a043c2e907f6001417482e1063a0c0c0b7804b008a0fdc04385c1063a0c0c15f8232860713a427683d0810f37b43e7808684670c743e780870b22109c224834103bf105c0b140a3882e) (q (ReplayFast.packedGroup 6 0xdcc0d384d5015d01f6186813d05ca0c74000822304ca089411880f907de05540b482ab05520a2417c801b00fa0034039847500150556186811503520e9c22781b881f30c740ba815505560be400640cd848604f400080850922033435c88a6819b04f40c680cd060a37c407b83ed027a08c415f8672819b04f4000822304ca013c11882e50b5203e41fa80cd01de033c10b8171815e0dca067c13d04620afc116807e819b227418680cf019a12d417d40f9827a0b940c68ded02e203e40bc860908ed08be62e847b17ad07e65bf8c750776315a0eacbd508f6316a056c04f003608d40564195832a21a2069cc5d0d7a2f5a042c2bf010a08c409e83fb00020b7c0c34085845e021409e800107de0fd42228307057e034c03485fd0c0205ce3b9803481a704f4000804f04460c1c283824301a612ea042c22f027a0004118808500d20436335807e810b04f4000804f0446186428388d70a4e02142008e17061605cc30083db048607e2042c04f03aa043411a801a80ff04f40008223044a082462b8c0718c62f4c03f818b07621a44042840082e7141c34383df02e508f6028816b150e27f4547865b05d908ce09e800080ff0824112807e846301540298000845f140428383070bea17e42528e4505c508b638184e70e0e38043844155865a193a03ec3f507fa03dc1f784bb061a05341d58155089e01f42c3856a840b066423b41d78cd61c8c33b41c988c21982089c40102260b920dcc07d0b0d06c645887e51042239c33c88da81b3239406c81d709a60724189813f036206d40dc87eb116e241447585970206173422d8a46837306e414882a480cf0bf403341f98eaa0e8405641d7903a1f142c9882883ab1d5408680ad815a098a0e5cba117262dd45b98b7f173a12e424d82530b9506e60dc8470839322b43f08593119106ee3c988e304ea221202fcb4516ce017c5b141b18f1a1d9c2c9879683530c3407b8115074e1ce20cec8d911c61e4c19388ce832b33b463941938d5a0edc363418791c61e4c467819511c105f61da86f106fd05ee35e8c5282ef1d1c5ed86bd18c105d616d82dd02e105ce39085d10ad905c6435840082df2cf423d8b5082db2f4c35e8c5682cf19ac1da4157812e160429c82e481a72064069414597aa1af462d414380e6143207cc01101f21d4c06882bc81a71d5413181a701a602b20a0cb9308f62db2057c0ab015d04ee659847b17e500fe590803e827316544cc411f874e0eac2f7841e8217042c46d40118022098208dccb70d7a2fda07dccb519920ee466640df81f6037a085c10b028a0dac1cc410b91a622dc44487eb0326240a082c52b094e127466040fb91be10a447040df998e332c1dc8cb281b3240c4158907118e232a06bc4e50edd031e33a83510c0a0ef41948cb481831fec08c8860806700cc228408d811a13ea02dcb5d00b6324205fc4670f6102f664683b9193502c647288d1058a22ca054c7471951029e2038dac81472d241de8b64811f060c6da408d9a120cd203cc1a700f10226039800a810f0bc42ee405b994e016c64b40838afe1614249406b80de0242031c5150905016620382b6808b126c2508caa806300c431140059c220012021c11f1011010661b8cb1183a01ac657403f99660ef45f9403785f605343034035926a20141918910806705fc0ba800a8007021c6264001806a000403180330c6e000c05f8045063200fc02183fb017a04241fb85c1011e0c1c12084510896023406b807d030e214a01ac00100c600cc31b8003017e091c022831900860fec05e802907ee023c1838241049a114425880370ad500ce000800300660114021808d0112018c05e80bf005201040a08034808316f430182e080670004021806300060104019803f1c5629b4713831d0d66280201fc0bd017e028a019c04100c600041fd8003017a02fc0228043005201ec04483f707e200cc713823d1a2e023471782930912050406b8da302c634f416185788067039c01f85bb006636dc3598a0101063102020c06305c2167c0008003017a02fc022804300520224301403f82120a4c151863f076900de046808901ae0c0c69e85fb06ba04ec29285d708410006001802900b202a401b806307ee0fec001802900b200fc28c804101ea000418f86210d6a0dcc10b8a7a8083000c01480590dfe000c0148059007e010403d824701ce05ec0b8800a8087018c00180290086016405f80a71a7602c2053c063000600a4021805907f602f405f808d07ee0fc405381410161029e00180290086016405f80bd1c46023404785c1014e02c61208266814f0afc06b803102120ab40ea8449037601f42ec408587ba0e32031c003014e0b9c0638109017a02c41978085048e182c03183730482099c27c85f10b39018e00182e70482099c03180c08193121c6c3406391ca018c472884b05961f32041c5eb010502c606380a7016200d60018109048200d433340b188fa000c06380bd017e042405382e714da3134047825d0161031e00180290582031c1828090818f16e423e80a705ce310401b8c4d0936000c01480590086300c6218a6d05820244000817316f2312c01283c1066e15a436983f50ca61a241b085568183310412386b30d7a2f2a053c003014e0c7405e80bf011e01140848241018e0c1c046810b01ae02740ea822b0376) (ReplayFast.packedGroup 6 0x8bc0b7810b096e2acc1a68731179a1a6c0ee400587f203cc1728243008e088c281800510b6013c126851d0f82146c06683110bce01e40ab87c3076214b41048249008208bc0b7810b1566073c398801f1cb900161218047044603cc17284bf0f8213fc2818075000a195c14581410b3101d603a822a800b03cc023854b0c4e10f412182231176013c17284bf057e043c04b877f055201f41ed800501c203440b884db02e60464403842b082a1d34090407d81e60c341218047044622ec172831d0f820ec42968209049a09240c2844302fe022440b836701d2153c03e80fb832a1e4a03ec041039601f407d811b05ea134439787310db61a6c422870d17c9043e079830d008e090c02782e5097e1f0412686cb034e01e408e8245021e0f2c0a5411d808e013c12680f305ca090c3e086cb00f2069c1868443021f34bc4cc40f3808e192c68e83050632370c28f832b0492013c07987c3076214b4104824d01d300e4117816f021612dc1a68bcd093a030634981e0817f04743f78453032a150a054c1eb00a2050c09d814306b60064074404d82c60dfa023c001009a17f41fe8307008e092409a80c0810f0ffc000406780ce06ac277406798f22f4c10d8c46809b0004023823307fa04d40dc8243049213d4401804d0a220ed43f6830500cd01363598dab1b32085c1da81ab0155011e2828001037202a400083fd09fe140c1198187017e00040268047038e0bfc1828233049a0fe409a80eb084e043c29f877f08d2021a087c84f03ea119c42a40bf84660924359820d04860934281850509fe02a418282ff030e12fc000804d008e051c0e383fd07f204d409580eb084e111c05f853f0efe0bbc0a18d99059e09ac15140bf83ea388415180ab1b3207cc13b80be8153141411982430002043c18683ff008e01340548d57051e05442ae40a9800208cc1ff8505021e0c341fe824307f20fcc2288625014611a405441f98a0a00fa0eac26d1109073632485031b65070610b84c1042e07020e4c2270092117410341c1993a32341d98c9a83730fe41ff858a835307e433b40a3814620dc41c41a5853207f430d40bb838219a405d413b8562002a05cc42b0f61010e0a78043122d017e09d81d50172017a040c081119d06562f0827103e505d60ba8796813f004471e809e8313166c3228db3097e00aa0c3c50309fe1cb4418411d8fde04720bac7910f36159c3c7410d842a0432051c42d014505ce2ac846a82ab1fe430641458c8e0692088c217023901d61cd85a480e7101c088401b844e012400d81eb00ea01cc028800b0562057a0a0c223098904765ef83bd1919044603c82b8802b022400a86aa81af0c240c3408981ae022435540df81be236a086c5b305d902f626080bd194503ee65a8bf501f611ea082c74701f32f8c35e8c94819f07ac11340c388fa1c7c3f74061989630ac5a78c5118820e8c03080210721030633587ed076902de09a8000815b238c3c9827d119d02ae5c68ca317be14bc64640a38d46255a04cc36f06e2182c10240858dca0c3203fc46318ed01f603e801d00462d0a03ecb6d003e2cda020c1050a562fac24c8be6807f021403e84e10dda08cc112803f00fa01fc16f806900820214118830501320ed405183f50cd5028e1da80a31be219aa051c44f048615ac0ef88da808300fc03e807f05be01a402b8305046203dc1fa810c807f08cc042823100fa01fc1128223015a14a41828613032a01041fa82170fd202dc01f4041810a01f403f8529044606541188305015a39e4104822505be0944121856b0e8e010408d40998446080a020c04101461af42df407f827a08c403f83fb057e061a03fc2bf010a01f404c80ab00021384376860b00d201fc1fa83ef08ee07340b9407f800202ac03e8069010a0264401835f009e01243c384ad09c21bb430980c30bf6033c1f6823100fe1a04269800104120afc0a284db02ce03841e584210182048440340cf800208240bb40c3800201a4121856a815704f40674099857e02641fd8231030d026609e808500fa1e1c25684e10dda124400082230092013c05585fb018602641b680010446030c034804f0c4208c4207800b01f20ec41fa81d682172f3c23d8c5281f3103c1b682bf090a03e41f7857502c600d207cc401088e0d5408840c399fe0652055c0010446021403e8787095a03e41d883f507aa030c04c806906e215ac0d080ab09d60bfc19040c384121e1c25684950c2608c467f80ad042e030c3f4815902820ccc08e8be481f30004104808500fa1e1c25684e10dda033c0348176819f0004111823109ea33fc0ce40cd84860724186402b826600ac3c18e3d01a215b203ec23100fa04f41fd85c10002089411182df019a090c132872302cd033603e813d00020b7416f822307ee0fec042823109ea0afc070824304ca1c8c335810a80fb02142488803046213d415f813d00020894111824300fa0b5419682fd060a03341fa83ed0ce5033618c8265072e0fbc6f885ab089e003420d81bb0ad501f604284911bf2033409e80010446090c132824d009e0124118807d028e0bfc07c83f507da033c10b836f06e613940cc8073104e062207cc4911bf203e41f781cd031211041d388db0e46058a07cc2e502ea13dc200407d827a0b94000822304ca013c118830d00fa0fd41f680cf042e)))) (q (q (ReplayFast.packedGroup 6 0x240fb40a38b061c72047c13f0c560c5c14887570a7609543eb408d811a18e4317895a811b2464315891c811708e41274085973602345da8b99174a02145d98b6f0a6a022a046cb9904922dbc01384a9011a078434c86db0fe6093459c408d84922dbc5c482191765022e5c48027093a086406040859732022c123808481172e245d9808b176a14dc24d808d09b208ec5bb408b9766126c11f824b16ee2ce404283350dba19940518a1080d70f5405e808f005e060c035808a818f27241dd8a7e80fb148c03e40c38c12184430c8080817b04d40c68181017a185c310860f0c3a0c64126815a817f082400d820c817b091c09a80011c76033c02840b98dc22c92059c42502121a3a053c49303fa029a055c25f049d01ae0298131025201aa054c55f0ff9028e05a8004813f12840464099844a08ca04bc231000902261118232810b00940108b38810300340df8dd30ab501d610b807480fb174c11b40798cd61eea03acc5718f62dfc6368025085d01ce24684891ba60cc2030c01f1c52101201dc2df0075017e1e58e3c80bb33c41eb818e80b70adc2b08492809f18142e44049801a0aac0d74047897207da021c24701cd010621986c318f208546034039890e163201bc6c9006e330424f8cbe806f125c24c8cc2806b239c22f88e0803704cc0004015852e02cc17b400f8b4e0572002c0050bfa140428385f903f20eb400281f90bfa0c1c1858047041209341218249044e07ac00782510e3e00541fe83f5018603dc41280ab08a6006c35e87fe802b011c00281f9001e1c7c1218d99060e141412483090221003e00285f90bea092402381f9044e117439085070c0214041838505041213d400a83fd006a003c0348559104900d604c819c802b00142fc85f50492011c2838501060e141400a400f83d6014422e84a50246081c09c800f002e05c200ac209002a01a4335816c802b129406b4005808e00141248015095600d401f86ed0f0e089c27181eb00a206fa01ac00507fe011c00286451a3a166c27f801509560934121824909ea00d411383fb07ee012402781eb097a12fc37c80510b1e07242b085550ebe01cc16c819f0022017401b8421084e00e40f988bf11c2159c473403982ea02040d44035800a170400a402b81021e4a00ac047000a090c1248015007e200c113838105260ffc1fb83f107f60124027802b006a00e42678723040e18240be8011079e11e201cc491048636646738217023e068421080de806b0a4c70486470332339c267402b800a00541fd83ff049206340b38005002a0fec1fb8451060a090c27a87231b32067200ac047000a16b410482430492140c27f859b0c8a061c1f883ff07ee051468e82bf002a08f40c482230ad601740ef8034802b011c00281870c8a34741fd84ff0a0605141fb85ad049a092425e81890df2088c2a780fb018d001600a80050ea1006e5ee8bc506ee2cfa00ac047041209240158177002a00ac023824900360014104874701f2015c0214015808e015c00d832f05fa0c140158249008e089c0f58005048613d4200878b002a36644018e648057090c01c8d99005609241fa83b1000a075a01cc02b00720f2c1fc818d07ea0102021c0c30e45010600d8005008e08241248559038100e612483f507620014121802b007236640eb40398056006c1fc83f50762001412482170156030c0eb402b85fa0c141fa84f5072d006e002803e802b085c06c400b83622392002c0470f82013c02b800b000a063407b809f1b8a1002002c4f50492011c002800b0b16005402b801b05fe00ac21e87c30ab20a8a015c58b00ae0824200878b0fde041200dc4f50492011c002800b0b16005425f87c100ae012411385030a5a08241268243061a006c21e81cd074a0fbc0aa8cd504ad006e2ac84510086016a00ac305065e00aa005c0470492001425f87c1044e07ac0278057009214b4104824d04860ec41fa83ed001606341e583d70346005401c815902f203bc020871f03fa16642b6801b102e156402d80bd00c2065405c404181de051c0ac83d7079601443f7815f017a018407880af032a114a00ac305114e0052005c3f5076200141248047097e013c02b8049044e140c104824d0486002c6aa80c9026e0f240d18015007203ac12281990aaa366c10340398146017c1924015897e0e243258dc3032e147c2aa81c880170fd40238249000a089c0f5804f00ae012427f8503049a090c020830505fe002c1ed80eb048a06940cc85551b3634bc05f400b808e0924002804f009201040a3830507da0fd425f87c1044e07ac0288057084e103c1e38443002a1c7c0fe85990ada0a34158800b015e156405582a3032a05cc3d840158fde00540558817054218d401c404187ea011c1248005097e013c02b8049044e13fc281852d0412093412184f500560764186804107b601d40fe861b006e01ca03ac7ef1a5a0454051805a80830c341f683f5097e013c02b8049044e109c1e3844d010a054c08a80a90a3a34740b88627029a1fbc01c402b85fa0e5a002c00500ae011a002c005008e1f04027802b013e088c3e0858b0a5a0824126824907de0d9c08983051b8611443e186f101d100ae00280470b1609341218249005500e60b984da8057010411184bf0f8214b4104840106ce10f4015851d0f8615ac01c85e703be) (q (ReplayFast.packedGroup 6 0x7a46f3838706920aec416800907ea156403c400b8bfa158418082970026035400c85ff01fa0cec029806302d217dc2f985df0056003c01981d1007612bc0f48387014e0134159800b000e14840028074809b0aec1fc80088077018c2fe80530be617dc2b08169060200ac14b800f0066013400c824f011613ac24483f9007501362b08301052e00642fe854d03f60acc127825b0015003e2f985fd0bee15840b4806300a60c04015829701aa00642ff80fd0efe0cec0cc8071001e1e94037800500fa01340258083047601042d7886c80e30c042f985fd0bee15840b4806300a600ac14b80d5003217fc038810700ae389c04583f900e501c630c84eb0da21ba4127402b8ac20a5c00c803500560b6c060824f015613aa037c2b3013501a61fa81d880c70c04727405582c22dfa029c3010ac20c2c37e404d90320aea013c6bd17b1002e2fb85f30015008e01185631799008e013802316f5012e0c9804b0d5900360488127025e0032024c1ed013e20ca004c009018500ee0048080806b00240244031801200c2003c009000d00ce004809c80570024096400d801201ba005c00900190016019800500e202b2002c305000a00ac183803b0c2a0bf40298e0d0fca22c447288e7117e173408488e30c56002c2cb8315005602946cc8d3f04c6236428581eb08b6221a005c00500560bf445f830711ce208409f803b0c2a014c70687e5036622c447282cb0b9a040c11482f31b161b02002c05300560bf401d8305060e1f940058e0905be06640028d9b04862102005c03b00561854458805300162394165859707ea239447388bf1042238401a8063072e14dc209403380aa00ea002c0ad060a02b402980050c8e00ca002c053000a00ce3f280ad065e00ec015861511ca2384458866b01b5001602987e5104202b419788e1001202b469c8199032e0c1c1978053000a0fdc07b804d0066053c5d68bab0a6e238a029c057007700dc000805304f500de0848070805700ac183803b00d200dc08487b7114209b443b403b80d200dc01580850076239a042c02b006e042400280c880d300ac01b864b010a023c470865d00d10216042808f806e04243c981d510a1021604280370056239440f82df1042166c17e8831117e15bc0e14085805600dc32585ad00d301a42a54037837600ac182882100a61f94471803707ea2384015830711ce06cc01580b5086e120c442870f0e221afc33f82fd117e023c6e386831aee03fc080827e806f02140158307006d02160158085060a0282042c3051c1a014c3e48833107a0c1c41f857301ee162c43f808481430284409403782b2014c04f805301ee00ac0e98037010a1d1c70481c4806f00ac0e9858b08ae38243e38201006e214204fc7e5009b039446d402b80562214467827311c500ae084802a8083082400085a3001202e40598061005a00dc104800100a6010405e809f016e07a4245816902560ff405783f901ba013205ec061008202cc104800100a60ff410b40b98412389a05bc0370412000408b843518a231045bc88cd187102ce104800100a601c201bc209000204f401b4071800a151a01bc4f900e208244e28037195608446144037841213e44e28e27006e02cc03880b70422306c5a68021066a1b4c36e86e70cca08ec5ff829f04da284205bc20909f227147138037016601c46498c1516be008419a86d30dce1ddc11d8c348167091c27c40718412000409e820900021c640388213043a091c5a5409f841202da038c20900e227141048719000101c610480010e32084c10e8061182e14dc038823b17f901c626c8c110042027a030c209046501460da81910249010e63c8c471c5a31f201fcc79096e318a004c051016602e401f8a6d042a010c4ce82470011010e02180b900c22a3c0388d9302d600840598051007e29b410a84b9063a0c6402b87ef013316b406b40718172010c0308a8f1ce229a4059816b09362724062807115060f4c04c80a9018d026605c8061151e39c453480c5007e29b40b580b3093601c454183d300a20a74506406182d6008405c803f14da02cc24d8051035a0434534872f146a368436d80c7066d010e0b580210166014405c803f14da08544fe81e30d321b6c067403f8086042401f806100f602f404c80e68087010c002806181722a2c0b5899d0166126c028831b063e0c6404c89fd049e083c0c58e5f0d2a29dc39a80611c720e2a021c07b008502e61188a99063e0c6439140b382d62a1c06680d9016602e451080bf0d7902e60f28b19004201441248b25017208ec2508a5f0eee1aa437386630db61ccc4418339087213f2059c0d9150e188430780b3144209242a280df044a07fa06fc31d063e0c645618e2f0e46014c3f740b382d62ca406c80cd150e01440f5831f0632076c0f8820b0d321b6c1d18b19116a089c05940d980a205ac54380d91442082c4f480cd03d60c6c18f831901be2ca4059822701d20c342ff82d7163103a603d89cd0335037e0b580d9144214bc4f440d982d603340108a8700a20c6c18c824904762c9452f84a10eee1aa437386630e66393471c85da819b26dc021c0bd0085002602884b902d6052406689f901ce009c0f180bd0d2226f44d0869d053a002206bc49b12b1033e24d87f2819b07bc05e80e681931f0c2a440c19c4a004c55540098506) (ReplayFast.packedGroup 5 0x2e1c6438565044a08846278c0d000e31a401d86a10db6014a01dc4b9004a00ec2598c3f053634b464083bb066e1b4c36a86530caa155c2378d6706f20b2c3bd405398be2e1c0128c870aca0cd2027cc41002a312c1e088da809b082411280d2807f00146204033806e00ca01dc2150075002e0c0800a801f015c007403d807e18cc01e4027804e317a005c2310015012e118806a809308c43d14047846239e2021c2310f6900fe11887ac807b08c43cf403187620394018801480770a7401e804680732f5c5db8bd9179a14d43e54035969e31040108c43189a0da46204033846219aa017c32f0ab100b61fe8558805712e406b401d812a024c328401b809e18145a0801d16d5005e00280068027089400d4007800e04f40308001044a05b2003cc4700562dfc62b8c79000e30ec00b8c7d0b66004a00bcc4700562dfc0038c57006612bc01681e90692005a003c02b16fe315c019802f18fa001c713402f98ae00ac5bf8c79005e00ca015c1350002082462b8c79007e00ac63e83d7006a311c0198247095e2d4c07b8011060a00240108099001d00d61eb80f706160962015c13518f200d40008019044a301c62381ad005630ea01ac135000208240b6403380ce1af45e9402b805e2dfc068802b07620a52015cc57005e2dfc068802d188e04d402f88a918ea31dc2a8802b19ae1d0c36d83a3048e2d4a017cc471c5a001c0434017980e31e461d8017035a31f200bc2bf03d6089c00b8c3b053a082462b84c718c5005e00b83b118ae0eec0548c74802f03843858225188e31e41108c071876005c2578c77053a00bc01985e5116100ce6038c4718760a7406285810b1201642a7855f117a0a1463a86b70afa315c33784310d1500be6038c4718760a74183802f18ae00cc1e48c750196226c35b4033807202c46e9800900b500be2f285831165005e0708c7d00fe2352003c007044a00bc2d68221180e31e425c820918ae009406b4007844a31dc01985ad000e31f4015828118ad001e2b08c7701c2001c39b83b1048e092411d8b53002e31ec617806518ad00ce02180070d2d00be02184af0ed100ae2f4824918f500661188800802f01545a94015800a2de2009c553036d003e15f81e7044236dc3f7400d991616cc643400b805e00340b240078462018c2ff85f70be615841858301060e0cec3bf829701fa006400b80d50016003c20582ab006a001c00280130b0a385c10f80690029004e0258048801f002c2fe83010bfe03f43bf833b060e014c18585f3001e093c03b80050096004c0518048802700142ac80ec801f002c2fe856106020a5c00980d5060e018c2fb84af0476))) (q (ReplayFast.packedGroup 3 0x34008803f002a00f402287d1004a038c05d801d0da5004601983fb0059003e01983fd07ea00a40078181008e03d2007c03307fa0fec1fa8097001600142ac804e801708cc0308089000a089400580270012008c01c830f0099003601b808c801305ec5e7400780c2002c04b80090d7a2d4462e8c53003e0c3c00340098076002409a80550001002601d8009026a0062004c03b048e2d5c62f80210026313c60681350002321c020802b0b5a003425783d700120174008800e807700ec5c3813d07fe313c64388e5001a014c02c86dd17b21a6c3b0405980ae389a01dc001007601565ec82090d7a317a01dc20918be) (q (ReplayFast.packedGroup 2 0xc1fd800100ae00ba001c0010412005c0058005012e000c01a40018002005c1fe80328017005c04b803300160cbc04b803307fa002c1fa88db0fca0fec002807b119e003c2138473001a0124410806d01ca00c4168805100850036007804b00660ff43f288cf037a025c00583f511b60fbc002807b0616) (ReplayFast.packedGroup 1 0x58017000208240018097044608940028009004e01341ca87310d36003400d84df000e2f32006c38503c200e2001c0170066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21249 : (runProg 6 (evenMask 217) (s21249,get4 s21249 0) p21249).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4385 u26 26) u38 38) u90 90) u102 102)
  have u81 := (R (R (R (R Z4386 u26 26) u38 38) u90 90) u102 102)
  have u33 := (R (R (R (R Z4387 u26 26) u38 38) u90 90) u102 102)
  have u97 := (R (R (R (R Z4388 u26 26) u38 38) u90 90) u102 102)
  have good : Claims4 f s21249 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5010,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z965 u81 81),Z6182,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2291 108),(R Z7307 u88 88),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u94 Z3223 94)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5419 u26 26) u90 90),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R Z6380 u88 88),Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R Z7555 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3454⟩,⟨⟨(R u15 Z517 15),(R (R Z5578 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z6624,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,(R u86 Z2788 86),Z3722⟩,⟨⟨(R u94 Z714 94),(R Z5915 u98 98),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z7089 u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,Z3002,(R (R Z4804 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5106 u26 26) u38 38) u90 90) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u68 Z999 68),(R Z6222 u116 116),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2344,(R Z7366 u99 99),Z2344,Z2344⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5480 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,Z6434,Z1356,Z1356⟩,⟨(R u49 Z2547 49),(R Z7671 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3505⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z5740,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨Z1606,Z6698,Z1606,Z1606⟩,(R u127 Z2846 127),Z3769⟩,⟨⟨(R u79 Z748 79),Z6050,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2119,(R (R Z7155 u104 104) u116 116),Z2119,Z2119⟩,(R u127 Z3056 127),Z4852⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5166,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z6280,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2378,(R (R Z7502 u88 88) u98 98),Z2378,Z2378⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5524 u26 26) u90 90),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1399,Z6480,Z1399,Z1399⟩,⟨(R u113 Z2633 113),(R (R Z7767 u98 98) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3593⟩,⟨⟨(R u15 Z622 15),(R (R Z5802 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6907 u98 98),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z2883,Z3847⟩,⟨⟨(R u15 Z766 15),Z6102,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2154,(R Z7185 u116 116),Z2154,Z2154⟩,(R u108 Z3113 108),Z4898⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5245,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1174,(R Z6340 u116 116),Z1174,Z1174⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7530 u88 88) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3375⟩,⟨⟨Z459,(R (R (R (R Z5555 u26 26) u38 38) u90 90) u102 102),Z459,Z459⟩,⟨(R Z1441 u90 90),(R Z6566 u98 98),(R Z1441 u90 90),(R Z1441 u90 90)⟩,(R u113 Z2727 113),Z3644⟩,⟨⟨Z689,Z5819,Z689,Z689⟩,⟨Z1977,(R (R Z6994 u98 98) u104 104),Z1977,Z1977⟩,(R u113 Z2947 113),Z3885⟩,⟨⟨(R (R Z887 u17 17) u22 22),Z6146,(R (R Z887 u17 17) u22 22),(R (R Z887 u17 17) u22 22)⟩,⟨Z2204,(R Z7235 u116 116),Z2204,Z2204⟩,Z3185,(R (R Z4967 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5025 u38 38) u102 102),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z6194 u98 98),Z970,Z970⟩,⟨Z2302,(R Z7316 u88 88),Z2302,Z2302⟩,(R u127 Z3249 127)⟩,⟨⟨(R u86 Z276 86),(R (R Z5427 u26 26) u90 90),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1273,(R Z6393 u88 88),Z1273,Z1273⟩,⟨(R u113 Z2526 113),(R (R Z7565 u88 88) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3462⟩,⟨⟨(R u79 Z544 79),(R (R Z5599 u38 38) u102 102),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1542 94),(R (R Z6644 u104 104) u116 116),(R u94 Z1542 94),(R u94 Z1542 94)⟩,(R Z2800 u102 102),Z3741⟩,⟨⟨Z719,Z5930,Z719,Z719⟩,⟨Z2086,(R Z7094 u88 88),Z2086,Z2086⟩,(R Z3013 u90 90),Z4810⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z5111 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z6230,Z1023,Z1023⟩,⟨Z2349,(R Z7395 u116 116),Z2349,Z2349⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z340 79),Z5503,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z6444,Z1370,Z1370⟩,⟨(R u49 Z2551 49),Z7684,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3524⟩,⟨⟨(R u108 Z595 108),(R (R Z5789 u38 38) u102 102),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1631,(R Z6706 u116 116),Z1631,Z1631⟩,(R u127 Z2852 127),Z3793⟩,⟨⟨(R u79 Z753 79),(R Z6062 u98 98),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2131 u97 97),Z7162,(R Z2131 u97 97),(R Z2131 u97 97)⟩,(R u127 Z3063 127),Z4857⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z5219,(R u100 (R u68 Z177 68) 100),(R u100 (R u68 Z177 68) 100)⟩,⟨(R u94 (R u86 Z1120 86) 94),Z6288,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R Z2396 u102 102),(R Z7506 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u1 Z423 1),(R (R Z5528 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1403,(R (R Z6534 u98 98) u99 99),Z1403,Z1403⟩,⟨Z2656,(R (R Z7820 u104 104) u116 116),Z2656,Z2656⟩,Z3614⟩,⟨⟨(R u79 Z646 79),(R (R Z5806 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1885,Z6916,Z1885,Z1885⟩,(R (R Z2909 u88 88) u104 104),Z3860⟩,⟨⟨(R u79 Z786 79),(R Z6114 u88 88),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 Z2165 108),Z7201,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u63 Z3126 63),(R (R Z4912 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5266,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1180 u88 88),(R Z6350 u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2469,(R (R Z7537 u88 88) u99 99),Z2469,Z2469⟩,Z3397⟩,⟨⟨Z481,(R (R Z5559 u26 26) u90 90),Z481,Z481⟩,⟨(R Z1446 u90 90),(R Z6580 u99 99),(R Z1446 u90 90),(R Z1446 u90 90)⟩,(R u113 Z2738 113),Z3665⟩,⟨⟨(R Z696 u30 30),Z5828,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1990,(R Z7039 u88 88),Z1990,Z1990⟩,(R u113 Z2956 113),Z4740⟩,⟨⟨(R (R Z914 u81 81) u90 90),(R Z6158 u116 116),(R (R Z914 u81 81) u90 90),(R (R Z914 u81 81) u90 90)⟩,⟨(R Z2214 u44 44),(R Z7255 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3194,(R (R Z4974 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5059 u26 26) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z975,Z6202,Z975,Z975⟩,⟨Z2313,(R Z7333 u98 98),Z2313,Z2313⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z295 u102 102),Z5457,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z6400 u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u113 Z2534 113),(R Z7648 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u79 Z556 79),(R (R Z5718 u38 38) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6664 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z2815 63),Z3759⟩,⟨⟨(R u15 Z735 15),Z6032,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2102,Z7117,Z2102,Z2102⟩,(R Z3017 u90 90),(R (R Z4815 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5144,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6246,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2358,(R Z7407 u88 88),Z2358,Z2358⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z5512 u26 26) u38 38) u90 90) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R Z6456 u98 98),Z1381,Z1381⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z7747 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3553⟩,⟨⟨(R u108 Z604 108),(R (R Z5793 u38 38) u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6884,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2862,Z3800⟩,⟨⟨Z758,Z6080,Z758,Z758⟩,⟨Z2136,(R Z7170 u116 116),Z2136,Z2136⟩,Z3082,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 Z184 68),(R (R (R (R Z5226 u26 26) u38 38) u90 90) u102 102),(R u68 Z184 68),(R u68 Z184 68)⟩,⟨Z1129,(R Z6310 u98 98),Z1129,Z1129⟩,⟨(R Z2400 u102 102),(R Z7511 u88 88),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3317⟩,⟨⟨(R u65 Z440 65),(R (R Z5535 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,(R (R Z6544 u98 98) u104 104),Z1413,Z1413⟩,⟨(R Z2670 u36 36),(R Z7852 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3620⟩,⟨⟨(R u79 Z658 79),(R (R Z5810 u38 38) u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R (R Z6949 u88 88) u98 98),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u49 Z2920 49),Z3868⟩,⟨⟨(R u79 Z791 79),Z6122,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2172,(R Z7207 u88 88),Z2172,Z2172⟩,(R u127 Z3151 127),Z4926⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5281 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R (R Z6362 u88 88) u98 98),Z1190,Z1190⟩,⟨(R Z2479 u44 44),(R (R Z7543 u88 88) u116 116),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3420⟩,⟨⟨Z503,(R (R Z5566 u26 26) u90 90),Z503,Z503⟩,⟨(R Z1470 u30 30),(R Z6596 u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2745 113),Z3688⟩,⟨⟨(R u94 Z705 94),Z5853,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z7054 u88 88),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,Z2976,(R (R Z4759 u38 38) u102 102)⟩,⟨⟨Z935,Z6166,Z935,Z935⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z7269 u116 116),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R Z3203 u30 30),(R (R Z4978 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5088 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,(R Z6208 u104 104),Z983,Z983⟩,⟨Z2327,(R (R Z7355 u98 98) u104 104),Z2327,Z2327⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z309 15),Z5462,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1287 u81 81),(R Z6414 u99 99),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u49 Z2543 49),(R Z7660 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3495⟩,⟨⟨Z568,(R (R Z5722 u38 38) u102 102),Z568,Z568⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2834 127),Z3763⟩,⟨⟨(R u79 Z744 79),Z6042,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2108 u33 33),(R Z7136 u98 98),(R Z2108 u33 33),(R Z2108 u33 33)⟩,(R u63 Z3036 63),(R (R Z4823 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5161 u38 38) u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1075 u81 81),(R Z6258 u99 99),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2367,(R Z7489 u88 88),Z2367,Z2367⟩,(R u63 Z3273 63)⟩,⟨⟨Z369,(R (R Z5518 u26 26) u90 90),Z369,Z369⟩,⟨Z1390,(R Z6466 u104 104),Z1390,Z1390⟩,⟨(R u49 Z2598 49),(R Z7755 u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨(R u108 (R u68 Z609 68) 108),(R (R Z5798 u38 38) u102 102),(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R (R Z1737 u33 33) u38 38),Z6900,(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,Z2873,Z3823⟩,⟨⟨(R u15 Z762 15),(R Z6092 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2144,Z7176,Z2144,Z2144⟩,(R Z3096 u44 44),Z4880⟩⟩,⟨⟨⟨(R u68 Z188 68),(R (R Z5234 u26 26) u90 90),(R u68 Z188 68),(R u68 Z188 68)⟩,⟨Z1136,Z6328,Z1136,Z1136⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7525 u88 88) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3325⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5551 u26 26) u38 38) u90 90) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1427,(R (R Z6558 u98 98) u116 116),Z1427,Z1427⟩,(R u49 Z2707 49),Z3637⟩,⟨⟨Z671,(R (R Z5814 u38 38) u102 102),Z671,Z671⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6972 u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u49 Z2932 49),Z3876⟩,⟨⟨Z810,(R Z6136 u99 99),Z810,Z810⟩,⟨Z2181,(R Z7213 u88 88),Z2181,Z2181⟩,(R u127 Z3163 127),(R (R Z4952 u26 26) u90 90)⟩⟩,⟨⟨⟨Z244,Z5285,Z244,Z244⟩,⟨Z1200,(R Z6372 u88 88),Z1200,Z1200⟩,⟨(R u49 Z2509 49),(R (R (R Z7549 u88 88) u104 104) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3439⟩,⟨⟨(R Z509 u90 90),(R (R Z5571 u26 26) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1480 94),Z6608,(R u94 Z1480 94),(R u94 Z1480 94)⟩,(R Z2775 u22 22),Z3701⟩,⟨⟨(R u94 Z709 94),Z5882,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z2040,(R Z7083 u88 88),Z2040,Z2040⟩,(R Z2990 u26 26),(R (R Z4775 u38 38) u102 102)⟩,⟨⟨(R Z943 u17 17),Z6174,(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u108 (R u100 Z2283 100) 108),(R Z7290 u116 116),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,(R u94 Z3218 94),Z4989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5021 u38 38) u102 102),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u81 81),Z6184,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2295,(R Z7308 u88 88),Z2295,Z2295⟩,Z3224⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5420 u26 26) u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1248,(R Z6386 u88 88),Z1248,Z1248⟩,⟨(R u49 Z2518 49),(R Z7556 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3455⟩,⟨⟨(R u15 Z518 15),(R (R Z5581 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1536 94),Z6628,(R u94 Z1536 94),(R u94 Z1536 94)⟩,(R u86 Z2792 86),Z3724⟩,⟨⟨Z715,(R Z5918 u99 99),Z715,Z715⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z7091 u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,Z3003,Z4806⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5107 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u68 Z1004 68),(R Z6224 u116 116),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2345,(R Z7374 u116 116),Z2345,Z2345⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z331 79),Z5484,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z6438 u116 116),Z1364,Z1364⟩,⟨(R u49 Z2548 49),(R Z7672 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3506⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5747,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1627 u30 30),Z6700,(R Z1627 u30 30),(R Z1627 u30 30)⟩,(R u127 Z2847 127),Z3771⟩,⟨⟨(R u79 Z749 79),Z6052,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2125,(R Z7156 u104 104),Z2125,Z2125⟩,(R u127 Z3057 127),Z4853⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5208 u26 26) u90 90),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z6282 u116 116),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2381,(R (R Z7503 u88 88) u99 99),Z2381,Z2381⟩,(R u127 Z3294 127)⟩,⟨⟨Z406,(R (R Z5525 u26 26) u90 90),Z406,Z406⟩,⟨Z1400,(R Z6482 u116 116),Z1400,Z1400⟩,⟨(R u113 Z2635 113),(R Z7768 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3595⟩,⟨⟨(R u15 Z633 15),(R (R Z5803 u38 38) u102 102),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6910 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R (R Z2906 u104 104) u116 116),Z3848⟩,⟨⟨(R u15 Z767 15),Z6104,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2155,(R Z7188 u88 88),Z2155,Z2155⟩,(R u108 Z3116 108),Z4901⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5259 u38 38) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),Z6344,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z7532 u88 88) u99 99) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3378⟩,⟨⟨Z463,(R (R (R (R Z5556 u26 26) u38 38) u90 90) u102 102),Z463,Z463⟩,⟨(R Z1442 u90 90),(R Z6568 u98 98),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u113 Z2731 113),Z3651⟩,⟨⟨(R Z692 u30 30),Z5821,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1978,(R Z6997 u98 98),Z1978,Z1978⟩,(R u113 Z2952 113),Z3886⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6148,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2209,Z7237,Z2209,Z2209⟩,Z3188,(R (R Z4968 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5026 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z6196 u98 98),Z971,Z971⟩,⟨Z2303,(R (R Z7317 u88 88) u116 116),Z2303,Z2303⟩,(R u127 Z3250 127)⟩,⟨⟨(R u86 Z281 86),(R (R Z5428 u26 26) u90 90),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1274,(R Z6394 u88 88),Z1274,Z1274⟩,⟨(R u113 Z2527 113),(R Z7566 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨(R u79 Z550 79),Z5601,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R Z6652 u104 104),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,Z2806,Z3746⟩,⟨⟨(R u15 Z726 15),Z5938,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2089,(R Z7108 u98 98),Z2089,Z2089⟩,(R Z3014 u90 90),Z4811⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5112 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1037,Z6232,Z1037,Z1037⟩,⟨Z2351,(R Z7399 u88 88),Z2351,Z2351⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z341 79),Z5506,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z6446,Z1371,Z1371⟩,⟨(R u113 Z2572 113),(R Z7685 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3525⟩,⟨⟨(R u108 (R u68 Z600 68) 108),(R (R Z5790 u38 38) u102 102),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u94 Z1644 94),(R Z6708 u116 116),(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2855,Z3794⟩,⟨⟨(R u79 Z754 79),(R Z6064 u98 98),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2133 u97 97),(R Z7167 u116 116),(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3068,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R (R Z5222 u26 26) u90 90),(R u100 (R u68 Z180 68) 100),(R u100 (R u68 Z180 68) 100)⟩,⟨(R u86 Z1121 86),Z6292,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2397,(R Z7508 u88 88),Z2397,Z2397⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5529 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1404,(R (R Z6536 u98 98) u99 99),Z1404,Z1404⟩,⟨Z2665,(R Z7829 u104 104),Z2665,Z2665⟩,Z3616⟩,⟨⟨(R u79 Z648 79),(R (R Z5807 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1886,Z6920,Z1886,Z1886⟩,(R (R (R Z2910 u88 88) u104 104) u116 116),Z3861⟩,⟨⟨(R u79 Z787 79),(R Z6116 u88 88),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z2166 108),(R Z7203 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3127 63),Z4917⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5277 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1187,(R Z6352 u88 88),Z1187,Z1187⟩,⟨(R Z2476 u44 44),(R (R Z7538 u88 88) u99 99),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3412⟩,⟨⟨(R Z483 u26 26),(R (R Z5562 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,(R Z6588 u99 99),Z1447,Z1447⟩,(R u113 Z2739 113),Z3670⟩,⟨⟨(R Z697 u30 30),Z5829,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2001,(R Z7043 u98 98),Z2001,Z2001⟩,(R u113 Z2958 113),(R (R Z4742 u38 38) u102 102)⟩,⟨⟨Z917,(R Z6160 u116 116),Z917,Z917⟩,⟨(R Z2241 u99 99),(R Z7256 u98 98),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3198,(R (R Z4975 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5064 u38 38) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z977,Z6204,Z977,Z977⟩,⟨Z2318,(R Z7336 u104 104),Z2318,Z2318⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z302 15),Z5458,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6404,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7649 u98 98) u116 116),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3489⟩,⟨⟨(R u79 Z557 79),(R (R Z5719 u38 38) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z2820 63),Z3760⟩,⟨⟨(R u15 Z741 15),Z6034,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2104 u33 33),(R (R Z7130 u98 98) u104 104),(R Z2104 u33 33),(R Z2104 u33 33)⟩,(R u63 Z3019 63),(R (R (R (R Z4817 u26 26) u38 38) u90 90) u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5158 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1051 86),Z6248,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2360,(R Z7427 u104 104),Z2360,Z2360⟩,(R u63 Z3270 63)⟩,⟨⟨Z349,(R (R Z5514 u26 26) u90 90),Z349,Z349⟩,⟨Z1382,(R Z6458 u99 99),Z1382,Z1382⟩,⟨Z2594,(R (R Z7750 u98 98) u104 104),Z2594,Z2594⟩,Z3555⟩,⟨⟨(R u68 Z605 68),(R (R Z5794 u38 38) u102 102),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R Z6887 u88 88),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z2866,Z3810⟩,⟨⟨(R u15 Z759 15),Z6086,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2141,(R Z7171 u116 116),Z2141,Z2141⟩,Z3086,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),(R (R Z5228 u26 26) u90 90),(R u100 (R u68 Z185 68) 100),(R u100 (R u68 Z185 68) 100)⟩,⟨Z1130,(R Z6312 u98 98),Z1130,Z1130⟩,⟨Z2401,(R (R (R Z7522 u88 88) u98 98) u99 99),Z2401,Z2401⟩,Z3318⟩,⟨⟨(R u65 Z441 65),(R (R Z5538 u26 26) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,(R Z6546 u98 98),Z1414,Z1414⟩,(R Z2671 u36 36),Z3632⟩,⟨⟨(R u79 Z659 79),(R (R Z5811 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R (R Z6952 u88 88) u104 104),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u49 Z2921 49),Z3873⟩,⟨⟨(R u79 Z792 79),(R Z6130 u98 98),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z2174 108),(R (R Z7208 u88 88) u104 104),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3152 127),(R (R Z4928 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5282 u38 38) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,(R (R Z6364 u88 88) u98 98),Z1191,Z1191⟩,⟨(R u108 Z2493 108),(R Z7545 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3432⟩,⟨⟨(R Z506 u90 90),(R (R Z5567 u26 26) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1471 u30 30),(R Z6598 u99 99),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2750,Z3690⟩,⟨⟨Z706,Z5863,Z706,Z706⟩,⟨(R (R Z2028 u99 99) u104 104),(R Z7061 u104 104),(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,Z2977,Z4769⟩,⟨⟨(R Z939 u17 17),Z6168,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z7274 u104 104),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u94 Z3210 94),Z4980⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5093 u38 38) u102 102),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z985,Z6210,Z985,Z985⟩,⟨Z2329,(R (R Z7359 u98 98) u116 116),Z2329,Z2329⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z315 15),(R (R Z5473 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1341,(R Z6416 u99 99),Z1341,Z1341⟩,⟨(R u49 Z2544 49),(R Z7667 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3496⟩,⟨⟨Z577,(R (R Z5723 u38 38) u102 102),Z577,Z577⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6692 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z2837 127),Z3764⟩,⟨⟨(R u79 Z745 79),Z6044,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2112,(R Z7144 u99 99),Z2112,Z2112⟩,(R u127 Z3045 127),(R (R Z4825 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5162 u38 38) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z6260 u99 99),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R Z2369 u38 38),(R (R Z7494 u88 88) u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z374 u4 4),(R (R Z5519 u26 26) u90 90),(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1392,(R Z6468 u104 104),Z1392,Z1392⟩,⟨(R u49 Z2606 49),(R Z7758 u98 98),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3575⟩,⟨⟨(R u108 Z610 108),(R (R Z5799 u38 38) u102 102),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1782,Z6901,Z1782,Z1782⟩,Z2875,Z3830⟩,⟨⟨(R u15 Z763 15),Z6096,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2145,(R Z7178 u98 98),Z2145,Z2145⟩,(R u108 Z3100 108),Z4886⟩⟩,⟨⟨⟨Z194,Z5236,Z194,Z194⟩,⟨Z1153,Z6334,Z1153,Z1153⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7527 u88 88) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5552 u26 26) u38 38) u90 90) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1428,(R (R Z6560 u98 98) u116 116),Z1428,Z1428⟩,(R u49 Z2712 49),Z3639⟩,⟨⟨Z676,(R (R Z5815 u38 38) u102 102),Z676,Z676⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6975 u104 104),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u113 Z2940 113),Z3878⟩,⟨⟨Z864,Z6138,Z864,Z864⟩,⟨(R Z2187 u98 98),(R Z7214 u88 88),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u127 Z3164 127),Z4955⟩⟩,⟨⟨⟨Z247,Z5289,Z247,Z247⟩,⟨Z1201,(R (R Z6374 u88 88) u104 104),Z1201,Z1201⟩,⟨(R u49 Z2510 49),(R (R Z7550 u88 88) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3449⟩,⟨⟨(R Z510 u90 90),(R (R Z5572 u26 26) u90 90),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1499,Z6616,Z1499,Z1499⟩,(R (R Z2776 u22 22) u38 38),Z3703⟩,⟨⟨(R u94 Z711 94),Z5886,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z2050,(R (R Z7085 u88 88) u98 98),Z2050,Z2050⟩,(R Z2991 u26 26),Z4781⟩,⟨⟨Z948,Z6176,Z948,Z948⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7291 u116 116),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3220,(R (R Z5003 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5022 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u81 81),Z6186,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2300,(R (R Z7310 u88 88) u98 98),Z2300,Z2300⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R (R Z5422 u26 26) u38 38) u90 90) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6388 u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7563 u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3456⟩,⟨⟨(R u15 Z519 15),(R (R Z5583 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R Z6632 u104 104),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,(R u86 Z2794 86),Z3733⟩,⟨⟨(R u94 Z716 94),Z5922,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2083,(R (R Z7092 u88 88) u116 116),Z2083,Z2083⟩,Z3008,Z4807⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5108 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u68 Z1010 68),Z6226,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2347,(R (R Z7380 u104 104) u116 116),Z2347,Z2347⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z334 79),Z5491,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R Z6440 u116 116),Z1366,Z1366⟩,⟨(R u49 Z2549 49),Z7677,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3517⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z5749,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1629 u30 30),(R Z6702 u116 116),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u127 Z2849 127),Z3773⟩,⟨⟨(R u79 Z750 79),Z6054,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2128,(R Z7157 u104 104),Z2128,Z2128⟩,(R u127 Z3061 127),Z4855⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z5211,(R u100 (R u68 Z174 68) 100),(R u100 (R u68 Z174 68) 100)⟩,⟨(R u86 Z1112 86),(R Z6284 u116 116),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2390,(R Z7504 u88 88),Z2390,Z2390⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5526 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1401,Z6486,Z1401,Z1401⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7791 u99 99) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3596⟩,⟨⟨Z643,(R (R Z5804 u38 38) u102 102),Z643,Z643⟩,⟨(R (R Z1789 u33 33) u36 36),Z6913,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R (R Z2907 u88 88) u116 116),Z3854⟩,⟨⟨(R u15 Z768 15),Z6110,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2156,Z7190,Z2156,Z2156⟩,(R Z3119 u116 116),(R (R Z4907 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5261,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),Z6346,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2454,(R (R Z7535 u88 88) u99 99),Z2454,Z2454⟩,Z3380⟩,⟨⟨Z472,(R (R (R (R Z5557 u26 26) u38 38) u90 90) u102 102),Z472,Z472⟩,⟨(R Z1443 u90 90),(R Z6572 u99 99),(R Z1443 u90 90),(R Z1443 u90 90)⟩,(R u113 Z2732 113),Z3661⟩,⟨⟨(R Z694 u30 30),Z5822,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1983,(R Z7000 u98 98),Z1983,Z1983⟩,(R u113 Z2953 113),Z4736⟩,⟨⟨(R (R (R Z889 u17 17) u22 22) u26 26),Z6154,(R (R (R Z889 u17 17) u22 22) u26 26),(R (R (R Z889 u17 17) u22 22) u26 26)⟩,⟨(R Z2210 u44 44),(R (R Z7250 u98 98) u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3189,(R (R (R (R Z4970 u26 26) u38 38) u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5027 u38 38) u102 102),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z972,(R Z6198 u99 99),Z972,Z972⟩,⟨Z2304,(R Z7318 u88 88),Z2304,Z2304⟩,(R u127 Z3251 127)⟩,⟨⟨(R u86 Z285 86),(R (R Z5430 u26 26) u90 90),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1277,(R Z6396 u88 88),Z1277,Z1277⟩,⟨(R u113 Z2530 113),(R (R Z7645 u98 98) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3465⟩,⟨⟨(R u79 Z551 79),Z5606,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6660,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,(R u63 Z2811 63),Z3756⟩,⟨⟨(R u15 Z727 15),(R Z5942 u116 116),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2095,(R Z7111 u104 104),Z2095,Z2095⟩,(R Z3015 u90 90),(R (R Z4813 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5114 u26 26) u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6238 u88 88),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2352,(R (R Z7401 u88 88) u98 98),Z2352,Z2352⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5509 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,Z6448,Z1375,Z1375⟩,⟨(R u113 Z2574 113),(R (R (R Z7734 u98 98) u99 99) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3542⟩,⟨⟨(R u108 Z601 108),(R (R Z5791 u38 38) u102 102),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 Z1645 94),Z6710,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2859,Z3795⟩,⟨⟨(R u79 Z755 79),(R Z6066 u99 99),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2134 u97 97),Z7168,(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3071,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),(R (R Z5223 u26 26) u90 90),(R u100 (R u68 Z182 68) 100),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z6296 u88 88),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2398 u102 102),(R (R Z7509 u88 88) u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5531 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z6538 u98 98),Z1411,Z1411⟩,⟨(R Z2668 u36 36),(R (R Z7831 u104 104) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3618⟩,⟨⟨(R u79 Z656 79),(R (R Z5808 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6929 u116 116),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R (R (R Z2911 u88 88) u104 104) u116 116),Z3863⟩,⟨⟨(R u79 Z788 79),Z6118,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2168,(R (R Z7205 u88 88) u98 98),Z2168,Z2168⟩,(R u63 Z3128 63),(R (R Z4923 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5278 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1188,(R Z6354 u88 88),Z1188,Z1188⟩,⟨(R Z2477 u44 44),(R (R Z7539 u88 88) u104 104),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3417⟩,⟨⟨(R Z484 u26 26),(R (R Z5563 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1464,(R (R Z6590 u99 99) u116 116),Z1464,Z1464⟩,(R u113 Z2743 113),Z3684⟩,⟨⟨Z702,Z5830,Z702,Z702⟩,⟨Z2019,(R Z7046 u104 104),Z2019,Z2019⟩,Z2961,Z4748⟩,⟨⟨Z922,Z6162,Z922,Z922⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z7258 u99 99) u104 104),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R Z3200 u30 30),(R (R Z4976 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5065,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z6205 u104 104),Z979,Z979⟩,⟨Z2319,(R Z7340 u116 116),Z2319,Z2319⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z305 15),Z5460,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6410 u98 98),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2541,(R Z7651 u98 98),Z2541,Z2541⟩,Z3491⟩,⟨⟨Z562,(R (R Z5720 u38 38) u102 102),Z562,Z562⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6670,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2824 63),Z3761⟩,⟨⟨(R u79 Z742 79),Z6036,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2105 u33 33),(R Z7131 u98 98),(R Z2105 u33 33),(R Z2105 u33 33)⟩,(R u63 Z3024 63),(R (R Z4819 u26 26) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5159 u38 38) u102 102),Z88,Z88⟩,⟨(R u86 Z1052 86),(R Z6254 u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2361,(R Z7431 u116 116),Z2361,Z2361⟩,(R u63 Z3271 63)⟩,⟨⟨Z353,(R (R Z5515 u26 26) u90 90),Z353,Z353⟩,⟨Z1388,(R Z6460 u99 99),Z1388,Z1388⟩,⟨(R u49 Z2596 49),(R (R (R Z7751 u98 98) u104 104) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3559⟩,⟨⟨(R u108 (R u68 Z606 68) 108),(R (R Z5796 u38 38) u102 102),(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6891 u98 98),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2871,Z3813⟩,⟨⟨(R u15 Z760 15),Z6088,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2142,Z7172,Z2142,Z2142⟩,(R Z3092 u44 44),(R (R Z4874 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),(R (R Z5231 u26 26) u90 90),(R u100 (R u68 Z186 68) 100),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1132,(R Z6316 u99 99),Z1132,Z1132⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7523 u88 88) u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3320⟩,⟨⟨(R u65 Z446 65),(R (R Z5539 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1425,(R Z6548 u98 98),Z1425,Z1425⟩,Z2700,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R Z5812 u38 38) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,(R (R Z6956 u88 88) u116 116),Z1912,Z1912⟩,(R u49 Z2929 49),Z3874⟩,⟨⟨(R u79 Z793 79),(R Z6132 u98 98),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u108 Z2175 108),(R Z7211 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3153 127),Z4930⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5283 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R (R Z6368 u88 88) u99 99),Z1192,Z1192⟩,⟨(R u108 Z2499 108),(R (R Z7546 u88 88) u104 104),(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3434⟩,⟨⟨Z507,(R (R Z5568 u26 26) u90 90),Z507,Z507⟩,⟨(R u94 Z1478 94),(R Z6600 u99 99),(R u94 Z1478 94),(R u94 Z1478 94)⟩,Z2753,Z3691⟩,⟨⟨(R u94 Z707 94),Z5866,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2038,(R Z7075 u104 104),Z2038,Z2038⟩,Z2986,(R (R Z4770 u26 26) u90 90)⟩,⟨⟨(R Z940 u17 17),Z6170,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z7275 u104 104) u116 116),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,(R u94 Z3212 94),(R (R Z4982 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5102 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,Z6212,Z988,Z988⟩,⟨Z2330,(R Z7361 u98 98),Z2330,Z2330⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z318 15),(R (R Z5477 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1343,(R Z6424 u104 104),Z1343,Z1343⟩,⟨(R u49 Z2545 49),(R Z7669 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3498⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z5724 u38 38) u102 102),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6694,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2840 127),Z3765⟩,⟨⟨(R u79 Z746 79),(R Z6046 u88 88),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2115,(R Z7145 u104 104),Z2115,Z2115⟩,(R u127 Z3049 127),(R (R Z4829 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5163 u38 38) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1108 86),Z6264,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2370 u38 38),(R (R Z7498 u88 88) u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u68 Z380 68),(R (R Z5520 u26 26) u90 90),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1393,Z6472,Z1393,Z1393⟩,⟨(R u49 Z2607 49),(R Z7765 u98 98),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3579⟩,⟨⟨(R u108 (R u68 Z611 68) 108),(R (R Z5800 u38 38) u102 102),(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨Z1783,(R Z6903 u88 88),Z1783,Z1783⟩,Z2877,Z3832⟩,⟨⟨(R u15 Z764 15),Z6098,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2146,Z7180,Z2146,Z2146⟩,(R u108 Z3107 108),Z4887⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5238 u38 38) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1168,Z6336,Z1168,Z1168⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7528 u88 88) u98 98) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3328⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5553 u26 26) u38 38) u90 90) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1429,(R Z6562 u98 98),Z1429,Z1429⟩,(R u49 Z2713 49),Z3641⟩,⟨⟨Z678,Z5817,Z678,Z678⟩,⟨(R (R Z1922 u97 97) u102 102),Z6978,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u113 Z2943 113),Z3880⟩,⟨⟨(R (R (R Z885 u17 17) u22 22) u26 26),Z6140,(R (R (R Z885 u17 17) u22 22) u26 26),(R (R (R Z885 u17 17) u22 22) u26 26)⟩,⟨Z2189,(R Z7228 u98 98),Z2189,Z2189⟩,(R u127 Z3166 127),Z4963⟩⟩,⟨⟨⟨(R Z269 u38 38),Z5294,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1202,(R (R Z6376 u88 88) u104 104),Z1202,Z1202⟩,⟨(R u49 Z2511 49),(R (R Z7551 u88 88) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3451⟩,⟨⟨(R Z511 u90 90),(R (R Z5573 u26 26) u90 90),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R Z6618 u116 116),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,(R (R Z2778 u22 22) u38 38),Z3704⟩,⟨⟨Z712,Z5890,Z712,Z712⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z7087 u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,Z2992,(R (R Z4799 u26 26) u90 90)⟩,⟨⟨Z952,(R Z6178 u88 88),Z952,Z952⟩,⟨(R u108 (R u100 Z2286 100) 108),Z7295,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,(R u94 Z3221 94),Z5008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5024 u38 38) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z969 u81 81),Z6188,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2301,(R (R Z7313 u88 88) u104 104),Z2301,Z2301⟩,(R u127 Z3248 127)⟩,⟨⟨Z275,(R (R Z5424 u26 26) u90 90),Z275,Z275⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6390 u88 88) u116 116),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z7564 u88 88) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R u15 Z531 15),(R (R Z5585 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R Z6640 u104 104),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,(R u86 Z2797 86),Z3737⟩,⟨⟨(R u94 Z717 94),(R Z5926 u104 104),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2084,(R Z7093 u88 88),Z2084,Z2084⟩,Z3012,Z4809⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5109 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z6228,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2348,(R Z7382 u104 104),Z2348,Z2348⟩,Z3264⟩,⟨⟨(R u79 Z335 79),Z5496,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z6442,Z1369,Z1369⟩,⟨(R u49 Z2550 49),(R Z7682 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3519⟩,⟨⟨Z594,Z5750,Z594,Z594⟩,⟨(R Z1630 u30 30),(R Z6704 u116 116),(R Z1630 u30 30),(R Z1630 u30 30)⟩,(R u127 Z2850 127),Z3774⟩,⟨⟨(R u79 Z751 79),Z6056,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2130 u97 97),Z7159,(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u127 Z3062 127),Z4856⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),(R (R Z5213 u38 38) u102 102),(R u100 (R u68 Z176 68) 100),(R u100 (R u68 Z176 68) 100)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z6286,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R Z2395 u102 102),(R (R Z7505 u88 88) u104 104),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5527 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1402,Z6488,Z1402,Z1402⟩,⟨Z2652,(R Z7819 u104 104),Z2652,Z2652⟩,Z3613⟩,⟨⟨(R u79 Z645 79),(R (R Z5805 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,(R Z6914 u116 116),Z1871,Z1871⟩,(R (R (R Z2908 u88 88) u104 104) u116 116),Z3858⟩,⟨⟨(R u79 Z785 79),Z6112,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 Z2163 108),(R Z7195 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3124,Z4910⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5265,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1179 u88 88),Z6348,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2468,(R (R (R Z7536 u88 88) u99 99) u116 116),Z2468,Z2468⟩,Z3395⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z5558 u26 26) u38 38) u90 90) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1444 u90 90),(R (R Z6576 u99 99) u104 104),(R Z1444 u90 90),(R Z1444 u90 90)⟩,(R u113 Z2733 113),Z3663⟩,⟨⟨(R Z695 u30 30),Z5824,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1989,(R Z7031 u116 116),Z1989,Z1989⟩,(R u113 Z2955 113),(R (R Z4737 u26 26) u90 90)⟩,⟨⟨(R u86 Z902 86),Z6156,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z2212 u44 44),(R (R Z7254 u98 98) u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3191,(R (R Z4972 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5028 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R Z6200 u99 99),Z974,Z974⟩,⟨Z2312,(R Z7319 u88 88),Z2312,Z2312⟩,(R u127 Z3252 127)⟩,⟨⟨(R u86 Z287 86),(R (R Z5455 u38 38) u102 102),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1280,(R Z6398 u88 88),Z1280,Z1280⟩,⟨(R u113 Z2531 113),(R Z7646 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3467⟩,⟨⟨(R u79 Z555 79),(R (R Z5717 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1553,(R Z6662 u116 116),Z1553,Z1553⟩,(R u63 Z2814 63),Z3758⟩,⟨⟨(R u15 Z731 15),Z6030,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2096,Z7112,Z2096,Z2096⟩,(R Z3016 u90 90),(R (R Z4814 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5139 u38 38) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6244,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2355,(R (R Z7404 u88 88) u104 104),Z2355,Z2355⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5510 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z6454 u98 98),Z1376,Z1376⟩,⟨(R u113 Z2576 113),(R (R Z7740 u98 98) u99 99),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3547⟩,⟨⟨Z603,(R (R Z5792 u38 38) u102 102),Z603,Z603⟩,⟨(R Z1657 u88 88),Z6712,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2860,Z3799⟩,⟨⟨(R u79 Z757 79),(R Z6068 u99 99),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2135 u97 97),Z7169,(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3073,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),(R (R Z5224 u26 26) u90 90),(R u100 (R u68 Z183 68) 100),(R u100 (R u68 Z183 68) 100)⟩,⟨(R (R u86 Z1125 86) u88 88),Z6304,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨(R Z2399 u102 102),(R Z7510 u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3316⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5533 u26 26) u38 38) u90 90) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1412,(R Z6540 u98 98),Z1412,Z1412⟩,⟨Z2669,Z7839,Z2669,Z2669⟩,Z3619⟩,⟨⟨(R u79 Z657 79),(R (R Z5809 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6947 u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,Z2912,Z3866⟩,⟨⟨(R u79 Z790 79),Z6120,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2169,(R (R Z7206 u88 88) u99 99),Z2169,Z2169⟩,(R u63 Z3138 63),Z4924⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5279 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1189,(R Z6356 u88 88),Z1189,Z1189⟩,⟨Z2478,(R Z7542 u88 88),Z2478,Z2478⟩,Z3418⟩,⟨⟨Z492,(R (R Z5565 u26 26) u90 90),Z492,Z492⟩,⟨Z1465,(R (R Z6592 u99 99) u116 116),Z1465,Z1465⟩,(R u113 Z2744 113),Z3686⟩,⟨⟨(R u94 Z703 94),Z5843,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z2024 u99 99) u104 104),Z7052,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,Z2965,(R (R Z4754 u26 26) u90 90)⟩,⟨⟨Z934,Z6164,Z934,Z934⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z7261 u99 99),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R Z3201 u30 30),(R (R Z4977 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5069,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z981,(R Z6206 u104 104),Z981,Z981⟩,⟨Z2326,Z7341,Z2326,Z2326⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z308 15),Z5461,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z6412 u98 98),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2542 49),(R Z7656 u99 99),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3493⟩,⟨⟨Z565,(R (R Z5721 u38 38) u102 102),Z565,Z565⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6672,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2826 63),Z3762⟩,⟨⟨(R u79 Z743 79),Z6040,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2107 u33 33),(R Z7133 u98 98),(R Z2107 u33 33),(R Z2107 u33 33)⟩,(R u63 Z3025 63),(R (R Z4822 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5160 u38 38) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1053 86),(R Z6256 u98 98),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2364,(R Z7452 u98 98),Z2364,Z2364⟩,(R u63 Z3272 63)⟩,⟨⟨Z356,(R (R Z5517 u26 26) u90 90),Z356,Z356⟩,⟨Z1389,Z6464,Z1389,Z1389⟩,⟨(R u49 Z2597 49),(R (R Z7753 u98 98) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560⟩,⟨⟨(R u108 Z607 108),(R (R Z5797 u38 38) u102 102),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6894 u104 104),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,Z2872,Z3817⟩,⟨⟨(R u15 Z761 15),(R Z6090 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2143,(R Z7174 u88 88),Z2143,Z2143⟩,(R Z3094 u44 44),(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),(R (R Z5232 u26 26) u90 90),(R u100 (R u68 Z187 68) 100),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1135,Z6320,Z1135,Z1135⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3324⟩,⟨⟨(R u65 Z447 65),(R (R Z5540 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1426,(R Z6556 u98 98),Z1426,Z1426⟩,(R u49 Z2706 49),Z3635⟩,⟨⟨Z669,(R (R Z5813 u38 38) u102 102),Z669,Z669⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6957 u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u49 Z2930 49),Z3875⟩,⟨⟨(R u79 Z794 79),(R Z6134 u99 99),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u108 Z2178 108),(R (R Z7212 u88 88) u116 116),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3162 127),Z4935⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5284 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1199,(R Z6370 u88 88),Z1199,Z1199⟩,⟨(R Z2504 u104 104),(R (R Z7548 u88 88) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3437⟩,⟨⟨(R Z508 u90 90),(R (R Z5569 u26 26) u90 90),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨(R u94 Z1479 94),(R Z6604 u104 104),(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R Z2774 u38 38),Z3697⟩,⟨⟨Z708,Z5870,Z708,Z708⟩,⟨Z2039,Z7081,Z2039,Z2039⟩,(R Z2989 u26 26),Z4773⟩,⟨⟨(R Z941 u17 17),Z6172,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7277 u104 104),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,(R u94 Z3216 94),Z4984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5103 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,Z6220,Z998,Z998⟩,⟨Z2342,(R (R Z7363 u99 99) u104 104),Z2342,Z2342⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z5478 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1355,Z6428,Z1355,Z1355⟩,⟨(R u49 Z2546 49),(R (R Z7670 u104 104) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3500⟩,⟨⟨(R Z588 u44 44),Z5735,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6696,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2841 127),Z3767⟩,⟨⟨(R u79 Z747 79),(R Z6048 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2116,(R Z7152 u104 104),Z2116,Z2116⟩,(R u127 Z3051 127),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5164 u38 38) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1109 86),Z6272,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2377,(R Z7499 u88 88),Z2377,Z2377⟩,(R u127 Z3292 127)⟩,⟨⟨(R u68 Z390 68),(R (R (R (R Z5523 u26 26) u38 38) u90 90) u102 102),(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1394,Z6478,Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R (R Z7766 u98 98) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨(R u15 Z621 15),(R (R Z5801 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1785,Z6905,Z1785,Z1785⟩,Z2878,Z3842⟩,⟨⟨(R u15 Z765 15),Z6100,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2153,(R Z7181 u104 104),Z2153,Z2153⟩,(R u108 Z3109 108),Z4891⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5240,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1171,(R Z6338 u116 116),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7529 u88 88) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3372⟩,⟨⟨Z455,(R (R (R (R Z5554 u26 26) u38 38) u90 90) u102 102),Z455,Z455⟩,⟨Z1438,(R Z6564 u98 98),Z1438,Z1438⟩,(R u49 Z2719 49),Z3642⟩,⟨⟨Z684,Z5818,Z684,Z684⟩,⟨(R Z1923 u97 97),(R Z6979 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2946 113),Z3881⟩,⟨⟨(R (R (R Z886 u17 17) u22 22) u26 26),(R Z6144 u104 104),(R (R (R Z886 u17 17) u22 22) u26 26),(R (R (R Z886 u17 17) u22 22) u26 26)⟩,⟨Z2203,(R Z7231 u104 104),Z2203,Z2203⟩,Z3177,(R (R Z4966 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5418 u26 26) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1204 u22 22),(R Z6378 u88 88),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u49 Z2514 49),(R Z7553 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3452⟩,⟨⟨(R u15 Z513 15),(R (R Z5577 u26 26) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 (R u86 Z1534 86) 94),(R Z6620 u116 116),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,(R u86 Z2783 86),Z3719⟩,⟨⟨(R u94 Z713 94),(R Z5898 u88 88),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z7088 u88 88) u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,Z2997,Z4802⟩,⟨⟨(R Z964 u81 81),(R Z6180 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z7304 u116 116),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R u94 Z3222 94),Z5009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21249 ok21249)
