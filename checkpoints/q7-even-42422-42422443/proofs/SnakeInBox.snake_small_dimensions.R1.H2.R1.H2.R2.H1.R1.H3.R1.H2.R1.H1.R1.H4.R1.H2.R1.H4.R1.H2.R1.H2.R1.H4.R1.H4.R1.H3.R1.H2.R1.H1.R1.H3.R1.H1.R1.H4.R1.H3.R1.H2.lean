import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s32827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 990902975072010314) (lf 57349)) (node (lf 57728186064937) (lf 131952334995520) (lf 990906273405468720) (lf 57728186064937)) (node (lf 1663051) (lf 9150422824656682041388) (lf 1663051) (lf 1663051)) (node (lf 13282160193960349040680) (lf 1004393985495842824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11342520453) (lf 3490135) (lf 8117414143935113560072) (lf 11342520453)) (node (lf 131403384971431) (lf 1135043456478969976) (lf 9003056050843736145988) (lf 131403384971431)) (node (lf 133605361377491) (lf 8855446057362144362542) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175194345) (lf 860280998322323492) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 878301993364799516) (lf 9003056024455457079316) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 1080949679992700956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139035) (lf 1008908577555349562) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 882810541734133802) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1826959) (lf 95668450885678) (lf 990883183661023270) (lf 1826959)) (node (lf 68723839311901) (lf 113260972589096) (lf 68723839311901) (lf 68723839311901)) (node (lf 17248821469) (lf 138553095848026) (lf 17248821469) (lf 17248821469)) (node (lf 2105567) (lf 1004410481391730744) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1597575) (lf 3359031) (lf 1098993770618060882) (lf 1597575)) (node (lf 8560118005452542083208) (lf 113260637044812) (lf 9002902918560800620594) (lf 8560118005452542083208)) (node (lf 981897982089117834) (lf 123156845821996) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 1004413776705437704) (lf 1925227) (lf 1925227))) (node (node (lf 1286277) (lf 3195235) (lf 7674584206371291693076) (lf 1286277)) (node (lf 62126769446953) (lf 94568469331996) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327672045637) (lf 116553870213172) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 1004411579561197604) (lf 16443662515) (lf 16443662515))) (node (node (lf 1515669) (lf 1135014318951071772) (lf 801730896981262372) (lf 1515669)) (node (lf 35737953558569) (lf 774711498374479912) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 14630469696) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956185273) (lf 105015708942384) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88255274414894044227608610) (lf 10939269172) (lf 9002956955159259398182) (lf 88255274414894044227608610)) (node (lf 532543) (lf 8265069178910537269288) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 1135023662652096588) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 891817742196850748) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 9002677715489687502856) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 1008919577168183374) (lf 8560226100085774745656) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 11677368366) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175112365) (lf 1004396185324437524) (lf 16175112365) (lf 16175112365))) (node (node (lf 14026924169) (lf 3277173) (lf 990873288056373268) (lf 14026924169)) (node (lf 1089973376418857106) (lf 1008892084880834588) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16443416725) (lf 981897974504865844) (lf 16443416725) (lf 16443416725)) (node (lf 112434528969722038816768052) (lf 1098968476817285156) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 1008913530189774888) (lf 8560090981101837107236) (lf 8043618171440365453450)) (node (lf 67623924949035) (lf 8855220874082240544808) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1117010363385823296) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250171) (lf 122610311200816) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811084653856798556166) (lf 107214598144054) (lf 9002857878166480322602) (lf 88859811084653856798556166)) (node (lf 581699) (lf 7600842279266732589100) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 8855446074954330406990) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 891820491177246788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 8560036922513145774088) (lf 11208351879)) (node (lf 12684992683) (lf 1080981571400237142) (lf 9002947960054632546364) (lf 12684992683)) (node (lf 15101206735) (lf 11677564974) (lf 15101206735) (lf 15101206735)) (node (lf 16175194287) (lf 1004413777510744084) (lf 16175194287) (lf 16175194287))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 8560136008302017871892) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1008892084880932892) (lf 64325255864357) (lf 64325255864357)) (node (lf 1843415) (lf 123157516910646) (lf 1843415) (lf 1843415)) (node (lf 8121147507) (lf 1004418176765280294) (lf 8121147507) (lf 8121147507))) (node (node (lf 14832607389) (lf 94568939356204) (lf 8560172045895129923620) (lf 14832607389)) (node (lf 1548349) (lf 7822239234749645635624) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 119860592590926) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 1004413779524010034) (lf 16980549853) (lf 16980549853))) (node (node (lf 31338833174565) (lf 927843788759089210) (lf 936852081955274800) (lf 31338833174565)) (node (lf 116561454579844) (lf 1080958476085526572) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798375) (lf 105014367084580) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1098986069003329604) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548869) (lf 3408175) (lf 1098989372571549770) (lf 548869)) (node (lf 92919941079177) (lf 1597516) (lf 1044950569250865200) (lf 92919941079177)) (node (lf 58829979623499) (lf 927836086473326636) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404841) (lf 860285394489851912) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033517067) (lf 3490139) (lf 8117450172732132589576) (lf 5033517067)) (node (lf 1071961176664260750) (lf 6715371533333206204444) (lf 8117504252211544850506) (lf 1071961176664260750)) (node (lf 8929206034056162730178) (lf 100059853537332) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175145169) (lf 122606552743972) (lf 16175145169) (lf 16175145169))) (node (node (lf 1761431) (lf 13087506460) (lf 6936723459416915230756) (lf 1761431)) (node (lf 135802102669479) (lf 8265096193911231774748) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 123157785346106) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872496543863466164280) (lf 909820589593149482) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6510092321) (lf 107214061273134) (lf 7231952430489609371686) (lf 6510092321)) (node (lf 68723570745373) (lf 123156577386536) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 136355548954736) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 945860937456959544) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1335443) (lf 3359035) (lf 1044956066809110620) (lf 1335443)) (node (lf 32438747504683) (lf 119857706909772) (lf 7305757431078695960632) (lf 32438747504683)) (node (lf 44535388921925) (lf 954857684640301100) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056427) (lf 990866691188293640) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3342691) (lf 9002749779680795328532) (lf 1171471)) (node (lf 1466419) (lf 783712100559470620) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 14227767348) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 936853736860024868) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 92369915904040) (lf 891802890870849572) (lf 3959660571)) (node (lf 66524816023605) (lf 94569274638376) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555767885) (lf 16912449600) (lf 53332555767885) (lf 53332555767885)) (node (lf 2056315) (lf 107764957872176) (lf 2056315) (lf 2056315))) (node (node (lf 774711505958748292) (lf 113260637044788) (lf 909820588183650346) (lf 774711505958748292)) (node (lf 1564859) (lf 8265123222106065813544) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 1080983764853276748) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 1004417078730031164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1613957) (lf 3260741) (lf 6567779555349635563528) (lf 1613957)) (node (lf 1417261) (lf 1135020368882270286) (lf 7453367414664683094076) (lf 1417261)) (node (lf 8781650092566125265038) (lf 819750793988456494) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135039063198040236) (lf 1004400583371014164) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 3422724115) (lf 3424633) (lf 7231925398996240449556) (lf 3422724115)) (node (lf 31339638579221) (lf 819740899189112860) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1080980466318344244) (lf 1761367) (lf 1761367)) (node (lf 136905641320661) (lf 860285396503117862) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478020867438799962132) (lf 1116999921246863400) (lf 7674674287159932289060) (lf 10478020867438799962132)) (node (lf 103916399648923) (lf 11274715176) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 1135030259721961536) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 134155384815664) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 100616656707719) (lf 981884785264377910) (lf 1044932977064558640) (lf 100616656707719)) (node (lf 1630403) (lf 8855220876281263800364) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 8265123246295321624660) (lf 1876165) (lf 1876165)) (node (lf 3326211) (lf 1004413780731969604) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13356032135) (lf 3178833) (lf 828737101985349640) (lf 13356032135)) (node (lf 1417381) (lf 1008926176385433690) (lf 9003002003250161090620) (lf 1417381)) (node (lf 1728595) (lf 123156980039726) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 945837291984273428) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 8117450179329202356244) (lf 10182981046450943836164)) (node (lf 64325524299797) (lf 113260167282716) (lf 64325524299797) (lf 64325524299797)) (node (lf 2040021) (lf 1008906378532192310) (lf 2040021) (lf 2040021)) (node (lf 7986667575) (lf 1044957720237375526) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 954857689941966892) (lf 8560226089090658467876) (lf 270351)) (node (lf 68723839311931) (lf 102265856147496) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 138552290541646) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345000124) (lf 1004418177570586674) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940786663433) (lf 1008913531397734458) (lf 909834881834975280) (lf 26940786663433)) (node (lf 1630279) (lf 819749695282135084) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 122609103093823) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1004417079401119814) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3244337) (lf 1004423677142073424) (lf 1106053)) (node (lf 128104447402121) (lf 14362894422) (lf 6936804531906789441586) (lf 128104447402121)) (node (lf 58829979607051) (lf 1080958476085624876) (lf 58829979607051) (lf 58829979607051)) (node (lf 136904835899561) (lf 1004406080123928584) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1663115) (lf 3375457) (lf 8117513223126915891208) (lf 1663115)) (node (lf 35737416622125) (lf 7822176177757792567324) (lf 9003002010946742485066) (lf 35737416622125)) (node (lf 8929206034056095482002) (lf 102258876825652) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 1004403882979688484) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 765702099828031524) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1008908577555447866) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130793) (lf 990896932791222314) (lf 16712130793) (lf 16712130793))) (node (node (lf 417827) (lf 1008901984982138926) (lf 7453331373773036159014) (lf 417827)) (node (lf 139100906021021) (lf 927833887450169384) (lf 139100906021021) (lf 139100906021021)) (node (lf 106994141370981130044981282) (lf 1008919572671742028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023615) (lf 1044940129259290680) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1099000919389798492) (lf 1409359877)) (node (lf 58827831894059) (lf 131952334995532) (lf 9002857885863061717048) (lf 58827831894059)) (node (lf 1695823) (lf 8043735273822407524396) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 1098953083654496264) (lf 16040943787) (lf 16040943787))) (node (node (lf 1433743) (lf 3342697) (lf 9002758786880050085908) (lf 1433743)) (node (lf 92487031301390908245950482) (lf 8264925057125391384604) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206611) (lf 16107044916) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867123) (lf 1004418176631062564) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537361547) (lf 92369916002344) (lf 1044925280483147812) (lf 10537361547)) (node (lf 136901614297257) (lf 8855211866882985787432) (lf 136901614297257) (lf 136901614297257)) (node (lf 53332555702301) (lf 123151745384512) (lf 53332555702301) (lf 53332555702301)) (node (lf 114248065300118170422165562) (lf 108858027065392) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1026915284114751620) (lf 123156241842228) (lf 6936777505910978658346) (lf 1026915284114751620)) (node (lf 35737953509409) (lf 9298167911833444024360) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876069) (lf 1117015860944044108) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 990896933999181884) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1105927) (lf 3211591) (lf 8117306057544056471560) (lf 1105927)) (node (lf 33538393350181) (lf 1008922875703066708) (lf 8560172059089269456956) (lf 33538393350181)) (node (lf 62127843434573) (lf 102266258800686) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554573095084) (lf 1004406080929234964) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 10403094675) (lf 3187075) (lf 9002812830075578630164) (lf 10403094675)) (node (lf 64325524299827) (lf 837755297698627612) (lf 64325524299827) (lf 64325524299827)) (node (lf 14430134471) (lf 1080987063388209204) (lf 14430134471) (lf 14430134471)) (node (lf 139104664461525) (lf 860290894061338662) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10478164998020038606868) (lf 819749701120606252) (lf 7305757420083579682852) (lf 10478164998020038606868)) (node (lf 102816351084699) (lf 963862685005807656) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520916) (lf 14362001484) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14020102025499227422780) (lf 1004406082942500914) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 127005875298439) (lf 1080963977066709046) (lf 936849882931986480) (lf 127005875298439)) (node (lf 55531042086981) (lf 94562295382060) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 8265123247394833252438) (lf 15369543845) (lf 15369543845)) (node (lf 3227913) (lf 1004418178778546244) (lf 3227913) (lf 3227913)))) (node (node (node (lf 145136138895364) (lf 3342673) (lf 945830694041813000) (lf 145136138895364)) (node (lf 26941189349391) (lf 1080987068958376032) (lf 8117477227315245695044) (lf 26941189349391)) (node (lf 102157552558725185994768402) (lf 981880382318805038) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129856913489) (lf 1004423673115541524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182981059645553156100) (lf 119859854393379) (lf 7748542319452104507412) (lf 10182981059645553156100)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 51133398278219) (lf 8043744286519220420662) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880279) (lf 105014769352746) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269911) (lf 1008900885470511148) (lf 9003001990056021557284) (lf 1269911)) (node (lf 33539064438813) (lf 92364077531176) (lf 33539064438813) (lf 33539064438813)) (node (lf 70925010313297) (lf 131955623329876) (lf 70925010313297) (lf 70925010313297)) (node (lf 1056863) (lf 1044957721042681906) (lf 1056863) (lf 1056863))) (node (node (lf 57727112241161) (lf 1335360) (lf 1044942872669356080) (lf 57727112241161)) (node (lf 12027736550504384708614) (lf 8043600165833586163756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 127556167467103) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 1004423676470984774) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1004423677276291154) (lf 1597573)) (node (lf 128105521160329) (lf 16107724912) (lf 8117414167024857743410) (lf 128105521160329)) (node (lf 99740291233317385788735498) (lf 113261241024556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110461608) (lf 891817738707189768) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3490145) (lf 6567779561946705330196) (lf 13624369291)) (node (lf 62126769446959) (lf 774704901304713244) (lf 9003056058540317540434) (lf 62126769446959)) (node (lf 51132995624981) (lf 1080966172666970164) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 882795693293994020) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237129) (lf 1080953531236483100) (lf 7305676355290286866468) (lf 1237129)) (node (lf 1515577) (lf 8855446047466539712540) (lf 1515577) (lf 1515577)) (node (lf 68725987057755) (lf 622656) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114409) (lf 1098983323848310826) (lf 16712114409) (lf 16712114409))) (node (node (lf 1466531) (lf 1116999921649516590) (lf 9002857875967457067046) (lf 1466531)) (node (lf 138551150198940) (lf 1080956277062467624) (lf 138551150198940) (lf 138551150198940)) (node (lf 1876163) (lf 981901273039798348) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 1099000916973879352) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4630683653) (lf 3440961) (lf 6051198663690790535176) (lf 4630683653)) (node (lf 102816082665643) (lf 954876376337989667) (lf 8117477220718175928376) (lf 102816082665643)) (node (lf 100949364644900102929432590) (lf 9298167914032467279916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980517099) (lf 1004392886789505044) (lf 16980517099) (lf 16980517099))) (node (node (lf 13892706439) (lf 3482023) (lf 828743699055116308) (lf 13892706439)) (node (lf 133602945163411) (lf 85766202359836) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443482325) (lf 116553870311476) (lf 16443482325) (lf 16443482325)) (node (lf 66528305913909) (lf 1044940127917113380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14698111123) (lf 92369916100648) (lf 7231925407792333471780) (lf 14698111123)) (node (lf 1531963) (lf 95668786282536) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 1135020364117164096) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980598971) (lf 122609505796144) (lf 16980598971) (lf 16980598971))) (node (node (lf 56628540153895) (lf 138551552344116) (lf 7453331375972059414570) (lf 56628540153895)) (node (lf 96718788228421268288176160) (lf 6862972516317008347180) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7852564549) (lf 8265096221399022469198) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 1044957721713770556) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4764917767) (lf 3162443) (lf 6789149491433807593480) (lf 4764917767)) (node (lf 1351112876781576228) (lf 1135023667417153620) (lf 8117477222917199183932) (lf 1351112876781576228)) (node (lf 1513262256791076940) (lf 95662612414510) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7449731119) (lf 891817739512496148) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 3391869) (lf 9002839851673342902292) (lf 14161207443)) (node (lf 33538930286629) (lf 10469507100) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 954863182198341686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117027414004498644) (lf 1004410480183771174) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 14832345243) (lf 94568939257900) (lf 8560136017098110894116) (lf 14832345243)) (node (lf 9224227824150620029098) (lf 1134999473396023336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763703452) (lf 16643981388) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980598973) (lf 891817741525762098) (lf 16980598973) (lf 16980598973))) (node (node (lf 8486322021408760414342) (lf 102265520652346) (lf 1098979471933243440) (lf 8486322021408760414342)) (node (lf 11953940561512599404548) (lf 954857684640104492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 9150666047623862812768) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1044942878508122180) (lf 3293461) (lf 3293461)))) (node (node (node (lf 145138219294724) (lf 3293523) (lf 6936804508817045258248) (lf 145138219294724)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 8117513256112264724548) (lf 61026049810471)) (node (lf 120410953392339) (lf 9150512897748741242926) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577312605488242360368) (lf 1098959680724262932) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295474325) (lf 878297595318222876) (lf 8117513229723985657876) (lf 14295474325)) (node (lf 65424767508519) (lf 954848888547278876) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 102259682181178) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577650871) (lf 1004400584847409194) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237135) (lf 1116999921515298860) (lf 801731996492890150) (lf 1237135)) (node (lf 35738221977629) (lf 1080956277062369320) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 123159664394326) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 860290895269298232) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 31338833158153) (lf 113260637044800) (lf 1098987168514752560) (lf 31338833158153)) (node (lf 963883583311200390) (lf 102266124582956) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 66528037642341) (lf 860277697908342792) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 1099000917913403462) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 1004423676739420234) (lf 90117)) (node (lf 57727649128457) (lf 131954482479168) (lf 1044949469739221040) (lf 57727649128457)) (node (lf 50033081294923) (lf 9297996777246626889772) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196222757368004648) (lf 860280996443275272) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342520453) (lf 3359067) (lf 8560136001704948105224) (lf 11342520453)) (node (lf 131403384938639) (lf 1135043458626453624) (lf 7748542346939895201862) (lf 131403384938639)) (node (lf 120410953375891) (lf 9150593962542034059310) (lf 120410953375891) (lf 120410953375891)) (node (lf 16175194321) (lf 1004396186398179364) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237139) (lf 837759151358033948) (lf 6272640672762163413028) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 1116978477548535836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1116994970222854202) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 1004410480452206634) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 999903581216882830) (lf 107214061174830) (lf 1044926379994775590) (lf 999903581216882830)) (node (lf 33538661785629) (lf 116559507521576) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821457) (lf 131956428636256) (lf 17248821457) (lf 17248821457)) (node (lf 2105535) (lf 891817741928415288) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1098993765584724050) (lf 1204363)) (node (lf 1044936279962468488) (lf 113262784528460) (lf 9003001997752602951730) (lf 1044936279962468488)) (node (lf 1053955576127045770) (lf 131952938975276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255266891) (lf 945860934235734024) (lf 8255266891) (lf 8255266891))) (node (node (lf 1417349) (lf 3228003) (lf 7748371182666264117268) (lf 1417349)) (node (lf 91882494649641645491191848) (lf 774704902915325980) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 51132995510293) (lf 138546787123252) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 909832139095752740) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515657) (lf 774711505823563816) (lf 828752495148138532) (lf 1515657)) (node (lf 66524816023607) (lf 6715389554328785485864) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 15033172032) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249018041) (lf 122607894986800) (lf 17249018041) (lf 17249018041))) (node (node (lf 88255274378863047984037892) (lf 1597492) (lf 846770192460939306) (lf 88255274378863047984037892)) (node (lf 516155) (lf 8265096200508301541416) (lf 516155) (lf 516155)) (node (lf 1892515) (lf 981902372551442508) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 1004411581171810364) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 6125057697579801018376) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 1008919579315667022) (lf 9002947957855609290808) (lf 8633859947400709554314)) (node (lf 8781650092566125297862) (lf 954858784151732270) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517037) (lf 105013292957716) (lf 16980517037) (lf 16980517037))) (node (node (lf 1712265) (lf 3309941) (lf 1044916484390125588) (lf 1712265)) (node (lf 8929061901273685835922) (lf 1080949679992504348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 1008919572671742004) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676543674628493180980) (lf 1099000915631702052) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286173) (lf 1080956280485314600) (lf 9002812838871671652388) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 819747494782468136) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1135026961187029056) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846119099) (lf 127556167467056) (lf 16846119099) (lf 16846119099))) (node (node (lf 100617059377319) (lf 927848737836482614) (lf 9003001993354556440618) (lf 100617059377319)) (node (lf 614467) (lf 7822203208151649861676) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 9150593980134220103758) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 891820484734795844) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 765686706665242632) (lf 13355835527)) (node (lf 1417387) (lf 1135024764781297750) (lf 8117513251714218213436) (lf 1417387)) (node (lf 16174948559) (lf 113261375242286) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 936853735786283028) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 3359103) (lf 9002857866071852417044) (lf 1220629)) (node (lf 64325255864341) (lf 1116978477548437532) (lf 64325255864341) (lf 64325255864341)) (node (lf 2040023) (lf 136351656640566) (lf 2040023) (lf 2040023)) (node (lf 8121147495) (lf 990883183862710310) (lf 8121147495) (lf 8121147495))) (node (node (lf 990895282651873428) (lf 107213927055404) (lf 9002893903664964468772) (lf 990895282651873428)) (node (lf 35738222026805) (lf 8264961092519480180776) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 123159127523406) (lf 778327) (lf 778327)) (node (lf 16980549821) (lf 936853737799548978) (lf 16980549821) (lf 16980549821))) (node (node (lf 22542605918217) (lf 954865386523361338) (lf 990895278289027120) (lf 22542605918217)) (node (lf 125357547602052) (lf 1135001672419278892) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 122606687084582) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 1099000917779185732) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3440943) (lf 1098989367538212938) (lf 90119)) (node (lf 128104447402149) (lf 13826023502) (lf 1098993765584617520) (lf 128104447402149)) (node (lf 58829979639883) (lf 954857684640202796) (lf 58829979639883) (lf 58829979639883)) (node (lf 136904835915945) (lf 860288693024784392) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171595) (lf 3539291) (lf 9002893888271801679880) (lf 1171595)) (node (lf 1071961176664227982) (lf 756690503600504860) (lf 9002947967751213940810) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 12214255668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17248952529) (lf 860285396368900132) (lf 17248952529) (lf 17248952529))) (node (node (lf 12282159251) (lf 89620667269148) (lf 7674593222366639472676) (lf 12282159251)) (node (lf 100617327796375) (lf 8855392004271011168284) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 136351925076026) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259417144) (lf 1004413778987139114) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 303139) (lf 927848737299611694) (lf 7674674288259443916838) (lf 303139)) (node (lf 95509714830349899516968988) (lf 131952670539816) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 942181) (lf 138555109113976) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 1004418177973239864) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597587) (lf 3391803) (lf 1044957723861254236) (lf 1597587)) (node (lf 32438613270539) (lf 119859854393420) (lf 7453331383668640809016) (lf 32438613270539)) (node (lf 51132727140427) (lf 981879282807177260) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925323) (lf 1004423672310235144) (lf 1925323) (lf 1925323))) (node (node (lf 5301985295) (lf 3178857) (lf 6936723450620822208532) (lf 5301985295)) (node (lf 32439284441139) (lf 6862972507520915324956) (lf 32439284441139) (lf 32439284441139)) (node (lf 14295916741) (lf 14362001460) (lf 14295916741) (lf 14295916741)) (node (lf 16309182643) (lf 1004417077119418404) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 107213658423336) (lf 909817289648767012) (lf 6107144219)) (node (lf 66524279119913) (lf 774711499985092648) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057749) (lf 116553870311488) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615707) (lf 107758515421232) (lf 8389615707) (lf 8389615707))) (node (node (lf 1026915284316102818) (lf 116561319460916) (lf 936842186350526506) (lf 1026915284316102818)) (node (lf 1564855) (lf 8855419032465845207080) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1117012562409111628) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 945860937725395004) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11074183301) (lf 3293509) (lf 6789140484234552836104) (lf 11074183301)) (node (lf 26941055131685) (lf 963886881576763476) (lf 7674728343549600366652) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 100067235512366) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957100675244) (lf 860288693830090772) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 5570207763) (lf 3449251) (lf 7305712375291212873748) (lf 5570207763)) (node (lf 64325255864371) (lf 8855256896282189807644) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426781003847) (lf 1008923970718318644) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664576213) (lf 1004400584578973734) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164982626875818004) (lf 1134999476013858856) (lf 8560118002699601379364) (lf 10478164982626875818004)) (node (lf 103916399583387) (lf 92364077432872) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890928797) (lf 1117024657037197376) (lf 123709890928797) (lf 123709890928797)) (node (lf 14020102025499227619420) (lf 860288695843356722) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 127005875314855) (lf 981891933365026870) (lf 1098976173398310960) (lf 127005875314855)) (node (lf 1663171) (lf 9150368781461153497132) (lf 1663171) (lf 1663171)) (node (lf 1876133) (lf 9150566961834990714964) (lf 1876133) (lf 1876133)) (node (lf 3482023) (lf 1004417079266902084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7305658333200028598407) (lf 3211601) (lf 846751500763267080) (lf 7305658333200028598407)) (node (lf 1548461) (lf 1080983770423492698) (lf 9003056046445689634876) (lf 1548461)) (node (lf 50033618231379) (lf 131953073193006) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040714415) (lf 1004418175557320724) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981059645553156114) (lf 3506559) (lf 8560172037099036901396) (lf 10182981059645553156114)) (node (lf 64324987297813) (lf 116558702215196) (lf 64324987297813) (lf 64324987297813)) (node (lf 2040033) (lf 1116992771199696950) (lf 2040033) (lf 2040033)) (node (lf 16712130803) (lf 1098983323579875366) (lf 16712130803) (lf 16712130803))) (node (node (lf 778273) (lf 963864889196724268) (lf 9002947946860493013028) (lf 778273)) (node (lf 33539064504365) (lf 837761894768394280) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827031) (lf 117661971955796) (lf 1827031) (lf 1827031)) (node (lf 1056891) (lf 990896933328093234) (lf 1056891) (lf 1056891))) (node (node (lf 57727649128487) (lf 1080966176089964602) (lf 936856480001851440) (lf 57727649128487)) (node (lf 12027736550504854511682) (lf 7600878308063751618604) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 111063492976714) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 1004418178912763974) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3162419) (lf 1099000918584492112) (lf 1138821)) (node (lf 101716168319113) (lf 14631329882) (lf 7674674294856513683506) (lf 101716168319113)) (node (lf 99740291233317385855918146) (lf 1116987273641459756) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 136905372803241) (lf 882810539452432392) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476787339) (lf 3408225) (lf 9002956938666584981512) (lf 11476787339)) (node (lf 62125695688749) (lf 8264898035527627112476) (lf 9002956978249003581520) (lf 62125695688749)) (node (lf 1744981) (lf 12482723892) (lf 1744981) (lf 1744981)) (node (lf 7852679251) (lf 860290893927120932) (lf 7852679251) (lf 7852679251))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 6789167521225479897124) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 8855401011470265925660) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810525) (lf 8043735281518988918842) (lf 1810525) (lf 1810525)) (node (lf 16712130745) (lf 990885382885965866) (lf 16712130745) (lf 16712130745))) (node (node (lf 1351843) (lf 1008913530592428078) (lf 7674692302657953431590) (lf 1351843)) (node (lf 139100905906333) (lf 954855485617045544) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892581) (lf 1117005965339246668) (lf 1892581) (lf 1892581)) (node (lf 1958111) (lf 1044957721445335096) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 1099005865245966440) (lf 2483101701)) (node (lf 58827026554891) (lf 131954482479180) (lf 7748515317645549535288) (lf 58827026554891)) (node (lf 44535523139655) (lf 9150539918246993887276) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846250187) (lf 1099000913752653832) (lf 16846250187) (lf 16846250187))) (node (node (lf 1695887) (lf 3285391) (lf 6936741465019331723284) (lf 1695887)) (node (lf 92487031319405306755432466) (lf 9150368772665060474908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510330785941) (lf 16643981364) (lf 121510330785941) (lf 121510330785941)) (node (lf 68727597867093) (lf 990896932388569124) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550643867) (lf 107213658521640) (lf 1098968476816900132) (lf 12550643867)) (node (lf 16711622839) (lf 9150359772062875484200) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 131948912148544) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599027) (lf 122608834625584) (lf 16980599027) (lf 16980599027))) (node (node (lf 1368103) (lf 123158389325876) (lf 6936804527508742930474) (lf 1368103)) (node (lf 96716463925156082222497824) (lf 9298275998224501112872) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7852597349) (lf 1135030259721961548) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 990895278490615868) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 8560027915313891016712) (lf 2617319431)) (node (lf 11068316686594672508964) (lf 1008922877850550356) (lf 9002893916859104002108) (lf 11068316686594672508964)) (node (lf 62128917192783) (lf 7822257252446690033710) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 882810540257738772) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 3219847) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 29140480991253) (lf 8264979100320919928860) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650899) (lf 7822257256844736544822) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040563618513108) (lf 1004406082137194534) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020239958036) (lf 878301994438541356) (lf 7453331372673524531236) (lf 10478164998020239958036)) (node (lf 138001260109979) (lf 981877083783725096) (lf 138001260109979) (lf 138001260109979)) (node (lf 1008927827197329564) (lf 14630469708) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025498824769596) (lf 882810542271004722) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6715398561535624495238) (lf 1116999922186387510) (lf 945857082320945200) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 11543150636) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 990899682979577924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972292462395396) (lf 3162451) (lf 990866690986606600) (lf 1188972292462395396)) (node (lf 61026184060971) (lf 1117015863829921888) (lf 9002920942854914785348) (lf 61026184060971)) (node (lf 102158438002440724053245970) (lf 1008901980485681198) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856913457) (lf 1044940126843371540) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537312403) (lf 756694358065217564) (lf 9002920916466635718676) (lf 10537312403)) (node (lf 31339772796967) (lf 136349911810076) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072694859) (lf 9298167919530025418806) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880247) (lf 93464864096298) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269903) (lf 1008913530458210348) (lf 9003056033251550101540) (lf 1269903)) (node (lf 68723570860077) (lf 927833887450071080) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555735073) (lf 136353669906516) (lf 53332555735073) (lf 53332555735073)) (node (lf 1007735) (lf 1098983324385181746) (lf 1007735) (lf 1007735))) (node (node (lf 31339370061861) (lf 1597504) (lf 1098986069003108400) (lf 31339370061861)) (node (lf 127008023109831) (lf 8264961094718503436332) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 134153237332063) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 1044943978019749958) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1044950575089516626) (lf 1138823)) (node (lf 828755251310133384) (lf 16644333688) (lf 8560136024794692288562) (lf 828755251310133384)) (node (lf 129207314800843) (lf 116559775957036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117020816129425576) (lf 1004411577682149384) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624500363) (lf 3514795) (lf 6936714443421567451156) (lf 13624500363)) (node (lf 35737416605737) (lf 6715389547731715719196) (lf 9003056064037875679324) (lf 35737416605737)) (node (lf 64327135158341) (lf 1135009369000722484) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 1004410480049553444) (lf 16577896691) (lf 16577896691))) (node (node (lf 1515671) (lf 1080971123422527516) (lf 7453250307880231714852) (lf 1515671)) (node (lf 35737953558581) (lf 9150666010240467468316) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555816989) (lf 13825065024) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 1098971775352168490) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1351717) (lf 1135014320159031342) (lf 7748515307749944885286) (lf 1351717)) (node (lf 1135011022429847708) (lf 1116985074618302504) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1876131) (lf 1008922871206674508) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 882810542942093372) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630814725) (lf 3473729) (lf 6567707497755597504520) (lf 4630814725)) (node (lf 129204361732267) (lf 954876383787122766) (lf 9002920936257845018680) (lf 129204361732267)) (node (lf 131405666967755) (lf 819750793317351470) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175161517) (lf 860278798225293332) (lf 16175161517) (lf 16175161517))) (node (node (lf 13892968591) (lf 3506545) (lf 846758097833033748) (lf 13892968591)) (node (lf 837769598262853778) (lf 10469408796) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14832803989) (lf 119852807847988) (lf 14832803989) (lf 14832803989)) (node (lf 68727329169461) (lf 1044925280483532836) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12550627467) (lf 107213658619944) (lf 7305712384087305895972) (lf 12550627467)) (node (lf 33539064487979) (lf 783718699239850024) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 1080980466318344256) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846315739) (lf 115455096930352) (lf 16846315739) (lf 16846315739))) (node (node (lf 30239724199943) (lf 100066497396790) (lf 7674692304856976687146) (lf 30239724199943)) (node (lf 96718788228421268019740704) (lf 783720897457799212) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852564517) (lf 8265105228598277226574) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 1098983325056270396) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4765048839) (lf 3195211) (lf 6936723444023752441864) (lf 4765048839)) (node (lf 11611234469) (lf 981902379597906006) (lf 9002920938456868274236) (lf 11611234469)) (node (lf 1513271052884099148) (lf 954858784151830574) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16175194347) (lf 1004411578487455764) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013756563) (lf 3416479) (lf 7231970434992514236436) (lf 12013756563)) (node (lf 33538930286613) (lf 85767007764508) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101255893) (lf 1116992771199598646) (lf 15101255893) (lf 15101255893)) (node (lf 1135041812513980628) (lf 1004411579695415334) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12684861589) (lf 107213926957100) (lf 9002857874867945439268) (lf 12684861589)) (node (lf 9224227824150620029082) (lf 819747495453573160) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232471708) (lf 16912449612) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17249050869) (lf 1004411580500721714) (lf 17249050869) (lf 17249050869))) (node (node (lf 8486322024707295297670) (lf 12483584058) (lf 882808885621522480) (lf 8486322024707295297670)) (node (lf 11953940565910645915652) (lf 963864884029063212) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 105012488036360) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1044942872669577284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3342675) (lf 7674674271766769500168) (lf 1122439)) (node (lf 91277957943850287122169870) (lf 1117024662070427760) (lf 8560235113882099269700) (lf 91277957943850287122169870)) (node (lf 118211795902611) (lf 8043735274921919152174) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132323012656) (lf 1099000914557960212) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295408773) (lf 89620667072540) (lf 8560235087493820203028) (lf 14295408773)) (node (lf 30239992635415) (lf 963856087936237596) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139091) (lf 927843783054721082) (lf 138003542139091) (lf 138003542139091)) (node (lf 9150697582724241866934) (lf 860288695306485802) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1564823) (lf 1135001675037114412) (lf 828753594659766310) (lf 1564823)) (node (lf 68723839311925) (lf 1116985074618204200) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 136353804124246) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 1004406083345154104) (lf 2105595) (lf 2105595))) (node (node (lf 57728185999397) (lf 116559171977280) (lf 936859778536783920) (lf 57728185999397)) (node (lf 1035941177349128326) (lf 7822257251347178405932) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66528037642281) (lf 738665112055087112) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1004417079669555274) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 1044946171204460618) (lf 155653)) (node (lf 57728185999369) (lf 136350381572160) (lf 1098992666072973360) (lf 57728185999369)) (node (lf 58829174317131) (lf 11543248940) (lf 58829174317131) (lf 58829174317131)) (node (lf 13282196226605860028456) (lf 105012487651336) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1384585) (lf 3391835) (lf 9002857859474782650376) (lf 1384585)) (node (lf 855780147877691534) (lf 6346436651858344083484) (lf 9003002008747719229510) (lf 855780147877691534)) (node (lf 133605092909203) (lf 9298276001523035996206) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192074449) (lf 105014366699556) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237127) (lf 878304192388087836) (lf 747687701318516772) (lf 1237127)) (node (lf 101717107957927) (lf 1134992876326453276) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 12482871354) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950943288) (lf 891817740988891178) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 4362346525) (lf 11678277678) (lf 6936777503711955402790) (lf 4362346525)) (node (lf 68723570810925) (lf 117659019165736) (lf 68723570810925) (lf 68723570810925)) (node (lf 1153045214564942032) (lf 136354475212896) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2056439) (lf 1004411580903374904) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1335435) (lf 3506487) (lf 1099000918718709842) (lf 1335435)) (node (lf 1044936279962452104) (lf 116561319460940) (lf 9003056040948131495986) (lf 1044936279962452104)) (node (lf 1053962173196812426) (lf 136350985551916) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7181262891) (lf 1004418174752014344) (lf 7181262891) (lf 7181262891))) (node (node (lf 1417373) (lf 3260771) (lf 8117306064141126238228) (lf 1417373)) (node (lf 11216124826914795126824) (lf 9150359765465805717532) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 64327672045589) (lf 622644) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 909817291058266148) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165137297544) (lf 783718705078321192) (lf 846766893926055972) (lf 101165137297544)) (node (lf 66524279136297) (lf 6862963506918730334248) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398229021) (lf 16107044928) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712016057) (lf 105015977410608) (lf 16712016057) (lf 16712016057))) (node (node (lf 88255274414891845003001860) (lf 10939367476) (lf 882798990016774186) (lf 88255274414891845003001860)) (node (lf 516151) (lf 8855392010868080934952) (lf 516151) (lf 516151)) (node (lf 1990891) (lf 1008923970718318668) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 909830485197799484) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1220741) (lf 3195205) (lf 6272631650169745866760) (lf 1220741)) (node (lf 8633913990596238000266) (lf 1080977173353726030) (lf 9002956965054864048184) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 1008901980485484590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418733) (lf 122605479002132) (lf 16980418733) (lf 16980418733))) (node (node (lf 13959807112) (lf 3252619) (lf 1098959680723877908) (lf 13959807112)) (node (lf 33538930286643) (lf 1134992876326256668) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470204565) (lf 1080977167783411764) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676557187076642734132) (lf 1004396186532397094) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 51129505521685) (lf 1080971124227833896) (lf 6936804524210208047140) (lf 51129505521685)) (node (lf 94905178124558541550600218) (lf 837761893560385576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766869) (lf 1080987063388209216) (lf 139103053766869) (lf 139103053766869)) (node (lf 9298289549712696230074) (lf 134153237332016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 96218610196615) (lf 954870335600754742) (lf 846774590507466800) (lf 96218610196615)) (node (lf 680003) (lf 8043564137036567134252) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 8265105231896812109908) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 1004411581708681284) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 6936741458422261956616) (lf 11208417415)) (node (lf 12684992677) (lf 1135024766928781398) (lf 9002956967253887303740) (lf 12684992677)) (node (lf 16175079633) (lf 117659421818926) (lf 16175079633) (lf 16175079633)) (node (lf 16040943791) (lf 1004417076045676564) (lf 16040943791) (lf 16040943791))) (node (node (lf 46732801187861) (lf 3383707) (lf 7453367392674450538516) (lf 46732801187861)) (node (lf 33538661720085) (lf 1134992876326354972) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711950549) (lf 954863182198439990) (lf 16711950549) (lf 16711950549)) (node (lf 8121147479) (lf 1004423674323501094) (lf 8121147479) (lf 8121147479))) (node (node (lf 270363) (lf 927836092177694764) (lf 9002902910864219226148) (lf 270363)) (node (lf 35738222026797) (lf 9297978760649094119464) (lf 35738222026797) (lf 35738222026797)) (node (lf 778319) (lf 131955220676686) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 1004417078058942514) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 57727112241189) (lf 981886984287633466) (lf 1044938474622779440) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 819749694476828716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638257831) (lf 107764958093380) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 909835982755938374) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 1099000918181838922) (lf 155655)) (node (lf 101716168335497) (lf 14228676692) (lf 1098999263142838320) (lf 101716168335497)) (node (lf 50033081278475) (lf 981879282807078956) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803301) (lf 1004403881100640264) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1269899) (lf 3277149) (lf 8117504215927661133832) (lf 1269899)) (node (lf 8781505959233624260750) (lf 92369446043676) (lf 8117513259410799607882) (lf 8781505959233624260750)) (node (lf 8929188018558074372242) (lf 954863182198259764) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419314385) (lf 1004400584444756004) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429642899) (lf 107212853313564) (lf 8117315080136474017828) (lf 14429642899)) (node (lf 135801968418983) (lf 9298113862040845713436) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 138550948364346) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 945860936517435434) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 319523) (lf 963877534318641198) (lf 8560118003799113007142) (lf 319523)) (node (lf 103916399599773) (lf 136350717116456) (lf 103916399599773) (lf 103916399599773)) (node (lf 876647) (lf 954876376337989708) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 990896933730746424) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 1098999268176199772) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 123156241842252) (lf 7674692312553558081592) (lf 58827831877675)) (node (lf 51132458688581) (lf 1008900880974053420) (lf 51132458688581) (lf 51132458688581)) (node (lf 1925291) (lf 1044940126038065160) (lf 1925291) (lf 1925291))) (node (node (lf 1171595) (lf 3211625) (lf 7231871355800711905300) (lf 1171595)) (node (lf 32439284424723) (lf 95667980976156) (lf 32439284424723) (lf 32439284424723)) (node (lf 16443416787) (lf 14630469684) (lf 16443416787) (lf 16443416787)) (node (lf 9224480056519836713138) (lf 945860936114782244) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6107389979) (lf 819747502097350696) (lf 936838887815643172) (lf 6107389979)) (node (lf 66524816023593) (lf 7600833269868454576168) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 117653516156992) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 122608700391472) (lf 8389615675) (lf 8389615675))) (node (node (lf 8412490009117514285188) (lf 119857706909748) (lf 1044928579018031146) (lf 8412490009117514285188)) (node (lf 1564847) (lf 8855446054063609479208) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1135026961187029068) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 945859282216828988) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 6936714436824497684488) (lf 13221666949)) (node (lf 33538393350187) (lf 981901277938794580) (lf 7748515319844572790844) (lf 33538393350187)) (node (lf 1712209) (lf 7822239238048180518958) (lf 1712209) (lf 1712209)) (node (lf 138554573144236) (lf 1004403881905946644) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 5570453523) (lf 3506553) (lf 7674647256766074994708) (lf 5570453523)) (node (lf 33538661834789) (lf 837755296893321244) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 1080981565829988404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028053) (lf 860288695038050342) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 85837127663781805736280084) (lf 94568939159596) (lf 9002839860469435924516) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 927833887449972776) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 13825065036) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227619388) (lf 1004403883919212594) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 127004935774343) (lf 1008906383028650038) (lf 846777889042399280) (lf 127004935774343)) (node (lf 1728707) (lf 819749693805723692) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 9150593983432754987092) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 945863686705791044) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1122313) (lf 3244369) (lf 882780298319101960) (lf 1122313)) (node (lf 1433647) (lf 1135026965952036954) (lf 7674755369545411149892) (lf 1433647)) (node (lf 63228026216531) (lf 136351119769646) (lf 63228026216531) (lf 63228026216531)) (node (lf 8855513644349823500462) (lf 990896931314827284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 9002893894868871446548) (lf 10182981059645083369476)) (node (lf 93091568025198314593337364) (lf 119857237147676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136354475983060) (lf 8855392018564662329398) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712130791) (lf 1098969576328912934) (lf 16712130791) (lf 16712130791))) (node (node (lf 221207) (lf 981879287706239020) (lf 8117513238520078680100) (lf 221207)) (node (lf 33539064504349) (lf 8264979106917989695528) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827023) (lf 119860995244116) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 1004423675128807474) (lf 1056887) (lf 1056887))) (node (node (lf 31338833174537) (lf 1135009371618508858) (lf 945863679390810160) (lf 31338833174537)) (node (lf 12027664488512300269574) (lf 7822239236948668891180) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577781927) (lf 115461539487826) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 990900782491205702) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3195187) (lf 990907379560972370) (lf 1204357)) (node (lf 128105521160357) (lf 15033720928) (lf 9002839868166017318962) (lf 128105521160357)) (node (lf 99739700883462732043010058) (lf 1135001672419377196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1117024664621465828) (lf 882780300131205128) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624270987) (lf 3440993) (lf 9003001974662858768392) (lf 13624270987)) (node (lf 35737416622121) (lf 9150341751067296202780) (lf 9003002014245277368400) (lf 35737416622121)) (node (lf 51132995625029) (lf 954865381221548084) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 1004406082002976804) (lf 7852679219) (lf 7852679219))) (node (node (lf 12416376981) (lf 1008895937198424092) (lf 6936741473815424745508) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 8265123215508996046876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817045) (lf 8043744288718243676218) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018101) (lf 1004423674591936554) (lf 17249018101) (lf 17249018101))) (node (node (lf 1368227) (lf 1080959579020197934) (lf 8117414160427787976742) (lf 1368227)) (node (lf 103916332482716) (lf 981877083783921704) (lf 103916332482716) (lf 103916332482716)) (node (lf 1925349) (lf 1135020364117164108) (lf 1925349) (lf 1925349)) (node (lf 1958079) (lf 1098983324787834936) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 1099005860212703327) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 138549404860492) (lf 8117450199120411656248) (lf 90068884532267570048622626)) (node (lf 61028331806791) (lf 9298122878036193493036) (lf 61028331806791) (lf 61028331806791)) (node (lf 16846250155) (lf 860277698713649172) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222795) (lf 3375473) (lf 9002776801278559600660) (lf 11745222795)) (node (lf 102816619585683) (lf 9297942725255005323292) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319253) (lf 16912449588) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727597867061) (lf 990882084351082532) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698127515) (lf 11275624488) (lf 6789203550022498926628) (lf 14698127515)) (node (lf 16711622825) (lf 783718697629237288) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556749) (lf 136347495530560) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599019) (lf 111057050353712) (lf 16980599019) (lf 16980599019))) (node (node (lf 30239724216359) (lf 131952334995508) (lf 7231970447087142141994) (lf 30239724216359)) (node (lf 96718788228421268288241712) (lf 783720896652492844) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7047258181) (lf 7896161339924160348238) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 1004423675799896124) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4764803079) (lf 3293511) (lf 9002749773083725561864) (lf 4764803079)) (node (lf 1351112876781576234) (lf 1080980471888609364) (lf 7674755365147364638780) (lf 1351112876781576234)) (node (lf 62128917192781) (lf 9150422825756193669166) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211023) (lf 882786897200971796) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161191059) (lf 3244411) (lf 7674674278363839266836) (lf 14161191059)) (node (lf 64324987412517) (lf 8855274910680699322396) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650887) (lf 12214337590) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 882810541465698342) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10537361557) (lf 837764099630121004) (lf 7674692301558441803812) (lf 10537361557)) (node (lf 138001260044443) (lf 1008898681950601256) (lf 138001260044443) (lf 138001260044443)) (node (lf 9298167940976811344028) (lf 15033172044) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599029) (lf 882803389875388466) (lf 16980599029) (lf 16980599029))) (node (node (lf 8486322024707362447522) (lf 1135007172595253302) (lf 990893079265738800) (lf 8486322024707362447522)) (node (lf 11953940565911115702338) (lf 94563100688428) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 9298140915524447191126) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 990899676537126980) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3195219) (lf 1044909887320358920) (lf 1188972292462395396)) (node (lf 26941189316623) (lf 1117015865977405536) (lf 8117504248913009967172) (lf 26941189316623)) (node (lf 102158438020455122562727954) (lf 1080959575597350958) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129454063665) (lf 1044957719029415956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14295408787) (lf 774708756574732316) (lf 8117504222524730900500) (lf 14295408787)) (node (lf 31339772796951) (lf 138548935098396) (lf 31339772796951) (lf 31339772796951)) (node (lf 104576584825608357357961242) (lf 9150666024534118629430) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 122606955397162) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564827) (lf 1080958479508570156) (lf 765703199339659302) (lf 1564827)) (node (lf 68723570860061) (lf 954855485616947240) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695248) (lf 138552693194836) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1007727) (lf 1098976173398679602) (lf 1007727) (lf 1007727))) (node (node (lf 26940786647049) (lf 10939367488) (lf 936857579513495600) (lf 26940786647049)) (node (lf 118211393151111) (lf 9150404810258172526636) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129454243881) (lf 860268901815189512) (lf 62129454243881) (lf 62129454243881)) (node (lf 3326245) (lf 1098987173548294214) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1044950569250971730) (lf 1204359)) (node (lf 1044936279962468516) (lf 16644595832) (lf 9002857882564526833714) (lf 1044936279962468516)) (node (lf 120410416439435) (lf 117659287601196) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117024664621465768) (lf 909832137216704520) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1286283) (lf 3539297) (lf 7231862348601457147924) (lf 1286283)) (node (lf 62125695672361) (lf 6862963500321660567580) (lf 62125695672361) (lf 62125695672361)) (node (lf 46734814781461) (lf 524340) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 891817740586237988) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416360585) (lf 1116982328255512604) (lf 7674611236765148987428) (lf 12416360585)) (node (lf 31339772813353) (lf 9298239962830412316700) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398294605) (lf 14227767360) (lf 51133398294605) (lf 51133398294605)) (node (lf 16712114361) (lf 105015306240048) (lf 16712114361) (lf 16712114361))) (node (node (lf 29140078370853) (lf 102265520603188) (lf 9002893904764476096550) (lf 29140078370853)) (node (lf 1135011022429847708) (lf 1134999473396219944) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925351) (lf 1080980466318344268) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 882808887433527356) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122437) (lf 3506497) (lf 7231790284410349322248) (lf 1122437)) (node (lf 102816082649227) (lf 963883583041880142) (lf 7748569360841078079544) (lf 102816082649227)) (node (lf 131405666967751) (lf 837765192095268910) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980467885) (lf 1004393986301149204) (lf 16980467885) (lf 16980467885))) (node (node (lf 1171593) (lf 3539313) (lf 882786895388868628) (lf 1171593)) (node (lf 1089973376620322978) (lf 85767007666204) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16443416773) (lf 123151745384500) (lf 16443416773) (lf 16443416773)) (node (lf 112434676557187077582389332) (lf 1044957720103157796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14698111115) (lf 981877088682983464) (lf 7674647265562168016932) (lf 14698111115)) (node (lf 67624059232299) (lf 7822203205952626606120) (lf 67624059232299) (lf 67624059232299)) (node (lf 105181121517887267174711324) (lf 1117009263874179136) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846315707) (lf 122609640030256) (lf 16846315707) (lf 16846315707))) (node (node (lf 56628540203047) (lf 13087719478) (lf 8117414162626811232298) (lf 56628540203047)) (node (lf 1597507) (lf 95669054717996) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 9150548944137946316878) (lf 6778560549) (lf 6778560549)) (node (lf 1157563659344281824) (lf 1098981670956818492) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 7674593206973476683784) (lf 11208302727)) (node (lf 11611234469) (lf 1008923975214694486) (lf 7748569363040101335100) (lf 11611234469)) (node (lf 1513271053890756686) (lf 1008901980485582894) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194343) (lf 909832138022010900) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161240211) (lf 3441021) (lf 7674692292762348781588) (lf 14161240211)) (node (lf 64325524332597) (lf 927827290380304412) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761493) (lf 12214435894) (lf 1761493) (lf 1761493)) (node (lf 1135043461982748884) (lf 1004413778718703654) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 14832345237) (lf 11544059948) (lf 7748515306650433257508) (lf 14832345237)) (node (lf 9224227824150619963546) (lf 100066832859176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 116562057658446) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 909832140035276850) (lf 17249050845) (lf 17249050845))) (node (node (lf 1384489) (lf 13087752250) (lf 891816085010481200) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 981879282806980652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 105013293342740) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 1044957722250641476) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11342520455) (lf 3408215) (lf 8560117987306438590472) (lf 11342520455)) (node (lf 91277957943850287122137102) (lf 1135039058432458864) (lf 9002956971651933814852) (lf 91277957943850287122137102)) (node (lf 120410819158163) (lf 8855392014166615818286) (lf 120410819158163) (lf 120410819158163)) (node (lf 111225898279995991730552880) (lf 860278799299035172) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954848892909928580) (lf 107212853116956) (lf 9002956945263654748180) (lf 954848892909928580)) (node (lf 65424633258023) (lf 981870486714155036) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 954865381221597242) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 860290894329774122) (lf 2039929) (lf 2039929))) (node (node (lf 1826967) (lf 107214061076526) (lf 846767993437683750) (lf 1826967)) (node (lf 35738221912093) (lf 1134999473396121640) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450596896) (lf 138552827412566) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105591) (lf 882810542673657912) (lf 2105591) (lf 2105591))) (node (node (lf 57727112224777) (lf 119857706909760) (lf 990902974870536240) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 8043618180232095678508) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860044900) (lf 1004392885984198664) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 945866978798223434) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 1044957722653294666) (lf 286725)) (node (lf 101716168335525) (lf 138549404860480) (lf 990907372917112880) (lf 101716168335525)) (node (lf 43435877294091) (lf 94563100786732) (lf 43435877294091) (lf 43435877294091)) (node (lf 136905372803303) (lf 122604673695752) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1138699) (lf 3473755) (lf 7748515291257270468616) (lf 1138699)) (node (lf 1071961176664260774) (lf 756690502795198492) (lf 7748569370736682729546) (lf 1071961176664260774)) (node (lf 133605361344659) (lf 837769590141796404) (lf 133605361344659) (lf 133605361344659)) (node (lf 17248952553) (lf 90166329212964) (lf 17248952553) (lf 17248952553))) (node (node (lf 1499287) (lf 89620667170844) (lf 6789149506826970382372) (lf 1499287)) (node (lf 101717107859607) (lf 8043735265026314502172) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855771) (lf 116560715481146) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710259515448) (lf 1004411579963850794) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6509830173) (lf 13087653934) (lf 6936804525309719674918) (lf 6509830173)) (node (lf 68723570810909) (lf 119858042454056) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 138553498501216) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 1004413779926663224) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1597579) (lf 3522871) (lf 1044956072647655516) (lf 1597579)) (node (lf 1400875) (lf 117660831105100) (lf 7231970454783723536440) (lf 1400875)) (node (lf 8634058124478159274122) (lf 138550008840236) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958123) (lf 990896930509520904) (lf 1958123) (lf 1958123))) (node (node (lf 94568470102148) (lf 3309923) (lf 8560027921910960783380) (lf 94568470102148)) (node (lf 11216124835161333661736) (lf 9297933718055750565916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 64327135043605) (lf 13825065012) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 1004413778584485924) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 878297596123529256) (lf 882795691481890852) (lf 1269787)) (node (lf 35737953542185) (lf 774711499179786280) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 16643981376) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302812360888) (lf 103360468844592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88255274414894044026257412) (lf 13086851124) (lf 891806189405732906) (lf 88255274414894044026257412)) (node (lf 516143) (lf 9150539916047970631720) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 1008926169741606988) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 1004413780195098684) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1351813) (lf 3227973) (lf 738665108900970504) (lf 1351813)) (node (lf 8633913991695749628042) (lf 1135020366734786638) (lf 7305793462074738245692) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 1135002771930906670) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 138554573144292) (lf 860285395295158292) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 1204243) (lf 3375481) (lf 6936777493816350752788) (lf 1204243)) (node (lf 31339638579237) (lf 100066027552796) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 981901273039798324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 105014500917286) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 51131384569877) (lf 1116985077504344104) (lf 7231952429390097743908) (lf 51131384569877)) (node (lf 103916399648939) (lf 92363272126504) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 1117015860944044096) (lf 121510733455517) (lf 121510733455517)) (node (lf 2072701) (lf 134148203995184) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 963877534855512118) (lf 936846584397054000) (lf 127005338443943)) (node (lf 1614019) (lf 8264925065921484406828) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 9150548947436481200212) (lf 2007269) (lf 2007269)) (node (lf 3293443) (lf 909834889686761540) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 7231889363602151653384) (lf 13355901063)) (node (lf 12684992677) (lf 1008926174237950042) (lf 8560280145480326545468) (lf 12684992677)) (node (lf 131956429430990) (lf 119858445107246) (lf 131956429430990) (lf 131956429430990)) (node (lf 16040911055) (lf 945860935041040404) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182836931262867980292) (lf 3408255) (lf 7748515297854340235284) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 10469605404) (lf 64325524299813) (lf 64325524299813)) (node (lf 1843413) (lf 981884780365316150) (lf 1843413) (lf 1843413)) (node (lf 8121147447) (lf 1044940128051331110) (lf 8121147447) (lf 8121147447))) (node (node (lf 270359) (lf 927848737165393964) (lf 8117504231320823922724) (lf 270359)) (node (lf 35738222026781) (lf 837761893963087912) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 136353267253326) (lf 1843423) (lf 1843423)) (node (lf 16980353213) (lf 945860937054306354) (lf 16980353213) (lf 16980353213))) (node (node (lf 31339370061863) (lf 1008908582051905594) (lf 1098981670956531760) (lf 31339370061863)) (node (lf 1026937276495052932) (lf 100067101294636) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 122608834625599) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 1004413780866187334) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211569) (lf 1004418179583852624) (lf 77978150488493595035746308)) (node (lf 128105521160359) (lf 14362632278) (lf 1099005860212703280) (lf 128105521160359)) (node (lf 58829174300683) (lf 1008900880973955116) (lf 58829174300683) (lf 58829174300683)) (node (lf 132506789388457) (lf 860290892048072712) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1400971) (lf 3318163) (lf 8560226073697495678984) (lf 1400971)) (node (lf 26941189365801) (lf 756690504405811228) (lf 9002956974950468698186) (lf 26941189365801)) (node (lf 8929206032956583854226) (lf 1080963973643681844) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804368) (lf 860288694903832612) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 8560036937906308562980) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029609626) (lf 981886979388571706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 1004418177033715754) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 352291) (lf 981891932828155950) (lf 7305757421183091310630) (lf 352291)) (node (lf 139100906021037) (lf 138549740404776) (lf 139100906021037) (lf 139100906021037)) (node (lf 942183) (lf 981897974504865868) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 1004423675531460664) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1089541) (lf 3522875) (lf 1098999263142862940) (lf 1089541)) (node (lf 32438747488267) (lf 123158389325900) (lf 8560136028093227171896) (lf 32438747488267)) (node (lf 51132727140421) (lf 1116987273641558060) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943819) (lf 1098983321566609416) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171591) (lf 3309929) (lf 7748380189865518874644) (lf 1171591)) (node (lf 63225878470707) (lf 783712102170083356) (lf 63225878470707) (lf 63225878470707)) (node (lf 14295916693) (lf 15033172020) (lf 14295916693) (lf 14295916693)) (node (lf 2007157) (lf 945846088077295652) (lf 2007157) (lf 2007157))) (node (node (lf 10537361555) (lf 837761900606865448) (lf 990882084149395492) (lf 10537361555)) (node (lf 12416639145) (lf 8264916056523206393896) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057741) (lf 119852807848000) (lf 68725987057741) (lf 68725987057741)) (node (lf 8255135803) (lf 108864469516336) (lf 8255135803) (lf 8255135803))) (node (node (lf 1026913085091496068) (lf 119859854393396) (lf 1098971775351783466) (lf 1026913085091496068)) (node (lf 35738222010417) (lf 9150593959243499175976) (lf 35738222010417) (lf 35738222010417)) (node (lf 8929278100447367282850) (lf 1080987063388209228) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 1004418178241675324) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7674584199774221926408) (lf 13221798021)) (node (lf 33538124898341) (lf 981901280086278228) (lf 8117450201319434911804) (lf 33538124898341)) (node (lf 53331750412365) (lf 9150404811357684154414) (lf 53331750412365) (lf 53331750412365)) (node (lf 138554170441900) (lf 860290892853379092) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 10134659219) (lf 3539321) (lf 8560090972305744085012) (lf 10134659219)) (node (lf 33538661834773) (lf 102265050841116) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 1080983764853276724) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641205973) (lf 1004403883113906214) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020239958042) (lf 107213926858796) (lf 7231970443788607258660) (lf 10478164998020239958042)) (node (lf 138001394393243) (lf 954855485616848936) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053717661) (lf 14227767372) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 860290894866645042) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 100617059360903) (lf 1008913531129298998) (lf 882806686598234160) (lf 100617059360903)) (node (lf 1613893) (lf 837764092583641132) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 9150666041026793046100) (lf 16443547813) (lf 16443547813)) (node (lf 3211529) (lf 945863680263340100) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972292462395396) (lf 3293521) (lf 936823494652854280) (lf 1188972292462395396)) (node (lf 26941189349415) (lf 1080987066810892384) (lf 7748542345840383574084) (lf 26941189349415)) (node (lf 102158438020456222141603906) (lf 138550143057966) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1974385) (lf 990873288258060308) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 117660831105059) (lf 9002902902068126203924) (lf 83418980840616371454885892)) (node (lf 93091568025198314593222676) (lf 123155772080156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 9150539923744552026166) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1099000915765919782) (lf 16712130743) (lf 16712130743))) (node (node (lf 86441664369572614215221262) (lf 981891932693938220) (lf 9002956954059747770404) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 11274813480) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 123159530176596) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 1044940128856637490) (lf 1056879) (lf 1056879))) (node (node (lf 57728185999399) (lf 1135014320964337722) (lf 990899676335603760) (lf 57728185999399)) (node (lf 12027736546106338197510) (lf 7896026213243641315372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15503777959) (lf 120959097626716) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 990900776048754758) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3227955) (lf 990907373118521426) (lf 1335429)) (node (lf 128104447385737) (lf 15033983072) (lf 7231970451485188653106) (lf 128104447385737)) (node (lf 99740291179273090748661770) (lf 11543347244) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063144) (lf 1004410478170505224) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476885643) (lf 3473761) (lf 738671705970737172) (lf 11476885643)) (node (lf 62125695688745) (lf 6420241642551826022428) (lf 9003002015344788996178) (lf 62125695688745)) (node (lf 64327672045651) (lf 1008908577555300404) (lf 64327672045651) (lf 64327672045651)) (node (lf 8255332435) (lf 882810541331480612) (lf 8255332435) (lf 8255332435))) (node (node (lf 1237141) (lf 1008913529384468508) (lf 7231889378995314442276) (lf 1237141)) (node (lf 9076653868811560468630) (lf 9298140883638609985564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817037) (lf 9298167921729048674362) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283577) (lf 1044940128319766570) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 8560136018197622521894) (lf 1400995)) (node (lf 138551150198956) (lf 1008898681950797864) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990885) (lf 963886874261880908) (lf 1990885) (lf 1990885)) (node (lf 1827007) (lf 1098979471933562936) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 1099005867393450088) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 138551552344140) (lf 9002893914660080746552) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 9150593961442522431532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 738671709124853780) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3457393) (lf 801722100888240148) (lf 11745222791)) (node (lf 133603213631667) (lf 837755296490618908) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832804037) (lf 113254932774964) (lf 14832804037) (lf 14832804037)) (node (lf 66528306044981) (lf 1004423674189283364) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12550627475) (lf 13087604776) (lf 6936777502612443775012) (lf 12550627475)) (node (lf 136351858475176) (lf 783718698434543656) (lf 136351858475176) (lf 136351858475176)) (node (lf 51132995575837) (lf 138546787221568) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599003) (lf 122609103093808) (lf 16980599003) (lf 16980599003))) (node (node (lf 30239321546759) (lf 138549404860468) (lf 7305757423382114566186) (lf 30239321546759)) (node (lf 96718788228421268288241696) (lf 6715398563727063498796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258149) (lf 8043735292514105196622) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 1044940129527726140) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 747672308155727880) (lf 4764852231)) (node (lf 1351112876580225060) (lf 1117009268907638868) (lf 7748542341442337062972) (lf 1351112876580225060)) (node (lf 12396716473473078771788) (lf 11677466670) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7584210991) (lf 1004410478975811604) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 3375485) (lf 7748461254658811691028) (lf 12013723795)) (node (lf 64324987412501) (lf 9297996768450533867548) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430036119) (lf 100060658925622) (lf 14430036119) (lf 14430036119)) (node (lf 1135043461982863572) (lf 882796792805621798) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12684861595) (lf 878304193461829676) (lf 8117414159328276348964) (lf 12684861595)) (node (lf 7010609527555859234970) (lf 1080956277062271016) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 16107044940) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 1004410480989077554) (lf 16980599005) (lf 16980599005))) (node (node (lf 8486285992611741450374) (lf 1135014320695902262) (lf 1044936275599491120) (lf 8486285992611741450374)) (node (lf 11953868503918561476612) (lf 927836086473228332) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 9298167937122211463254) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 1004423676336767044) (lf 3277077) (lf 3277077)))) (node (node (node (lf 145138219294726) (lf 3277139) (lf 9002812823478508863496) (lf 145138219294726)) (node (lf 25841409253391) (lf 1135030262339436640) (lf 9002947964452679057476) (lf 25841409253391)) (node (lf 102158438020456222074355730) (lf 1116988373153185838) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132323209296) (lf 1098983322371915796) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312389) (lf 878296495806578716) (lf 9002947938064399990804) (lf 10537312389)) (node (lf 65424767508531) (lf 927827290380402716) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357895706) (lf 12482773050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 860285396771553322) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826971) (lf 1116987276527599660) (lf 6936741474914936373286) (lf 1826971)) (node (lf 35738221977645) (lf 1008898681950699560) (lf 35738221977645) (lf 35738221977645)) (node (lf 12986944728738600452128) (lf 119861129461846) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 974943) (lf 1099000916571226162) (lf 974943) (lf 974943))) (node (node (lf 57727649128485) (lf 13086851136) (lf 945864778902454320) (lf 57727649128485)) (node (lf 1035945575865442498) (lf 837764092986343468) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66527500754985) (lf 1004384089891045384) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162407) (lf 1098987168514957382) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1044957723190165586) (lf 1335431)) (node (lf 1044928033423917192) (lf 16913031292) (lf 9002893911361545863218) (lf 1044928033423917192)) (node (lf 1053962173398212802) (lf 119858310889516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621449384) (lf 909801897895477256) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1417355) (lf 3162467) (lf 7305649324896429572116) (lf 1417355)) (node (lf 62126769446957) (lf 774704902110019612) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135158293) (lf 5100798004) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 891802892548751396) (lf 16443662547) (lf 16443662547))) (node (node (lf 1220745) (lf 1134996726765027356) (lf 8560054952304818077732) (lf 1220745)) (node (lf 66524279136309) (lf 6420241649148895789096) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605909) (lf 14362001472) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018089) (lf 122607492284464) (lf 17249018089) (lf 17249018089))) (node (node (lf 88253503491431971867082756) (lf 107214866432052) (lf 8560226090190170095654) (lf 88253503491431971867082756)) (node (lf 138551150084252) (lf 7822347321140702724136) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990887) (lf 1117009263874179148) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 1004410481660166204) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10000343173) (lf 3522881) (lf 7748299118475156291592) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 981897981551394894) (lf 8117504242315940200504) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 95661807009838) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517093) (lf 860280997248581652) (lf 16980517093) (lf 16980517093))) (node (node (lf 1712271) (lf 3178869) (lf 945837291111579668) (lf 1712271)) (node (lf 1089971177395601554) (lf 954848888547082268) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14295802005) (lf 131948912148532) (lf 14295802005) (lf 14295802005)) (node (lf 112434676557187077582389300) (lf 1098983323445657636) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14698373275) (lf 1008898686447255592) (lf 8117369123332002562084) (lf 14698373275)) (node (lf 32439015923739) (lf 8264925063722461151272) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890978005) (lf 981902372551442496) (lf 123709890978005) (lf 123709890978005)) (node (lf 16846250203) (lf 120952655151152) (lf 16846250203) (lf 16846250203))) (node (node (lf 88859811120685952419553314) (lf 100066497495094) (lf 8560136020396645777450) (lf 88859811120685952419553314)) (node (lf 565315) (lf 783720898263105580) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 9298122896727891165262) (lf 1908965) (lf 1908965)) (node (lf 3162371) (lf 1099000917242314812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 8117315064743311228936) (lf 13355786375)) (node (lf 12684992683) (lf 1008923977362178134) (lf 8117504244514963456060) (lf 12684992683)) (node (lf 132506252353743) (lf 1080959575597252654) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194319) (lf 909808494965243924) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161436819) (lf 3506557) (lf 8117414150532183326740) (lf 14161436819)) (node (lf 31339638464533) (lf 954848888547180572) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711950551) (lf 116560447045686) (lf 16711950551) (lf 16711950551)) (node (lf 2023543) (lf 945860936248999974) (lf 2023543) (lf 2023543))) (node (node (lf 121508719730837) (lf 13087637548) (lf 8117450188125295378468) (lf 121508719730837)) (node (lf 9224227823600260169882) (lf 819747496258879528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 117661569302606) (lf 794719) (lf 794719)) (node (lf 17249050813) (lf 909824987639660594) (lf 17249050813) (lf 17249050813))) (node (node (lf 26940786663461) (lf 102265520750650) (lf 909830483788398640) (lf 26940786663461)) (node (lf 125358554259650) (lf 1008900880973856812) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040927463) (lf 122606552866852) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 1098986074036666436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3424599) (lf 7231970428395444469768) (lf 1122437)) (node (lf 96218744414351) (lf 1135039060579942512) (lf 9003002007648207601732) (lf 96218744414351)) (node (lf 133604958691475) (lf 9150566940944269787182) (lf 133604958691475) (lf 133604958691475)) (node (lf 13577380161131920359472) (lf 1004393987374891044) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1237015) (lf 819744752848519196) (lf 9003001981259928535060) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1008892084881031196) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733373595) (lf 981886979388473402) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 1004406082405629994) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1564815) (lf 878304193596047406) (lf 936839987327270950) (lf 1564815)) (node (lf 68723839311917) (lf 11274911784) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305041) (lf 123159932829786) (lf 15101305041) (lf 15101305041)) (node (lf 2105583) (lf 882806688410271800) (lf 2105583) (lf 2105583))) (node (node (lf 31339370061833) (lf 123156241842240) (lf 1098989367538040880) (lf 31339370061833)) (node (lf 8486466157489704943750) (lf 8264979109117012951084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 860278797419986952) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244331) (lf 1004418179181199434) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p32827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64c0d7530d83324c32977c3ab25dd0f8e02483e2898b013426253c98cc21a3a9e3c0c500c2075a144c1d303b217a414453c580720f6a9e1c0ef278342441ed53bf819646729dec8251103226c44048239196208a9ddc6c127730f6c42588c2a16303248ce50ada15a42c29dbc7d911854ed631c863f0b5d4ece3cc828303050ffe03485ef07fd4ec605b80b500590f6e1df83daa75f168401081d6a7570eac37781070625466e2af87af0af142be1b393aa891b0f3424650ada15a42bc253919aa15b127c24d90aca75b0df49d5c52d27154ea61d680b125c149e624f9278a4f7129c24f927aa74f04f49d2c0ad030521f63d38563273e11ac441888511ca236c448887d0af2059c26653a38b7e186a9d0c7a70a5a4e4c0c3889d029a1f8e42087e2a71706249c5539f825a1cbc23584f4a2bf1ce41ac50a5a14a457484e849922bd15f62af857c87cb010c1f2539d8ad6159c276539b8bca186a9ccc65d0cb616ba9cbc3ab020e0c3a9cac8951193232c46453938abe061c29685788c2f179430b51a1a1fe49fc24e9296a33b0efc01c80ed21220f6a246c6ab091942c685891a1093a46729c8ce7b204a12747f1538fa1c6499424e9252a41747cc862849d2415123606f848ca71b1ecc989937b0b5d4e2e2af87af0af24c7c1dc5389808e4e1e13481ac86b70ea41ad538582e204929c1c17d02490f9e02783e6a7034dec9bfc05d03b14df62b4856b09114dee2f685e90f314de611c8358856306441585377879a035424653758e720d6a852d375214612548525375894612748b653138f664c4a9b9c3cd09194dc62ec80550c064dbe03a936d915e1f4e44787d2a40b041c18a51ff8792178c1fd51f9a3f247fc2199204a6d706542f281d486bb0ea41ae536987521ce41ae53678c6e026c12253658f3a1ad43a7428b875a0a2a9b1c5b50c054d8614386698cd219942d743d7877e0f5a9afc5b507b54d761d4869d0d420d629adc19304ca06c2425c88f109506be2e8804f035d4d662e786d4a6af032c01b82eb093e4b9c9aad2e501d91f6644787d8a6a7011c0d441b1808e06c29a8c5c70ec61b529a7c765212b12e436b5091909a1f6e41987daa113424484a849b21114d362ca85970e892ffe2f78bfea69703940a644478ace11840598446a6931e8c1db47fd8ffa1faa9a3c7330f621e629a2c3c90ada15ac1ff4237811208da409c8d110254d0e0c9804b035d4d062d786c70c8d4cfe06f849086030e9418047cf8f9e211299ec5c503594c6e1d0931aa67700d41ec5339805a4ae415c8312a66f171499ac25b2667011c0d6533181221082997c56b0ca200b40978182a65b20d4403c8e5100d052e2af857b02964cae44987df91b61f7a42cc85910bd1cce39a87330b5d4ca605880c4835b064c0d641d7832a075a993c09108452ffe0ca8bfea59715b405d92caa64b024421253238b7e18ac32553218abe062498d857b263f20f444cc89b11314c761d28321263706241dd5319808a4b4401653178e5e04b41a1531587521d04989c65b0f314c462b483a90e861e62987c6cd0ed14c3635580df057d4c2e34d85af0dda1b62984c2d7094e032407753078b6e0692982c5dd00b60fc2981c1e32603068c97fc07325fb1fb43e7c8d30f9d4bee02a8074a5f31ce43cc52f783fa068a97ac7c110854bce0fb824b03454bc60c582e7049e069a977c6f902260c4a976c5b90072129c1ee52eb8d0e1a043cc52e9893e032c07752e78b760bac0d347e5830e05bc2bc87e511ca2242972c7f10faf22cc3eb52e38e8e18f435f86910b5d4b86330828aa5bf1c2c41088e5118d06ae2e281aaa5bb1c4496dc71f0f314b66048862b084615b4224877f0f0e1a043b48646a5ab0f2c96a52d7822a060a96ac6370136108a969c74106b14b4606880cf03054b3e0c985cb03614b3640988d1117d4b2e3358446a5930eb414452c78ada19ac22552b183324ac2962c56d088d215644788548cfb1de433e88e310b3239445a484f91a221623e0c7c1109d001e00380010bb60702262c3c709891ff646887fc915b214442d48778212060a3e2c7c510ed002600480010bb20fba3e1c7c3115920663e2881890a31f0c4284815878e12fc1f047f98ff2234c40a44c58b9a13121f1c3c70b860f8a262c4c507c90a161d68284a58712fc960c3c707c91fde46887f6a57f0f1c1f147ff918a1ffa95ec19303614aee06a84af01f9194608681110059193632885950c994ae6087810b00594ade082810300594ad639b81350a1933fe2df868e97ff01a40ec43b987420ee23e5c8970f9622dc33d46dd81a60afa040c07d010200b236bc6dd0b2e1b5a5fec19504fe08fa1b5c36b06ee0d8c5fe8bff0a2a2fea1b5d2b519fe0dac6068515181d33fe680851519fd4ad660592b386d633f2958c0d30d420afa957c131026a10928a6c133026245320d1c18b03454a960ca859f056e076a90ad135242a4a948ad82c7243944d689a82dd058a0b648a152ad8f061dec099835aa54b0b2c170913693ef4a944fb52aba24a0b548e252a9879a0f2c1e3925324b64994934842d09e228aa90ad13525514536069802d0b560b0289ad14d05a20b9c89a514da29a0b3490a52a9a28a484416a9230a54f11542288d62a54b262414c8a32a5471e0c3c092a180c201940c1529f808a03f294ec189076d) (ReplayFast.packedGroup 6 0x4bc098802c8f971eac3e5857aa89f04dc0c14861910a218245ac8b50cf551360999368a8971cb41b48750a8931bc43cc54478806511632c8436a8871cf41ad86a58d4a1e62a20c65904f550fe02592bca87b180ca1dc7c30fd95036099940ca87304a41b3814ea86f0e043d183b8a81b08e4a06878706b950d63dd8584a86718b4120542b8cc202c4347942b018950c60c487af0af921de2b58876a6c31e8c9b0542f918220daa16c0f701e600b2a15c21125c150a6142828b0cca0912a13c129284b053c3ef88930aed508e0d294218fea2132a0fc17902495076397840309ed506e0558438a8331d0c28854178c8216baa0ac0a3013e00b2a09c6e90202133aa08c1070625503e05780c4a817195c14c940aa81b08e4964540ba7ee502645e867aa80f1d44470c7e311c1501602e81d6a71b1e84297938d0af5500e0b28344a6c30ee49b08836a80317940eb53ff8b920f7a9fec54d0b094f4e32f80b30d1e33fc9e98448a7f704d428748bb8bde0ff23b7c72b09ed19fe45d867a8cf319fc3b78678a7f3061c2bd53f7830a20ea9fad3ef27e720f49f8c8990af920ee3d683b884a706243d783b9106e2004129480381624b2212cc3b904b2200c41d53ef8f5e0ee29f6c041270d4fae995814ea7d302c49ec53e78f5e0ee49f2d31f0af54f8e01e93e18122029a9efc7370a1d22f641f88bca6af01049ab48bb917615f29eec72d0ea122ee44c88baa7b702c411c93d98cc24b229ebc66b25914f5632c827ca7a7178c30d53d184ca4d4a9e7c5c307bd4ece3e2884889eb1cac27a53a7912a21fc266539f918223529c6c75127032304449537983e244c29b0c8c10ea14d7e41e889923354d5e2e293868f8f1f1c3f3534982de22a29a0c65f08914cee2dc93baa67301040d45321a24e16e4899531d893642f2989c82906854c3e06f86ab05814c264608752a5b316fc96c52e38c8a4b8a983c19527194c0e1d693b2a5e70eac99c52f18b8e4d023f2c55f0fc90a260ca828890fb1b9443e520587564812973c3ad26c14a760ca93808297061c0a5514d80664c0a2bcc7a70af123b61d0932091d706648a648e98ad24e9a473c561273d239601a935e8e6b1cd498948e3875a4de246dc3a1269123660c5935691a70efc99d42378c4a08da468c03725cd232e2dd92f0918b062c98348b98f5e4c7244dc0392611223e3d8930e911316dc979419f8316067a1ddc3a1077509ee1d3827a846b063c11a4419878610622bdc55f0af50fae1e083ea87e30f041f84303874a0c0a0dfc18d037d07060c681c084fb0e9c13e44178786105a17fc3a505fd06960c581a48343062c0d041a78316069a159c191056521061d0929c876f0e841db43b587420ed21d9c3a107650f661df83d887ab0efc1ea43dd877e0f72239c3c508e50fb61e083ec87df0f041f7446f878a11ba23bc3c508ed11c61e2847089ef158427b44378aca10da3e4c8410f9120fe420883e905f210441748279082209a402c841100905be44d816e8fc3226c3f0486591362192419c89b1111003e419800e8feb20cc3fa47d590661f5240ec83310391f1e44787c690df223c4374879911e21e245bc8b9116d218e45c8862900722e4401481f9196207a43fc8cb10fd230646d88d8910b236c442482b91b620aa400c8db1001229647288a491072394441485f91ca217a414c8e5105120864728820916722cc460488d91662232418c8b310611cc6462873090db2314436485d918a2172408c8c5102121ae469886a901f234c407489f91a2227a3dfc8d10f7d21ce46888728ef323b43bc48d591ce1de2454c8eb0ef1229e4748778914b238c3bc473191aa1cc22c8c8a50b21228e4518590914322842c8489f913e16423f4c8a90b211f9e453859082df1f9c0b747c98fd205ba007c7c9001d1f1e3e3800e8f7f1efc007434387460d0a1a2c3a3068913d62b084f4899b158c26644cf8ac6133a21cc565087110561e1841488270f0c2094475878a11d29e6c55f0af115d62af85748aef157c2bb519b8312466a8afc3a922bd0f961e383e4a6ff06549bf43e7878e0f9a9bac3a926e906c60c981b0a6a7064c9a9531b8f5e4c6a998c3cb26614cfe355933ea64b0f2c99252ed877e4bb298bc3a3262d06ae0c981aaa64f0f2c993530587824c12970c3ad25c14b4e02492bea587170c96152b587524b4a5fec549256920560268814850f0eb4143428d875a0a320d4c1930351112e2b6844a847f065c11f4243832e090a120c197048114262b4850887c30f1c1f043df878e0f7a213c3cb084d10861e58420883f0f2c20f46dd83321b72222c56d0889110e2b68442889315b4224431187560c4218ac3ab06290c5e1d5831689130f34244435f87520d7a1acc3a906b10d5e1d4835683b306540ec41d5832a07520edc19503b509160cb82448127024c5fe42bb83320aea15fc199057d12461e6849089170f3424541d3832a074a1fec3c907f913662b584d8861f0eac187431387560c4a161c19905850af60cc82bc858306641604247832e091a1fdc3c907f50fde1e483f687f30f241fc44238796108a212c3cb0849123e1e6848e8a2315a4288450d8ad21432285c5690a15143e2b4850ea55f0f2c95745858ace16121ffc3c907fd4eae19993aaa797172c9c4537d879a4df29b3c19726cd4d0e2e79342835f)) (q (ReplayFast.packedGroup 6 0x2312a8dc5c925a554663128416aa2f005496055158f7e1fac0d253f1a7e22092a89c4f115f950f62db943d118953ee06482d329f554463e68072aa1f0eac1d6950d8bde01a40ed550b806e0b7ca7d55098b3a006c0ed55078c564c92a82c4932581540e3a3855aa9e751640d354e78bb20faaa72c4f92649537e268943380be0ff2961c5cd07bd3bae34884749dcf050c3a3839a9dbf12dc1f04ed587520eac06f86ab05853b262e194e69d8f013496145d1809e17449604e7d87520eb4a194aab852a2aaa71dc17b024937fe35082bc899f133c73e8c9b8b9609a40d84b5186ce326a267d4df1d92133c1698e3b058e5392267c4cf29e63b9c10c8dff00663b7c76a85c3024238ec5a88ec70fe61f640768ed189260f7a763cee729e61c9476f8ed5099e08646ff80331d8e07740d2819f0b7609447758ed1097a54063b186d69dbf53cc2678ee7043237fc01981dd0b7a06943f987d90e4a048471d8b5101da127424984a71dbe3bac34f94fd8b821b62773d4f3099e077477394fd1daa00ec46287f30fa6133c0ee812300f237faa7fc15d253d2b163b086d695731a7c3b086da956f2ae455b8369158953f6267819b043e010e02185c9257d53ee07692e511890fc62ec805507e10f962e683e4a9f300dca6d54f3899e05eca7994f7810a0492a7ac5d926c553ce267819b023e086aa78c4d126ed53a662082991961538e2e684bd07c9537e26781dd07520eac15e82bb261a520c35080c71dbe38ec775849f05d600dc2dd94dba6aa0692766c8b30fe1133e7668e7d29d20eac2678c8916860eb4a6f4ecd899e0eac1d694e329e23b240d78ed5099e3bac7668e3b16a200e425394db0d2a0ac440d87d901d953c61d483ab057a0aeca76c597002a4e1aa6dd4db05ae3b22766ceeb07520eaca41804b29da3b249c382cb0b8a3b34a77d4eb066d538ea718c891686537ea6f8c3aa9cf010c95f53bd8ec60e5a5a8c3a90756031c06482bb1d91133ea79831929e239f4a7786fd29ce0484392812309c638ec7738dff006e16dc0fe937116a21ba408094b5277a133aa79cecd29e239f4a7981f31d8d53cea738b48a74f128c24e93a7233553c6a77817b29e24d0c2e7938700821c7409254f1835e3b54a7794e71dd653b471d84a709d232a2a77d4e7075632cc19b8ecd06460c945a354ed9dd60eac02593870b8a3b9ca758cb3066e1c0476654eb8f061e440908726a9d3536c76483ab29d1539ea6d8ec90756539c73e94e9858e0b5476694e11dd5539ea6d8ec929c63bac16b82cb1c7653960908ecca9c7536c76483ab268638ec1648ecd29c31c7419b54df852a3b1aa6ec0410b9e4e1aa6dc3a907560af415d94830b2e1a8400a8e3b270e3bac1758e7ca9b30eac1d694d780ba074a9a0c463268153561bd88daa9a70e8c39688a4a9a350840d154cf832e06541434485890a1362a66c46b0806147494646a58d521a92a65c037033d53262e692d2a98f1eec232858484774b24145823b298b071c2d7544581565112a61c03303f216ec17092fd80ea4bf40d254c180a600d403a87cf07ad52fe09f87430a1952063d09480a97b02b4057802c826304c409794bb80fe01ec01654b9871e4da2a5bc6f7062d4a2628b8403089e4a22a5ac6e902020c0aa59c533029d20b6411882ca96314eca0354af90562352a56c7f50fd152ae0fc9130a95314cca0354a78b7a0f6aa03c375280d5296a5294a7229607d48eb54a7840607f489154a5a0d241f40fb904aa633023c0cb9318a947011c11253eba7d64f32a50c11309b1527e372870681b3037406c8182962f14bc2988517162d2c3629785310a522c32a4ec0110036029aa4bc3a90266060aa3cc5430b094fbe099835c9acf1dec39e874119fe16ba685c66b0176112263bc10128f130be11483650e5e04b49f78345105620da400c08f1435095612a844d27fa200250dc62d048520066c294971b11095622687b304aa15b432f80b30d1e031422492c50c72182404e807d07920ff49928bfd0906286c04042558f661134a1580a527fa18e4a4d944d1a1630bc63b8d47186e320c6e18365052208a405594411012200412a4c77889e359a617cdb11b2631dc69a8c2f03121964055822906ca0a449f7827ba65a09eaa4dc08f048551361c8944ca93306249f7549788aa3562a4ac13326e922d635086d88c3f229445a461d8c3a164c30f54538266514aa49c0b7039e0a2aa48c0f501f600b2a47c5c70da9523607c8162a8fb19aca3e548b8c6a0912a44c72b0ea1521e085830ea90b218c44b531785564c5a413c101104d520e06982baa9034f349c0874e904f158c1d186e905560c044138778a8ff0f341e5850aa8fb02ec145547b8d424d42a3cc6e9060151de35d80e521fd1f263e48866a8eb04e40c154738ef61dfc287947182e64b12470c8e1029d501e094872d280e053aa37c1730a1d51ae0e18287050a1e34a35546d83860a2ca35c17906294f5e05d93d6a8d31f0c42252f3a5e6086aa21c3a92885519e9c093cca8cb05cc062546380860f82a30c37d28b94f9e0c493e6a5e7031411280af0c12076c2d786f325e54b3e131835ca11f0104967505da11e413c0f2905ca8bf2214449545d8772516e0a787e110795166a1083daa7fb1ed49fe545782121362a2ac1cf056a00b2a29c23926d14cbe050932ea8a3) (ReplayFast.packedGroup 6 0xcc17081a50fe61f4c028806e9c4f0eac1d685e503b601449b581dd0422082c7fa94eb09423acca618e26a9d716e47f694eaaa130b840d254eb8b7237e417093a7807654da819c84b07b53fd61d583ad0bca076c00e801102ba12ec07e4ff38dfa18527f6c0352a9d3bee1d583ad0bca076c028936b03ba083c108820b1d1e3c847be8e0b0b7a00ec77d93009fb31a2430a4efb8492092c1208efa9f070eac1d6936b041e084471d42f599360bd242ac4ad26e51f9e42a87e69eb3076c00892bc9e9716743274f2f802206b2120c3a907560eb41209509047d0bd6a8d82f51d3b3a742db85b51d2d3a767ec85bd1d710bd6a8d82f5099d38b62ce86469c3b171c36985a50c8d3866337860099df0c846774c8b8c564c9a17bc5c70ec21b4a17acf4b2a1e0eaca9a8e191d2e3ae474e8e8b1c3a38b437e8f2f1d1e13ac27184e9193a322c6528ca9195632bc17a832105ee0f4c9d393711c6a047c6fc4f2f8e3a38b67a585c71d2e54d474583a907560eb47168e3509821b6436b859f0b4a1d8c0ed8e930036552c1238e809c5b03248ce8493093a1b6434f8eac9c3b3ae4a9a8e8b1d7e38b465987011d1e048470e4e2daa6a3a2c75f94eb1c3b538471a4e199e96543c3c187911c3a38b47f98fc11fea0efc01d8f2f0e4e550470c81fd034a1fcc42588e5094e048472c4f2faa1e54d47ac8cb30e023e0c09094e11cb138b61d583ad1e5e3fb4819952b2a7207740e994d9066e014471694c31f2154e601d81a50fe61f4c4259538aa7f0324076553987b6129c739811f25f638b2a95cfed2a6a3dbc01d87830f221c9caa08e2d00aa54ac0ee92fcaa5740cca778e7329c3129c8584fed9fda5504a7086fd2a5e07f4a95552f807654e40d2552b875613ac27184e9024232746458caf195632a46fa86e902024e9aa70c03b07560cdc0ee81a50fe61f4c42583db25f638bc25395549fdb176401d87830f221c9c6598fed29c253a602a955aa9c338bc3808e0a9fdb00eca6c81dd034a1fcc3f6884b0f860f6c300866f1fda3e54253811f1c953fb665983ad0e023d147d0d4e919393cbe3c187911fb23f7caa88e132a823df478bc7271e0b1c046594e1d9e96543c1d583ad1e2e00dc70e8fc11fb255442ec8e1329b20174aa081dd1e52076c7be81a50b3a167c3f887ed10621f0c78287470ec61d847cd94e11fa53c162e3953e9c3b3c5c01b86af1e96543c1df952f1c3a3fcc797806d03fa06943f9884b11ca3edc24984a31e0a3fb4aac95569e5f00dc2e3950f07560eb470c952b29b20174aa081dd1e5e076c7c181a50b3a167c3f887ed10621f0c7d0953f8c8e1b5433786fd0bfd3e863a387630ec23e847f694e1828e0ebc128838a9c3b1abca9783ab2a7e557470e81dd03f65364a708e0aaabb00dc2e383ab075a38b4a6c805d03ba076c0d2859f0fe6212c1ed849309461b6c3b09026aa7f032402a955d2a7e3e448ce84a3204e556638e8761212954fe01b955e9e2f3d2ca9f803b1e2e556402a955d1ce604847c8955f83f24bf2aaec0550076556e0fe92fcaab301b4357952f00760efc7a5950f1fe639640fe81a50fe6212c47284931f6e3c1409095578b8e543c1d583ad2a963e843b186db044a167c0ea554b87520cec6494fb784c639f278bc6af2a7e54bc2e3950f07523c5caab8e591c325504aa58f2f1f061d8c7d08251075e32445e8833b04c63c1278bc5c7075239cc71695412a963d0c7c887631f6e09441d78c9117a20cec1318f16aaaf54fc70e81dd03f653647059555824237d270ed52b00760efc2e3818b0f1605d41d583ad034a1fac3f987ed0f82212c3e183db07b253d424986fd0dae1b643b0859f0d22169434f81db113e1434028801b00ba0fbc21284051c3954fea9a950f07523f047ec8f531ca654fc3b18f9b2aa2384caa08f291efa09441d78c9117a20cecaa9c2631e0155460fe954d8066015497e553f9fb2543c7e085c72a96384c019953eaa970eac1d6805d03b6167caa1c4c10db554fe2ec85c703fa06943f687c30c02180c33786fd0c8e54f62d286d49e970ea4a9a8f4b1d2e3d4ca9e82cd05a63f7c7cd953f1ca53d2ea9a950f1e963a7474595431d1e55046fc803500aa552c75f82d705a238d474994ef03ba55343b38eb30942553ea8f83daaa9b0ea47bc554b9e9654d474595431d1e0ea40908e35059e552674995478ec65512aa1c3a905960b241628ebf1c6a3a4ca9fc7631ef3056c1cc4f4b87523d2ca9782cd05a60b1ca9f95431ef255161358396aa871d8c7bccf790242393aaa0c20d29b154fe73b81211f2954bea9a950f1ee654bc7b7953f03ba07f4a6c8e08aa7f550401d953f034555061d482491cfa3bdc12793bd1e9d54fe2e387f30fda212c3e183db29ea124c37e86d90dae1a7c3b08f67092a3daa7a5c03b2a6a543c35782d505d60b847a58f591ede391ca7781dd1e3a54fc3f987ed10961f0c1ed86b929e954fe0d18889049239f477b54ef875653baa9ece972a770b547a955398fda1f0ca7a5537a8b20692a9ac3a907560eb4a99c2bd0576167c00e81daaa5f0ea41d5952eaa630ea41d58fdf1bfe3d4aa97cf591bfe3fd2a96c0fd07261b6aa95d50f07560eb42e985d903b6017470c5529aa3e0f62a93c0352a41549602a951eaa47547c472552180aa4bfaa8fc84d0faa01d2a8ec03305aa))) (q (q (ReplayFast.packedGroup 6 0x30c61d487d91862551c75f4c318752226c135814307290e6e2dc803907521b0c3a3839b02864f0a5e2c7db01d9133e2678ead09260ea45e28eb302c20e643b28ebf094e38d406a929e899f12740908e3485970ea426782cb186230fc756849d1ef238d261fcc3105960ea45e2839902c23aca618cc311d150b2e74582cb18633a4c162824105e60eac64483af1d090b2e7458c311d5a090417983a907560eb45e28eb30eca058475f83950596097c61d88d91d012f162518e35008a2f12618c49b092a3afc3b28eb2978b056c95d44cf9d16090417984cf0b723afc5e282c9186238d25e2cfb71d020ea45e2833b2a912f161d483ab190d133e74584cf1c6a2f14618c24105e60ea41d583ad058a0b2c7498ebf02b60e641ca825f1d023a141378c49189a0ca43668c4e978b38d45e28005001a090408f8df903da553a5e2ce3504820bcc61f8c471862090417986950562206c4098879109622fc1ee8bc5085e10a423a8eb31d463ab427c9506988f047c1534c3f84820bcc7548319048206cc1d580c31d0a086c0f38b4298633afc26083ab19192f1627786c30e8e148c759815d09761562554c1bf0b1e0ac2267ce851d160b2412082f307560eb47db8e8104de30ea118c23119363b541d483ab075a0aeca4182bd0046169435082471d02133caa28ead1d2e38d424e83a90f2e0eb4135839502c22ff475984c72a0e3a8c2788d1318f608a461844cf875216941d682471d023afc7568e971c6a12741208e9305d2133c46cc26f1d09133e1d483ad188630f461f84c706d20d9c623854f155108c615482310b7a16eca98438b828603c2118c8d9007608c476a8241075237fc18c81e1099e399caa88e770716126c34981a50fe61fc4721884b11660f7436187471c462f14135839a978b09043c58175075a02940b08e7d0a1a39b471f852304de092c5e24e23863205ec72783af29ee2d1a267c2411bfe078446c803b1f8e3b541d483ab05be06943f987f10fb21f4c459806f099e388c24e952a9c47090401d81e105be54da267ced5094e3e242678e229f13129c76a95350d221b0437e8f89099e406aa9ac3a907560af27c4c0c3094e0ea43ca878307560214076861d018e33fc161859f0c3537fe46c82312a8200ec76a82412aae37fc7c482eb034a1fcc3e9953500de388a7c4d5511daa09048108e2f093a55526ffd55700763b541d483ab02463e24a9a8dff1f2954d617595350349555e7259557024637d2aabced51cce554473b849b048255560298fec9fb316fc7ec555187520eac6ff55418482078c0ef8e0502463c8246cc23111b2394aa9cc1df1e5154d624f80cb26a901be029806e91b33ca41548ed51f9a54d412488d9055254c2a9ace7d1e02092c46c953084630ea41d59482837b06f4118889eaa4706940ef81e11e413f1e1d483ab29063f1aa61c7010d813f1e7e38ed507520eaca618e672a46126ca9c552380760efc12081e52a6a37d40299522aa6b0ea41d595352a7337fc73b55359daa399c349950f02460e2aa87c03b0482079446287f111661b0438081231c95530e7e3803b077e09040f28ed507520eaca8788c50fe61fc43ec884b1166530c25388e5099e388c09180ed1f12031c38082c30d221b02a61c03b0482079446287f31096530ca9a83a907560eb404782470b4a0af2a9aced51e1a12741ed54c3807609040f288c51daa0ea41d594c32a5737fc81054c38482176c1d483ab0196127415e86910d42530aa87cfc7007609042ed8ed507520eac1d682eb05760af406380230d22169435082471e32408424e94c311123d12a61c3bf048206343f58873113e11d431284ef2a0e40227e3c2a907520eac7e394832a620bac7294fc79daa3f341e282410bb60794154818d07520eac1d682bb29060af4a9880c70046394c34885a5006e127c12388c51e021fac439889f08ea189427795071f8d4db67808fc184de3ca27c1c5d91c4d3bee039936d0c01389e33a8600985f0a4461748ad8bb2180220bc8ad082d384e702824b1c05133e06580ec87170b841758e4a85eb0694a1083d88483133c1d583ad2a360bd49b5820b04223bec7138f831c260904153c03b006a37e2120c3ab075a17940ed801d00224dac105838b1d0a3afc7e08e93075e0eac1d6936b041608442f281db002200747e08e9325623a2c6fc805103ba0ea403987d110220a9c67c833b1d02098c12042a787560eb49b5817f042203142e0820b1d0a17940ed801b00220774a8780a704920a9c33794c2aa1f05740528eb3085a3a8ca75c68926450e2e1d583ad0bca076c00e801107160b6416395351e9e3dcc7e0c15b098203f21c5c5bd07560eb42f281db00a24dac0ee8211034a1fcc3e9838b00ea38121c5c5bd07560eb49b581dd034a17940ed801b00220e2c12482510496090477e883182b6029a1c5c7f30fa60eac1d685e503b601449b581dd00ea1fc441883ab075a17940ed801d00224dac1088e2f1f82383c1d784c10e3203f436b81430e8e0e2a7e0c7f310960f6c249815b01f9384e7c18e271df60eac1d6936b03ba0844105950f1f823a5c7098f291fbe00cc9588f53058e53aca90819ea9d7092412582411e01530e38c86149c4f0eac1d6936b041e08447138e3a9feb1f3c1ed4e279df60eac1d685e503b64dac0ee82110416389c74b85bb1c26) (ReplayFast.packedGroup 6 0x1fe62a881350ab51f1e09a85108b1b003403a458b8bb201541f74589860a0762267c305057d0e2e5e2887a855f1be4a5042ad8076069a117c0cd059a0acc55c81a6837b070415288110ff506e602280fd033f008c05340e7859608c4073819f037208bc15781bd059a0b4c72741bd855e16f401d8493055a393c63d80c90fd61fcc43987d9109603bc1ee8493095a12e47d581bd1f610ab615785bd0076124c62487f30fb254fc12083a9075a0ab2157c5bd0076391c7a782e518921fcc3ec84cf028e162a117c5bd00760abc1178f4f18921fcc3ec8f4f1c8e124c07680f11c8e032c7b381470b1108be2de803b092608bc7dd9459189108be12083a9075a08bc72782ad9f6e38fc19d88d9187908be2de803b019208bc9aa8c7a845f032434a85bd007631243f587f30fe2204c3ec88b30566226c1ba86c28373067c07382cb046206e461f8493055e0ab43f987d900760ea4135822f07160e522c5c4b91ed5133e24980ef019612b47b342ad8b7a00eca918240837b149440e41b98596067c2de803b01ce124c118824104d608d4157822f099e06f47b581b91ede048c70481e3034a1fcc42583dd085e10b47b194eb1eb906f61358235037616f401d8241075a06f478c8f45049609bc5da422b876e0e6c38341bd819209ac0dd82410d2a06f411581e3034e048c709422f855e09ac0dd85bd0076391c71f8e770d2a08bc739858b055a069a2c5c7f30fe2212c45983dd0d86313c3a3864d1cba1a242148e628b1312a47b542af989a391c1758f72833f039c24982cb04623d4c729819f01920b4c120826b046a3f7c34a9539037908d61d493bc833f3d4c1208e53033e032416980371f360abc62485890b163edc780824f0676532c15981b5102e1ffc11a42af9ea6394c06482d3006e124c9aa419f848254e406482d3006e2f0c7ef82af1f361634643819e8b1b032424987eb0fe6204c3ec82b101de1a640a38fcd09623f4a157c03705a6032412087c70ff1039e165823104820abc0738f531ca606ec01b82d301923c042c68aa91f821fe25e1c5bb0d2a06941588ab990261faa554d53904811fe655487eb034a162c2c382b10ff206fa554c7f710262aa22c6c2cb0b1a08c47a9824105e63df455c8fdf0e3a540255cc4a51fa6133e0b084ce8f8f06ec9b6458d8b1a08c47a982d3075a310a2c6c1bb1e023f0412041bd806e16ec11581a481cf0abc165823101cd06de38e934e81cf06dc0738e470946129c7b58ab91ee5039e0db81bd01ce163425184a1092a39cc73b8bc31ccd16360db81bd01ce163424e84a70f8e40b481390151787170434f87190db11f1e253849d01920b4c0de85bd00760efc120818d0f2a05fc0b087c7034a1fac55c90211786048c71780530f7e022480484f929ca4cc42a985a50afe12242688448978709041d583ad1f2a0bcc61d826f1e891f1e12081df15723d122c6c2411cda2ae46268e770b1a077c721458d8936399c2de803b048206945e187eb0b1a174c2ee884f1cb213441fb83fd0862007424584ef09f23974044841881cf09040f285db01ce1f1c7368bc3157239da5e1c5bd00760efc120818d0d2a0b5424d81a51cce1fac44f86210c4a539472e47c78482176c0f285bd0076128424a8e771cce1a7c3e38e4b05e60b1c0d287eb0fee23640df47c78e3a4d42073c24103ca16f401d82d3019206943f987d9099e050c07344cf8752133a116c18528b906f60dd8e3f0946129c7888ab91e3106de0dd81b71c7e06ec77b82d304d606f2115c3a90fe61fc43ec88b301de3b9c36141bd875a32846218bd905223bc20ddc25f1cf906de0db8241187e391c7b982eb075a3c741378c428373391c7b982eb0b7a00ec12081e52a6d06de61f81bb189a06dc61f8c4d0b7a00ec1df81bd04963d120dbc0c90b7a00ec1df8241031a0ea41d68695178623440d2824917da06dc0dc81b518a608ac11687c6978703249aa41bb989a16f401d83bf191a06ec156c24b1c8508be2de803b04820794a118cd283772fb412083a9075a2fec5e182ad045e06ea627c62b0b7e4c8c32786890ece313c7314cd38b7a0efc472950f1be9313616a82d31ced06ee2de803b077e06340da81bb2a292fb61d483ab075a334c626822917d9323612481bc903b033440e41bd834e06f43f54ab9875205843b28398903b1a6423a42af859608c440e8f9b007616f47a78e4f05a631ec3f583bf1f6e3bf40de849d0946129c7d58fb115723eea0dec241031a0ea41d583ad191a325462182af037931ee12081a503be3c9240ec2cb0462207463d4c878492093c73e8f0098f708c47a982cd04820ea41d68fb71e020cec7e08c3c989f10bc7364c49848206940d381df0492093c73e8ef091b309bc721481d875220746248e47059a325419d88d8989316f401d83a905ca3254650836506ce069c3f987d901e1207640e8e47094e3dcc24e8f670d3e128c7b58761188f171c36d481d903a236424e84a709463edc78c8f0d1e222ae62e38ab891b33edc71f481d859a552a1cdc83f119d0b2e1188e8b07360b2c71a8e93059e09041d483ad1f6e3a0419d881c859708c474b82cb02423a3a40ec8d918791fa6159881d0fd10e6e1188e8b1d2e0b2c74783a9073638d4618c15b099f09ac1ca439b899e032461888c3187e3afc34a82d704d60e6a61fc3a92a8d)) (q (ReplayFast.packedGroup 6 0x23c0df8242987715a4a8385c70ec63cdc4448c3b1e15545680f85b703f60b1c16c86031ec23e9c37e947a837f09b40df550f896a13040908f8b058e0b647b48faf2a03034ca64c15b253d52be0fb81fd1c0d528627887e90ace15a42608d6d1afe14a46a94fbb9f760b1c16c8f509f773dec1668f4c9c271fa444d8e131f761bf42db85c7098a405479681f70c0622c43fa81a104a2092c7cf8fab1e053eee70986fd0fd2226c2b495071f7607dc0fd8f111e8215a4a83871d096a15a47c58f87098230fe24a842d187d3eee01d85b7034a1fcc3f6884b0f860f64301901f1e2210b47e94e41892613b2709c7e90ace15ac26084ec896b12d47274cc1898a1fa664d889b1c721fa42db94c91cae00ec66088450f8621343fa85c71f7639044448e44998315a4a838e6107b20f6c21684931cb239c23f4ce7b294215a4a838e610786226c64d8e390b6e062c71e951b1cae00ec3f485950b2e33041ed8843109a227c3fa94ae9983124c24d937d1cd51fa671c803b1cf652842b495071cc20f0c2db818b1c7a15aca8783d907b610b4249849b1ce239ac70983cd267e122c7288e49018e0b9c20288a10fd21f0c19d9500880b15a42b68409080a3302a87c5692a0e39841e185b7031638f44218845113e1f0c31295019f763902713c5b703ee389a7ddc5b71c7a18b41318fbb1c32192aa57c6251c82098c04782451f76069416a82e7295e3922a75c5690ada107aa57c3471ca152862b585690d261a547358e4b1c9151a60ae85670ad2517625d8552a8830604062542f82b60e7a9e1c4ad1ca512c62588e52a77b057c2ab53b7a8d24d8a8a6c05322994db62338e64a6bf159c2b48e3ea6ab119c7e5532388ce3fea97cc4331f254bde2ed805303e20702974c5b725ed3b9e2da83d88987057c2b3856909863b9a824c6e7114940de3168244896712cc727502d8bb61764815ce7f07fe3a82813c1890f5e4d7c1dd4e3d8ad615b42ed85d91c7a0ffc72d4b039606146c6d8502195e6146c6c24e638ad615b47314d618ad215b42198d609ebb12ac7ae501f8ad615b42ed85d91dba0ffc7f347c98f9210da80dc5691aa540562b5856d0bb61764804ced907fe3f12803c1f71e593f762b5856d1dde0ffc7fc4e5d8ad615a472e404d809a0f827b7c7810f1e3dba7e9c56b0ada176c2ec8fcd9dca0ffc7f84fc18ace15a42908fc09f8f047c7124e8b87ca3a2a7e0c52d1b4d3eee0fb8e44903b13c440e4fb98d42034c1604fb79f4e0b3476e8f871ec23ec618292b09f571d8c61d42ad8b7a0ab27cac5670ad21d842ab4f9380b617741f74f89a72a1c2a7bec56925d21b0c76ac1431da93de62578e4e9ee716541224f7180be4d127b7c1211ed71c9c9ce4f67895615a42b58f5d89164df4751c5972a2d3a2e9c18e758e3a4e72717c56b0ada382244dc89b1c5e39d425e8fdc9ceb38bc44d84931c46401c26084b91cea40ac01c842d1d460f742de8e8a9d47226c71784ad203e388c80384b9205613c42608e750072032c27484931086213443987db08ea03a4348814726a23ee2739c68f0c8d38be44d8e2f205612ec717902b113612a481b8e751d4638bc8158e731fba16e444d8493277e407a7a5c5931e953a8e1758e8a9ce712dc44d4e2f9c5e546c7ee4e2f8a26226c71190070ace15a41e7842d1ce603e47178abd997a2af428d8cba9c5f38bc81b4e739fba40dc249856b0ad239d4263803925da0f3499f884d1ee21f6c06482d701d9226e2b585691ce6407c1e6933f1c9e122c9be8e531ee239d400a80c70d22165c81b82d7113640ac25292c11fba16e48ce489b85ae159c2b493ff1eba15442a98fdd0e8e050c2dc86c3276e226a739c5670ad239cc81b86931ece40ac9ff85510aa6384c7ee8747028605747dc85b9093639d417480391d4603c27b3ce73206e388c803856909e2125c7b585c91ecd39ce72c8e73205539662b385691cb139ce2e38e23200e13c47b58499092a39cc73a4f6b9c46401c2b492d31ecf36642168fdc9ec71d84786c4b91e193c463b085670ad2130c2a84e2f9e220b8416e8e2e9ebb15ac2b48493094e127c7ee901f07c200542454f4f8b923c6625b83de9e2304847c944218ad615a42b68421083e008c2d284909e1b159c2b485509def15a42b6809b0c6e109a773c7650aa938be7178fb89dab1d1c2ab4ebf8ad215b4210841f002616549604ebd91921c2a759c5cf03613ab62b585691c953aa60768ea3a76e1b0a745cc9b1d7939de05594409c5f38bc75e427b8156196413d4e73898a3f72736c72f295e4c5a733c1890f5e1cac28c837b29aa50bc3a74e6387f20fdc0088593257d397606a84909cb31d842a84e4f8ad615a47274e538d3e4df2727c0d50915392e1e6933e9c8f172c9f64e3f8ece057c2aa4e358976384a717c2670b9650fa711c5690ada4cc2709c5670ad21d9c2a84e0980be0fe23a9c7a10ea537fe3a1813f06b937d60ca8193043922ee03488ba9a27157c29586b30af2334e9ca8706991b1ecc97c4c87865e0c5242ac0d910a931ee19c824498a7016c0e04c4f8bca1622626cc4d05aa0b5c81c4c4da0760bac8244c498c5a0d1c1224c438e6e142261fc4f11b3130ee31682610c9d2fb6316864a978b1bd42d74ab98c56108a554c2430b3a075a46cc6370849205e33787ff8afe119a3fdc11b0305) (q (ReplayFast.packedGroup 6 0xc141068347857a0d1c14445f580da0f9a2c3c56b0ad2031c06584912a2d06462ea85a11fba161c71781908b0f15ac2b486930d2a545c99f86fe832317d4750818b1db601747ee85b30baa168c2d0859f0b3a01b42f886c10dba1fa42c3803f1cba17dca7595171fce0f1444f86251e0e023c01680c701a63ccc0c886fe8dbb17d47508fdd0f021e3c2f882eb02463c5c7c246c18b661fac360803705d606940fd81231f091b0645f87eb1db616cc2ea859f0b2617c43f48587007e17dc0d2803b1f8a048c7c287012a0a1b022fbc2d505c21bfc7c283050db917d676d85d50b2608249f645d59ee2175464d8ea08bab17dc37f85d51f0a3dc476d85f1114e17d417082d90fd23f7461d8fa2914f17dc37f85d51f0a3dc43c0878f0be2229c7e2951d1ed5229e2fb86ff0baa3e140fd85b7007606943f9884b007616dc7b885690ada0f649988fe708521f5e0618fe88bef3dc476d805d02fa1e3c1548123062602140ec41919dee3f9c1e182a90322023c2fb825f1026064444f82b30c4231ea2fbc08f1dee3f9c1e1878902ee3e8c1ad825103421fac44f862104c609122c3c1f71e650f9e2db81f71c4e50ec0d2406d8be2174c2ed85d900da51b47b883e70fd217dc37f858702423e122fbc5f10ba6176c2ec806d28da3dc41f387e90baa3e143eb88a709823f722eacf712a7d0f9e2ed85d900da51b42ea85d31db617d4709820927da163c2cb8fdd05c60ba416b8f8507ce1bfa2fac2d305be1bfca9c8f848b1f0824a6e45878baa0b1caa043e78f26060476d8fa3060a0afc15e801d068e4b240ed406d8be201b478885d90bb617d47ee83e7202a00d42ea85870b1e159c2b484a705ae0f6c421884d109221cc3ed87d511661bfc7569517019603a423a814300f217dc35e87470a4e155c7e946ff8ad615b4a8a45f58bb617642fa84ad2a2e12e47e9858f092601b40908e3d01960f9c80a80350b0e0f6c421887308ea21343ea87db0e3a159c074814300f217dc81045f58bb2176c03681211c7a1c741f39015006a161c72986d72a2e12741ed884d0faa01e40ee81fd0bea17dc7098dcf0b9e190c999406d8bb2176c2ea817d0ad61e3c2b685f11f0a1f5c7ee806d19361fa470984c1058e229c1ff83150b9b4ac4765406d80da386a1f3c5d50bb2176c2e994a10dfe3e143eb8fdd097a173445382df07ce384a453c5d50bb217c464d87e91c260b1c16c8f5b2a023e8a3ebc5d505c2550237fc5f11e22174ca5085d50bb2176c3eb8fdd097a1c742e686d90d423d6c16986fe8faf17542ec85db05d61bfe37f8e128bab17642ed85f10fae048ca368f110bb2176c4538fdd0baa40542c3856b0ad200c45a18e130bae1fcc3ec8de31eba545a6f1c0cb093e03b25a1c5db0bb21f5c2ea90150ba6528437fc6ff1db5229e2ea90150fae12f473a46ff840e06ba2ebc1fd034917562ec85db2a8a175424984a7093a3f7472995168bab55142ec85db0b0e15ac2b685d507fe42c47658ead277e545a2ead5450072161c3eb85d90bb617547ee871d07b621343fa88431026163c2e98edb0bae42c47ad86a1057e32cc00e85f703b206941038e128baf0bc41828f5b01920ac22ead5450072508c70985d90bb61f5c2eb85d50b0e163c2e9856b0ada4eec37f85f7114e0fdc76d48a780720f6c42488b30d860c646f1856b0aba15b41ff82071bce229c41190b11eb60bfc1828b429bcf081c2b4872b16a5378e2b5856d1bce0ffc6f154238b0e163ca1155458fae17c47885423a7760f6c2fb9422aa873b340d255419936384aa9fcedb2a73083402e8588aa6b00dc07655319f460ffc769552b82ba154aa8acf5b07fe3b2a3ebc7d71c365452a8bc56b0ada3b841ff8feaaa2b54542f881beaa2b176c2ec8f850f021e3c2f88f6b9e2e3f7270dc0e327051f5e70d8ead0bb238bc7f5811f1c7a545ca8a80cb0bb63e142c385f101da1f5c3ec884911863dac7ee951d07b64052a8ec4bd07c93dae2c3858f29850f963c0878f07ca3daaa8bc5d90bb6124c24e849f202a0f947ee5515993600dc7094e1b8bb617642e9817d0f1e0c4ca8a8e3d2a3a3b6ca8b80370062384c70d952384124dfaa8ec5d32941545ea8a8e3d02fa1e3c18985d90bb6174c3c085f1270638bc76d8f5b26fe07741048e1329f6124c9ce87271ca60f947f5849d202954560be878f0626176c2ec8f850b0e174c2f88c9b1c2607ec08f946d006606943f987d329423b6c03a8051044a0762a50c56b0ada0fdaa36c56b0ada386c1ff8e009f0b15ac2b68f8507fe3b3aa2ac1fd2a394b3e106937ea05b1fdc3e6501f83ca07f47004fb78b4a165c3274f1182421fa2709c56b0ada40b20dfc7e91936226c3c481770ad212d40df8eb12a0e13147888ea71d363adc2da842d092a0f544218873103a3a347dc8e131f6e407c13592cea03f1e240bb880106ba1d8ca174fb7a5620c143c981810515384e3f492b10d423ee40cc8c9b008a226c3c9878902fa05dc3c78e91062a384c74a835d0c5a098c04782431d125154a368201075e24ca709c5c70ec6550a0dfc7e91c2606fc78881211f1e0b1c16c8f6d1f6a30ee069815b09824a7a0dfce13113616dc3f485691982541ca8794a1203e3f2401d849507b6210c42688450fee1fd43e1951518763edc7d381e5059a068c7b08249049e4ac478582f10c5a) (ReplayFast.packedGroup 6 0x3a341728f5087cb0b4c1678e94831f03a4791820303ee38342c78e9081d317c407487e91ef23b840c781bf1dde126c24b8ed91e9e3b920c7c3e50be203a43f48c9b1cfe063c2db81211d9e07ec2088ed9081e54da208c5f101d233021f2c5f101d21fa464d8e7f031e16dc0c887810f1e3bbc09087271d9e07ec380952f1db212fc1f28221174d063e0c78eef05c20484767418f82fa1e3c0908ecf062a0b1c2e640e9832210142c8951b1db216d420783db109a1f542fb818f1dde03a4348919d08221bf436c85cf1cfe0b7c76781231c02407c97d44118b22546c76c85b5080a06448ce80e9031e3bbc2fb840f07b621143e184c51dc215ac2b494f50822371c2368dca882305f43c7871d1d9e0c5418e8cde81d31014a8d8ed9081e16d41ed884310e616442628ee108ea17dc42687db0ace15a407481430822109c2aa8ee4884f1014a8d8ed9081e16d41ed884310e616442628ee108ea063c77784110ec23b92208c5f7080a159c28d85251b35063e202951b1db2103c2da83db108621cc2628ee10b221a4c23a919d05d60ba42088e7f1da6063c76e84f10ece3b92208c4c51dc2546c76c85f70821063e20281912a363b6420785b507b6210c1e0806d0ad215b477b8ec5031e227c31085cb04ce109c00992bc8823159c2b485511dca30fc20845f7880a546c76c840f0b6a0f6c42287c3109222cc42687db098a3b8403685f71dca12e477786c105d60ba473f8ed327a2099c3b381dd1c321932360c6930ace3df22fbd51b1db2131477084110beb15a4278842d1aa510467118edc801f01541e0806d0ad615a42b68433147236d46db858b08da215c428800f08222282262c4051ece3b642da840f1ece3b642b58569079a4cfc76585910bea12b42628eee8beb3d9c76c856b0ad20f3499f8ecb0ace13b4729937d0dfa3bbc34882d7277516462b58569019603247708e4b1d95103e01d8c9b1cfd08de0c588d10ffa08da205c20d08150d1e3cb818105d60b9416f82d3081e3bbc7df8f991eee017410683050b12167c1a3440f85be538c0918f80880b06442fa85f7080a103c17282df0d823e0409185908d83124c72984a3093a40647d781b71f1516462498e53006e16dc7e88e171f3e12640fe93711fae1bf49a7440f880a17dc01b85b70bea0644207859129d2385a2c8c4931ca600dc2db849d29d23892207c493080a394c2fb85b70322159c2b5840f093a048c7c581fb0b2112d62288ba0881f124c2fb80370b6e17d42b3856b02463e040fd81a5096a1fb43e185b700da180a202c5f7006e17d4249819100da15ac2b4856d080a3b647f182eb093e3f441e6933f09164df47ab80c70046167c34885a5084e3f242078e170d824b3c178900717851b067f187810f1e17c43938f051f0110162fb80370b6e062c2fa849301c606441e0806d0ace15ac2b4856d094e4e4477783cd267e122c9be8f77018e008c00e859f0d2216941698427201a101415882f103b207742c8c4b52a5d103e2db818b078201542eb87eb0f821efc44f840f0b15101640d88191096164420283d88bef17d436085f70dba3a6c2538ec28dbb124c071856b0ad21b743eb84a727221bfc77747d7892615ac2b48ed91fa21bfe103848b29da4df236ec49301c605f42b5878f0ad21bfc76c86dd1fa11bfe24980e302fa15ac3c78569094e4e4477786dd879a4cfc9be93830626167ca9145f78d8217d42498e531fa23ac477085f70b1e386a2fbc4931ca6128c2fb90188d8317d4249849d0932127c74d8ed91fc63f5c2c78e1b0bef1c7456245f58b923b422eac767073d131616b919c8323064464d83c2896b1bf427643c38ad615b48154191898a0f0c7ee85f72a2e0644a36803303fa16dc2f88f6f0fd212d4175849f29b513161e18fdd032251b401985b70be213142eb82eb05c23c447c244c5892617dca8b83c31fba0f140c8946d006617c43f987d9109623942fa84bf0fd20bac6f143c3832251b40fe85f107861fa4262819b098204847c282250baa2d3a1e1c5f72a2e038c1e18493093a3a2c2fa43c3832251b401981fd078653ec37f43c3832251b40fe84b52a163e1438e80330b6e536c172947b078517de2fb93c31fb917de2b58569079a4cfc37f85f70d82124c253848b26fa3a8c2fa46c1832251b40fe803329f517de2f88f790fd117d62b5856d2011175602282d9058e0f0c37f815b01a603f2262c5f10fd2159c2b585690ada124c72795170baa0ffc2628fc5092a54ac7f844c58be21fa42498e4f2a2e15b42b585d507fe13147ee849709363fc47a78fc48bab17c43f484931ede17c43f484931c9e545c2b385690baa3b6424a952b1dc9175624992c28b0f0fe400892c0896b032c06485872a2e1aac37f440b860a0cda1e1c56b0ada54c20e5d2e52a69064671787d71c5e072c7d18f330cea1e0422685f10f261a3c76d81910baa1674036858f1d4216dc0fb825129d63f9c1e187e9006e0b942fa43c38786062c2b585690ada12d4a8b85f7198a333466781a1081611b4a5645f7859a0b6437f8fb11f09072e7178f330cea1e0422685f10f261a3c76d81910baa16742b4858f1d4207dc2fb87e9096a130ca7595171fe23f9c2788bab199e072c10692b11f0a0b1c37f45f79c5e064476d858f1d423ccc02e85d50b3e1e5c0c080370bea0b4c16f86ff1f0a))))) (q (q (q (ReplayFast.packedGroup 6 0xd440c146778f5619dc2be53d181b6060a9e2c0b327894c269848836a78b023404887d7244211129e1c3791f614eee09f8137091d4e8601995211c354df60898314a6af048c10e4c4d80763132833c0330076419a629c5dd18a54b7e96f94b4a683131c276480f901e1fb40d148db830a0e0446d5077910a20da598cb371fa62cc2626d4d11bcd238609588e12911054e0cd8c4d20820b4c83b415182a205940a9533f81ca4e8298fc3fb016e0a1297dc13701014ba60b0839ea5cb08040f3910ea2cb01940ec513ba27641f40f59058a277080c0f4918ca13f459484f82d722752de601e900896832de414f829318ad2cde5a0829f05260a7459b4c5f98be0a7c967c29d16dd317e5c5829b1a492de663582911a492d0662f8b7905222d02960c06903ad4a7682181eb20a53f7605a8fdca0ab313482a5225a90a15f21cec13f026a0e72910c06709ae0ff262fc29b051e317a413c72d104d43be3358466a16319ac816c467018940ae3ce86b50e0d40868038bf50636304a80fc0112011405621e806907f540260468157014d3f0660282a11651233e27083f6860716542c993291f81059e46388cf104220fc1818167076d3af61db8ebd1071401e18f832917c93fa60c38f7c9fbb023c1424fd39fa60a641508b1e9fa72c9c14b8bba9fa31b9c3834fc78312228a7e0c0c5016619b27d8d19b263e2102451c7af27e62102398c73111453e1606c84909efb3e242be4f798386321a7b8c6e70e153dbe01a95289ed7017c8ff4f67a72a15f27b1c0b1050919de44b88b70ced3d76392861c9eaf1ad419492309ea30a043364c039ea20dec1b18c029ea32fdc1b78c149e2f05740dc4f1181ae0afa783c35d27de04ec0534f05806a014c97b902d00e510ee21d93269ddf017c1fd40078bb6180445588af0fee212c00383d89dd7012c0d4440d81921032774c0532a3d3b7604b8242845f1a641174855a786215211dc6690475359e3c38d669db716cca614ed98076508a5e1c2d51785344e3ce8d129da7061ca594ed18f5a502a767c53928ed3b16a6c929c8ffb036c3fe44c58a3613122ebc5b70bad3a8e2da93c4991b0ea46464e8b8156511a72ec38d281938f6096941c8af3157c2bc4de78b7a379a57dc10f15f517d61be85f49c3700cc9744e198a6e3f02643c107190d121637884849c2712bca7848e5871e514a468c185286d0efe1df88e48317062c46848418f5e210261dc0411875200613188009c0302cc9a04bfd8ad22ff2074c0e91dd1379e01d83d89bc7378c6f389ed06ce247a6f3c3690702240a6f1c9d9140e0dd44834dcf84a2092c8dd4dcb9b960a4414a89229b9724c414789589b8f0e5c1cf813306bd36de2da88d29b4752940f9820120a5358627c842499bf50a411f4ccfa5a203f2662c5df0bc21e62180c6e70601330610d85c5044531ee047808b259110e62bd9485087130ee10b933c975704d42864ba18f1a1e1c35693989687179c1fd406380c6060a57dc1c906292b060ff8205295528e605781828383176c0e048ed91da0b5416990ee91db432c1759220914f229c91282eb219d229e16a82d32201228610b9356911b09040f281e11f21207612081e303be381240cd37b254207623fec17702ea1a9416047d78ada02cc0c1479786c60d9c56046ff8d1e087c32e81da8dbb43d48b382eb25291b0633185ae8c07061c3d794608bef1ebc47645f5853e4fda2e6c08f0489164647494bb0b1f15a4a3a458b810a028404e853da56e0492262c12b097905360c3814c897b061c0a7446d830a50e2213c7a7293d103634a82b0880f0bac16b8e8c87cb15ac2b485310a36368a1e0c5670ad615a457d8b0f0a2e2c421a3c0c905a64672007c5f1001e06fa0c7c6a10da9003e1f28c9b084e3a6c01b93c31fa2032c20285c70b6e063c0c8806d0ad2541c7e483c11f96003c70b834707ce3cb2007cfcb27863f4400784b91ac213c47eb43c1806e032c202818b0322030c70b80552a22064402a85692a0e3f24074819507821f04439858b0f7e022420684071e0611d45158b9504c6200431686912989109e25e842701c63a2a213c5f1198106be5cf8ba308a62e920c7c3e501d2063c0d7858f1c2e080c79641af83ba06ba0c7c3e5084e063c071846d200e3a6a0c7c5f10fd204840c7446d897a3a2a213c1fb040a3a6ca718dfc881f047c3f4440b80aa3fb21f2c19127860f9420584050072103c79e85b507b621143e1806d0ace15b410086011f0619bc208c467201d103e0c883e5081610149e18f8b081e10440918e24882316d402a82031fd9103e9e18f3c881716d42f88c9b0fd23de40908eb11f1600eca8781fb034a549c7e343e58be206fc64d83e508163d8c75b440b8ad2541c2fa8ea687cb15a4a838c9b07ca00e42da840507b621343ed884310e6032c07481f703f652bc20780ef02863e5479b8f411e46207438e840b1e3d103e0fd81f71e4603a438e840b08210f9601c81910b6a10141ed88450f862124446884d0fea1f6c421887301d201b42b486030c021bf433795070b8e109c23683e50d421b543a38761081e0b7c17295251ef6102c708440f9d4e3adc20784f1085a14f2236c5c726a21d8c13585a50c91109e2b49507019603bc0d281431d4e3e5475b840f09e23bac9a8441183ee0b4c78f440f9d6e051c74a43e587ca) (ReplayFast.packedGroup 6 0x2254464944685df5474332865f050630140c48b2d11460d841b193ef2a2a2ee2176c7a72786306c32e865b0cca0a0c3c682ef05da2f44a428a99010a14b49c988951192207c18c8323179a041ca08812505724a7a40fca990f4e196c3c3877f1f823ec45f18361153a0d9c6088bcf0dce1c1c3578769293637fc2a942ed8cba196c3c3878d05da0c64194900728224f3457d895b153e321c2d79517254a4cfc0948bf685db1ae43d382ed103e2a6c54f86e70e0e233444c8fe92335207e35c87a70a5a35d49c942eda9f61ae432e865b0f0e1e34083832f190e0c4c9e68afb05522a5c17688f7153e16bc54e86a1254a0e5491842ed8d721e9c29680e527264c1c44a895b103e16bca8b82ec952f0e7c36b8c15154e0de491842ef8cca0bbc85a8bd085df1e9c33286b92a3a2c7c54b852d27260bbc6bad307112a3f445f24a97952e0a5454f42ef8d721e9c32d866505061e1c29680e527264c1c44a895912b6207c46493990e12545c0fb82ee963f2a145938b1f0a5a0de46ba551d86560ca459354fba60615dc54f53c385065312981c52b26054c1e19493c297e3167c2d2866c910b159471e872f11092fae6048c07080630325f4c48117f92ede5db8beb17d22fc476ec44f1d152a7676e8a9d15320d9c5e74edd86c2197432d87871dba5214983837911ed4c1e3ca87870f261e349cc9307032e0664a7d4a9d86f20d8c54e551786c20db476e8bf6aa2b0a545925511872e300c918410f86260c4408781d69dbb0adc1ac8edd06b5543e0bc80c4aa17197c8a0495392a625449cc54fba9f60c5a9f7c65b0f0e04cc9f7835b032e090c15b8027273115de3ce8576aa0b0a0c33794c4aa03076c1114577830e15da9a5c12906da4d2aa7dc17106bd53c63138648a79b06540cc83108aef0e1c29986b50aee4f32a76d4d30e5a0dd446b874e910b221446a54eba97a060aa74c5df0c29538e01992ff1c35536e5e8829917695316313864a8d83199c36054b3831252caa61c5130ed152ce3d783230afa522444a54af8f3a1acc38354ad8032009c05354ab870e2a7aa44c8c90dd21abca4f5485929e25342d75313a6262fe2a3dc199079a1aac2d7497392ee25e42d7487f92ca259c2d7470d92e225cc2d746658cc20a0c332864a8dd31ba408087870f1a21fc411870c8edb065c0ca8f628e1b133463b846905521ab2384c70d0eda1c22a36c2830c95368e6d181ff29490a0e141948528da51eaa42d485050619845df5485a8da0a0aa3dc661051d51863d09460a8ef0214112547586d21cb4359874ea8db183c04286610efe172ca33c6830dfe0cbc1124cd38f4e1ae42948cd2a6270d8c7e342ff83120de417f416591ae059498954618a5e15d2a29c52f0ee71e9c35a8772a88f1c1c3738be69fd314a42968aa29b171e9c7f447738aea15de44a889311922304383877326c913160c3857711261f7c2624d75852a3ec45974d699b1635d435c8cb49ab7356c2278d68a87738f4430c8611d1550de5eb8bdd9d162f72a14c51102e213629fdc6bb19654e7e9cf9488a7e3113c68d4439889e10e29f2d46727b91bfe06280af0dfd40b635a902ca78f12a4288428fa78e0a6c1478c56a78f2ce41488b6ea6070dec7d84b339666304c14a8bca977f2efc59452cf83ee077c8305141984230642278c1699a7334c2ba4bc18f1a40540ed806509b12efe602829517792cb6596829517822efa596cb2d165542d65da829516412cb6597844f16592f1ea0293c697832f042278bc6a163080c0f481f5221d15262a493fa874b15841d250a78f4e15f282ac72d2901044e08983169fbb1444254855a9fa323247e84e6d9fba50a21d2c3a51cd93dc699593cc914f229c8538f7122e5054e0a99054a05b1d343b987069ee30b5c175914085070a0c62f8f7118453f0629983811f613dc67b8829f05063f027b8c283259e3f026c4c1230e4d2cde1918f70850702141418b3718be308a67ac0b1205933b60b883169793143c284813926e52cde1418c5f1f812c2e1bb8fc685ff14c417f43038f5e0bfe9f288408507172c2df8225066a2cdc2e585bf043e4fc45e481c3050208942e3943b05060c0c326943709ce06e4676877f09ce06cc18c87870f261e3408d84e10afe4c0c3b4812706c236243d486e702ce1c1c17f8ac30d722c2a17fc185076e20e441e88230fc252d417f814905ae3332676ccf5191e2b2c85a8cec8507172c2df821f050642c2a1dd3f11a4950e63d5857ca8471eac2ba50a7914e429a9f8c5cb0b7e4fc484fc335044923b6476909ea7e32f2459b85cb0b7e087c14182250b8e03149f8864ca16b1ae407290b4a7e30a7c140866b08ce139ca1b8d2728464fc2a1bc7870f261dfc3c6854d0142046c3b490092605508e0dc829f1a3a1ae485a80e515b142d685a824b21514fc614f8c9c97932f2461150ef8afe1da25e4cb370b9616fc10f81c3036608945e490ef180a19343d693f1066a30929f8cbe70632171c5e986e70f0e1dfc2bf84e70ed2306c1b086b902ce1c1a877cbc921de2cda7e9d3f1296930465e6837915352f2659b85cb0b7e087c14180c4966f508c598cb31166e3f4c60882951791508e2c985c70b2a19b42e585bf044a087c3ca87870efe0cbc0ed864d0022006c03280a70fae40240ac8768a83b00ec1ee540d80aa22b69b788aca817)) (q (ReplayFast.packedGroup 6 0x2212183c225060e087a64bc2e521ed323e463902a990f189c3234c83831215f2632c2690449314632285ae988b23043a54ae395c600b217fc7af05fd05963d381649867037c24748a7820e229a60fc6e706462ad22bbc6810aed30461fa806a846f09bc11b4c0d8fc20542604c18506f22ad200fc085003d300650b8c0914152f6e3c3878d28512f360c28ab497831e746a44bbf81be0aba0dec36d1a05016e02d81bc96370d9c6284b198a664f92589c5c70c8d2b8e3ca879301ae4f42570c13b25f52b5e3d483b695ab2b8468083751a910fc61f88d1895672acc2884ad38d420afa565c0b308892b0e2148f6e956b1ea475e4ab38a1e11f42ad4a9d815e01aa453c065153d228e65a8caf0a3232b23cbc5e707ed12f67e384bc8dd306642d782b928291ade1b1837906f62b5a264c7971a2e2b4c1c38c96897b2f6c6c143f19aae0a64630401f914e15dc25e88a70202027c052877f03ba1e543c387930f1a228c54e86e90632048464d826b0c4e20045df821f00a2008400f801d015e4dec03480c5030619b4226846109da13245e0930d06b2050424085af0b8e0fc464e8bcd0d6e2b0c7e348a3865e041ca0881251073034c94f46e9824a088c54f801d253d12f645384bd0aef16fca7444bd820209a426e84e7114e02943bf81dd0f2a1e1c3c98bbf044a087c0288021003e041405781c9063204840d9937b018a060c2268127097a32cc2bb86e906f22b52374cab305322c6a2bbcd4b1a8e35045718cdb0f56061c7e944bd8c4e040413587870efe12f43d48577179a1ba41bc8be905de144c41c883710462324460902d180219143b486cb0b5d1ba66068b188aef1ea40c4857d112a208c2bb86b7199a52d464746b7853231022bbcfc70f52189c55a83790c8a16bc365857705321ba22bbcacb29662c4a25ec26904d6348c64e84bd0c8a15da25ec62709261e1c3bf92d30c8e16bc45187a70aea225446484bd18221adc17382e9213a3fb481c4c11a93e347a25ec7a70aea224c3ef84bd15b1052e093814a981b0a64558457795b234a42bb8d2297ef059c81548a797ee30321f8c15307e2215c3ea807687e3229c0a983f111d930363ca87870f261dfc3c692eb28cd30262278a089803375ca5a8cf297ef09a40804bef86f63d5a5f4c18506f2516c1774a9d820a046c54e4ad59f8e2fa45f74ac395aa2b0c1b38c9895ab0de41b18ad4963b09741ae4ab5956a2c723ffc7ff0ed12ad614c837906f62ad258ec37906f62c725dfc7950f0e1e4c3bf8bbe953f1e543c387930efe2a7a5f7cdd91f8e352a5f5c62f08452fa614c8c8297b70a646344bcd99a20a646224bbf844a087c1978a9e953b2a74a804bb793e624241bc89a297431a849ac4b33811a4e921a4c0db06920aea596c2ab18ed2c7e2988b928203040407b8c5f0202198414780f6954b02bc1fd4a9fa6f6076a54ec5df0bd2088a080c10127851bfe37294ec8dd3312c6328aad0dd220e4177410185061e543c387930f1a021437f92eb02011bfe341877f0506198404287950f0e1e4c3c681b125d61bfa54dc155014d2a5e2d6848e92f3348c9f88d1892ef373c8aa824d2239256e25c84a91741254e2988fb08a97152ca6348f78a9a531a475c0ff062d228e36594c28fcb146c09587e490c314cc7b88ed286230c6418842b78632086a12ac39b1081059685386e51f1103de07b8255056e184c19a828302c9207e2f390148ccb177c30c40f7984a03dc273828301ee095426e82b7010a19942f88685018a05e4056881f1842137432f87a7180a062460e86e510c245047be486186520c8c5e6481f865e049407d80f9014d1996042810118423074602865f12be25745f39399228252ca266c01f07f50406083832f024a50fc11240f7984a03dc12a8465056e021406280af02f219742708665298e0a0c3bf878d0362207c37f81db0be2086c18c8c051836257c60e895d17ce2f4c3d493990dca0404a448b37107223341778881154213342a1846b183d207e1979411024a034ca7f42ef830a0de41db42b78cca2efa12ad5051845059604281b1044903de9e18165186e30cc33282830cb619744b98b33056e2a94a4d8c1312f225dc65980f720424c0c6138255289a3f1c1b18c00856f1e346598c130f5e0624296939306f2224c7d887df063240849a59411056e3002176c1950326086a0b2cc212786306c32e865b0cca0a0c176816517a225345da894f290a062414a8b2101ee2f3437382ef0646344c5f142ef979a0a0c32d865d290a19945da87a70cbe2f54a8585290aea52cc4488bdb10be2fa4a1b40f7810a1e543c9878d020e0cbc189812515f60ae407b88eb29d5059617693c31836197432f865b0cca0a0c3c682ef06320ca480393cd28222eec4ad8c09055251ec2d782b717ee05945fe8c0d180e145471e844f10c105965fb86b9182a300c295872d26ca0594a4042ef85de4f0c60d86b905da1e9c32f86650506207c0c493031146309ca85857d112a2244464885f0e0e109c373895317de2fa45db48a3a786197c141878d020e0cbc18980850362089445a86852282490a40fc6b90cbe302440f8be50dce301c2278cd2903f256432e865b12b616bc32f878d020e0cbc189947b0d420adca888bfd083e2fac91d42efa786306c35c82ed0f4e197c332951d05de30140c48b2d0afa) (ReplayFast.packedGroup 6 0x1a9415e46a79ad21a9c65486b51ae5069e76681a694af295c52c8a830d7226e252bc6a714ae1ad44d540b5803602d40ec92e08d4f1acc9fd46a38d4e1a8c3cc54218de21e6435384d8a2db128424d916ca83702d4122480f9bce211c22b42a3901e0a8aa04c21503554fd62f281d8908f21b442353f38d3a1a6c3cc53f1841e4e6a9f7c73906bd4f5605593d4a7cb098c9f453cd8b7e1852375c6ed0dd616ba628c63d18a11b1e3db93b50dd61b1c39353bf866648127bcc6ef1ef14ee63dd868ea763113434753a5804a10929c9d24508c602cc700865f258a1ecc34795070bc6537c5fe524588c602cc06247358f661cd43cc87372649121e14a8381045901e6243851080ef01e4000807699c7491467181fb03de44129bec65525811e5e1fb879726f317ac3cc5365998a18529acc8bb051619ac3cb52b3a99e00b49d8805d051546360ef81f323193256083812498171a7c2444bfb981632545ec836317f532561bb83651929302e60592b3194144068809280899b168c266534b97a630141bd8c26870b0e1464e837f19690e161bb83851a514cfe4ae895f00592a962cf8aa4a18342c48f7920d094e430299dc5930b3a1922922d1d7248a448a990d32116a50d0e0cc8103020e0d0a990c51f0d664682904d20923e21274861531da3de481c24e90c0a61318cc20f52fd8c52192297dc1b522f9340e0c48d02a5b3041c18b52cf8c12183c399427b84f65262007c00f11354b063d6940907694a9630987b70d1d03c62de849d019653e2075c0f1000a03aa94ecb69151a0d9c5b74ad595ba33ec1ba8d38928b2a2c5be837516cd13262648ad4917b251445e519fa56e16427a8c1e70402467a617c189185d21f628a887c8c6318c47a84bc18f4e2f0294cc6592835175e01985d68a931cdc2a4526b8df24df2242c5ef258110ee317843a821b0434242524987225252675c3cb25b11f262b287c896bf2d7c67592491a6933ae190832d19d549261928cd6a48700f4061924299c7460c0f09130926724cc6718325065a3352671cce30642349a2efc6810bbd49160f2917aa4874ff4053523b85420a6459d5237a482462c0f29148a467467c0f09168a3d310bc21591e8a4172984535846b14a946b65c58b8908aa2dfa8cbc05f168545ce21491daa00f16fc3254c6ba00e45cc63582951a4945ce14b82a118ad31d614a8c749ddf179c21f8eeea2df0174845515d8a4a14c46e44505813214140a042f58b7a00ec17a5101a532127488050a7807653ca851d0a3214e42a2851c49b094e428a81cd26b233207948ad4d138b7200e425393b90d89320681c8d13241519b664091e4896b19b422a84b4a16342c486284a1217942c625284a323e531f614a82a118f9320689281e522f92d861918b6095d32ba4578845115cd17a62f481d4928b251414a82a1190140b6858902c92672dbc5c6832316b922f64998b76877722f41dd4f518bd23d42887d06923ae07c48bd50f98b6e55325afcb9b16e20c8c5af466d972e114c5c8443d8bce10f433650ef97022e242298b8aa1d32dbc594837d151920ee45e883aa1b32ddc5b18323175d435e0c48187151535066a08d56917b22f433d50d38112546285fd421055908be19d822e9e0b09bc78250b1a1624b3c94e4ba5967a2dd414c8ba4a16b0ab42de803b28b1424e2dc93bea10f16e48b94981852e0a844c0507da1a6436424d90d6a0c30cb41928be4a0af07e482b5053819612748ce504389364cea102c20520c2414c82181ef2095418683e81fb03c2418283ed08720f90816849820503da07e48875093a126441c0f8914aa12707f40f1918ca11717a40eb508783ca4162820d3210b7616f48f94f0583e23c1281fd03f094e1274922503fa46e127c919503da10e40f481f849b2081421e84384a7093a424a843d08b093e421a853c49d22dd3e260f18f88a05b429c83a902d208d429e85393792209429e0fe81e32305417683a81fb208d40e6905849f094e47b20cfc015033d40b60fe81e520ad351634986c298bb3174841904d03ca416a62ecc5d22b207c48844c5d83c607f48cb4bada2ba427424f9162967f2e042278b88940714c44c1c1872849177e2ef85bf0c3125166a2829718b924ce5d68299167d249e493893314060a5c4c1493385420a544cb4927928a249c14c8932a04346b48f2824f22614056a879465018a1f5c552500796722dbc14c8b8a9fd32dfc5c5845117013f4ea2b84ec9bb30d9c6ec4d4b9a963552331c663264a2b2a7e8cfd120b935962278d649fa33f440f881fd22153f468b481e3233d3e260298f7d80664bf2571c19915c53dc601c84a7267530ce3558c329ccf00cc03c43719cce2b64602837119ed3d9e6928d1908aa348a7abc187284d3af628d8d989ccf399c1be836717f1399e5508365159d3766094822c9b9f1e543c9848b81b2122a6bac017004a029a6a5d2a71b05351e87c849b21d10eee3d683ba9a83114c6a6467b8f5a19ea68bc7870efe43ba689d31d217d340e9f9931a9a030624679c7af27e92ace559842f08564922559d2590852493a2eec1391565016e2ee805a999b0dec66682ee831f171c0c744278f4e3d9c2134343857e16ac95b430189ce03f20b6c30102da0d0a66dc6b30a565202668c6b51ccd333629d930895cb0db41b78ae497831ea45e04c998a3a))) (q (q (ReplayFast.packedGroup 6 0x3ff47f28e131cbd0f9e00285b3001215942b0855f0c9e193431085a50c5619bc22b886910d61f0442788451be6104c97683d51fca397c24d8e131ff908be33a845c819f15942b080890c4a1062021cc9b008501be325864f0cbe1ecc39b87990de22f12021cde5000a16cc2ae8e9900863854019806f1c36175ca2a83e704920b9c1758f551efe3e7472a819901a601140ad9009295a52f496b406f9d3207f401980050fd61fcc3e087d31be63f0c0678fcf09a222ec0378ed6819f1fcc3e987eb10e615842b186930b1a11da021ce99001200140218fcf019e395411787eb0f8237cc7e194df0bfe17bc2498ed703ca048c2e98f7e845f0bac01b85b3034a07dc79540cf895e17fc0674043800a010c11746b18b3a192a2ffd4df09a2167c2f7848d26ee4dcc76b8f551caa031c0f2803717860bcc40745d385c61c042d987f10fda22cc3e185c90d8a174c2ce85b30e8e1ac4323866f0bfd203e0918f7e8b930b8c76d40098b92002234cc86b10b517662b2855f0d32386a105c5650abe19d40fb825108ba082c0d043e783f65422004c00907ce16fc7ed44bf808a39521f3c009000a172c74c83e71e5511c6022884687cf16c42b2855f0cea07dc1f38f831f8611c470a845d10e21f5473343e78cea15942af88af10de1172067cfc30bb237cc3e088ab1c4e3caa004c005097e033c2cb85950b6211342e58009085e10a475a900100764c9c2e190170f8a384c73784a705d63b641f38f3e8f8b00ec7f78d0b1be6200442b8f130fea222479f40098b9616c430288430f8237cc00446059bce0f542508eb48013172c3028e9f001219d479846058b62172c30287c522da3abc23793b307a91f1601d80090b8619d479d460589a2158c6a840cf8c0a12fc00285b1101e126c2e1846f005e00d401c88750f8a21444248df307aa10a42e5859b0b3216542ae8de11bf638dc74f8ea500be0244993802d019e0e2a407c005097e18142cb85950b6215942b085cb1d5e539475284290952203c74f8df310a61f0442e8843082a000c1ec480f8ac6384c2688e37094e365a302c4bf0c0a00123e8c26b1f4a53947d64605901e10a401d85b10aca157c3e8867503ee1174438886b10de1fd442288af118a0f6c35c86048fa33cd42d8803b0b861654a728f3a897f00142d887d10076170c407842f097d170e24d85c28fa316fc2e58eba897f10a425f45c387b64ecc23744bf8b2a16fc814900529ca4072237c5610ac61a4c23744718b2650cc2688fcf0abe047c09184e309ba138472a8f7f093e1c046e6438ba64a110427f8182845f047c72a4043893e0bac06584bf006e0e2a002c043000a39e42b085632a363f8401c842f085240bc805862b29ca408c065849d08e21f1442483db0b7a326c76040438fa23f8411780431c6108be2b2855f08b208bc7cb88710faa3d1c0ff80768117022c04892c4845f048c71885c3206a08bc7768c3b16fd08be2e1822f20693bb60ee85c3206a001473c81231c6200c443887f51fee3bb41038f471d82222470d85d71e36092412882d3011e3ef46248f749fef21c43ea80051cf2048c718803100dd170e0028e79024638c401885650abe170c0ee820f1dda014c22c886d80e61f5443845c38aca157c2e1885310da11622e1c7d11fc2170c2b1872527e2186c77685e3260a3fda6f9c5650ac6539a117c55f0aca08ba3e8c7d11be616fc81a4df38abe15940028e7900721f442d883d9108a21ac11747d1800a39e401c85650abe37cc81784a30fa20f5a6f9c0051cf24cf481185650abe50dc422886b08ae19bc6f985610aba158c2af8d531aaa354427d85410b02134c6438798a86f001473c933d204600e46f983d90b6a40d42b0855d0ac6157c6a98d551aa213ec2c084df09a64bac9b2533d807212741eb93b3097f15842b180cb08e108be22b86751e8d00160028fe1045e01321f6c0d5005908be00284bf1fc100162b28563000a3b042de811f1c6208bc7fb805507da1f0442188d3085e10a4817900b1e8e01140ae809103ea50da117c0051d8208bc407484782b64f82117c0051d82047c71894571dda01a41e48195007616f42178429205e402c022815d0122541c9f0802d09f20924135826301a6408c7de8f1b045e3dd2407c5650abe379c3e8c84708b11a6622e820b90da1fba004c5650abe203a002c5650ac2158c2af8193009651643e890350b6a082c7188f470cea115c434886b0f82213c439884507b2000c0028009082a3fdc80583c900be024401680d501a6408c7ba869908ed082e3e89035041630ee1018f468fa3012c134933d18760774718820b806a1f4403980531dda15942af945908b221ac4228db7206a082c9e55459809651623e8c04b0aca157c3e8886d08b251662178429205e402c134815d27c1515e2de81e300a63fb48a68f6f092609242178f17205d0ac634c82b0a88f00740e482baa86f00cc0538249260150a63d5857aa7db4fb42c9940486070624181542787561bbc3cc54178c76505aa12c6612549490e3dd93e908ca4f9467f932918f6490c316864e91b3026c46c541b8212164406253fb88c602c4970909d80d24272950c60d0c0e16ba89cc28319fd432695081da9d9b3b3417582d5219142762f783fa869b0d34a454ecda13a0b5c89c42878cc24b84a0d82869ad316742ca861a9507) (ReplayFast.packedGroup 6 0x330a237c46f0086157c26e8d6e88e31204360446f8ac6157c0218d78883302cc962404389d6010a105d00508523f6a021c4e1002615942b1820b08ee150429f8419008636d220cc46f000a1acc20c446f8aca158c0218dbc883315942b18dbf0087010c223420b89c215842b18d770026113410594730b09082e270858c80df110c96284d107e605cc0258510809f2f6c221404b8e761cfc2d74043801200be32f8c868027174c27085d3005e000c002855f002640a40218fdb085e128426e8d9a8027174c004801309ba0f7a009c5d30abe004c01780050096013c2b2855f1b2215846d38a2d0ba60f2c004844d09a2120436085c2809f13746cd849b0942405a025c0130ba600bc1e58009000a11347ea804f0aca157c6c885611b4e28b4268848308f212046cd820b009612fa009c5d3005e0024002855d089a004c217809107c6379431595071572013c26884d30a064bac325826b016633aa027c0911572541c3158de5079615742af8fcf092e11bc43988bf08322944037826b04d23e740278e9888333f3c24b846f10e622fc2638c9b1d32013c7ce818b84d611c2027c5bb092e1d241738d448027174c01783cb001200142ae8def08323b1c95f8e6f07be004c00b804f092612ac75a90170c562ae4237842510f601bc3fa82490315106601785d3079600240028fd50c56541c993841909ba181220cd5070c5600142dc802f1bde174c20080090aba113480b84d30a0617fc97580450c9639bc25384188c0b37bc2ae855f093611bc528887b00de1fd4135826904c63ecc75a8f130076232a2ffc62b264e541c1e5855f09a2120c2408d0b041620040ca89911e263b8c1378f3e8ba713e42b185d309ce35aa2e9c02f000a158c2e985d98ac613ac6bd45d3889a1acc2c287b51af916362b285631abd012e25384a51fa900be01785610ac613e40258d7689f3158c2af8d78809700bc2b285631abe00bc02584f90a7e00241ef858d0ba6197c27594e88ba711342e1c0b30891163600180050ac640747ed849b1ad5012e01785630abe16340258d7889fb1134062404b89fe13f427c802f00060024002855d0a7e16041ef85c3088210fc2e992212866060c6f2804b006a376a2e9c55d0bc617ac6f887988b8715741fb87970bc637c22c6c02f08ef15842b18d7688bb026421244138f1a10fc26c43e789ae11040c1402faa0e1384017404b8b72170c6f6402f89ba322c20e80050012000c315802f09fa13e40d384a7093639a480e8ded0aba157c0ae80450ab64f843218a150095069e2af8d6e805f1384002845d005e11dc1f3402f88ba0014004800309f2104c78c8fcf093e39546f28fdb09fa18ac1e5855d0abe107450a802f00970f2c22c865109b2178c21f92db0c2900be6f280031fb60024002855d002e00bc0258e990b76191c03787670eba09247ce9365198a0b9c37e81a725c511de2b2855f254e370222ec413092613fc27e84f90c56000c00483df1fb611746f283cb0abe138c43b84411fa6285422c445d9bca0f2c2b2855d0abe290497584598bc21bc42d7441389fe138426e80090abe15946dc83df021237943eb43e78aca157c6c884db0a82137c6c68d950d66364a117c4d1095213e46b085a50911000e021800284171b042218449012202e401640cf8c5616ba021c00925a5000e02180050b660f9c0018413019e10bc134822f0832129c2d98003082609a4048822f0c564c9c1e5824908b253943e88eaf1e760b9c10544598ac6113480b8e6f1e7e3ad402280d50cea17643e28e2900be1344507802c883309ac134824908b23ad420c8fb288b309a4315824929ca1f44757841985ce429a117c5b30aca157c24d85c308de00ec43a8e8710d608ba067c0050006104c31580cf007609a42d985650abe3a1c33a845710d621141ea86050936539475740cf800a16cc2b2855f0b860f6442188450f8221ac6f984570cea158c7988f3b09a23542001c5b30aca157c214826904c6000c1ec8843108a213c43580cf08ae19d47794003885215942b0855f000600ec20a8e8710b619d4435845688270924134826b1d4a3e9479a82e70cea176485a84a708310f9e00285b30012157422683e7085e10a423b90011bd611642d286290c4e18b4209845d1f4a174c2c685ff1ffa124c253875d1cbe1e64269937688bb15942af87670c9a19bc22e44138b6621a443587c110e621146f9862108de0f6c01c84128c43129c24d84128bff16942d985d31ffa163424984a71cbe05749bb84e10ab516362d985d31ffa17fc2c683db108612a43e0848d1be613447f245ff86c23c247af92b5067612a468345d38b86163601d80391d4a50fc72f44599bd616cc2ae864b0c9e1ecc3a387671f4a174c348858d0d461a947fe84591ebd163633088011e6a163478445d38c9615942e986610cbe1974400887f1e6a093478445d38c9e192c3d985f10d1d11de2d9855d079618aca8393270c96193c32f87b308ee005c0178047008a170c073873500de174ca7286a31d6a16bc2f587c48ba7158c2af90171cd215042a284a71b89163612680f688b3126c168846f0d8621e446143e7801200142b2855f07ce11642d985650ac221a443587c1109e21146f983d911a64bb41ea802f0006126c20a84130c96106423bd3e127264c9a20cce1f023e397a209c5a50c56)) (q (ReplayFast.packedGroup 6 0x1f1e16a82e705d6431a3e2c7c505a60b9490e47c5a1c60b34868477783860a2a3b8c6ef277d1d261b393f68e77149c47047358b2a169436d44478166111c56580c50cce1384a19471583fa4e82382cab70d6e2b9456646cf86ea3242362c5bf0d12191a360c3a918611a7613792f68c430aac90846058ad651222ffc59f0b2e186a27bc6a5058510de2cb864682d3100c397812d1c7a13dc443816910c610da23ec13908fa142a1f6c091088e1e5433393c4807f00fc1f645d9848237e40f48e848ba7145c20184f78af6517c27b458d85ae44ca2c4c79f27b914fe71c84071d8514362da8fec8a0717a49b5868e82db0dbc0b644ff90b23a2a27cc1e103c641a226dd05722f5134e81f907c897f3d2c30d42b198660aba066c0cd05610c7e14a831e890716a42cd864e88f311e45b88c59052e34ca23cd23b18ea2e6223bc5a30b361852238c0dd152e5142237c19b1d9a487c16990ec889316d484344458b52166c32344418b4e166432344258b3a165430a43e7a56e04c40c1423587f20ff4223859d0849042e1d5810b27a21bbc18941bb9e520ea41d681bb046a39f478083e7049a2eec5dc8363176908d61348f29046a098c1f342358376554c74b83a9075a08c47a9833b059a30f20ddcf9b04d63ca47cd81bb1e0208d41258c9b1d2d08d67948f9b03760f9c11a8fdf19363a5c07383a907560eb45da94832a75106e9e583f3823e039a1f3c24104de3c021ecc10707561e6418b83530ff90c7e19081b522f50ace57c8da10a66366a0d4c25d035103260648c9b1d6d06962b5856d00090326064951b1fad03261598e2b034a16f401d80c91e8207d498042b38b7a00ec06485690ada0acc1f981a30fe6212c1ec80c32662404421490028567030c2b6856905664cc480142b3a02215b47b58ff10b7a00ec064842908660f646268843109a07743e087f51f260ab4772805d0bca3d040f98f8f023a16241598e70834b15ac2b6805300aa3f32064c1a50192171c7a082511f563ed2159c2d31ed9032606481a59e2a092c7a040c9a062106c17580c9063e0f9c124808f088211147b681a510260acc19c9036834b0bac01b85bb0fd606947a081f707c6226a222c08f04923122220c08f063e09247eb844118923db2220c41b206203241f38249094e0bac01b85bb206e0ce415990331035106e18f8249083639c221fc5bb2a86351220dc08f08270114418431f9f6a09447a040c98196032418f43f3913607dc7a043e78d2a1a4c18fcf6d1d5a4062115c455285105b618f82ab0dce1cb46478821105205b20d3c485017642720b5c51f11cd04f636786c90b5d033e9cc868e812b061c9f540058bc60fda001c00509c2000c2c6404f827a013a021c0a50c9d00be04a8422800b000c2b2855f1ac5000e001802f0e2a00142e3875b0da9001601780050f6a1ee400186af0d42010c06784db0dad033e3be87770ac205ac3b885631baa34fc6e980cf0456158c2b08d3f06320c8ca088cf0819f15842b1836107020da458792ad1a2900162af80430ac21134017877d0efe000c34f85631ba200142d287830aba02cc962842501320f9a021c02f0ef6000c34f8043297e2eac06787150eb611ba067c4e700061b2c2b1855f09ba375c6d28b11199614ec1c383991f65010e2b1855f008635e42c0802e808700bc001869f0efe1dec3be855d089a001402192c509fe1e0c1f34005800a1122017c003019e12e420d802f034d033e20d80cf0ac200bc2af8dc909ba10fa067c43f089a033c24184d10955033e059843f0836000c2af844d07e6104c34e8a15019e000a209c55d000610fc209844d07e6106c017855f019e110452844138d3e14340b8817508264fca220c43f0aba113423c850d02e205d4209879909aa112221fc4f90837000c20d84b909c200bc2b18d6a883711342c2402f889a00bc2c2841b0ec2000a20dc41b0dfa11c220ec13f0e860d6a20dc41b005f00bc27c441b805e17621fac5e328650e6e1cd8704805f02cc22683f3000604241fa802f088a1124209869f019d00be0018441005e113426884d5083610fc3b0848288371cdc001855d0f321d840ba850c87eb13842af8a1480df166c2d686d2805f1384220844d07e6000c017841b00de1c641fa85c71ce50fd620d83cb0006157c32f8a1525e101be0018493258601bc32f8e1c80df1104017841d0796138424980030aba113422484d107ea171c36985ad0d3a4fcc0ba8ded1bca143424e855b285a3772017c44d258a01bc0174471892611be36b800287e7199c1f98448888315842af84e11afd033e1e585c7019d01be2e38002809f04e4016404382e611042884013a74a16ba001c55f0006010c2b08d7e8013110c222878d000b05e426c400388ee004c0218003000a0f34004855f09f228542384005889a1062001c00508ee010c00980090abe113427c804f0792000c962806f02e629dc105c7370a21000e23b8013008613e42378493000600242af865f07be355410584e329d10016009844d08ee1064021846f08ee00142268013097e134c3c387c70926540a269c44d000a004c021846f08ee1aec26984d11595134e2b1855f199512fe35d85630abe120c25584d1199512ae22184450f0e51ba241c5090a161e1ca384481827e506223bc04308de00142af85650ac636ec2718dc30d72) (q (ReplayFast.packedGroup 6 0x1fe61e583cd0a221fe4284454584aa0f241e68b3c884f0f2c1e694cc84ab287412a84dd1421095627383c907960954226898c84ab139c50b82550a8a268c5098427119a2422213c9a3078e0f3407c854f098e1abc4f981890652109a262c37d0989264e1e483cb18b515162a28b9892930a7c4f948cd8a364c1c4f948c787920f3437289d684ab287c12a8a1d09ba1b94508484186f60ca442042559346095426e84e7118e28744c988cd113226644a449d3a33627ca4ccc44d07920f2c4c6cacb180125263d08c8313e5231e1d38a7514be273c3ce8563131a25244638993991e40aa4c6c3c918aa19645388e01148525261e583cd114a534c3958c5884ab268c64284dd09ce252450e89f30d6a1e741bd899916a226344c98255293d266650b837b18023f1a4a4c5ab00560c64647899913e60c9c18d89491876274a647c32913e5321e14a938a939f0f241e686e50dce273a52dc5630ac2296a642c5990b4e193a4e1c3c9079a270c1578a3c93af1b9c4eb4b9f87920f3437286e7173d31fe52d82af139531166228892976f144c4f987af031215ec44e883f13460c0ca6a8bb70a9e287a63ec3c9079611342298acb141531e64c9829914e131de4d1831b137931d61e483cb18c7119c62dc0b308953166534848113d1315632a865714862d444c94c4d97b6191a3e5c65705321f2a624c1770f31286e099835690ef286c43b47e58f421f925e2c3c916a238044c38a19053227ca11cc0b10472238c5e2828490c31e844304c43875e27ca61ec6570caa26245a88a229877070ca35939704720b024ebc9d7055e2992618c86319c50d0e013801924920d0ca4b4bef8a2e50ea105c3cb079a082a5a7c3c907962d3a5edc3c90796197c22f8442920b19849214901920a24840b689009797144ca0345418a822e625e2c1c3057d2f0e3e387c497770f2c1e689dd0902284a4e7c9cf055e297a53dcbbb14ea1eac53d4bbb8f4a1e9c5384bb9939e05b44d94bab9426282c9448a08973f2404157891297330f2c1e68c428a87150c5874b518cd60f241e580bb08952d3e32f8442967b1e147e94b3b89c2289a588c3cb079a282c509851d08064a3423584e114212c3e09a947e960f14d428e8a6c95cb16642d3864a952f145c5124a4b81764b1a4e2c9c5055e292a3e5c4550f95111e2238b9694370e0438248778e0a1adc5a843ed86d2336a02fc10900be0fb40588a1a87db22ec5ff83ed021242749eb81a7032a017c1e4887691a7234c17387c491a7234c85482d12131234e16782e9228521de1d6807f10ee048c04b88d32821286ea3e8b43051526563ae87570f31251e34785e32745111e5478fc1173910e63d98f4a87db17ac37c9432845f1d647a54109952e04242428123045e2dba1f3d27721ee1274949422f9c8e218a084ca97021208bc50a823588ca4ee2117c10907ce08bc1508295132a04241e48946845f1214470810900fe017c1e48a0f087202cc23083ed282a4adc08f844709c2139ca318eef046a164402787830462161411780e0928f4f2ca8d807f08c20fb495b80b3023e111c07385912a0d11e623087b50b0a111c2a09506887304241f3c4e11c1104261f3810908f22a5c1f48a150d1e11342318a1b03121ebc21c8871852a318221ccb911676489494c4109928e017c6358a1507ce2a5c347846307f617ac7048109099a030422688711c5e0f240c487af08720a6c14a8ae5065a2c1c43b85910f32049c3948c630ba6319a583c24103d6048c7c84ae58f5e06245e58c790c863214297857b1126230457283a928963152572c10910ee16443cc812718fe1ca42e94439942a2a5c34784631c1211341f484390afa224426e885f15c910e62948b3908722e02572cb9f25322cf21f3c3e718d52b3628b85310a522c1a1f3ca9710e212141f3494798d20a545c443e78f661e0c03f8e2f079202f44a380a5013a120c1f34947a796546c05e80c30f661e0c03f8e2f00be0f244a38851099a38241fd810910ee506c2c9859f166600b496880d9026e036c09184dd10c61b4c2aa8399242a32cc5ac9321169d251e9e580bd0f0601fc1e480912a0e4f841358ab70b4650cc0cc8113066e218c4a34ab780fe467a4a3c5ad128e24a44a5948f17dd2a5e43883c90c3a178c7b58d69142a50cc30d80b310a2118c2cd8cff0f06506c9924a1b98e60a545cb4871943631aa431c86325ca21c250dca9708c6286a54bcc6b0f6e285434785e309c650ca50dc4e31c11285632f919688df3b342374a0f9286249414c89309323189c314879891c3214c59844398156196421c48d381b600b2465c5931c5921fe2de887e90a7040442948698cc221a2462c27f289e40da334c6690b5e18b496448c38616502a45fc6270c5a200a443c5952a7921fe01d94d107b521ee63e8c5b052e34ea43cc7b7019d21d62ee855684c3098450d402f816600ba003c5b5000d21c6431910703d6452a437c1010c9e21a63d9868e90c707dc8c6485d83d6462a42dcc7b014d21663be878d0d1d0a7617a8de7053a42fa42bc5bd274d214e058828a90a302cc32f84632589212e22a85310f95211e31682630b9920c60839164905b4f0407541138df2044a410d1cb05a6431240dd3b71b6d11be2379162901f0dbc1559317105a31da3fac60d0dd51fb62cf85970c291f4670d81fd2a41) (ReplayFast.packedGroup 6 0x51320a8c1510e721ed412a85ab0b3205ac36c876882d705444f98ae504c6457ca5c801905420ee450e82550b5600ac1e383cd0afe0bdca32816b1ec603f415f83050386134c194892a82d7021449341518b32169c1c7864a81cb04ac292837d04590026221815102d6095407289110546150c527852310fa28743ce872d0012295c4d5874b11ba23246478706854705ac12a8443143a05443ce800914ae0a8a1d1d44b2702466a151ca530a5e1cb4139c74b11be22644e9416b82d609cc0a88a1d13e60fb45dc416b943a00240728151088609cc1518543074605ac4f943a38a6a1acc3ce872d0dca1b9c2bc812d074505ae29a86b30f3a51d446e88c9295e0c8c4e584e102d6271a151c339120223f2139c27301ca0a8c2a1890885470f241e682af04aa13b2139c3c9079a0abc178844302a214d450e86b30f3a1cb42d5859904aa002436982730dca1b84371857911de04b4151855107470e8c29c876e874716642d38403189a270a151c3bd078e0f241e5929124fe4a14201840907a21f9c1f5427387920f341578a5b0886054429a8a1d0d661e7439685ab0b32095400486d306720e8c2d383c7079611b48d0929124fe0f441e984290e964a54423864f0c8e09ac362826911ae047c8e182490cde4aa494d920d22e22294844836904e6080c151446d87920f341578151143a110c12a80090aa2110452d85350f3a1cb41d18bdb0a2228fc23688a50cb224144c7446d8f3a11b2288c5350d661e740b58a3d1c7a220c236c8d728ea27ca0b5c5350e5a05aa221ca1d02a21e74396825507920f3423685110a86289451586b30a3e110c1578a2702d705ac29cc88311ae1d2a288c0e5121911b612a8a1d02a2289451783ed13e5110e50e8151138205b44d343ed8e5a06241f643758a262c3c58340e582a20dd43968009028609540728559086216ac2cc86d3143a110c23694c7088111b60a88375143a1e7412a8a53030e2c62221c79d078e0f34359929724fe1d3c24e8c0d11bd05460048a1e81cb00240a8872d146e15040a185ab0b32095400486d300560f1c00c83cb079a29640a887290a1203f452b89b90afe039487b90f3085243b2218c4310a7614dc52c4431946e14e451241518a82002450e825507920f2c1e6846d08861e143c685110a1205cc289843108960542236c3cb079a1dec2c08508888715041e583cd0ac251fc28887870a2610c44c98009143a09540a8c46d02a21e7422187e111be1d3c2c486b314a9054600483a3143a095452c88c7149229fc2b287a50caa23543ef815101ca26e2236c993074624144f987a9030a11b4a0387e1118e29244cd85650cb222a22b0c3c9079a05c426c81750a8215a400483a3143a16642d38647298e144c28087990ca627cc2b087a9030a11b4a5887e1118e29942b188a88ac3002450e8255146e2894513879d0d66158c37f4541801209541e483cd119910c61b389f2841717ec55a4009886200245cc85130416049c2a08a1d13e61ea40c2836708da02543ef8837076e0ca44d9443180120f345fe890882d3009c00c8643014d0026504800902d210c42308a0a886300240b48255086215fc5888a0c87730954506400982d21ed42c2816927fa284c50e85130012244c2b08a33121a24144c489f3030a0d9c1dc8b3a8ac30024289816914261cbc2b083a3143a09541e483cb079a1f745a889f30f521f8c52284e1080638f4530920b10661b949419287086a22a23f1c7dd120a05a23eec0090a2605a49fe8a130fba265c47c8bdb0fc6262a3eec0090a2605a49fe8a1307462874417891b173e2f6c48786590fba2212417c9130a2605a45098a1d13e606141b384e114220ee63d4812d0e5e15841d186e511ce222c419883f105e22a41dc82730689244e004851302d24ff4509825514aa28944888bdb14761f8e71e888b0fc6110a3eec7a913e5110e23689f28013144c5098a1d04aa0f241e587a5001221f43ee86530caa110c51d487d943a09541e483cd13191f7651283a307920f2c4428acb1475002650e87a50a2605a49fe8a130e5e15841d183c907960f343ee890d173e21f445488851066243c4738009122521f61e483cb0ca61954221890e8fbb27cc2898a13025a28743ee83670f4a19bc11689f705424ca4042893a8fbb0f241e58acb06ce06142898a13143a11b43ee87df110620dc71e88e715ae0c8c4e1416984aa05a443e8a4f14d2258c321896e92c728ac2948339004e169c1248245079238049f48a3f13e6263c227836505224f9a43ec169142e27cc12a89990796466c448888310fa38f4428896690fb09544cc8a1d07920f34512887d144e0abc4e083231f62190c1b289629333145454b4967943a095451d887d13860c8c3218fb106ca259a4c6c6e50dce27123bac44f17dd174e14c8323263515e61e483cd0dca1b9c63f4169931a26642b28a7b0746287412a83c9079a27cc0b48a25145e28cc61e8a2b10fa062428a872f144e15e41578891209227020b4c9f3131a266453d85d314261dd428b844f02d11dd61d18a1d04aa273c64c8a528ba71dd432a8a7114d60624227812d0ba5266653d83a3143a095451d8a43148a28fc511855f10fa115428a872f138615d43738895113222a446489f306462cdc33985f6931b09541e483cd13261e347e943438ada02cc1a148cd967a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd362f2821126fd0d0e1ad83570c6a526a160c6830d164fca12bc39102c509562de85b5226103f607e91e923fa10a48f740fda3f6480421691ea81ef40b45bf404380121cf43a092a0805706640cb874306bd009e2998750804316fc32340098012268a00cc5b907b5002600480210032009c12a84eb13e60a7c585837718aa4b02010c027001213ac63e8a1680330d0c07b80190b5600ac1e683cb09020b042778513004e09540048a111776095c50b8c7d284622544118b2d275626f200cc00909d6285c07b802704aa006463e8bb680330d0c02180271422284c506846b18fa095400480210b32168400c83cd247a0cd4392812306664e1c49b81d91fa103de1a180fd01ed0d0e271800881fb010c00484e9079a0f2c284877b0b0a2e6458783c90956120401385ab0056166400c80fd0db60d0c1a684531476243c7678a48869b16ac2cc86db003200ac07e8a5314f23b3c48b43438b56166436d825513e60e6435b8fc724c2294c35d8a7881ef0f2402183cb159603dc5088a13141628242138a0c81ef00241e584e51756285a021c00909d6285c4f9844d004e19bc12a834d1f8e0a641bd837906c6010c07b846716a223e41a1897e81ef266c49089ef01623972021c0270cde03dc63a40278772010c00480210b422864309802703b60cd40428222804f00241dc8a19134609540158021004e00644f99425089a0ef499f8b0b06e90ef650c80090772509422689f3134609543218a1f06f63f1c1ba43b9808624dc1dc83bd004216840ec8599003218641e3938710c50f1e0918043126e0ee41de80210b4207644938f630b32186499a902c877b00842d081d9275227cc14a89868773286449b8021008616840ec89f304aa00241e489bd1c024ea45058987015619640da827d1016201c4118835296a22e450884df142d0dd62758a16869b095419cc7af1a05097612f834c8087286400486ef06664eac3b889f307920f3415782550b5600ac27584e904ba4ebc3308a17141a0b044d183392606010c50f8f8b1919097600484e927560ccc37780270b4e184c7bc82390772047c1ba822504ba090a1dcc0090666041ca7b43758b5600ac2cc801901fa3ee4a2686da854711ac79e42738cae13fc33d425789d6002212ac255001227cc0ee83190b5600ac1e4808509d6285c12b8273143238043098a0b044631dc0d98f792756261c16093d5067220345dd8a0910ca3b72139c00909d6285c0c484e9141a0f3427186fd078e0f2463e943919e6225c45b827320e247dc8f680770faa22c4a7a867884e728441e6846b0086284c857836912122ff450f425784aa00244f9808509d6285c3d781890632310c139895f053e0a4450c89870c264fa4a128225044e11340cd857d04ae201444e4273978a002412a808509d627cc1398a19053233d44c34273978a282c18c80091886095404284e9141a0f3427189f30b5600ac2cc801907961edc3098c770dde4eac64a8727058254b419c8bbb00862824201925684ab24dc4f98327134508e63db86130e4d070e27c84da82d7213c86941698f0e1da20a8c6ef062900260048a08808728442358bba8013002411c816904aa05442cc81c3298e15642d3804282d305440b5844d169e05a460041c382d605442268b4f180105ae1dc8255054605ac15181c30772002450e82550b5616641e583cd06ea1b4c1e8855109021fe44f489ef0e521e9c359827286eb070c1dc82550b5600ac2cc83c707960f3436c83d106ea49bc939849f29fe43921bac1510c860ee40e185990b56095436c83d1077a09241e583cd07a64a3c253837521e10f4e12483cb093612741ba90f287a30f1c1e583cd24e24a3424d9290877b00ac010802700324cfa1bac15d29590a8e0e183b904aa16ac2cc82a3077a1b641ba43bd878e0f2c1e683bd0afe49c424d928c877b0f1c1e583cd24da126c943437587964a2c2bf92908387002411c81c302a22f6c1dc8a1d04aa16ac2cc83750da60ef435994c7078e0f342ac857f02ba0f9a1deca6d080629221bac1c302d30dd42a6816902a10dd6a6381508547054428994c682d7144c1f58b9902d5070e00481c3047313bc5dd41c382a2070c1e48e008387070c5058a1d0772100c2bc89f307a226ba0e1ca690806290a0a8c151143105ae218853506ea24820a8c16b079a0f2c2408151077216642d381c30c8e192c39c838f04721da43da83eb078e0f349069207093647ba11cc3c707720f346408255005600640ae80fc838709542d585990db1054622081c3079a1b7c12a83c902a23f4a0e1c1c309de00245dd41c3801211044a481c30472115450e83b913e60f4415185990b4e192c0e1854507790f461948cd2877b28743d281c3088200244a4823908aa0ee41f58575112a23244f98299074222442af8747077a0f2c1e683d30e061c1c2fc86730be60ebc45283d124c6496427986970c4623c439843d184aa16ac1e583cd0aa60bdc1e8925b24ca2394279898e87a728740e1844112920ee44f9829904aa1ae41f6855307a60f421f6c6af0386110412a83c9079a1da43be8fd2847316ac2cc85a70b4227a411c89490e1908e639c85ab00560e3c4f982a118f208e44a043eb8a52147453443d391ca25f21e8c009014a255a151c99f071e253a0e1c44102a305440b5c00913b90546572815104c6) (ReplayFast.packedGroup 6 0x120a013c36306361882009c199032e01bc015897b0026009c1c08357026623d2009c01300560fac19a85ad0b36253436a810906390fae1f580128057004c037802b07d7064c0ca83b5810a086a1c5c539032606540cb83eb224900ae2d6859b005626dc052891f06f2042418e83350da90c7629c8195032e0c72015c0a50055042608e85390332064c0ca8197088900ae3d18319076a0e2c0c2873b021226b4015899d29622692084c11d0326065c29c8199032a0424222d2ab05aa0fae88a826f2211042646d883711821e8c66681090e990f4629c8195032e42ec859826f21550e2e1da833511f614e42d6859b032a065c36a838b12390ed61bd838111f504260cc81970e521cb41ac89de80df004c0378109066a0ed2084c109076b268450385390b5a166c0ca8197140a1b541c5c6b5063b479c8cc826f2381047629c8199032a065c8d891c504de4612084c59b0b5237d4309864680df281c0378959140e0fac4838387134101be18e89d880270474009806f140e2764084831d86de2682084c931080214e41368193032a0c7414b8a0110a227e41c5910903ea416c08480c3231e10cc8c9438b8a72064c0cb826f03be445218ec193126216a40ca866d13ea1b141f1917323c101be0098401023a14e40c985a9032a01bc14a831d014a11146f1885122fa449433681e30d8a41ac8f083e31ed6476c8ee84290866288218ec53900de0a5408e85ad0332064c2cd85a9032a168c0cb897b12aa009c3d1917d1e4e44948d181b504f207844a883b5022620d44b594d30dca1dc44b9406f823a252c491892f0f46029449c88f3030a52c2013c4db12b1004e08e802700de004c1e885430416159c01285a90b463c948ef8423088a38041c594c6802701bc013811d12b225ec47a895506d206640ca853912460c740da8951022625ac6e581930b36168c009854b8c3219b2009c0090b5a00a42cd85a90b461eec232854b28f225a4247801312da11ac92b406f823a14e40378dcb12b225ec491895512e21e8c1b4855f0312526441e88350a720e9c0cc8195032e45f48d191c5036a09e413b833f12a2534c0b785458dbe23aa037c11d00de150e0528de280df009c03783d1814a241a037c02700de029448f406f804e082c3d1814d106e230403780a507a1150609a948c87a32454297890a841714e414a80a511e505360cc8195076a526418c8541127d01be3d18027023a01bc3a840ab88aa242a037c72d014a240a013c11d0a72050c6f180ab00de009c09489d9125e279c2998c86804f04740a18de3015601bc0a6883d11be009c29c87a3030a234414a892f295224fa013c9d913fe1cb43d08026829b1f8408e81431bc602ac037814d1da627fa0a6c7e10332064c2a188d1106e230410589e70a66053407187530d5e26743e383d1226d082e3f0820b0a8714e414a8ed3127d082e10585330a7628b218ec5391b960f4a037c0ab023a11142b381431bc614e42d485a300de27644978295298e0c7479291df07163802037c5431262064c0ca85a309ce13ac4fd8a0500de4e8c35990388a871e8c0c28bcb298d082e468883711821e8ca2540ab823a050c6f189ed015604a4503894b0a720a542a1820b14ed150e2a1856d129614e450382950b52168c22294c710a23804792838ba4420e2a2a1c94b0a72281c14a831d8b524c9c8ef420b8f5e08b2055c1290a260c744ea80ab14ee14c451a40ab940e06140558a470416117c222420b8416281a055c185129614e414a80ab089a082a055c539015619641d38199032a51143e4886701fe20fc2a1830e841706640ca811314c6252c29c826d0b4616143be87b90f76043c5408a7d06321b94105431d940e252c29c8295032a4bea08ec11d129615144ea8199032e0d5c099891f0a7206d45038295032a45f41bc89b6823b06640cb83570266047418e890706f623ea18ec11d070227c208ec539063a04740da8574863b06640cb835702660d643948545005614e44dd89c9125a23fc14a81850a4e4d8208ec195032644240cc91850a8a15d42b2831d05aa0b4c8c3919921560cdc38d811c8aeb06640cb8357026600ac498893d11e61e8c0c2873a8acb06640cb8357026623ec0048195032e06641ab813302e60d643c38729005614e42d6859b0b52168c2b291950aea27f44fa86470aae004c8c8840313f2117c9624575852a06149b04565805614ec2938a288ac3139c2ac4545833206540cb835906ae1e14676454386320eca2a0c321272e273229cc76d130914d69cb892c8a2306640cb91c7067646aa17ec34105f60bf49a444ffa7de0e52279c4f30326065491b8193032a48ca279c193032a17c491b81ef03f6442a277d13d22920b2485044df922a0d9c4f344db86d22552255c4ab11ea0d9c4aa44ab86ca0df4481446d92ea28041b289ea8887064c2cd81950b461864392821a888316a42cd864a8863062441d442788aa0c0a204d26922ae0b5490c43ed8332065c1c7915e87a3038c16b83d087d706640cb838d14350f9e22a853127cd0f4e0ca917c823b047462e43d18332064c3e2915a805704fc01543cd926224944a1892f11e60d9c76843cb80120274a1643c99b1a114c6ce43c780120f1c03d9414878f002406280af28290ef615a835e82070024a7b8103020a50521dcc009010a14f21bac5bd1f11)) (q (ReplayFast.packedGroup 6 0x674012402983ba000c1b0853913ce27fc52083271cee2024403882b106a05341d9876b280500964f8800306c2094a009c00306c214e44d889a104f626a2001c539032e00ac03781090452468c29c806f0212044c0018013004a16a4148802913fe4e4c4fa842313f215243ba89fc8213044c00180132726044c00986430026000c2d48025084615240158539032a065c4b0896512da100c8dc919104de477a07fc539149a27ec5288c2f12d101be0018199032e004c8af806f021211349fe80fe821314e40cc81970026457c03789eb13b20a644ef8003004a16a408489e727fa118421189e10a9209cc4f241098a7206640cb801322be01bc4f589d90532195c015843080df06640cb801322be277c01580030a7200942d488f7272602944f38423023a25544ec85490522279428b93e68057000c0cc81970026457c015844d27fa0424037836501fe4e4c08e406f8006004c015844d27fa01bc4ff89f52726113c4fc411d93ce278422789de821304244b08003002600ac22693fd021225c422a844f12ea4e4c4b2402b805619bc089c109088100ae0848199032e004c8af802b08da000c0cc81970026457c01285a911ee4e4c211854913b614e41b289f513fe27e45f789fc805704240018199032e004c8af8539004a16a44aa897511ee4e4c4b88965084625842a48bef00550426052800281ff27ac4ef845513cd01be50089f508aa27fa015c16f12d900a600980030a7200942d493fd08be27d4226842313f215244fe943b0a3a139c4fd40178326065461881232059000e014800300560472001c0290006005c1e8402b8056066447d81970026457c48180290006005c03789070a7208a447a816f12320a640c982d3224901be0cc8193032e46c40379114805306640cb801322be00ac48188fb06c6241a00bc029002e0c02015c0130332065c8af802b002635d400181130f6a05bc0a785850ec203fc12487470b36168c08e838b063a16ec084869503421fc44598ff30d7d053e2cd85a30186110c30a4113822603fc6ba816f0026000c3da8199032e457c29c826d029e24bc507893112860f3409487ad089a08b42898584829f064c0ca8085043d044e0098199032e457c01540ff9aea004c0cc819722be00ac0b780ab03ba064c2cd81950b46152a055c539052a0a5c500402b805627641bc899c80570d9c17d4003800606640cb801322be00ac0a78906805706640cb801322be000c26f8d7500560d9c222402b8332065c009915f0006137c3d7820b0abe03fc089802b0a720e9c0ca8903123202ac19d833d0cae0a648bc861f05f20eea089c113120e000c0cc81970026457c0a7c2fb13b1044e001802b0332065c009915f0a720e9c0ca84df0abe082c3d780ff0226240c47f8919067a195c14c80ab2872224444e88a5107e1b7c188931a822706640cb801322be000c26f80ff0f5e082c29c836713d6195c14c867f08aa277a07fc16f1ae9000e6ba801301fe000c08988ff0c8626ec29c89d105320f9c4df41139aea000c0cc81970026457c089890313b206640cb801322be14e40b789eb05320f9c4ef411383320654089918500560cfc6ba800304ee082c009864313ea241c13a8a01029e4cac1154277833206540899185055635d41e98539053205bc4da4271a9324cb413e4113805635d4001820b023a14e413b82790abe004c1d3833f05560bf43218112841706240c3890682271eac4da400381fe35d40158199032e004c8af8539074e06544f38915139a04a408e816f13fe29bc76881850f5a195c14c800322fa09dc17e40ff9aea00ac0cc81970026457c29c80ff13fe279c48a816f14de195c14c87ad0e9220fc5168199032a044c52e8563032e004c8af89e70a720e9c6ec85130a6e14945288a670e6e223c53986e50ef20d0408e40ff81fe35d4015820b067e0472105c199032e004c8af820a81ff00ac29c819501fe09c413b917c81ff35d40cc81970026457c07f820b89b6240a07fcd750026190c07f89f104161ebc04a420b8312082c29c40ff9aea004c321802b0a7209d40c480ff0417246448586570532082a07fc1890a7206642988a310cae0a6407f8341238909d6483853113e9082e22a883a82df190c00940ff8abe14e41d38199032a1ebca4c883d106a05bc2a288a4805703fc1f58199032e004c8af8539041625646e5802a841703fc009853904da190c1058907126227fc50089f5030e260432b884a8417004c0c981970c8603fc2a18539032a0adc13a818906ce2464485820b11e6195c22a911122ea07841dd42b781fe150c29c826d032e245445e8367234503fe2a183eb002614e40cb80ff12e227fc48a83672346190c14c8a6e81ff150c00980ff0c860adc4838a0113ea04a40c385310456224c3ef814f05f70db44d042b78a72064c0ca818904ea0d9c48c890b0cae0a6422a85110776030c15b42758f5e14e40cb91a30532246451881290a62025207fc3eb0a86157c0cc81970026457c29c83a7032606544ac88f5095606243d7812922ee46c48d1827501fe05bc41e83b706320ed207fc199032a03fc17d8951065e0c3a2a1c3eb0332065c009915f12aa240c4f38199032e004c8af84db93b211160c38199032e004c8af85390c86277c4f585310f950fae1248d7480df0b4c859402b8956468a009c0130492) (ReplayFast.packedGroup 6 0x107c0be80f9024a030c27483190f2605f43c0878f010a2d7c3478cff27360c52151c653029304ac20f85690286146c1f284111a5e05242748daa829315a43728cbb0ad230ac3c987810652044c58585f1276105160908e908257107c0a282a30286162c095851b203504ae0718567185a0e0c2b385691b4e04ac6d78c2d1a6217d40c2883d0fc20522218c2d51d210f2620f85670ad2198c6d38db30a3e366a151c657028a107c2b682a301f219a428a8c291b3a363465c83c91a560a7c32a8377086119a620f85691856366465d8d2f06ee19a2339c5691d623a6c61f8ea68cd3107c2b4856d0a2a36a46c78c2b1a5e0a7c2298d008547159c6d78d310ace30b414f85691b4e15ac6d280f91c9e0a8c6cd46638cc614ac28a8dac8cc7368428c8d988caf107c2b3856908562bfc5518b010a46162c56d856715fe0a7c1bb8d008ca7107c5734527883e159c2b485f31b66369c2938afe8be717cc582851915f917ce28d85331b59162e20f85670ad22af20a2c5690ada4cc420f85130f121e042b5864d028a1da41b08c9b0b16101c72585f327fe188c3288647201a0bac7534651a04a0bac758464789e212646cc46238ad239847358c3f1cad101e2038e7b1c720b54724458b8ace15b465f8cbd17aa32dc3118c9f0caa06242c54407880e3ddc1698ec28be7144c0a285f28c4732fc2298cb68be7546c263452388a62c0428d8da88823107c2b485f3067b0cf42968ebc867b2bf428a8af8851b16940a3c5970c95051632685690ada4cc420f85130f261e240c0856b02ee171c3b1864b02c616742d2862d033e52741ae8491268a05143f4800f03660a3419e8fa71e16051c291433d867a1e240bb835d083e1044278851b1e1e148e5688aa304522aba19ec78902ee0d7420f856915fa30ac6878c71028e08a477f41458a2605dc0b185690ada4cc420f85f1067a051472d8fa31fd6145e0a39512828b144c0bb8163085610cc0a2442b883e159c2b4856d1b1e364428d8af6828b159c2b6936d0a2605dc0b181450823107c2b385691b4e2bfc27881471f5d05162f885670ada104420f85690ada13c46d48afd1b1e19540a28676867b1e240bb835d0a26058c20f85670aba15b46f48e611f4e3c2c7ff8fe7028e0f045688aff15462bdc58084cb067a1eac12684530caa19f220fce23083e159c2b68517085610b4a8d93548a2f107c2b3856d2a363f242179322883f188c3c987810d1e148c2b685690a2e107c323951b1f91191e291856d0ad2145c20f8f370c46226c036866f0b6a030c71080350406180445787d300e618de02980550321188e291856d0ad2145c20f83e31f9210bc3448ffa8a4710ac21686230d121e4c3c085228c4710b4215889b2a363f2c3108c9b1d35188679680c31c2e080c036866f0b6e00cc3108f0310024fec7e280551df51886019824b11121c543f586210321148e7e583e30d1d145e2ce85a50b520e2c29185690a5e145c6c045238b3a16a42d2838b0ace15a46bf85231b0d18863fb869c8c3f16cc2db8ec28bf331a42978c6e8be7159c2b485f316122bfc28e8b148be7159c2b48e190056366a2f3c641019e182422f427d911a09f22ecce3d089e220c44894608b5f11449be45ab8a5e0c0a2d3c8b50ee24ac204dc13f0e8637fc1ad809b261a12022d0c199032a0cbc9cb45358332065429a44f58a4e13d2033d0c5216e0b5484b406380ce018a2ccc7ab27f1026e04d86370485095e09982568b230d94680458d8caa162e14f883a8b13456c16b91368a8f027405082fc8a83151c2a044f5825613d483b88da8b031214965909c8afb07dc2db803301db01549b78f828003000400680ec88eb032c23a406b8b4617942f1806b005915e6042868928c915d66918a0315b100963d4802506461b9c0b345658f021dfc0d9824103064a8c08382fd18f6076a046c08d1535158e2f3937888ff11fc35080e08013002443c455f80122ada2a5c0090cd1151600487f488e30024238403f801200fa09ec0090279150e0048c5080970024025445980121162027c009009d033e00480ce8a7b0024959451180124cba27cc00928a1137e00492ce89b7002436344ab80121baa236c0092541117e00494168893002429e444580122b8a220c00915c1108e00486e887d700244ad43e7801216421e9c0090b150f4600494ba8263002409843cd801252f211dc00904750ef6004942c87770024a4843b780124c621dac0091acd0ece0049414874f0024979438b80124ed21a0c00927310cfe00492e6867700249a3431d80124c2a188c0090e650c0600492b885fb002495b42fb80121942040c009010100b6004802c85f300242d742b78b1a4482155c123186109f61208eb903de3a3a13dc7870d1d03fe07f89e284f305d462442778b36168c30d4275830e2182055c0ab141d09761b088d284a7077c27c422d826e0ef2115c81d0bb1082e3308776834316f4224416f84124fb203cc13900f1053e6e58538829b023c12e411d8cc6170a089c329181104260fe94e280df1a7c42a402b8a6e4572014c1fd21f100963d48b368027000c29c839300260094114895c804b23dc0cc924900060d844ec89e7031233cc0cc9249272623dc08e401383324924001839306c214e447b9393002600a4012895904f62592012c199249223dc9c980130052))) (q (q (ReplayFast.packedGroup 6 0xb720a2c1450256032425c81451cea057a0a2cc9b028a3b0c7df82e505910b6e0fa8f4885930b6c73d4145828a0b2216ec03300a6078c03a42c999363a5417582c885b704840af414599360b9c174814485af083c62742cf8256032423484b1096609620dfc5c5271105de77483be82bf057c0bb8f99037e3dec17383a0837f057c1d081bf02be05dc7cc8569025603242b382eb277a39320dfc12b0ece03220bbc15f037e3d3409580c902fa1e3c162800f03660c54958817705b61d942e386a10256032425c86da82ef057c0df8f4d0d421e3c0be82c5001e06cc18a82bf002a0af42e792bd074a1e240bb8b1c837f0b5c16782cd02be0b4416e81bf0743326c74842dd99363b0a0dfc12b019206fc38d84b927390b5e0af82dd05ae0e847bd8fbf0256032425c8e7487430b741d0815f05ae3e641d2c12b01921d9478643a185ba038c154812b01920e841c9c5cb26b506de09581b701910b76154815f0256032416482dd1c9a0e4c1d0c1b7080d0e4e3f4838d8b8a4d6a16ec12b0192130c0af8c9b024210c47cc414582be0512164ce5102be04847bd415f9936057a162c12b059203220afc12b0192159c2b482c5071a0e4c76182dd1d2a057ca2e4393858a0e3417082d91f7e04ac71a80c8858b0b1409580c9001e0b2625c812c858b0b1418c82db025603241c68765269e12e438c87e905be0b2474686a1188d0e361c68ec305c638e21c6c2df05c239ea162c3190f1e05f40d98315025603242b38569058a12ec1c682e105b238fc7df438d858a04ac0648ec305ba4d7c74a42c5863204ac06492b109863eec74682c51d290dae16b94e0868b0d1401c80351bed0d1672b80311c2d0b6e16d83451c9a0b64728434585be0b947bd42db9d2238e416d8e9486370bcc06642ef83d23fb2151ce4b1fd50a6e0fa8e4484cf00e4077909107ad09662b4856b080e392c3288e6a844f1a4c34a82271d6108e62b585691ec2392c7ff42279d5a3a32105c4e9066d07ae0f581e51d11066e1968cee82933d847b284331eb504b638c939c825704ac105878903361e0428986430ad215b49988769025a107c2b38227029210ac29184c1095a119c7328fa91ff6145c807422782921042105c19b025a107c28981770ad217cca4683c8825b04b40cdc26b025504b62b3841f1a6232f40cd8d1106c604b42b48da70ada3ebc27893311f4d066e2b3841f1a6204b465e85691b4e04ac0bb81490a4e2bfc1c794b906f23bdc7d784f11f4d0526052812a825b159c20f8d310ace107c756820b1a2232f42b58da502560e840cd8363029236c437287a9025a20d417780a515fd04b62b385691b4e04b4397856d1b2206042ae8829114a0d1432a8659044e36bc9ec8c7282933ab40cd841f0ace082c6888cbd0a261e243c0856b0ad208e46d981490ed2223c60541498ace107c0958cbd1d5a082c688819b047236cc21085691b4e0e4c20886cd04ce052211cc5670ad2369c2b58da5101e4eac674420b82561e240bb835b071e0e34293419b883e05f42b3878f06320c4c674831b197904ae2b3841f025635520a4c149080e12bc0cd84f1201a0b547b0419ba04a0b547b441499d4e13c47588ead095e101a0a2c1451c7104ae20f851302ee0e9409582a3047203e412c816306c20a6a095c3a506d60524095820b2a36066a105c41f0f2606042b3856908560f0457e8adb09d219645818aaf04160a2c56481b3064652d44128899110250c421a9412833704ac1d2841f0a2605dc2b4823901f2058c1b083e5010a05dc07c816306c2124c0cd83bd0ae20a6a1ded38303ba50241078e9b1bfa530473f419b82ee03e40b18085194a124c0c0819b0d1203120cdc7e9006e226c2db819b010a07740c082eb018a087c310876303660f74719952503210e96095841f082208e427e8569083e147c1de93ff26a614542b585691c9e3ab4605853e86d70e949ff8569083e0e9415186630a3e15cc2d381ab06d514567118672877b0ef428a8c2b033a2e521decc29033a2e4a1b5c5130f261e243c085670ad215b4998858b1c9e056c28d80030ed20daca2692491002023c95894930779162e2b585690bea101c2c58e4b0c4517d620f85691ca619cc31182d30e3253f43508f690c8e3d822d3c5730ad2107c1d281770a260a8c331851f0ada4cc49a985a702c61fa43b1858b883e15ac2b484071c9619cc32882eb0b15169e2b4856d266204ac28987890f02159c727815b0a361da41b5863f001e49240d985a68b17191c8064573883e0e94151823909fa04aa2b8c7930f024ec227ec08527fe4e740ee86fd0c260cd444d8f811c1a01b440d43a5854608e42b880850a2605dc07c816306c206049c184e9065e0e9427e8fc6874b0d8420f856b0ad234b46978c9f0b1634d466b83910f4e1b941d28cf88ae30a8c289817701f2058c1b08239083e096414dcfc71a310966289817701f2058c2b3856d12f215c42b98361083e159c2b685f522822dfc14d82588beb159c2b6914116fe067465243e58b160f947e3458b9a5e146469b43e5883e15b46ad8519203508e618c812b083e1e3c2b483e50a3e162c28a8d2b06520c6c1938d9f19ca08e45c9458b86321e3c2b48d2f06520c6c1938dab19ce2e5411cc2390ee2184c0d9800e8a3f32ec28a8cb88a3715a47d38f9f187e3eba1f2c3190256) (ReplayFast.packedGroup 6 0x1f042b6803b00023dac02080cb0ad615a41548e4b1fd64cc411c92f91dc2017416b8f8b1e7a07cc4508eb0806f032c226856b0ad208e4869814908660a8a007c15f01dd002e07785b90015003601b8f0e8003388c000400b8062414a000c04103ba04b49e58001113601040f58ddf019603bc01c889b01d23b9c422886b109222cc421884f0f8216d4036804100620644007840508663b0c1f782270016003402c80571ee21b0c20a82670bf61f9422b4001819603bc01c889b01d23b9c42687db10861f040368041006207940c88405086600041f7412d808207749e58ea71136032c077803901d23b9c42287c300da04b2074c0ef113616d4036804103ba00e4065842901d20f6c42287c31c464f2c0d2812d9c4e3cda075c5690ada4cc480640e9819603bc2148041007610140f7812302ed01060778039019604ac06485670ad20104074889b0b6a3b9c1ed84290926129c2a88e230ec24032074c04101d603bc01c80e907ae4bb42498145025a3b0a074c0e9007501060be804081d3069410b80e8834b032c07784290ad215b49988ea682fb05f4074c0cb0ace15b459f4041808203a40a281b681d3069402088450f86210c40980eb019603bc44d806d0b6a180433a8e890196226c33a86fd007600c409580c90382084c1048f491e4603a43b084b117423cf418d8f1e838315b42b384b50195069642287c301de069444d806d26c50696020803b034a06dc10b8b9a836f03ac1628ec2834b010407581450e323b0a020c041028a06920d4c8a10075069602081b7034a210c07587c1019600ec2b4856d26623a9c21992f91cfe08445c8404181d621143e181b7034a03bc2dc80cb113601b47c193630e023a24421884f0076010406585690ada4cc479b8f230866084c86981a91de906de717803a834b03bc2dc88450f8603ac0658ea1028a226c03686010cea3cca0a2c03b042e2dfa075c56d0ad204ac0649331006203bc065885705ea124c25384291cb24032065c0ef079e00ec09580c90ace15ac06580eb09da047c24984b9095205120bec0850075032e07783cf007605f408f80cb08d206dc24e80eb0289032e01d817d023e13a437e856b0ad2032c2448691034a06de0758e64834b03bc0188f7101d6404a065c0ef006204ac06485670ad2409473585b91a2600e42538747019620b20bec0ef00761c6444d85b5023e1fa4075829c82ef388c7c3414380ba0844a0040efaa3603bc018856d194e15a46568403194903be7118fc881d7030c01d40cb8286155201dc03b063205f414d81248077326c018812b0192159c2b48f4f02ee37f470b85bd00760a6c6fb81a501d612e42548e331c4a032c0e087f30fe21f6445981b701dd07060bb812b01920a6c6fb80eb0952389406584b91c661a4c7a78e17034a326c6fe803b0b7a00c41568ea90256032464d8dfd0ace15a43a3855702c2070470840eb825603247a78e17053637dc0d28c9b1bfa00c42b385690aa6050c0b08e1101d61fcc15681c184a2381a075c0310fb203aa0d2c12b0192129c24e8e33096238920bbcc9b02ee07040d2812b01923d3c12c429b825651a40644259913618dc0bb8c9b006204841a287e904b207f497f85d684b300c409580c91d3616d48298eb109623ab4761815f1d1906962b3856d034a096475541a5825603247a785670ada069412c8fca834b16f40d2829a859f124c42b429d806204ac0649053201e12c4756901302be3d920d2c725034a00c42b3856b001a015409084ed1cb6124c8ce429b853600c42de8f7d03ea3ce214dc5670ada0966344846684670a7422d41c1889a51020dbced51a89063609580c91d6212cc71c417782fa05dc071812482ef326c7488e0d025603242b3856b1c9a12ec276812b019239342598f8b006600c437e81770e323b1c7cc8f810d26410a0bbc0330062226c03681fd2879057e2dc836a828b00c47329013201e424c7e540878d2a0bcc20692cd0b9101d62cf86d8806f3ab477c40319936057c09081b7028a0d840af812b0192096401880371d8638e424f80750dfa1c9444d861f010e3aac0bb8f4f1d3505de036812b019215b475188450f86205c2fe408780da032c24f8ddf044e05dc74d8ea310862124422887311661f0c23a84730d7a17f4265808682ef04ac064856d096e3afc6ae84331d4d021e3cf872b02561574338939e80eb06dc12c80371c723b0c24f803107d20b3c0af812b0192159c3c78fd3096e048c1a28e9b1bfa16e402a83db109a1f540384037806206dc12c815f006e0bac2dd87e9024605dc1d0834505ba015424d83db109a1f5414d8074806f00c41f482cf036e057c09580c90ace1e3c73d8037010e12dc0bb889b0c3e3f4c37e8123074207f49b841778256032425b85670ad61c942764087836e00c4167815f05ba4e442de8123074201547f681b705b500c616781b70ad615b401883a507fe069471780e911361fa41d081e305d600dc73182dd272205da018c1b704b20f140a2812b019215ac2b68ec3044e3a841e18e39034a38bc24f80cb113637f430f81f10c6e00c40438843077e3a6ca5084b70b26161a043c18d0f7e021c036818d0fee227c3df81c1046609b41308e82874b06dc72d82eb1ff10e860db8e3305d637da16ec1b71fc60bac72b42c980660b24a5341b7828a06dc0af42c98f9e)) (q (ReplayFast.packedGroup 6 0x1f343fb8c53202a4542200c007068603b610c828e800f001c12588012a360ffc1658401049a447c82285b5040600d45a0828f0cde087c0768463213a503488c40ed84960934822820312ee03b41fd91188803001c12588012a360ffc8ac904d222a16d410180351e0a2d04884866f0802118c84e840fa81a4542200c24b000e4134400951b07fe456488a8f052212080c165897708020fee2f79014800f200406189770496546c1ff82cb0686001c126911f0cea16d45a0828f03ba083488185db0c0222ac3e083fb1c024464645840da5f2446a1fdc28f00fa2d0401e80bd018620040018249142a1a3c3bd84071e0e0fec1fe837101161442003c801018625dc125951b07fe0d0c18c9159222a19d45a0828f03ba08342009109142a09bc3478c57000e1ecc3dd85f91f6231a2203c5930b3a21ba1c4c3891a510ffe8a7824d222d0dd62c981da85df015401a85b51159092e1ba824b04a20d0c400951b236a0a3c10c820f20ca45dc5a086890c2625dc17783fe86eb092c1288801237e546c1ba80c320ca16dc0fb906716820a3c3378463043e4274a0691b686eb20041a1828f010a087c1ba8405865e54321f2c1451e950dd6125825112ee46fc832857d236d0bbe0fa803300a601cc3ea884d0b7a0dd41778de709261ae421791c1158a46f21e7c3052a190f0602985db1df50d0e40083c0847f00f402e949b011e16741a1823e87830f041e78003051e0f94749951b229e1014112821b209a00d45a0866f0d12455420391511c02322c8a9800d88520032203c5e50b7e427445d84d510a2032402595068803454470084011916454a0b5c03500e61f34214816a880310a42da8f83086605ac45543e5851e0f041e7800304963bf41f285bf2a3646d42de8405043641942f28b410d021a2434389770802427445d950d10a24bbc315812d05f11016042828e88071a1c01e8f6b07ea135c26a88510fae08cc95793e08803170c8db8c8b00aa2b0c8dc43ff98da0a4469343ef88520bd21dac3b506b90f06001828f07822d04309822501864a9432e84db07090f06147824d04a2200474083c1075e000c124810107ca0fbc343951b222e0ffc0968191226a32721ffc689223a18242df82f91a3218ac214911a87df16fc12483e98d6218521f2d477051d0f7607481da87b7092432643d981d20be21ebc11900810d0e001802d03b604dc15a834287830f04128824d1002444a1eac0d300590f3e1e081f303ce07fc1009109209a050c8ac43c1a28a092c40091b2856f0f0415b43c9a9b62f8216fc2df05c644ca0e5c1cb29950f163ac81488787012c284415182a20c542f0861487830bac41043bfa29247440ef918a877b079c0f9910a876f0bac86e43a5825a0afa1d0d2050ee2178430d436b8e0a132443b853319450d1e025850e80870ea40218056858f0d1c16f82c721990d1e86a82d324250b6616c82c723890d166588ca708a632ba09dc13b026e00b219dc13508e10c6e09880bd00810bce0da832525bd0b761d5810700810b6e058804085af2f0c2c4909a80cb01940308040858b037c35584ce858316f41a3415582fa055402042ad833a44c2154c2a9055a43f425090e6855b125424b90ec8553351c87f42a38bca0d3434383b505f21bcc02b429d827e0d741ad92d528f61202031c78d0bd610641fd40018002018a14dc0010ac5099e00082c084b30004541423980022312119c0011321089e0008994842f0004461421380024b72108c0010ff5082600084f683d700041ec410b8002042a0f2c001091507060009420836f00049b241a980022cca0d2c0010d45064600093f2831b00043cb4183800243220c0c001284d05f60008cce82ef000440c415d800228e20a4c001198905160008c8c825b0004352412b8002525a077c001076d036600080d881d70004a2140e980024dea066c0011d89032e000833a81930004975406d80024c5202cc00125a1015e0008798808300040c1403b86322b046d1905c806f0004050809d05fa02941d680b10306525c27c81c51cd900c600086a31f09003e5c08b7f16722e245b48775170d0036219805510da116a005cb170be500060058001019603bc01d80310ada388c01b8f6b0082398472d84290866003c0068de6801f0004007803a808304ac06485690ace124ca9540378926000409580c90ace15a4a9587e88017388c005829b01de16f400080cb007600c42b687e91cc23dac2148e5b283a10cc006c84510d608cc722400b800203bc01d800b0b6a16e444d800d001f228471c400d807604ac064815d114204ac0648f951d85002e000803b081e15b401d8f6b1c4600f400080cb01de00c43c9800b069a050c178800d034a3a847538e39031a0f5421988431026213c06690d31d1a3a0c069808f0a79003601d814304221e4c0c093372591002e2b6803b1ed6003400581a91d4100360d48e7e8017388c0d480cb01de069475383d525ea4be2000c00d0002100400580ea800303bc005856d007600047b580cb001a40347fc842908663532006c2c50001002e06580ef001600342148e23001e08e2006c0ef0b7200e425383db108a21ac421884f0f8215b401d80011ed601040ee80cb089a00c42b48057001e3d6c99885bf047200dc0a492f9001a3b2c0cb862d0bca0be43488f710dfa185c337845a80af) (q (ReplayFast.packedGroup 6 0x6540d9824100ca00b411680bf01da01cc183848b1e9508b60d982410106001c124827b080e060c23a822d072d128625084ad81060a3a251c39f072a108431c841f02891286124949d0902020c0038c9b043e08940d98241073e1ecc3ac847507b909ee3bd827a893f089411185cb1eb111ee23d84d8800300041fe449783221b642c986fa892b01940e9414181da06a40a0448b836609043ac875f201211e2240c083168111d600382490eb21d7c23a447981d2060a23ac1b304820c24080805681db02fc020408381064fa404180ec84db19841368539075a18e43d9863f0eb211ce20f805688e300041fc44698ab6155c254848088af2dbc7e38b88850709b429c815701420df211ec7b10301020e0418007047a1d7c3ac824907b20a0c31f826d0a7218b41d6866100ae107c229c3ad02ee4ea2141c3ad17da164c14180b105b60a2c16e9164888309b429c83ad00ae0a2c20f85ed03b108f6124800707b2020c1cb839f047a19347a5826d0a720eb405893a9008201940ec80a106010ed6330826d0a720eb43db84ab00ad0e266a48d371a724a246a1428789460aa213fc2a9094e4682041c38901064fa211cc62901271cf417c4083871218b41d6800704920f6413f8083050e024c1eb4083876a0e24124827f047a198431f826d0a720eb404182fd024614f495e8239043910fe30286f505f10ed613f8249211e09fc0038249073e0e5c04183b526ad09fe64d827e886b32746918d210a321dca1edc16d1b0909fe1248007043e09fc11283890cc20f6a218c52f0bb110ae0058fb0812b04a404a439381b24dca1c4c3890726001a210c395073e1d7c1d293ee883f1bdc37982f8882b0bf40204411848a1694161440f8c66015a1dac26d0a7209fc11e83b4881b1bec02b4389810a0e221a5c34b07290f6e1d692c904220f661a58097206d0e2612493c3016208941d6800710060e2442343b18eb21d7c02b438986960842003cc9b000d0df61d682fd05b50d6e0bf80c4861b03140bf90148617000c220835c85eb12ac39342a3822e010214ed227245610a4916424b8466089c327420383660904096830d04660be2040c5570ab6012c9e3407795660f6c92540738366090402083010305006609b8040800f001c1248853000e000c12480810072030c00c40398b7e1a2409994c510050066040951b00e6001c00c8039209a453c8ac80350b6a080c33793fb081d00e600380190102198463d868b089a0eb4001824901624fa448288bf08c603bc4238217050219841d68003059e18fc0a287390bda1da42a5829d0a2604b412e8cad157632bc2628c9c8033546c0398007075a09249e180b1117e200c077824b0c96426c826914f22b2171c01c820322b6129c00c884d0faa01da125c00704924f0c63d80031006211c140824a8103001c12482a3010209449f442cf859e0e2456c42cf86fe0df457a42a3a652001a0acc15900810a7e00180b10a9619849f4946501d6211a140c0b101420ed2128c66118f600f429e83ad0006211c11c81370602035c1a6835b0ef61a3a125c24b053e2b641c18c9c849b21a41c2424b95e20df469241338b7e18b414040ef808a03bc046806480e7001c0018249049618b41268661108e04cc2df868704a24b840b9807284a31a2434385bf108e198431683ad0006179415182f928ca03aa099c24d000e546c9d48007049a0f6412880c3081a04cc92880c320fe00cc2db866f27f6503492342178b8e0c2c327413384a20924125808f07b2030c206824d0d16211c00386610c5a0eb400181330c9e0c2c0a287390ed217b417c812d01d6492409f80a7120a01142a98bc3059d04ce2e3824d0c7e0944124824b011e0f642268847000e241410b812706a204cc09f80a7008a2f0c4518caf13062aea10bc3d9049a001c48285c70c7e165c125827f04a2030c206844d108e0eb4032804101de0bd410b8f1085eb09441ad8bc308221ca417a8caf196a32741d8938c88230d6c5e18743114632bc1818c9c87b3001c12693a9049a001c330868f0496211c124827f080e0f6406243db956610421ecc08f000600f402e802d026e1592185c63f0f66099c3aa83d8849b092c316800700060924058841f049a16fc140c2810c910936a8d824b108e001c058862d04a20eb4124808101861934325840d0e8e164c2e3830b038a0894077824d24a241fc92990db00660bac014924711761344926849f087d093639c8249051a094412684790f6a1ffa185c41502e2459418593748103092c00380b10492317c1ed80c5011e211c1d680030882020411c80d726e90a061d682810bca100220fd46d051509360ee824d06a2010406b84ce849b4dd49248bc3027e215c24993bb0aa609349c74415811e001c1d68249025601040538351008a2f0c5a3829f16ad0ede1db92608823497c2169254881b07dc0fa9082880318541ffc4ab01950ed617e812a86871d6c0c8424d894e0aa2125c00727d2001c076c249117e51b4401407381d60be42f081450c9d001e5a0800704960d0c12486891002546c4bb83ff0596100412680ed28ca411401a828f03ba083c304910300a601cc3e687c1076a0dc404e9245202a2ae42069118876b000c1da44018496546c165880107fe001c5a0868906864454200904d006a0a3c0ee820f0c124424029826f00e6) (ReplayFast.packedGroup 6 0x31845bf831f19b9032e896917f03c24742009c26d2a36181c34085bf049218e406587670c7209b4a8d86070d0216fc344800d000e056c9c980e719160ffc07e80131271032e6ba84ab07e6032a1e2c6810b7e092424f821287230ea4020426d84da16fc0068249097d09b6136815b04921a24343800d07221a1c76480e707890e461ad83c484db092413686810d120f6c2df8d75033e10d41ca426d801a09244238801072209b49d4949d27e905f6022817c86472a54544832315150f060248edf298d07c60f883c087f710cc22d869921a50fbe16d8bc6811310a431280890866105c97c438b836a33721bfc63500ad0dce5b78d0117110cc65b783391711065e38887b7032e39f402182130c6a1732177c00716de2e242c88b6884fb164c79741c1820e0eac37c82af0382015c06e827c85030d5402b427d82e2137426c8507091d09465b28b7d06462eca126cb6f16fe2e2454685310bed0816102827d01d20752041c09d0142055c041424392662dbc5bf8b8f0b562e220b5d12523ca41ac0fe816a8407178437d4181812e091412181370cc214f2077c8471002023c140885a81d703ac694837319ed03ae1bf83651a19003664d818103ba02140068613044a087c19881b3048203ac07794652a1e4a94a12815d153d03be003866f02d606cc12087b700061a0ca8d80ef0c5a211c400808f05020942075d50d27f65092014c007049e418c8d791a705ce00a2006c2ef001a021410f81b30482060433781dd2a3603ac0e383fb01df001c07741c7849a2002075c00d2a360bbc042821f030219bc0ee800708c6427407580efa042080c12783ee81d70214006821f0d1602fc341846505de06cc12081810006092431688471002023c0778217070a0a040e3863f0006001c188838b0ed204b4075851304ba049c64e8caf0c062aea1f7c0072042419c8d390630b6e5032177c00d010a087c0c0866f03ba001c0b582d9a48a4272101d04722520bbc893416ba24a479483591dd0b6e00cca06400d840602140c0866f03ba001c304820f27521a24a8d880106b60b641a79245202a322c0069105208e4444894912b224e014c219816a801b001c12791a9234a469c831906700190b66003824923c244948be906b23b6014c2de8fed1ede124c217842923c6477c5628f17012218ac6b08c80840702140c0800303ba089410d860f0c1206cc12086890d0e1a041018421045e0e12101c6892a1e1a1c340951b0006001c8f09125239a476c2108203095a0b6431583ef23bd1086a3281b304824ca41a3425184920dc41c287390c7e03a41ff423f84a208fa209c0071de2093c742434f800e44b412791aa845f18e431f831108e50606124834f0842021419a841303261edc3098223036609042e58683093e015c0c084ab117e08ba24fc7590c52193a117c61304461edc117801b039a098426d849e8863346c6948d231a3233dc2188d2088430d3c3098085213d0d3e64d808509624fa41248421044a087c197834f28ca543c13d84c30f6611e21a7c1b304824fa434584790eb20d3a23cc1b304820f7480f84788843021492284b106c2001c12485f10c121a047ec8c8b0826546ca32835b065e10840b0943501fa346466e8d591aaa062460f44c3836609040ae8f4b03b60c146e344b79aa631846aa8d19185e341225acabb0a6232ba259c1610ba9127e7a593e9093d08be0d9824103b608bc1ee44b1849239f41ec88010162084440080850162023c12483d9032e03141be8689294512be2e581b0895b0c4c251877d0f1a33fa236c12d08d9128e20f8312851f107ca08428b8b7e193a0a7d385192a0d1a0a6c347043504ce04b824481070bf4076403983ea07a48864007851e00e4124814f0106001c05885bf117e177c1458803273605341da8132851f00e414744a1817a0f5a237c09d02b60284073831b88920bf418d44598c52084a21ac3a909450f6e5bc9464878b16fc6b4861b078a193a1c6c3d1079a0312148c5c5287d00e6003824900720a4408a804502b60e541d4839c8523020c01c8335042a0a441c683e301cd0e3604180070492120201cc085000e020c01c838d043606cc120815b008a0924149c117073900e61488293010a020c0038249283e03141ed838d0072086a0a9c8ed08de102c0a943dba9ee05ec0428c95270a020c003834719824d6c10d43478bca060a148c249010604040429245000e1a24343951b19160d6ca32942b1002104c18c832f024210840b094c707b6020c34386890492184c080860f0c12001c1a3829109be1d8c31c838b019211640d293408523001c1b0829112f20e2421a8d268843067c2104413810a543c1ad81a9018a104ca0f4291852231bc6368c6918ce3344620448b8466192a240c5bf279a4cec3af8759036d11d6076808d808a02321f4c5bf07d100fe01f80e701b1024e1cb84c680db0ea402b806d0125105605881da80330bf400c4407817a00f4098809d0829020e04184ac85371ecc14d80568107021404143db8a720a444f842938a720a4c1ed43fd81ae0e921edc53905222802133c5c704ce1b6a1cec1a9014d0e5e0c8948e85370a6c1fe86f107150d3e7a586290c9e172c10f8183069e0e749a64307834a4dca116cd0919c20f6c6574083895a001c25081570142020c4008c9b013a1204124821f044a))))) (q (q (q (ReplayFast.packedGroup 6 0xaae0ee933905550c8603281d685bb1ae48fc42c3813a028401640398072417c0ef9050846f47848dd925523264554930823721b902d62c98595016a45940958244853f4fa405893a9016a45940959036849f2a841bc8bd283e30c9c1968cb2836b30845de8be718324c6c0da81f08497309c1c08aa0847f0dec1bc8aa683c307840fc81ed2211078682681e120b508a638587090dca1ad461a4089984a02243728c1c842f036424741f1a65a4f520e3cbd117c63f0454c416b89fe0e7a075c24101d607b40f08df881330b7404c83d082774184609832117e903be1d4813a81d7090470581e31d1d02266028c25179a2a82012c1b5004900f612080e8805330147e38c2080270c14554835e801b09240069353001a004c00180eb0c7218fc01e951b02d600a43448681053e0d6c12788010bca178c1c2834e805305ac01e80eb0c7e18e43d9801300060034124808908c6119434180bf191600a49f485cd01de1ce4008844080531a0ca8d863f0c721ecc0018007049220048108413038e40b424282170052449c89581f10bda03a40a2824b0e6e12dc216912e83e31ecc11781d4838f2dbc5c48b7f06ca1ebc1618b68811305aca8d803d01d61ecc00694652a1e0d6c9e4868f038e057432f908b168602241a7416baa3600f4075863f0c721ecc0098003001a001c792816b0d121a0414f824f100217942f1814905b2380439b930882d700f4009800d000e19bc8f2816b03e100f60758013001a030c11f93e92a3608a4209834f007a050c20183859c0202266458088849f0ffc9d14089811234641bb8ca4807b0d3ca8d803d0f660924347827b0cbe45bc50a8f0719160dc404493fd0a9212da114c23f27d2030c01e80eb0f66004c00684210d1e09ec8b7822881d7004c0758433053e20041c2824e853f1a1c2df86892752179414f424f8026001c219951b23b603ac34491e10cde468c1278e0123ba322c1da91de849f0d6c2f190148113001c21a824f224e44a48958089220910d68d284292351006601e8019005910ce00680eb084208fc20986810b7e09247a5864f08b24e8a210c23f27d2050c1f186890026001c79284031c02322c16c44038492100a16cd1a323b647848be91dd0112477a075c0eb084220041c2816ba752004c003866f05b205aa210c0eb00260034003866f27d240841c281f1a24a41ac0b585b7006612140f8917c81d708fc21080c304f600f400982491e0e03aa210c23f00264fa4061827b007a0034114805d086908a600391a3049219b459c82291e0e2da211fc0c300260924400823f27510fee3fe84a2827704ec1eb43d9a2ae42040fe9266878b14bc21042c3800e51346ff8a8d01ca2e1a136c35301b60b0a126c3ab060200b402080db062d08f60168ab900f103de027845c8107008c55c4063971e2ce45ae8b8116922da45c48b850f4219644134013849203dc24180132a360934041401380c6092407b8fb70906004c004801300c6092407b84831f6e09b43db93c91e9600340038333073e07540b0815b09d21c7411e43b588520fea136c12300131edc42c80090b8e1c9a121cb73089e2dda07bc0f70026018c3b182430c7e1d6431c83b50ece1edc006800706b62164a32950f0d1e1c9c0ae908b09d2048411ed02d2a3643045c140f78026018c3b182430c7e1d6431c83b50f6e003412486832a3608f423c902d01ee1c9c02b94ef01cd090e3db8d89018621620bbd3ff01cd03de49a84aa80c705dc08383ab0492018c12187d701ed090e0ab839e81ef09b4031824901ee05dc645951b020e0eac7a58013001a001c16d8bc7048505de136924501ee004c13d80f704da5194a8d8063049205dc126d42f01cd05de64580f70492018c7a5826d00260d84006950f02ba05dc0ec902d0f760f120bbc26d049203dca8d8013001a001c0bb8243a05a12cc07e8b7e81ef0924031848301ee0eac041c083073d03de232844d0492018c7a5848304da004c006800701ee090c3c5808301da20c4499902d049903de232844d0492018c7a5826d00260d8400683d927d203da121c68b08ca113412480631e9609b40098361001a114c07bc1d5205a090a031c063020e0eac00987b308664f243b3826d001a001ca8d9465248a1a3c0ae8c8b211603f407b4063886609b40068063066e116a237c33d1b4e366c2908afe867b2b3419e445baa1e2054092429b840a2a3c2948a90840b14b458f418b8f523762031c00d066e004c3d9843327921d9ca63875904da0d840068249040a116c03188510cbe4e4c0c5949d1aea039c14d406386c2004c1368767298e10cc00687590f664f24102845b0492322c266846f293a018c5a1814504f2143c007445b801a001c7008b7f167e0dca219c767298e1d6431f86390f6609b400983610d06116c1d58057083e0654816843288b711343b394c704da004c006845a88e72ea42928a9288b7001c19b8447007700eca52444786c20dca21ac00d0492422c5e384390d1d10ce0068007089a0dca210c53b1525105e5a58b45169a2d5459a877516a50e2e5bf838b18c10f6e330916e84db092406180bd07b609b405e824901860f6c009868f0f060f5a1e2cb7f167e090a136c79507ad084e2238b70802709b4344801306b60f12021c4ab0085004e009826d2a361a042df8249093e50bc073821287e7) (ReplayFast.packedGroup 6 0x35546348b891a462bbc3d1853b090d08ae6c38d551a46342457787a3296108a6008826327d209ac13480a500c609ec091946506b60d7424a902d17622e5c5bb8a9316da0f14106c7a3030a501a0e5cc691712348c14a82d8837b19042f383eb047a15620dccab1052a2a4a0d1c22d1b0d065e115808080c700443218062818f06f46594081848206ec16582a70b7a068c8a687ef1c0a380c408826f0549018e00880a50356000c03183190c8209a4131820d0452048408d8081089a1a2405f868325a61a2c10f80e7072e0104063813707660e940e6823906b1031e3fe81b9047d02069228c8b002209a432080a3013e02940ee856f001a51941c68081018e0624a8d81cb032e25e46ad8fb106f63f0455d4197832e49d20e5c6d708fe523a0cbd16721ea4a5436e84a70395020604081970c1209ea12bc5010aad094e38288771a520e1c64e424f87020d9c686423f9f8e34a464e8d190a5e1dcc6934229810a018a106c33500c5078e392833680c70044321806283af15bc6ad897906d23f0455590268313144c005847d0311071e2b78d5b12f21e841d18fc1159d00e601c90732302078c89741c3a34209fc93c82a881d315bc0748430831315bc586818880c70cdc0318003035709ac00840638e4a4f2c031844d0f6e0c64008863b0d06190425581210e3a13a49ff81ab017e039c1088057024e070c0e3835304ba075655d8c9d070232d20e3c2590371070e7e38d2904ea2b620dcc70510ee09743678d2883570294008408b90ee2512031c7b70ade0c6400883c701164f2413d80a7002a19049c384e302465194816826b04c60d7403141979fba155a0c4c2b30a5614b458241458f4231142bd410f90e22dfa074c3030bee02d638282951635004e474823c802302d434480130022021417680c5015a02bca0f83bb079606e205ac011010a004c2578224811702cc428865f248a18ac347808b264a1e0c2af40a7a7921a3c0328a9e813747fc7b5940e80b709bc02d408d836609040ca87b70a0609ec42c800901d21c9c350810e8113301412780288027003418c8011028a11342318465065e0cd40448195036602d40c4809b006e004c053808c83132f7c61b8c0f17e630e45e086e706f62fda0b3c43f00ad051604481b304820194008820d041e0cbc062946504f602c41ee8439030501960d9824100ba519403240cd836609045e3940104f603a205acc25180a2f4c6108be7182e1b9c17f8cd31542306c2a780f904ae4c4a044c145063200340668011010a326c10f85f1016a531c270854d180a00341278088816b0034610800d180a00440428c9b043e17c40a2832f019a0c640c480b5001a30945e98be70dce305c8a08cd302ca306c26e8c1c816b2144922939327c5026e04d8be518262f4460a8c070dce51849ca902a8137309c7e3943106c20dec05a8891176a2f5c5ea809b10be2f720a2c0cd063200340a285f10022086410a832f032e531c27384e107824ba484a8c2517ce30145e9934b0d4e1ea411486e702ce494c842915b0b7a45320cbc5f1184230945f38c27180a2f4c5e086e70d6a0e6c42041458022021409dcc9b043d033619a8011801a004459440c181c60ada05acc0317c60da45e740a7847e52ac60a408d819a2f4a009c1c717bd00460ee80c10026029c0d580eb016a17940088c95011a20c403282db03ad02d606080a703ba004c0d58145001a02a4196813a8153070c891904b03d2441a053c013028a077405485e52745006e0d9824128ca0fba008c013028a07749fa936b0022006c05793e9014e02d49cd40a981521a2400940a9832e0c6406092450026031405791ff075607740a28d6904ee17fc9d4800d005e02a4a6387bb09ce53f40ea81012272107c113828a83ab309460c8bd305ba306a054d141015103366128c171842514c6134013818207740668013007607547758c9483ab07740ea93e90cc202c49998c7b008e094a0eac1d504fa074a009c0cd036609040608197020e0c2400993e90cc202c416d80c50d160a044234013832e0c640068013089a1194054cc21177a301414a83388027041c06681dd036609040609245001a5194062827b178e06a403280a901d2004c3d987bb17f2308460c8bbd180a2f4c613836f0cb20a541384253816a029a0dac08d0545065e0ee8337028b07740da81450c0e065c3308685178d065e0a28253032e4fa2129c1450c0e06d40ee8689178d051606081dd028a08be9e5803a828b06d40ee8333028a19842f44145866605140ee81b527d222fc2e6822f0dda0f92117c1d9053e52720a2c333063213ac0609245001a05120dac0cd0d1206d20e1c1c304a607d40f99058836b00340da80cd0c1a13ac060924503ba4ccc19341b58e4a03320c0ca9d077505165de8c05052a06d2066c0c1205a07749a940c183ba01ec1af87b301820c7c0ca94d907b6179411793f481830d7c3d981dd05560654a6c83db0d1e030431f8639024603340a2811907ae0fec0c040cd832a1e1420f80cc86bf077418f94d9032a01fc03d835f020e0d949f480b105b6025c077903686cb0c7c0ee8f4b28090d7e18f811903030774a6c807f00f607640e9859d27d2060416d431f82464ea4006831f03ba0aac196c5bf0741077e8a381df23110c9e8a080ca863f2f9c5de831f1809032e1df83bd0195)) (q (ReplayFast.packedGroup 6 0x118c42880b32a0e012e1f380c4801b0024006833300120eac008863b00961edc13193e9013e066405183010c82107c02b831505ea023435080bf08be042c0e883b280971edc0cc868108d900360048011013e066405183010c8218ec20f83ab001a4814039812501a60ecc1e381d10d161a0c025400d8022190c004818f191609ac13193e9013e0664051830100ae4f2c05286410c76107c1d5800d06320c1407183c700ee007415c80d301b6037c15a85f10192108c3a285e30a160abc969851301fa21dc264870512f2061c06381651a3d03f611b81c70395038e1d5868b0d0607ac076407780120c1418c801104d6027c0cc80a300ae4f2c05286410c76107c32183c704f6007415a8875049a02f4816808b04264b4c03b4073833202f402e8073008102d60fb924081031aac9dd930e80e7036c1d94057801200440838085065e1684092863b0c82107c1478afb01a60eca004c0570012009400880810c12029404f80a3010a4914176810305fa15e41be80b5017e03b403987912576001426e84d9253e00748ff400589da00140c040b58022028c04f80250012021417680810af20df41ad8347014f09a410d408180220024012826928ed015e00480250022184c63286130f6e009400880c304d2029c10e4039974e2d845ba40098022190c01c89330012015c9d493f5003a17941a6801127d2097c12d93db0cc20eb401c80a50be2009405a844d0d1a186c10485c1242a32cc071808102cd038e264870510ee362c3738c88816b015c9d480090bca45941a6801a810345148e681f520f1015e02b8681001101b68e6829d021d015e01c893300ad016e06d804080af015c00486890022098c134826b26d600e4052802500b6322c1f18081016a37fc2348203247248d4214923e80b71a1c34493d280af00e4499802500121a24008826926d6032c1358687007202940548ec9128e016c7008c8b039a02d4217842908d248e201cc01127ca00e2025c057017e0044051809f014a01b402582fd089201640a04043848207b40f38e04807f090479081e91c1500e6004936b0c1a181c3db8011014a009431d868104d609a4344800305f21514021803f06b6064409680c9242a012ca83855710a2105c054803906d6078201fc009002218ec30687b70d0209ac00180430d1209a49b583e3013e029401280bd007e1c6427184e9023e04641e883f50ab6039c2c78e0104b2541c90a8ca500ee03f41d7808b12f2032a01fc0bd0012004431d860d0f6e1a041358003008609a41f1809f004a1c6403d84e9023e0f44073803f04b2134c90a8ca8816b0a7404584c9016a032a02dc1df239d002600481ab0006016c0f180110146027c05283a9004a09a4131803b1bfe051422680bf0d061a2c10c8b5f04a24364191844904061e84071814b054508661d48397043248545ac8b55168e3f04543421987520ff41d2813701d9080e0058472828b09ec11440098f6e06ac001805b03c6004405283a9004a18ec320826904c612ac17a803b00121abc226868309d2015c3948b890536435c0a28b8e83c70044061826b04c609ec001835906ba036c1e34009800621643db872726ba00220b6c003079901e6109805f96922a345c482ff16dd016e0128011001a01e4052805b27960e64499803b0116451491790790b6e1c549148bff229a461a02dc011014a01e4012800d0cde09ac134826327d2535c618808b126646cc8c391cd00b6017c91441679266059c7e38b7b16b62d9c5be816d168d043e0878d18839b0fcc68c41b9a276443a05ac44f15aa02d48e781a5885e409a089d24110ba4742040cb5f042501e63db802500220034337863b0c82029404f826b04d2098c00193e905ea01e406192d3007613a4040826680f31abc00187b70a061a3c0678c310cba197c5f5869f0d92022c2ad93ff00ee0f0c5cb8b9d16d611bc86b9054804b0044321802480c71b94089402580c611943dd8025075201e404d812328ca069203cc1e300f1009603187bb08ca009404d812328ca0d6c0d2d50f018a068e00880a304d61a0400185e7079a04b40d2812101c1026e3dd94c708ca0044051809f014a08d413d80a70cbe09ac1348003043e01f405e84450379009603184650f76241428194c70022027c05280790be21c941f1812302420d6c92284e709c2026c2ff8d690ab2080c123932703560bdc06484fb004a068c5c18b8f171a4a74359938e834706e412781a305b100963828024837334a466a8c571a3e349c373879d05e5068e14a818518da307c6254025951a2bcc5568ac7004a2b6203cc063298e1194008809f014a08d413d865f17d6190413580030682139c1e380790ab1065e5468aad15b21c1414a866c82cf2d8c5d88b55175e05b45b640938372236c0c2853b28b5018e008826b0006065c031860904321a24340868708be51941ad950f025a069409080e1078d018e0cb801104d6098c13486410c76029403181a308c64b4c06180bf0d061a2c645821f036609041158dff08d2059c0188121066a024c27641678366090413580030146027c0b382fb047203b40e68137076508ae6918aef030a08aa0d1c1970022098c135827b03460c2c114d46506b9068e0cb8063066a068a0cbc1e30022098c9f482690c820294031800d0cde08a496980c30236065c07681271b0e) (ReplayFast.packedGroup 6 0x3c7f69046805f18f4001915f039609743aa875b005e150c0fb83430d361a7c104871d1fa5082640f830c830f1d6c0c386d88397324c64e836715750436173887f23e500960e18024801b0924134826b043a080c051809f0c8a000c18c82fd024208ac11f8243066a0cbc276950d006608240e5801f078e51942e1810d26d21b6415e800d03860d12121c48518d600ca11fc22b092613a426e88bb041108ae10f902d235a115a104c21d006631ac0ee801f039608242e1897915d203f44a98d4a83971134076822b097a049c2ba41099fda4132011c023207a04240e5423d8db2025211cd1ad00bf017c5bf421d84823a74749914d1c1d080e9eb8cf480570cf40154201843a080a015c201005500ce892906b006608e211dc405043d08e689291e520d61f448ee4237994233f41b68ade846b087c19783dc80874f5c84e8043154a0a12119cfc71a39024e049948e83a712140e985e900c2112a03cc07903aa31720e8c1d1098d08b68af94b9026e2b4a0e3c87f038e08320b4c77f02d1071e43f81c68457355c68c8ae71da23182114d2d9066d087693190df093a493a041c48926e6020c5e44219a15a008c81e81cb00a6538a109c0030c8a0c443b4420da29e485c16a92528413492c43f9154840b06842dd85b72501080e1ec915710fe493a015c33d005611ba100c46f0a3a14dc58a41ff97460ce45ba41df986637fc987400b8016102206ec0dd0a09074698681c28017002c8b882cd2445036e06d82be839b07340e8916b05d242820d6cb45150e0d9c5a34023a20249ec87d849b21d5005600a80231ee606b201cc2ef16510046008803883031304a7e40f1a1ba455492580f124b904f6167813c8223060499240b9822202e460841d583be07520fcce7d06fe17320fbc6cb0da20be20faca9116ea2e8c10285f683af075c65441f183e607fc82741e783ce2dbc5a48329171907b602d82be804f2c9c5918b21004e2c920f5d0e906e507a60ad80030a8d00062f1800083cf07c4693832b1939078e896906f03f24742038c03500e1077e0ef8d29070e2b62071c5a501c5078669385fb1a49077e1bd837915e900966568ca5193a31046588025194d075e6568cb5193a32ac55d846b09e907461738c96839b0edc8aa41cba1462eb2015c02b1611071e17382cd243d070e12e82d6838346b419840d7800e035a0dec00911c101060ab804083570eac02d948681af14e4491829712e9016e06b805a812b070c15484a50129068e5948c250bf6308a0cdcb4706722d520cbccaf067232720c8c05d1ec5036e06d80d707220af20b2c165224642e417591d8831f32cc5a485fb1961062e17282d323890626892887f23b5061e5f88190830318bc2074167910e2c4a0b2c2df212e0b84862414b840207cc8b441018202089a0a4cc81091a019a0a2ce092866199c20c40c18e6a2c4a05ac0b52291024e38b809280cf0304033413d84963012096d3d726ce292a094c87b1749043e6b88b8305423472081d373190103f66a08d5481d3473c85c849d23a502ae3b680aa81cb16fc30c859d200d038e2cb8648819f2dfc6ac85fb1aad03362e3875b091503262c986b080bb536402e94d701620a22063c5a5086d02a605482e5059a433a054d21b05a6438204dd0c322620b4c8e440938e1e08cc09e408785c6021a046c4510b190096228802481170274141407d800e039203bc76d047501b600393ac80871db419f403f808600fa02bc3ad05b500f6354826c805f06cc01e4025853209ca009c44308ed00460cd8cd9064a34f2007d1f3224e0bac85e400da4c2492c25390dc801300443218009298e11943dd8011001a08d413d87950cbe190400780c52a1e06ac05280a3015e000c06780130ac1003e008800908ca003432082350cb6197432f827b298e1eec05280a3013e09ac001800f013601f421181bc801f00240088465001a09ac13480a5046a1974a638513120a2f1c007802503c630c40cb8b8f16de08345b4400f8012241400682350cba11945e3801104d6000c05e809f0146216403d824c801b00242758009120a11943dd80110c76190400681ab018a0d6ca32950f000602b40518269001e068c1d3400f80220024232800d04d2098c052863b018a00bc05781ab2a1e51941ad951b0c8224143dd861b280205240078357296e009449980a9011601b2007c0110012119405180c500060f3405294c701a6037c27388b50ab21d0c12986a722b6494c8429199271e0b22006c08500120044232951b298e09dc05293cb017a139c08f855901ce0464025400b85ce0b4489f4009801200349d580110c8606ac00180090756041c00580ed017e118c00880a5001a18ec320868b0d06546c20f80c704f2038c0908257213a0e5c0e084ed098e141c018400b8012041c008809f014a003402b81ab00060f1c00e86430c761904131841f095a4fa418b8485019a38043cd877b15720d642ee8875013e2ae418c93cb00060f1c052812304560624005800f03ae03a2005c00b085602340498389240242348b381f500ed0236049844f0119031e2518195061d025624c828724f9024e7d88adb012a33e2046cfb115ba025467d4077878a01dc7d8824316ce3d5c5454077878a2ebc5498b7716da062c094809280e741ec0fa9148801b066400483ab0022028c04f8301001a))) (q (q (ReplayFast.packedGroup 6 0x7742498009043e22ec038844d018a02cc04940718112001c0a581970062476c835840b23b900c61bb838315b1005e00b811f04d600c400b80f501f60d8400484e700ee3bac274861d00e2031401d8935079901de00b80f501f600c417683cd072a0ea40da4017aa3601dc04280172672039c03f8119073901de00b80310012137471d84e709d204542e58076822b00240188e3b09d2005c24084e7283e0d84062822500e1005e018809f0146002c042825f00ba099401883610012139c274861d1862005a07bd433028a16742d180f6802f46b40c2400b801211241768013002e24d2000c00918c60004005822280e3002430e844d00760612018d51b00120014018811501f61b041ce403180620024a8d800519360e7c07387670ec6131c08d930d00ae06a4130816a806300240ba951b000a05cc26e839f072a1d9c3b1875f026e04fc26380310922189c0a3403580e200d47fa40dd81ba318a0c5c0e70739062618783130bda2f1a0c3c2c709dd053e0a78b8882cf13a430e416582ce0a340a040d7832a035c61881651251061649984568303000445d822082e352fc9b382450e7e14220afc14f067207820aac00926522cc20a7cd850bf6360a09ccb21029e2caa03bc13900ed053e5938a8505fe2cba099c08529ae4dfc02e80570b3a04ca03bd4f1267601da046c1850119052e12a91270b6e47c20a1c4131e49038e2e380e28283032437d80cc8273032414694c50df60ec2087d0bb03164492080cc8102020252084cb2116aa2d1c00390b1204d038e14686d881ab40b40fa407383c607c403940b581aa052c05a40d5a40644b40fd91d0818f1e3496440a9828602a2060c719030102ee0cc83d480330ea400c40b78efa125a00dc831003502a671d814e80fb01140aa407781c64bf43de840c80c3043420e812c80b30d3c8f0404f957e2f646648cb91942331c3d6807c80870cbc64a403d80b60aea019cbff1496074a017d3ff0009009610281a122c616cc8b04023a3e2430c907815f239100866b885fb1ae500160918004803f1f5c238401d88c2233a005d50d27ae002a006d359016e02ec1fc400b808642742c9931e800b0034392801d014a00347ae800d0e4a003410a8005004a00ca002c0050f6a00342bb85bf0c2a178410a826b003e161405f820f00161da43c5802100b6036402c84c7012a070c65440218ed21cdc3c58003076604140a0401f8afe0d6c1134005801a00140108725084900762128020800b00147ae800c800b0034107800500170e3c1f683a90c7a16fc131809f01464da47b1817102e6519409b83b300d62a7421e8400800b02940068215041e007c135809f000600bc2bb93cd0046178c2f094652a1e0d6c2e18a9d19160ecc9ef8033001611ec0018215041e0c64197800503a20072005c3191fa600ac619800b003900ce2df87550eb606da017c71b0e42182c109402388ce02fc051809f001a08542bb93cd0bc6112ca8380230422009609080e6804705c409c806a803f00342df87570eba007c1ad8725036d007e00687570eba028c04f821503ba092405f87250b7e4f340db85e30bc205ec0dd80e7059601ac06a887f09b2390200ec1cb003d003e0c1821e801b0034007801d0ec6030200ec003001e092400e8269014a008c0ea821c803b003400780030b8e18f427387b50ec21d542c284eb08c222d409084e10236029400e86d9063a061c2cf869f17e209e412083f701c206cc54e83b2803b09241d680b111c606341348c8b00de142400e8201004a2b9c6a785211aa500960128d6d0a4a2baa012c51d0a6e2bb200ec1cb003a42946838363046d007616680a905ca40ec38a90ca801f09ac1248269014a003c00e802518d60754121866d23ce06245a486bb171d009600e80c71196003c052826304d2003412483ad1ec64ca40588803041213840ea803309ce0e4c090810f0afe025200ec00f000602941318269001a0924322863d09ce007409084eb066e107c012902d045200bc5c1402584860c148af81c3039500769948d171005003e00180a3013e0bf40528269001a092418c81dd065e087c0d98241004a232c06381d5001e54340ed803300a20074030806507e2133c23081df041a070c0d081550926071c084400f814a06cc120832f0006028c04f82fd0632015c99480b1038a003c0f684e109ce013c0e181d6804b09a410f81b304820cbc00180a3013e0bf4131864509ce01dc090803d08c2009201ec7b5043e06cc12080650b0a1d5c11a40258f6a03b42bf87690e6e00f4012407785fa015c0588803038a013c03b878d0f0e11142708dcf0d5907de1c580cf2305030606380c109ca4d420efcca71962327462082990b5d04369eb88d914950036131800c81fb14dc2948aee81a3449c8f881fd20d9024e6a580fd08aa359203ccc6b06610036052800c805f077c10c400d84d609a418c800d005e087c81691ad00f100be006826b04d2000c0d982410046031c46583190242075400f81c3060a133c0f6801d0829008e06388cb0126030200fcca51962327465784b5084d003e001811501da03441d9400d84d20c64006821f205a08e2006c2690242039c006826b0006092418c8203005e0c1416283cf2a6637fca5c8137045a541c0b9946507661134233805103a6112c01181dd066a007c0cb9041021a) (ReplayFast.packedGroup 6 0x2403184e100ae019481683210b3e007c081406596fe2dbc8748a8d170202345c5405980b205240844063802e0cdc0278007018a02cc05780ad28ca4ca4005800900aa00c4031902d033a2aa4182816b2249018e87781ea809f005c9a9804e80bb001c6b98d71195217ec156404f8012005c18c804f034601742708bd3183a30146128063154101762268088809f048400593ff01ce002400b861d017e0c64003804f00ba1384230857f00de015c90490a5263a063c0678537033a2a3202bc00700ad0176005804f0dae005c19b812127fe039c00484ed0df20332027c0070242002c9ff8009002e046c18c804f08c215fc8608057995234746a78d711aba00c42d7404f800e0cdc9ff80e701da002430e844d0632013c040830519020352027c0090c3a113402e4019808a0a4a00bc00907d2005c64d8224802f326c1978009043e00649948065002d0066197821f00ae546c270811b036609040d481210016002405f80ed08c2160c2bf819f00da18c400c834b00d20c1c05b8171012a070c027406d824e0c64005800900da306c6128aa1184630145e98c170a6e1e945f4406da93a02fc197821f2a3622ec0d9824103ba002c0048007029601b4401878d0f0e10ec3268165051a020c08080db1792054c027406d843e0cbc00b40578236087c0d98241065e048418c800b001201b4058932900ae113423393d700320d2c044800700ee0152036c32f043e002c27681b30482046c090823b293a076c54f859d0b3e1bd400f949b09b20b14036946502d6070c02a406d801613b426c800901da4eec06e406984f20d540fc4059835e07fa016c19500d200b202acabb17a63274657806d195100f60d98241192a4e140c14039a4d61dc4276401f8b2601d200cc09700b60d44208401583862f4a005c015014a002c03d801501f2546c08c801f000604c420382c302c608c400c401f8012002c04284e90c3a046405e801f002a03e4a8d84930116010412080e704622cc4a6e8f1d1c863c847a180871e8900d6006810c803f048c005cc9b0015006625480e08017005404e80a101f2002c00a80f9014a002400f801928ca058c2a7864c80330054050801f0006046ca8d80f901ce03b427c8051017e04ac273800908ce11342a084e90032187418c80a5092600e48168069021a2cc40a5815f01a200d483a401f801213a400c861d0236546c00a80f901ce139c05284dd0926055c04580ed003e1f5c0498b31029647d48f5906f00aa00d200cc01509d2029400483e9002a006400180370a820c6427380f9001208ec01e9465023a058c04981390972073201ec0150032000c01b832f03ba046c18c951b01f2039c27484e7014a028426e84930012113405f80ed025600f427c805100b2001c09e864d051a050412e813880b330145de8c2318420a6419c4019802a0cbc08d951b01f2039c27480a50012055c045815d07d2087c00bc0c903b5005600480170756041c0d4805900f601fc04280bd018613a430e8071032600b400c805b002a048c03cc313018e062200ac25b002901c602c80c3017a021403f807b002e041c1d581a9024601c40ca802d0032016c18981890f1a211c9644071810a0bc40d58c310a6a0f4202cc00900b213a430e807109d20164004807909ce079c11c8269007501e609080788137476c01a906a80f301c400b951b192a00240024071802e016408383ab001201c403c8c9506661872038c017020e0eac038807981f60e72038c059002e4d4c08384e7192a0ccc18c83ab0352546c2498009293a01e4182805d089a4ca4a328155155205ac08a807080bb0224003805d066101e69a98009037a01ae81681c080bb065c0af809a80b3005c08383ab0352002419794f70b420eec0e482231982054200bc00900b202140b3801704c6016403c84e909ce030c042951b001201740c8893318d647448eb91cf03ee3d9c0d2814e802f016405e807f00f6005c00180ef011e006417e806a81df005c02c8079010a01740de80bd00fe01ec00184e901de24cc1b891cc80f3048c02c406b8266337a02cc0590146027c00b80032a36124c00484e709d2045c22480f5097613041dd83c700a21134035861d126604fc0ea816904c609a4401803b00f101ae02c809f002e000c0518117089203d41e684e905fa0024035413fa0f2489c91885b9006901ae134822500d64f32029d06b22fa014c09ed1db20d614348f241399f42065a08bc0092a36001402c411586e24dd409e4071a17644948ed82c12389016602c80711dd60a4408b80fb0242088c0d98241073901c600b800300b203ec07a83cd018a016409084e909ce002408a812109d20186112821b0bca4f3202cc4e7002e000c02c804726a64af42e285930b2e01c4a0f81251c761124a4e922103da0244a87800908ce318c1118061153d01c602392bd0b624d4c0ee84e72a36124c18c811b040e01c4226835b073901c60448007032e00c48ed906b2aaa45f202cc4e909ce016403881252a1e0456004861d089a00ec4998139021f001c0f5407184160166a8d80e709d2139c26e801700b24e140c0941f0012086c11280c501521fb423381ed00c10166a8d80e709d2139c26e801700120c6403884250fda043c06293290166526c0498089000e0162087c44d017e02240f68007032e01de018810e80e3)) (q (ReplayFast.packedGroup 6 0x10c0038003006e519400740078002055c045800e800b003400080a5002e004400080a5000e4d4c006800b27fe0284001800b001203149948005079a2cc464080df0386063c0114011800202940039353001a002c9ff800902c2022c598801721820012003c11b0632001c0008003006e010c00680a50012519464d821f0192060a003c00d001600049ff80a500120d840ab81610fae001c9fe864c800f024c00c8029000e4302006c0bf0002002c015800d00020294759801d000202740508011007624d4224401d801a0004052800b00121c74071400d804a02fc000811b0422003402081590002027405f811b0256029409780a1005a048400593ff003a4d4c81681bd21822fec029401d800204bc050809d005a02fc08d812b0242002c9ff80a500120cd410f80210362164c00e40258002004405f80a5013a02840059353004a00ae0f4807c804b002406b8448801b046c00080bf042204bc020800305862a7409a81590256048400593ff014a0024015800d004a13ac19987130e46119c0888032804b0004052800b27fe00ac006802500a2002c0048337039e2cc48608bfb0135003602880030002002c00481dd006e511c0e1800d21822fec09e402b840e4d4a010c13508ce13b405c84f90676166c2d6823d01fd004e0f48012802b507c062401380fa53240b6401180020bb41e980f300220414161401188ea0294000400d800e0f22002cc1b00ba2e0a000c005005e004c000817b008a106c1ad4001802600bc00280010016002400884e309d6005405880a30eda00341f080c5078e342c08c811f07ae04dc085805b0b1e036404981910aa600ac12d8021240248fc0f99166802b004427584e3002600bc0028009002a01ec03f8119017a0f5c07b8031235a024c08e85c3009645bc2cd81930cca30c2018c015023e004c0178031007e02a401a4031802213ac0028009006100d645080ca802b00442758013005e00140008009018a02cc0498035002a06fc0394035812600c2008c013005e0014000801101621db406283c70232016c13180b1018a01e40c8402184b6097c0c3803501e100460048005002600bc00080110072046405e803d03120664010403d8c3a535c9e58c308073004400080a3013e0024002861d002600bc06294652a1e02bca0f80bb0312079c24a81b8802b028c04f84f305fa005405e83d1007a016c0c494d6802b028c04f84f305fa1124a32803d078e125406981888023002c9ff800100120014009802f008e046408f80bd002a138401c8011126631ac49a80e907ce079201cc2f1031214d4010c05b078d00560028009235a00240058005005e011c08c801309da005401c8020808f00240028013008e03140598fe8808f00bc00080a3013e00240028013018a543c057941f01760624635893323a10116005804d28c6049201fc0b502de00f60898f51240607bc8bf4035830e06b2009c0c3006a13ac01780050012004c22683ad007e00c2009c009006a13ac23380b3000a00bc2268001013e028c005817d002500c663580308027002422481950326000c00980ab1862111a01ac0c3006a041c1d5802f0016325405f807c806b030c01a402196fe2e345468b8b17062d745c48b3901fa00842cc40358012001430e802f045e0024002802f0002002c01a857f16fe2a345c18935126614dc7c691d518d602c4051809f05fa01f42244035889a0014499805e8043227441f85d316dd004630e8021002204a48eb403196de2a341b98379169100160008269000900661198d6e800b02140028335006205e409280b102fe05cc005801910724eaa002c00104d200240428061006202c405780010016002401a85d1000900d619780850016002400293cf07be0dd410f40318002021405180090062004c04f802f0772002c0be82410366029a017c0010012002c0174031800209a4042800100164ffc00480050449000600080852672000408f811900fe546c0c5402180422e0a00ac08500fe065400a80b1079a069ca6b8bbf0311005604294d9032a01ec1f3801503b22ffc2cf85ed0062136200ac08529b2065400592ef002a016c04c85808063002c1f38216802b0ac49774001802a0004062835b2a1e005c0224019829a089200bc0c501665194994835b09d6138c00580090632048419a83330e3a1c940aa849526a640b4a8d8058800300049a9800100120394000801700762ca400b803b0002113400a84eb021d000600a80010c2206c400a80010c161c7c388801709d6138c10d81b30482006445d8009007a119c3358035262204b2000c01705da005427584e3044a088c02381b3048200c402180008063011c1494001836609040048125270a0ee4047809108ce00049eb88a6802f002c9ff80bf089a005427584e30632048419a83330e3a4d4c07382110112001c00b8055033a019c01883492249005e0ff81490335005600b9353002a0124062835b2a1e0116a0f80450739012600a80170012187401d8b29002a002400b861d0076001c0048017089a07ac2308064802b046c027835b002a011c1ce40158092013c06280af015a5194994835b002e002c004861d024200548168b28802b12541908aa9060a007c0b580148093012400b80090c390126027835b02360e740248007033e031405994652652048418c80170016) (q (ReplayFast.packedGroup 3 0xeac000948301e609040d9800b001a03ac0528e7d299206f40a18026801300140048007001e030438c87ec800f001c000800501e6000c3c587830016002405294ff0ed21932007c085000609040d9813a801b048400240078002056c002c0030016326c0bb40038002002c0508007001a000404e80a1000a000c18d40058002055c2508001001a0014052809d0142002422485a9200d003600280090002029439283e8800b000400280bd080e000c0ab83d6800b0034000800b0142001400a800781e6004a002c121063200340058001014a0014759871d0dae007c003800127fa0024994801b166201aa003c00d0002) (ReplayFast.packedGroup 0 0x1408f80050012001c9a180030752)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32827 : (runProg 6 (evenMask 217) (s32827,get4 s32827 0) p32827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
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
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h70 h72 h76 h88 h90 h96 h100 h102 h108 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z6615,(R u1 Z3 1)⟩,⟨Z988,(R Z4542 u96 96),(R Z7548 u88 88),Z988⟩,⟨Z1871,Z5361,Z1871,Z1871⟩,⟨(R Z2670 u36 36),Z5968,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u72 Z179 72),Z3722,Z6835,(R u72 Z179 72)⟩,⟨Z1168,Z4730,Z7767,Z1168⟩,⟨Z2121,Z5503,Z2121,Z2121⟩,⟨(R u118 Z2886 118),Z6174,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z531 15),Z4140,Z7171,(R u15 Z531 15)⟩,⟨Z1364,(R Z5162 u102 102),Z1364,Z1364⟩,⟨Z2331,(R Z5659 u96 96),Z2331,Z2331⟩,⟨Z3086,Z6310,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z755 79),(R Z4326 u96 96),(R Z7316 u88 88),(R u79 Z755 79)⟩,⟨Z1516,(R (R Z5269 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u108 Z2492 108),(R (R Z5782 u36 36) u100 100),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u127 Z3251 127),Z6456,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,Z6670,(R u65 Z27 65)⟩,⟨Z1020,(R Z4590 u102 102),Z7604,Z1020⟩,⟨(R Z1919 u102 102),(R (R Z5378 u36 36) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,Z6000,Z2700,Z2700⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),Z3767,Z7046,(R u72 (R u70 Z284 70) 72)⟩,⟨Z1200,(R (R Z5078 u36 36) u100 100),Z1200,Z1200⟩,⟨Z2153,(R (R Z5535 u90 90) u96 96),Z2153,Z2153⟩,⟨(R u113 Z2947 113),Z6200,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4188,(R Z7202 u88 88),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1399,(R Z5194 u90 90),Z1399,Z1399⟩,⟨Z2355,(R (R (R Z5712 u36 36) u96 96) u100 100),Z2355,Z2355⟩,⟨Z3115,(R Z6354 u88 88),Z3115,Z3115⟩⟩,⟨⟨Z886,(R (R Z4378 u90 90) u96 96),Z7387,Z886⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5288,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z5801 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),Z6498,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,Z6747,(R u65 Z64 65)⟩,⟨Z1071,Z4634,Z7670,Z1071⟩,⟨Z2016,(R (R (R Z5421 u36 36) u90 90) u100 100),Z2016,Z2016⟩,⟨(R u118 Z2792 118),Z6112,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u72 Z386 72),Z3847,(R Z7091 u88 88),(R u72 Z386 72)⟩,⟨(R Z1286 u90 90),(R Z5111 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2178 108),(R Z5561 u90 90),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z2989,Z6231,Z2989,Z2989⟩⟩,⟨⟨Z669,Z4240,Z7224,Z669⟩,⟨Z1465,Z5219,Z1465,Z1465⟩,⟨Z2377,(R Z5741 u96 96),Z2377,Z2377⟩,⟨(R u127 Z3165 127),(R Z6388 u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z940,(R Z4436 u102 102),Z7443,Z940⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5319,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2569 113),Z5832,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3318,Z6534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,Z6776,(R u65 Z126 65)⟩,⟨(R u118 Z1111 118),Z4684,Z7717,(R u118 Z1111 118)⟩,⟨(R u72 Z2065 72),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u127 Z2841 127),Z6140,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z455,Z3879,Z7125,Z455⟩,⟨Z1303,(R Z5144 u96 96),Z1303,Z1303⟩,⟨(R u108 (R u76 Z2275 76) 108),(R (R Z5613 u36 36) u100 100),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3019 63),Z6272,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4278 u102 102),Z7254,(R u70 Z717 70)⟩,⟨Z1500,Z5240,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5763 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u118 Z3220 118),Z6420,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z972,Z4482,(R Z7515 u88 88),Z972⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5337 u90 90),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z5887,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z6567,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3538,Z6626,(R u1 Z7 1)⟩,⟨Z999,(R (R (R Z4556 u36 36) u100 100) u102 102),(R Z7554 u88 88),Z999⟩,⟨Z1879,(R Z5365 u96 96),Z1879,Z1879⟩,⟨Z2680,Z5978,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z213 1),Z3739,Z6844,(R u1 Z213 1)⟩,⟨(R Z1179 u88 88),Z5060,Z7799,(R Z1179 u88 88)⟩,⟨Z2130,(R (R Z5510 u90 90) u96 96),Z2130,Z2130⟩,⟨(R u118 Z2897 118),(R Z6180 u88 88),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4152 u36 36) u100 100),Z7177,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1376,Z5174,Z1376,Z1376⟩,⟨Z2342,(R (R Z5668 u36 36) u100 100),Z2342,Z2342⟩,⟨(R Z3095 u44 44),Z6319,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4336 u102 102),Z7333,(R u15 Z768 15)⟩,⟨Z1520,(R (R Z5273 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R (R Z5786 u36 36) u100 100),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6470,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z6691,(R u65 Z31 65)⟩,⟨Z1025,(R Z4602 u102 102),Z7634,Z1025⟩,⟨Z1925,(R Z5383 u102 102),Z1925,Z1925⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6015,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z300,Z3774,Z7052,Z300⟩,⟨Z1235,(R Z5088 u90 90),Z1235,Z1235⟩,⟨(R u108 Z2163 108),(R (R (R Z5544 u36 36) u90 90) u100 100),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u113 Z2956 113),Z6206,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4198 u90 90),(R Z7206 u88 88),(R u15 Z621 15)⟩,⟨Z1407,(R (R Z5198 u36 36) u100 100),Z1407,Z1407⟩,⟨Z2359,(R (R (R Z5716 u36 36) u96 96) u100 100),Z2359,Z2359⟩,⟨Z3124,(R Z6362 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z911 u90 90),(R Z4390 u90 90),(R Z7403 u88 88),(R Z911 u90 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5303,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),(R Z5808 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z6508,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3637,Z6751,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1076,Z4648,Z7689,Z1076⟩,⟨Z2028,(R Z5432 u96 96),Z2028,Z2028⟩,⟨(R u118 Z2801 118),Z6120,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,Z7097,(R u1 Z414 1)⟩,⟨Z1291,(R Z5118 u102 102),Z1291,Z1291⟩,⟨Z2189,(R Z5569 u90 90),Z2189,Z2189⟩,⟨Z2994,Z6242,Z2994,Z2994⟩⟩,⟨⟨(R Z692 u6 6),Z4248,Z7231,(R Z692 u6 6)⟩,⟨Z1479,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1479,Z1479⟩,⟨Z2384,(R Z5749 u96 96),Z2384,Z2384⟩,⟨Z3196,(R Z6400 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z951,Z4450,(R Z7498 u88 88),Z951⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5324,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5843,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3327,Z6540,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3689,(R Z6794 u88 88),(R u65 Z130 65)⟩,⟨(R u118 (R u70 Z1121 70) 118),Z4696,Z7729,(R u118 (R u70 Z1121 70) 118)⟩,⟨Z2083,(R (R Z5469 u36 36) u100 100),Z2083,Z2083⟩,⟨(R u127 Z2850 127),Z6147,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z481 u12 12),Z3883,Z7133,(R Z481 u12 12)⟩,⟨Z1307,(R (R Z5149 u36 36) u100 100),Z1307,Z1307⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5621 u102 102),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u63 Z3037 63),Z6284,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4286,Z7275,(R u15 Z728 15)⟩,⟨Z1504,(R (R Z5248 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5767 u36 36) u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3226,Z6428,Z3226,Z3226⟩⟩,⟨⟨Z976,Z4500,(R Z7523 u88 88),Z976⟩,⟨Z1765,(R Z5343 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z5922,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,Z6576,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3547,Z6640,(R u65 Z19 65)⟩,⟨Z1006,(R (R Z4568 u36 36) u100 100),Z7567,Z1006⟩,⟨Z1891,(R Z5370 u96 96),Z1891,Z1891⟩,⟨Z2688,Z5988,Z2688,Z2688⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3758,Z6870,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1184,Z5066,Z7814,Z1184⟩,⟨Z2135,(R (R Z5521 u90 90) u96 96),Z2135,Z2135⟩,⟨Z2912,Z6188,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z4164,(R Z7188 u88 88),(R u79 Z556 79)⟩,⟨Z1389,Z5179,Z1389,Z1389⟩,⟨Z2347,(R Z5676 u102 102),Z2347,Z2347⟩,⟨(R u108 Z3105 108),Z6334,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4354,Z7345,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1536,(R Z5277 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2524 49),(R Z5792 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3259 127),Z6482,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,Z6700,(R u1 Z37 1)⟩,⟨Z1038,(R Z4610 u102 102),Z7642,Z1038⟩,⟨Z1977,Z5398,Z1977,Z1977⟩,⟨(R u113 Z2739 113),Z6027,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3800,Z7067,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1259,Z5098,Z1259,Z1259⟩,⟨Z2168,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2168,Z2168⟩,⟨Z2966,Z6212,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z646 79),(R Z4210 u96 96),(R Z7212 u88 88),(R u79 Z646 79)⟩,⟨Z1429,Z5205,Z1429,Z1429⟩,⟨Z2363,(R (R Z5721 u96 96) u102 102),Z2363,Z2363⟩,⟨Z3149,(R Z6367 u88 88),Z3149,Z3149⟩⟩,⟨⟨(R Z915 u90 90),(R Z4406 u90 90),Z7412,(R Z915 u90 90)⟩,⟨Z1623,Z5309,Z1623,Z1623⟩,⟨Z2541,(R Z5812 u102 102),Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6518,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z6760,Z88⟩,⟨Z1087,Z4658,Z7694,Z1087⟩,⟨Z2033,(R (R Z5444 u36 36) u100 100),Z2033,Z2033⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6128,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,Z7106,(R u65 Z437 65)⟩,⟨Z1295,(R Z5129 u102 102),Z1295,Z1295⟩,⟨(R u108 Z2217 108),(R Z5581 u90 90),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3008,Z6250,Z3008,Z3008⟩⟩,⟨⟨(R Z696 u6 6),Z4262,Z7239,(R Z696 u6 6)⟩,⟨Z1490,(R Z5229 u90 90),Z1490,Z1490⟩,⟨(R Z2395 u102 102),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R Z3201 u54 54),Z6408,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z963,Z4458,(R Z7505 u88 88),Z963⟩,⟨Z1729,(R (R Z5329 u90 90) u96 96),Z1729,Z1729⟩,⟨(R u113 Z2577 113),Z5853,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3353,Z6548,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3696,(R Z6800 u88 88),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1132,Z4712,Z7744,Z1132⟩,⟨Z2105,(R Z5476 u102 102),Z2105,Z2105⟩,⟨Z2865,Z6156,Z2865,Z2865⟩⟩,⟨⟨(R Z485 u12 12),Z3954,Z7146,(R Z485 u12 12)⟩,⟨Z1341,(R (R Z5154 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2300,Z5638,Z2300,Z2300⟩,⟨(R u127 Z3056 127),(R Z6294 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4298,Z7289,(R u79 Z747 79)⟩,⟨Z1508,(R (R Z5259 u96 96) u102 102),Z1508,Z1508⟩,⟨Z2468,(R (R Z5771 u36 36) u100 100),Z2468,Z2468⟩,⟨(R u63 Z3235 63),Z6440,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z980,(R (R (R Z4514 u36 36) u96 96) u100 100),(R Z7528 u88 88),Z980⟩,⟨(R Z1789 u36 36),Z5347,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z5943,Z2647,Z2647⟩,⟨Z3493,Z6588,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,Z6660,(R u65 Z23 65)⟩,⟨Z1016,(R (R Z4580 u36 36) u100 100),Z7584,Z1016⟩,⟨Z1897,(R (R Z5374 u36 36) u100 100),Z1897,Z1897⟩,⟨(R Z2696 u100 100),Z5994,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,Z7040,(R u65 Z238 65)⟩,⟨Z1191,(R Z5074 u90 90),Z7841,Z1191⟩,⟨Z2143,(R Z5529 u90 90),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z6195,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4178,Z7193,(R u108 (R u76 Z600 76) 108)⟩,⟨Z1394,Z5187,Z1394,Z1394⟩,⟨Z2351,(R (R (R (R Z5708 u36 36) u96 96) u100 100) u102 102),Z2351,Z2351⟩,⟨(R u108 Z3111 108),Z6346,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4364,Z7352,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5282 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2528 113),(R Z5797 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z6492,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3616,Z6731,(R u1 Z44 1)⟩,⟨Z1051,Z4621,Z7663,Z1051⟩,⟨Z2002,Z5414,Z2002,Z2002⟩,⟨(R u118 Z2781 118),Z6104,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z344 79),Z3830,(R Z7083 u88 88),(R u79 Z344 79)⟩,⟨Z1277,(R (R Z5104 u90 90) u96 96),Z1277,Z1277⟩,⟨(R u108 Z2174 108),(R (R Z5552 u90 90) u102 102),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2981,Z6222,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z657 79),(R Z4218 u102 102),Z7217,(R u79 Z657 79)⟩,⟨Z1447,(R (R Z5212 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2367,(R Z5731 u96 96),Z2367,Z2367⟩,⟨(R u127 Z3154 127),(R Z6376 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z926,(R Z4420 u90 90),Z7436,Z926⟩,⟨Z1630,Z5315,Z1630,Z1630⟩,⟨(R u49 Z2549 49),Z5819,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6524,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,Z6767,(R u1 Z103 1)⟩,⟨(R (R Z1102 u6 6) u54 54),Z4672,Z7708,(R (R Z1102 u6 6) u54 54)⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z5455 u96 96) u102 102),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u63 Z2826 63),Z6134,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,Z7117,(R u65 Z447 65)⟩,⟨Z1299,(R (R (R Z5138 u36 36) u96 96) u100 100),Z1299,Z1299⟩,⟨Z2241,(R Z5601 u96 96),Z2241,Z2241⟩,⟨(R Z3015 u90 90),Z6256,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4270 u96 96),Z7245,(R u70 Z706 70)⟩,⟨Z1495,(R Z5234 u90 90),Z1495,Z1495⟩,⟨(R Z2399 u102 102),(R (R (R Z5759 u36 36) u100 100) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u118 Z3212 118),Z6414,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z967,(R Z4470 u96 96),(R Z7511 u88 88),Z967⟩,⟨(R Z1735 u36 36),(R Z5333 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),Z5869,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z6558,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3704,Z6818,(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨Z1142,Z4720,Z7755,Z1142⟩,⟨Z2110,Z5486,Z2110,Z2110⟩,⟨(R Z2882 u54 54),Z6167,(R Z2882 u54 54),(R Z2882 u54 54)⟩⟩,⟨⟨(R u76 Z498 76),Z4132,Z7159,(R u76 Z498 76)⟩,⟨Z1350,(R Z5158 u102 102),Z1350,Z1350⟩,⟨Z2326,(R (R Z5654 u96 96) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3063 127),Z6300,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4308,(R Z7307 u88 88),(R u79 Z751 79)⟩,⟨Z1512,(R Z5265 u96 96),Z1512,Z1512⟩,⟨(R Z2477 u44 44),(R (R Z5775 u36 36) u100 100),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3247 63),Z6450,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z984,(R Z4522 u96 96),(R Z7538 u88 88),Z984⟩,⟨(R Z1813 u100 100),(R (R Z5353 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2658,Z5962,Z2658,Z2658⟩,⟨Z3500,Z6600,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,Z6616,(R u1 Z4 1)⟩,⟨Z989,(R Z4544 u96 96),(R Z7549 u88 88),Z989⟩,⟨Z1873,Z5362,Z1873,Z1873⟩,⟨(R Z2671 u36 36),Z5970,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u76 Z181 76),Z3733,Z6836,(R u76 Z181 76)⟩,⟨Z1174,Z4732,Z7770,Z1174⟩,⟨Z2122,Z5504,Z2122,Z2122⟩,⟨(R u118 Z2888 118),Z6176,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4142,Z7173,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1366,(R Z5163 u102 102),Z1366,Z1366⟩,⟨Z2338,(R Z5661 u96 96),Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z6312,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4328 u96 96),(R Z7317 u88 88),(R (R u79 Z757 79) u80 80)⟩,⟨Z1517,(R (R Z5270 u36 36) u100 100),Z1517,Z1517⟩,⟨(R u108 Z2497 108),(R (R Z5783 u36 36) u100 100),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u127 Z3252 127),Z6458,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z6671,(R u65 Z28 65)⟩,⟨(R Z1021 u88 88),(R Z4592 u102 102),Z7629,(R Z1021 u88 88)⟩,⟨(R Z1920 u102 102),(R (R Z5379 u36 36) u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2717 49),Z6006,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),Z3769,Z7047,(R u72 (R u70 Z285 70) 72)⟩,⟨Z1204,(R Z5079 u102 102),Z1204,Z1204⟩,⟨Z2154,(R (R Z5541 u90 90) u96 96),Z2154,Z2154⟩,⟨(R u113 Z2952 113),Z6202,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4190,(R Z7203 u88 88),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1401,Z5195,Z1401,Z1401⟩,⟨Z2356,(R (R (R Z5713 u36 36) u96 96) u100 100),Z2356,Z2356⟩,⟨(R u108 Z3116 108),(R Z6356 u88 88),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z887,(R (R (R Z4384 u36 36) u90 90) u100 100),(R Z7400 u88 88),Z887⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5294,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2533 113),(R Z5802 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z6500,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z6748,(R u65 Z65 65)⟩,⟨Z1072,Z4636,Z7672,Z1072⟩,⟨Z2024,(R Z5424 u90 90),Z2024,Z2024⟩,⟨(R u118 Z2794 118),(R Z6114 u88 88),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3848,(R Z7092 u88 88),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1287,(R Z5112 u90 90),Z1287,Z1287⟩,⟨Z2181,(R Z5562 u90 90),Z2181,Z2181⟩,⟨Z2990,Z6232,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4242,Z7226,Z671⟩,⟨Z1470,(R Z5222 u90 90),Z1470,Z1470⟩,⟨Z2378,(R Z5746 u96 96),Z2378,Z2378⟩,⟨(R u127 Z3166 127),(R Z6390 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z948,Z4440,Z7485,Z948⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5320,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2570 113),Z5833,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3320,Z6535,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z6779 u88 88),(R u65 Z127 65)⟩,⟨(R u118 (R u70 Z1112 70) 118),Z4690,Z7719,(R u118 (R u70 Z1112 70) 118)⟩,⟨(R u72 Z2066 72),(R (R Z5465 u36 36) u100 100),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u127 Z2846 127),Z6142,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z459,Z3880,Z7127,Z459⟩,⟨Z1304,(R Z5146 u96 96),Z1304,Z1304⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5615 u36 36) u100 100),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3023 63),Z6279,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4280 u102 102),Z7256,(R Z720 u80 80)⟩,⟨Z1501,Z5243,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5764 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3221 118),Z6422,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z973,Z4486,(R Z7518 u88 88),Z973⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5339 u90 90),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z5890,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z6568,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3539,Z6627,(R u1 Z8 1)⟩,⟨Z1000,(R (R Z4560 u36 36) u100 100),(R Z7556 u88 88),Z1000⟩,⟨Z1885,(R Z5366 u96 96),Z1885,Z1885⟩,⟨Z2682,Z5982,Z2682,Z2682⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3741,Z6847,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1180 u88 88),(R Z5062 u96 96),Z7802,(R Z1180 u88 88)⟩,⟨Z2131,(R (R (R Z5511 u36 36) u90 90) u100 100),Z2131,Z2131⟩,⟨(R u118 Z2899 118),Z6182,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4154 u102 102),Z7181,(R u79 Z550 79)⟩,⟨Z1381,Z5175,Z1381,Z1381⟩,⟨Z2343,(R (R Z5670 u36 36) u100 100),Z2343,Z2343⟩,⟨(R Z3096 u44 44),Z6320,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4340,Z7336,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1526,(R (R Z5274 u36 36) u100 100),Z1526,Z1526⟩,⟨(R u49 Z2511 49),(R (R Z5788 u36 36) u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6472,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z6692,(R u65 Z32 65)⟩,⟨Z1031,(R Z4604 u102 102),Z7635,Z1031⟩,⟨Z1926,(R Z5385 u102 102),Z1926,Z1926⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6016,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z3793,Z7057,(R u15 Z320 15)⟩,⟨Z1236,Z5090,Z1236,Z1236⟩,⟨(R u108 Z2164 108),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2958 113),Z6208,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4200 u90 90),(R Z7207 u88 88),(R u15 Z622 15)⟩,⟨Z1409,(R Z5199 u102 102),Z1409,Z1409⟩,⟨Z2360,(R (R Z5718 u96 96) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3127 63),(R Z6363 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4396 u90 90),(R Z7404 u88 88),(R Z912 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5304,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z5809 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6510,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,Z6752,(R u65 Z69 65)⟩,⟨Z1077,Z4652,Z7690,Z1077⟩,⟨Z2029,(R (R Z5433 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6122,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,Z7098,(R u1 Z415 1)⟩,⟨Z1292,Z5124,Z1292,Z1292⟩,⟨Z2203,(R Z5573 u90 90),Z2203,Z2203⟩,⟨Z2997,Z6244,Z2997,Z2997⟩⟩,⟨⟨(R Z693 u6 6),Z4250,Z7235,(R Z693 u6 6)⟩,⟨Z1481,(R (R Z5226 u90 90) u102 102),Z1481,Z1481⟩,⟨Z2387,(R Z5750 u96 96),Z2387,Z2387⟩,⟨(R Z3198 u54 54),Z6402,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z952,Z4452,(R Z7500 u88 88),Z952⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5325,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z5845,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3335,Z6544,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z139,Z3690,(R Z6795 u88 88),Z139⟩,⟨(R u118 (R u70 Z1122 70) 118),Z4700,Z7731,(R u118 (R u70 Z1122 70) 118)⟩,⟨Z2084,(R (R Z5470 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u127 Z2852 127),Z6148,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z482 u12 12),Z3885,Z7134,(R Z482 u12 12)⟩,⟨Z1308,(R (R Z5150 u36 36) u100 100),Z1308,Z1308⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5623 u102 102),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u127 Z3045 127),Z6290,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4290,Z7277,(R u15 Z730 15)⟩,⟨Z1505,(R Z5249 u102 102),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5768 u36 36) u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3232 63),Z6434,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z977,Z4502,(R Z7524 u88 88),Z977⟩,⟨(R Z1786 u36 36),Z5344,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z5923,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z6580,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3553,Z6652,(R u65 Z20 65)⟩,⟨Z1010,(R (R Z4572 u36 36) u100 100),Z7571,Z1010⟩,⟨Z1892,(R Z5371 u96 96),Z1892,Z1892⟩,⟨Z2691,Z5990,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z232 65),Z3759,Z6873,(R u65 Z232 65)⟩,⟨Z1186,Z5069,Z7822,Z1186⟩,⟨Z2136,(R (R (R Z5522 u36 36) u90 90) u100 100),Z2136,Z2136⟩,⟨(R u49 Z2920 49),Z6190,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,Z7190,(R u79 Z557 79)⟩,⟨Z1390,Z5180,Z1390,Z1390⟩,⟨Z2348,Z5688,Z2348,Z2348⟩,⟨(R u108 Z3107 108),Z6335,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4356,Z7346,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1546,(R Z5278 u102 102),Z1546,Z1546⟩,⟨(R u113 Z2525 113),(R Z5794 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3260 127),Z6484,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,Z6706,(R u1 Z38 1)⟩,⟨Z1039,(R Z4612 u102 102),Z7646,Z1039⟩,⟨Z1978,Z5401,Z1978,Z1978⟩,⟨(R u113 Z2743 113),Z6028,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3823,Z7071,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1260,Z5100,Z1260,Z1260⟩,⟨Z2169,(R (R (R Z5549 u36 36) u90 90) u100 100),Z2169,Z2169⟩,⟨Z2977,Z6218,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z647 79),(R Z4212 u96 96),(R Z7214 u88 88),(R u79 Z647 79)⟩,⟨(R u76 Z1430 76),Z5206,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,(R (R Z5722 u96 96) u102 102),Z2364,Z2364⟩,⟨(R u127 Z3151 127),(R Z6368 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z917,(R Z4408 u90 90),Z7423,Z917⟩,⟨Z1627,Z5312,Z1627,Z1627⟩,⟨(R u49 Z2543 49),(R Z5813 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z6519,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z6761,(R u1 Z91 1)⟩,⟨(R Z1098 u54 54),Z4660,Z7696,(R Z1098 u54 54)⟩,⟨Z2038,Z5447,Z2038,Z2038⟩,⟨Z2806,Z6130,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z3868,Z7108,(R u65 Z440 65)⟩,⟨Z1296,Z5134,Z1296,Z1296⟩,⟨(R u108 Z2218 108),Z5591,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3012,Z6252,Z3012,Z3012⟩⟩,⟨⟨(R Z697 u6 6),Z4264,Z7240,(R Z697 u6 6)⟩,⟨Z1492,(R Z5230 u90 90),Z1492,Z1492⟩,⟨(R Z2396 u102 102),(R (R (R Z5756 u36 36) u100 100) u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R Z3203 u54 54),Z6410,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z964,Z4464,(R Z7506 u88 88),Z964⟩,⟨Z1730,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1730,Z1730⟩,⟨Z2594,Z5855,Z2594,Z2594⟩,⟨Z3357,Z6554,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3697,(R Z6802 u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨Z1133,Z4714,Z7747,Z1133⟩,⟨Z2107,(R Z5477 u102 102),Z2107,Z2107⟩,⟨Z2866,Z6158,Z2866,Z2866⟩⟩,⟨⟨(R u76 Z486 76),Z4122,Z7151,(R u76 Z486 76)⟩,⟨Z1343,(R (R Z5155 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2312,Z5649,Z2312,Z2312⟩,⟨(R u127 Z3057 127),(R Z6295 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4300,Z7291,(R u79 Z748 79)⟩,⟨Z1509,(R Z5260 u96 96),Z1509,Z1509⟩,⟨Z2469,(R (R Z5772 u36 36) u100 100),Z2469,Z2469⟩,⟨(R u63 Z3237 63),Z6446,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z981,(R (R (R Z4516 u36 36) u96 96) u100 100),(R Z7530 u88 88),Z981⟩,⟨Z1808,Z5348,Z1808,Z1808⟩,⟨Z2652,Z5951,Z2652,Z2652⟩,⟨Z3495,Z6590,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,Z6662,(R u65 Z24 65)⟩,⟨(R Z1017 u88 88),(R (R Z4582 u36 36) u100 100),Z7585,(R Z1017 u88 88)⟩,⟨Z1911,(R (R Z5375 u36 36) u100 100),Z1911,Z1911⟩,⟨(R Z2697 u100 100),Z5996,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,Z7042,(R u65 Z239 65)⟩,⟨Z1193,Z5075,Z7850,Z1193⟩,⟨Z2144,(R Z5531 u90 90),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6196,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4180,Z7194,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1395,Z5190,Z1395,Z1395⟩,⟨Z2352,(R (R (R Z5709 u36 36) u96 96) u100 100),Z2352,Z2352⟩,⟨Z3112,Z6347,Z3112,Z3112⟩⟩,⟨⟨Z864,Z4368,Z7356,Z864⟩,⟨(R Z1550 u96 96),(R Z5283 u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2529 113),(R Z5798 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z6494,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3617,Z6735,(R u1 Z45 1)⟩,⟨Z1053,Z4624,Z7666,Z1053⟩,⟨Z2006,(R Z5418 u90 90),Z2006,Z2006⟩,⟨(R u118 Z2783 118),Z6106,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3831,(R Z7084 u88 88),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z5105 u36 36) u90 90) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 Z2175 108),(R (R Z5554 u90 90) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2984,Z6223,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z658 79),(R Z4220 u102 102),Z7218,(R u79 Z658 79)⟩,⟨Z1452,(R Z5213 u102 102),Z1452,Z1452⟩,⟨Z2368,(R Z5735 u96 96),Z2368,Z2368⟩,⟨(R u127 Z3162 127),(R Z6379 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z934,(R Z4426 u96 96),Z7437,Z934⟩,⟨Z1631,(R Z5316 u96 96),Z1631,Z1631⟩,⟨(R u49 Z2550 49),Z5824,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z6530,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,Z6768,(R u1 Z104 1)⟩,⟨(R u70 Z1108 70),Z4676,Z7711,(R u70 Z1108 70)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z5457 u96 96),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u127 Z2834 127),Z6136,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,Z7118,(R u65 Z449 65)⟩,⟨Z1300,(R (R Z5139 u96 96) u102 102),Z1300,Z1300⟩,⟨(R u108 Z2269 108),(R Z5606 u96 96),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R Z3016 u90 90),Z6260,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4272 u96 96),Z7247,(R u70 Z714 70)⟩,⟨Z1496,(R Z5236 u96 96),Z1496,Z1496⟩,⟨(R Z2400 u102 102),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u118 Z3214 118),Z6416,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z969,(R (R Z4474 u36 36) u100 100),(R Z7512 u88 88),Z969⟩,⟨(R Z1736 u36 36),(R Z5334 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z5875,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z6559,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3706,Z6822,(R u76 (R u72 Z172 72) 76)⟩,⟨Z1153,Z4724,Z7756,Z1153⟩,⟨Z2113,Z5489,Z2113,Z2113⟩,⟨(R Z2883 u54 54),Z6168,(R Z2883 u54 54),(R Z2883 u54 54)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4134 u90 90),Z7160,(R u76 Z500 76)⟩,⟨Z1355,(R Z5159 u102 102),Z1355,Z1355⟩,⟨Z2327,(R Z5655 u96 96),Z2327,Z2327⟩,⟨Z3068,Z6302,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z752 79),Z4310,(R Z7308 u88 88),(R u79 Z752 79)⟩,⟨Z1513,(R Z5266 u96 96),Z1513,Z1513⟩,⟨Z2478,(R (R Z5777 u36 36) u100 100),Z2478,Z2478⟩,⟨(R u127 Z3248 127),Z6452,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z985,(R Z4526 u96 96),(R Z7539 u88 88),Z985⟩,⟨(R Z1814 u100 100),Z5356,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2665,Z5963,Z2665,Z2665⟩,⟨Z3501,Z6604,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,Z6619,(R u1 Z5 1)⟩,⟨Z990,(R Z4546 u96 96),(R Z7551 u88 88),Z990⟩,⟨Z1874,(R (R (R Z5363 u36 36) u96 96) u100 100),Z1874,Z1874⟩,⟨(R Z2673 u36 36),(R Z5974 u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3735,Z6838,(R u76 (R u72 Z184 72) 76)⟩,⟨(R Z1176 u88 88),Z5057,Z7793,(R Z1176 u88 88)⟩,⟨Z2125,Z5508,Z2125,Z2125⟩,⟨Z2891,(R Z6178 u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4144,(R Z7174 u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1369,(R Z5164 u102 102),Z1369,Z1369⟩,⟨Z2339,(R (R (R Z5663 u36 36) u100 100) u102 102),Z2339,Z2339⟩,⟨Z3093,Z6314,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4330 u36 36) u100 100),Z7321,(R u15 Z761 15)⟩,⟨Z1518,(R (R Z5271 u36 36) u100 100),Z1518,Z1518⟩,⟨(R Z2504 u80 80),(R (R Z5784 u36 36) u100 100),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u127 Z3253 127),Z6460,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3578,Z6672,(R u65 Z29 65)⟩,⟨(R Z1022 u88 88),(R Z4596 u102 102),Z7631,(R Z1022 u88 88)⟩,⟨(R Z1922 u102 102),(R (R Z5380 u36 36) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2719 49),Z6008,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z3771,Z7049,(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1205 u8 8),Z5086,(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2155,(R (R (R (R Z5542 u36 36) u90 90) u100 100) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2953 113),Z6203,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4194,(R Z7204 u88 88),(R (R u76 Z612 76) u80 80)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨Z2357,(R (R (R Z5714 u36 36) u96 96) u100 100),Z2357,Z2357⟩,⟨(R u108 Z3117 108),(R Z6358 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z888,(R (R Z4386 u90 90) u102 102),(R Z7401 u88 88),Z888⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5295,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2534 113),(R Z5803 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6503,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3633,Z6749,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1074,Z4640,Z7677,Z1074⟩,⟨Z2025,(R Z5427 u90 90),Z2025,Z2025⟩,⟨(R u118 Z2797 118),(R Z6116 u88 88),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3854,(R Z7094 u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1289,(R Z5114 u90 90),Z1289,Z1289⟩,⟨Z2182,(R Z5563 u90 90),Z2182,Z2182⟩,⟨Z2991,Z6236,Z2991,Z2991⟩⟩,⟨⟨Z684,Z4244,Z7227,Z684⟩,⟨Z1471,(R Z5223 u90 90),Z1471,Z1471⟩,⟨Z2380,(R Z5747 u96 96),Z2380,Z2380⟩,⟨Z3175,(R Z6398 u88 88),Z3175,Z3175⟩⟩,⟨⟨Z949,Z4444,(R Z7490 u88 88),Z949⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5322,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2571 113),Z5839,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,Z6536,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z6782,(R u65 Z128 65)⟩,⟨(R u70 Z1119 70),Z4692,Z7722,(R u70 Z1119 70)⟩,⟨(R u72 Z2076 72),(R (R Z5467 u36 36) u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u127 Z2847 127),Z6144,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z478,Z3881,Z7129,Z478⟩,⟨Z1305,(R Z5147 u96 96),Z1305,Z1305⟩,⟨(R u108 Z2280 108),(R Z5618 u102 102),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3024 63),Z6280,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4282,Z7264,(R u15 Z726 15)⟩,⟨Z1502,Z5246,Z1502,Z1502⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5765 u36 36) u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,Z6424,Z3222,Z3222⟩⟩,⟨⟨Z974,Z4494,(R Z7519 u88 88),Z974⟩,⟨(R Z1762 u100 100),(R Z5341 u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2624 113),Z5915,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z6571,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,Z6628,(R u1 Z9 1)⟩,⟨Z1004,(R (R Z4564 u36 36) u100 100),(R Z7563 u88 88),Z1004⟩,⟨Z1886,(R Z5368 u96 96),Z1886,Z1886⟩,⟨Z2684,Z5984,Z2684,Z2684⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3746,Z6865,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1181,(R (R Z5063 u36 36) u100 100),Z7804,Z1181⟩,⟨Z2133,(R Z5514 u90 90),Z2133,Z2133⟩,⟨Z2902,Z6184,Z2902,Z2902⟩⟩,⟨⟨(R u79 Z551 79),(R Z4156 u102 102),Z7184,(R u79 Z551 79)⟩,⟨Z1382,Z5177,Z1382,Z1382⟩,⟨Z2344,(R (R Z5671 u36 36) u100 100),Z2344,Z2344⟩,⟨(R Z3097 u44 44),Z6326,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4348,Z7340,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1534,(R (R Z5275 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u49 Z2514 49),(R Z5789 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6478,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,Z6698,(R u65 Z34 65)⟩,⟨Z1032,(R Z4606 u102 102),Z7636,Z1032⟩,⟨Z1929,(R Z5386 u102 102),Z1929,Z1929⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6018,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3794,Z7058,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1247,(R (R Z5092 u36 36) u100 100),Z1247,Z1247⟩,⟨(R u108 Z2165 108),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2961,Z6210,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z634 15),Z4202,(R Z7208 u88 88),(R u15 Z634 15)⟩,⟨Z1412,Z5200,Z1412,Z1412⟩,⟨Z2361,(R (R Z5719 u96 96) u102 102),Z2361,Z2361⟩,⟨(R u63 Z3128 63),(R Z6364 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z913,(R Z4402 u90 90),(R Z7408 u88 88),Z913⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5307,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),(R Z5810 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6511,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,Z6753,(R u65 Z70 65)⟩,⟨Z1078,Z4654,Z7691,Z1078⟩,⟨Z2030,Z5436,Z2030,Z2030⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6124,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,Z7100,(R u1 Z426 1)⟩,⟨Z1293,(R Z5127 u96 96),Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R Z5574 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3003,Z6246,Z3003,Z3003⟩⟩,⟨⟨Z694,(R Z4258 u90 90),Z7237,Z694⟩,⟨Z1482,(R Z5227 u90 90),Z1482,Z1482⟩,⟨Z2390,(R (R (R Z5753 u36 36) u100 100) u102 102),Z2390,Z2390⟩,⟨(R Z3199 u54 54),Z6404,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z953,Z4454,(R Z7501 u88 88),Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5327 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z5848,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z6546,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z6796 u88 88),Z141⟩,⟨Z1129,Z4708,Z7741,Z1129⟩,⟨Z2095,(R (R Z5471 u36 36) u100 100),Z2095,Z2095⟩,⟨Z2855,Z6154,Z2855,Z2855⟩⟩,⟨⟨(R Z483 u12 12),Z3886,Z7136,(R Z483 u12 12)⟩,⟨Z1311,(R (R Z5152 u36 36) u100 100),Z1311,Z1311⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5635,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u127 Z3049 127),Z6291,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4294,Z7279,(R u15 Z731 15)⟩,⟨Z1506,Z5254,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5769 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z6436,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z978,Z4510,(R Z7525 u88 88),Z978⟩,⟨(R Z1787 u36 36),Z5345,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2635 113),Z5931,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z6586,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3555,Z6658,(R u65 Z21 65)⟩,⟨Z1011,(R (R Z4574 u36 36) u100 100),Z7577,Z1011⟩,⟨Z1893,(R Z5372 u96 96),Z1893,Z1893⟩,⟨(R Z2694 u100 100),Z5991,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z233 65),Z3760,Z6880,(R u65 Z233 65)⟩,⟨Z1187,Z5071,Z7829,Z1187⟩,⟨Z2141,(R Z5525 u90 90),Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z6192,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4174,Z7191,(R u76 Z594 76)⟩,⟨Z1392,Z5183,Z1392,Z1392⟩,⟨Z2349,Z5693,Z2349,Z2349⟩,⟨(R u108 Z3109 108),Z6336,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4358,Z7349,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5280 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),(R Z5795 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3261 127),Z6490,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,Z6707,(R u1 Z39 1)⟩,⟨Z1045,(R Z4618 u102 102),Z7648,Z1045⟩,⟨Z1983,Z5407,Z1983,Z1983⟩,⟨(R u113 Z2744 113),Z6102,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,Z7081,(R u79 Z340 79)⟩,⟨Z1273,Z5101,Z1273,Z1273⟩,⟨Z2172,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2172,Z2172⟩,⟨Z2978,Z6219,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4214 u36 36) u100 100),Z7215,(R u79 Z648 79)⟩,⟨(R u76 Z1440 76),(R Z5208 u90 90),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2365,(R (R Z5723 u96 96) u102 102),Z2365,Z2365⟩,⟨(R u127 Z3152 127),(R Z6371 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z922,(R Z4410 u90 90),Z7434,Z922⟩,⟨Z1628,(R Z5313 u90 90),Z1628,Z1628⟩,⟨(R u49 Z2544 49),Z5817,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),Z6520,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,Z6763,(R u1 Z92 1)⟩,⟨(R (R Z1100 u6 6) u54 54),Z4664,Z7705,(R (R Z1100 u6 6) u54 54)⟩,⟨Z2044,Z5452,Z2044,Z2044⟩,⟨(R u63 Z2814 63),Z6131,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z441 65),Z3869,Z7111,(R u65 Z441 65)⟩,⟨Z1297,Z5135,Z1297,Z1297⟩,⟨(R u108 Z2223 108),(R (R (R Z5598 u36 36) u96 96) u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3013 u90 90),Z6254,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u70 Z702 70),Z4266,Z7241,(R u70 Z702 70)⟩,⟨Z1493,(R Z5231 u90 90),Z1493,Z1493⟩,⟨Z2397,(R (R (R Z5757 u36 36) u100 100) u102 102),Z2397,Z2397⟩,⟨(R u118 Z3208 118),Z6411,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z965,Z4466,(R Z7508 u88 88),Z965⟩,⟨(R Z1733 u36 36),(R (R Z5331 u90 90) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2595 49),Z5856,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,Z6555,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3699,(R Z6803 u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1135,Z4716,Z7750,Z1135⟩,⟨Z2108,(R Z5478 u102 102),Z2108,Z2108⟩,⟨Z2878,Z6160,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z489 76),Z4126,Z7154,(R u76 Z489 76)⟩,⟨Z1344,(R (R Z5156 u36 36) u100 100),Z1344,Z1344⟩,⟨Z2318,Z5650,Z2318,Z2318⟩,⟨(R u127 Z3061 127),(R Z6296 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4302,(R Z7293 u88 88),(R u79 Z749 79)⟩,⟨Z1510,(R Z5261 u96 96),Z1510,Z1510⟩,⟨(R Z2475 u44 44),(R (R Z5773 u36 36) u100 100),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 Z3238 63),Z6447,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z982,(R (R Z4518 u96 96) u102 102),(R Z7532 u88 88),Z982⟩,⟨Z1809,Z5350,Z1809,Z1809⟩,⟨Z2654,Z5958,Z2654,Z2654⟩,⟨Z3496,Z6598,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,Z6663,(R u65 Z25 65)⟩,⟨(R Z1018 u88 88),(R (R Z4584 u36 36) u100 100),Z7587,(R Z1018 u88 88)⟩,⟨Z1912,(R (R Z5376 u36 36) u100 100),Z1912,Z1912⟩,⟨(R Z2698 u100 100),Z5998,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),Z3764,Z7043,(R u72 (R u70 Z275 70) 72)⟩,⟨Z1195,Z5076,Z1195,Z1195⟩,⟨Z2145,(R (R (R (R Z5532 u36 36) u90 90) u96 96) u100 100),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z6198,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z605 76),Z4182,Z7195,(R u76 Z605 76)⟩,⟨Z1396,Z5191,Z1396,Z1396⟩,⟨Z2353,(R (R (R Z5710 u36 36) u96 96) u100 100),Z2353,Z2353⟩,⟨(R u108 Z3113 108),(R Z6350 u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z875,(R Z4374 u90 90),Z7361,Z875⟩,⟨(R Z1551 u90 90),(R Z5284 u102 102),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2530 113),(R Z5799 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6495,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3618,Z6738,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1063,Z4628,Z7667,Z1063⟩,⟨Z2009,(R Z5419 u90 90),Z2009,Z2009⟩,⟨(R u118 Z2788 118),Z6108,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3832,(R Z7085 u88 88),(R u72 (R u70 Z380 70) 72)⟩,⟨(R Z1283 u90 90),(R (R Z5106 u90 90) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2176 108),(R (R Z5555 u90 90) u102 102),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2986,Z6224,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z659 79),Z4234,Z7220,(R u79 Z659 79)⟩,⟨Z1456,Z5215,Z1456,Z1456⟩,⟨Z2373,(R Z5736 u96 96),Z2373,Z2373⟩,⟨(R u127 Z3163 127),(R Z6380 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z935,(R (R Z4432 u36 36) u100 100),Z7440,Z935⟩,⟨Z1659,(R (R Z5317 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u49 Z2551 49),Z5826,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R Z3316 u96 96),Z6531,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,Z6772,(R u65 Z117 65)⟩,⟨(R u118 Z1109 118),Z4678,Z7712,(R u118 Z1109 118)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z5460 u96 96),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R u127 Z2837 127),Z6138,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3876,Z7121,(R u65 Z450 65)⟩,⟨Z1301,(R Z5140 u96 96),Z1301,Z1301⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R (R Z5608 u36 36) u100 100) u102 102),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R Z3017 u90 90),Z6264,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4274 u36 36) u100 100),Z7251,(R u70 Z715 70)⟩,⟨Z1497,(R (R Z5237 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2401,(R (R Z5761 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u118 Z3217 118),Z6418,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z970,(R (R Z4476 u36 36) u100 100),(R Z7513 u88 88),Z970⟩,⟨Z1737,(R Z5335 u90 90),Z1737,Z1737⟩,⟨(R u49 Z2610 49),Z5883,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,Z6560,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3718,Z6826,(R u72 Z173 72)⟩,⟨Z1154,Z4726,Z7758,Z1154⟩,⟨Z2116,Z5491,Z2116,Z2116⟩,⟨Z2884,Z6170,Z2884,Z2884⟩⟩,⟨⟨(R Z510 u90 90),(R Z4136 u90 90),Z7162,(R Z510 u90 90)⟩,⟨Z1356,(R Z5160 u102 102),Z1356,Z1356⟩,⟨Z2329,(R Z5656 u96 96),Z2329,Z2329⟩,⟨Z3071,Z6306,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z753 79),(R Z4316 u90 90),(R Z7309 u88 88),(R u79 Z753 79)⟩,⟨Z1514,(R Z5267 u96 96),Z1514,Z1514⟩,⟨(R Z2479 u44 44),(R (R Z5778 u36 36) u100 100),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3249 127),Z6454,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z986,(R Z4534 u96 96),(R Z7542 u88 88),Z986⟩,⟨(R Z1815 u100 100),Z5358,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2668 u36 36),Z5964,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3517,Z6607,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,Z6620,(R u1 Z6 1)⟩,⟨Z998,(R Z4550 u96 96),(R Z7553 u88 88),Z998⟩,⟨Z1875,(R (R Z5364 u96 96) u102 102),Z1875,Z1875⟩,⟨Z2678,(R Z5976 u88 88),Z2678,Z2678⟩⟩,⟨⟨Z194,Z3738,Z6842,Z194⟩,⟨(R Z1177 u88 88),(R Z5059 u90 90),Z7797,(R Z1177 u88 88)⟩,⟨Z2128,(R Z5509 u90 90),Z2128,Z2128⟩,⟨(R u118 Z2896 118),(R Z6179 u88 88),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4146 u96 96),Z7176,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1375,Z5173,Z1375,Z1375⟩,⟨Z2340,(R (R Z5665 u36 36) u100 100),Z2340,Z2340⟩,⟨(R Z3094 u44 44),Z6316,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4332 u36 36) u100 100),Z7332,(R u15 Z762 15)⟩,⟨Z1519,(R (R Z5272 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2509 49),(R (R Z5785 u36 36) u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6464,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,Z6690,(R u65 Z30 65)⟩,⟨Z1023,(R Z4600 u102 102),Z7633,Z1023⟩,⟨Z1923,(R (R Z5381 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6014,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z3773,Z7050,(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1208 u8 8),Z5087,(R Z1208 u8 8),(R Z1208 u8 8)⟩,⟨Z2156,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2955 113),Z6204,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,Z4196,(R Z7205 u88 88),Z618⟩,⟨Z1405,(R Z5197 u96 96),Z1405,Z1405⟩,⟨Z2358,(R (R (R Z5715 u36 36) u96 96) u100 100),Z2358,Z2358⟩,⟨Z3119,(R Z6359 u88 88),Z3119,Z3119⟩⟩,⟨⟨Z889,(R (R Z4388 u90 90) u102 102),(R Z7402 u88 88),Z889⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5296,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2535 113),(R Z5807 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z6504,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3635,(R Z6750 u88 88),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1075,Z4646,Z7688,Z1075⟩,⟨Z2027,(R Z5430 u90 90),Z2027,Z2027⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6118,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z406,Z3858,Z7096,Z406⟩,⟨Z1290,(R (R Z5117 u36 36) u100 100),Z1290,Z1290⟩,⟨Z2187,(R Z5567 u90 90),Z2187,Z2187⟩,⟨Z2992,(R Z6238 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z690,Z4246,Z7228,Z690⟩,⟨Z1478,(R (R Z5224 u90 90) u96 96),Z1478,Z1478⟩,⟨Z2381,(R Z5748 u96 96),Z2381,Z2381⟩,⟨Z3177,(R Z6399 u88 88),Z3177,Z3177⟩⟩,⟨⟨Z950,Z4448,(R Z7494 u88 88),Z950⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5323,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5841,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3325,Z6538,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,Z6783,(R u65 Z129 65)⟩,⟨(R u118 Z1120 118),Z4694,Z7727,(R u118 Z1120 118)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5468 u36 36) u100 100),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u127 Z2849 127),Z6146,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z480 u12 12),Z3882,Z7131,(R Z480 u12 12)⟩,⟨Z1306,(R (R (R Z5148 u36 36) u100 100) u102 102),Z1306,Z1306⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z5620 u102 102),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 Z3025 63),Z6282,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4284,Z7274,(R u15 Z727 15)⟩,⟨Z1503,(R Z5247 u96 96),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5766 u36 36) u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3223 118),Z6426,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z975,Z4498,(R Z7521 u88 88),Z975⟩,⟨(R Z1763 u102 102),(R (R Z5342 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2632 113),Z5918,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,Z6572,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3546,Z6632,(R u1 Z18 1)⟩,⟨Z1005,(R (R Z4566 u36 36) u100 100),(R Z7565 u88 88),Z1005⟩,⟨Z1887,(R Z5369 u96 96),Z1887,Z1887⟩,⟨Z2686,Z5986,Z2686,Z2686⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3756,Z6866,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1183,(R Z5064 u102 102),Z7807,Z1183⟩,⟨Z2134,(R Z5518 u90 90),Z2134,Z2134⟩,⟨(R Z2910 u88 88),Z6186,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z555 79),Z4160,Z7185,(R u79 Z555 79)⟩,⟨Z1388,Z5178,Z1388,Z1388⟩,⟨Z2345,(R Z5675 u102 102),Z2345,Z2345⟩,⟨Z3101,Z6328,Z3101,Z3101⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4352,Z7344,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1535,(R (R Z5276 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u49 Z2515 49),(R Z5791 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6480,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z35,Z3596,Z6699,Z35⟩,⟨Z1037,(R Z4608 u102 102),Z7640,Z1037⟩,⟨Z1935,(R Z5388 u102 102),Z1935,Z1935⟩,⟨(R u113 Z2738 113),Z6026,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3799,Z7062,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1248,(R Z5093 u102 102),Z1248,Z1248⟩,⟨(R u108 Z2166 108),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2965,Z6211,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z645 79),Z4206,(R Z7211 u88 88),(R u79 Z645 79)⟩,⟨(R u76 Z1428 76),Z5204,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2362,(R (R Z5720 u96 96) u102 102),Z2362,Z2362⟩,⟨(R u63 Z3140 63),(R Z6366 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4404 u90 90),(R Z7410 u88 88),(R Z914 u90 90)⟩,⟨Z1617,Z5308,Z1617,Z1617⟩,⟨(R u113 Z2540 113),(R Z5811 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6512,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z6757,(R u65 Z71 65)⟩,⟨Z1081,Z4656,Z7693,Z1081⟩,⟨Z2032,Z5441,Z2032,Z2032⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6126,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,Z7104,(R u65 Z434 65)⟩,⟨Z1294,(R (R Z5128 u36 36) u100 100),Z1294,Z1294⟩,⟨(R Z2214 u44 44),(R Z5578 u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3005,Z6248,Z3005,Z3005⟩⟩,⟨⟨(R Z695 u6 6),(R Z4260 u90 90),Z7238,(R Z695 u6 6)⟩,⟨Z1483,(R Z5228 u90 90),Z1483,Z1483⟩,⟨Z2393,(R (R (R Z5754 u36 36) u100 100) u102 102),Z2393,Z2393⟩,⟨Z3200,Z6406,Z3200,Z3200⟩⟩,⟨⟨Z960,Z4456,(R Z7502 u88 88),Z960⟩,⟨Z1712,(R Z5328 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2576 113),Z5850,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3352,Z6547,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3694,(R Z6799 u88 88),(R (R Z162 u8 8) u12 12)⟩,⟨Z1130,Z4710,Z7742,Z1130⟩,⟨Z2104,(R (R Z5472 u36 36) u100 100),Z2104,Z2104⟩,⟨Z2859,Z6155,Z2859,Z2859⟩⟩,⟨⟨Z484,Z3950,Z7144,Z484⟩,⟨Z1314,(R (R Z5153 u36 36) u100 100),Z1314,Z1314⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨(R u127 Z3051 127),Z6292,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4296,Z7282,(R u15 Z741 15)⟩,⟨Z1507,(R (R (R Z5258 u36 36) u96 96) u100 100),Z1507,Z1507⟩,⟨Z2454,(R (R Z5770 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z6438,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z979,Z4512,(R Z7527 u88 88),Z979⟩,⟨(R Z1788 u36 36),Z5346,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2636 113),Z5939,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,Z6587,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3557,Z6659,(R u65 Z22 65)⟩,⟨Z1012,(R (R Z4576 u36 36) u100 100),Z7578,Z1012⟩,⟨Z1894,(R (R (R Z5373 u36 36) u100 100) u102 102),Z1894,Z1894⟩,⟨Z2695,Z5992,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z237 65),Z3761,(R Z7039 u88 88),(R u65 Z237 65)⟩,⟨Z1189,Z5073,Z7839,Z1189⟩,⟨Z2142,(R Z5528 u90 90),Z2142,Z2142⟩,⟨(R u49 Z2929 49),Z6194,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4176,Z7192,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1393,Z5186,Z1393,Z1393⟩,⟨Z2350,Z5704,Z2350,Z2350⟩,⟨Z3110,Z6338,Z3110,Z3110⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4360,Z7350,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5281 u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R Z5796 u102 102),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3262 127),Z6491,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,Z6708,(R u1 Z43 1)⟩,⟨Z1046,(R Z4620 u102 102),Z7651,Z1046⟩,⟨Z2001,Z5413,Z2001,Z2001⟩,⟨(R u113 Z2745 113),Z6103,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7082 u88 88),(R u79 Z343 79)⟩,⟨Z1274,(R Z5103 u90 90),Z1274,Z1274⟩,⟨(R u108 Z2173 108),(R (R Z5551 u90 90) u102 102),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2980,Z6220,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4216 u36 36) u100 100),Z7216,(R u79 Z656 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5211 u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2366,(R (R Z5724 u96 96) u102 102),Z2366,Z2366⟩,⟨(R u127 Z3153 127),(R Z6372 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z925,(R Z4418 u90 90),Z7435,Z925⟩,⟨Z1629,Z5314,Z1629,Z1629⟩,⟨(R u49 Z2545 49),Z5818,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z6522,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R Z6765 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z1101 u6 6) u54 54),Z4668,Z7706,(R (R Z1101 u6 6) u54 54)⟩,⟨(R Z2051 u36 36),(R (R (R Z5454 u36 36) u96 96) u100 100),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z2815 63),Z6132,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,Z7112,(R u65 Z446 65)⟩,⟨Z1298,Z5137,Z1298,Z1298⟩,⟨(R u108 Z2224 108),(R (R Z5599 u96 96) u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3014 u90 90),Z6255,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u70 Z705 70),Z4268,Z7244,(R u70 Z705 70)⟩,⟨Z1494,(R Z5232 u90 90),Z1494,Z1494⟩,⟨(R Z2398 u102 102),(R (R (R Z5758 u36 36) u100 100) u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u118 Z3211 118),Z6412,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z966,Z4468,(R Z7509 u88 88),Z966⟩,⟨(R Z1734 u36 36),(R Z5332 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2596 49),Z5859,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,Z6556,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3703,Z6817,(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1141,Z4718,Z7753,Z1141⟩,⟨Z2109,(R Z5479 u102 102),Z2109,Z2109⟩,⟨(R Z2880 u54 54),Z6166,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u76 Z496 76),Z4128,Z7157,(R u76 Z496 76)⟩,⟨Z1345,(R Z5157 u102 102),Z1345,Z1345⟩,⟨Z2319,(R (R (R Z5653 u36 36) u96 96) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3062 127),Z6298,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4306,Z7296,(R u79 Z750 79)⟩,⟨Z1511,(R Z5264 u96 96),Z1511,Z1511⟩,⟨(R Z2476 u44 44),(R (R Z5774 u36 36) u100 100),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 Z3242 63),Z6448,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z983,(R (R Z4520 u96 96) u102 102),(R Z7533 u88 88),Z983⟩,⟨(R Z1812 u100 100),(R Z5352 u96 96),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2656,Z5960,Z2656,Z2656⟩,⟨Z3498,Z6599,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,Z6664,(R u65 Z26 65)⟩,⟨(R Z1019 u88 88),(R (R Z4588 u36 36) u100 100),Z7596,(R Z1019 u88 88)⟩,⟨(R Z1918 u102 102),(R (R Z5377 u36 36) u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u100 100),Z5999,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),Z3765,Z7044,(R u72 (R u70 Z276 70) 72)⟩,⟨Z1197,(R Z5077 u96 96),Z1197,Z1197⟩,⟨Z2146,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z6199,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4186,Z7199,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1398,Z5193,Z1398,Z1398⟩,⟨Z2354,(R (R (R Z5711 u36 36) u96 96) u100 100),Z2354,Z2354⟩,⟨(R u108 Z3114 108),(R Z6352 u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z885,(R Z4376 u90 90),Z7380,Z885⟩,⟨(R (R Z1552 u90 90) u96 96),Z5285,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z5800 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z6496,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,Z6742,(R u65 Z63 65)⟩,⟨Z1070,Z4632,Z7669,Z1070⟩,⟨Z2015,(R (R Z5420 u90 90) u96 96),Z2015,Z2015⟩,⟨(R u118 Z2790 118),Z6110,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3842,(R Z7089 u88 88),(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1285 u90 90),(R Z5108 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 Z2177 108),(R (R Z5556 u90 90) u102 102),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2987,Z6230,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z660 79),Z4238,Z7223,(R u79 Z660 79)⟩,⟨Z1464,Z5218,Z1464,Z1464⟩,⟨Z2375,(R Z5738 u96 96),Z2375,Z2375⟩,⟨(R u127 Z3164 127),(R Z6387 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z939,(R Z4434 u102 102),Z7441,Z939⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5318 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z5827,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3317,Z6532,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,Z6775,(R u65 Z118 65)⟩,⟨(R u70 Z1110 70),Z4680,Z7714,(R u70 Z1110 70)⟩,⟨Z2064,(R Z5461 u96 96),Z2064,Z2064⟩,⟨(R u127 Z2840 127),Z6139,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,Z7124,(R u65 Z452 65)⟩,⟨Z1302,(R Z5141 u96 96),Z1302,Z1302⟩,⟨(R u108 Z2274 108),(R (R Z5610 u36 36) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3018,Z6270,Z3018,Z3018⟩⟩,⟨⟨Z716,(R (R Z4276 u36 36) u100 100),Z7253,Z716⟩,⟨Z1499,(R Z5238 u102 102),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5762 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3218 118),Z6419,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z971,(R Z4478 u102 102),(R Z7514 u88 88),Z971⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5336 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z5886,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,Z6566,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3719,Z6829,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1167,Z4728,Z7765,Z1167⟩,⟨Z2119,Z5501,Z2119,Z2119⟩,⟨(R Z2885 u54 54),Z6172,(R Z2885 u54 54),(R Z2885 u54 54)⟩⟩,⟨⟨Z512,Z4138,Z7169,Z512⟩,⟨Z1363,(R Z5161 u102 102),Z1363,Z1363⟩,⟨Z2330,(R Z5658 u96 96),Z2330,Z2330⟩,⟨Z3082,Z6308,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z754 79),Z4324,(R Z7313 u88 88),(R u79 Z754 79)⟩,⟨Z1515,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1515,Z1515⟩,⟨(R u108 Z2491 108),(R (R Z5779 u36 36) u100 100),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R u127 Z3250 127),Z6455,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z987,(R Z4538 u96 96),(R Z7545 u88 88),Z987⟩,⟨Z1817,Z5359,Z1817,Z1817⟩,⟨Z2669,Z5966,Z2669,Z2669⟩,⟨Z3521,Z6608,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32827 ok32827)
