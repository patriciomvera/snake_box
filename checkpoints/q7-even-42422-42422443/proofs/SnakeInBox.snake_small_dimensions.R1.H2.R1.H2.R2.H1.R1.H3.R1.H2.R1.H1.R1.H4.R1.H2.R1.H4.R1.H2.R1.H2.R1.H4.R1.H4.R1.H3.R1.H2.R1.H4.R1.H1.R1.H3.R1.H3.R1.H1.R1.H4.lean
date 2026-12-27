import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35693 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424537) (lf 9932406804) (lf 57349)) (node (lf 6509830173) (lf 981880387217866798) (lf 16375513180) (lf 6509830173)) (node (lf 127008023109831) (lf 1008892084880769052) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 12818907144) (lf 8255266859) (lf 8255266859))) (node (node (lf 10268778631) (lf 3162439) (lf 909820588183601188) (lf 10268778631)) (node (lf 59926403964965) (lf 1135017065582231587) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 117653516058668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 1004406082137194534) (lf 16175194349) (lf 16175194349))) (node (node (lf 1319057) (lf 3539313) (lf 8707691956389057855526) (lf 1319057)) (node (lf 1499191) (lf 1116971880478507024) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 9150512902146787754038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554745) (lf 122608163717180) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393353) (lf 963853888912646168) (lf 134152364916786) (lf 12416393353)) (node (lf 8389107771) (lf 819738699360550936) (lf 8389107771) (lf 8389107771)) (node (lf 8929278100447367282850) (lf 8265123239698251857992) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007727) (lf 765686706262540296) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1138823) (lf 3178789) (lf 7231925398996240449556) (lf 1138823)) (node (lf 319523) (lf 1135014320695902262) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 1080949679992602652) (lf 13490512009) (lf 13490512009)) (node (lf 68727060930637) (lf 860290892853379092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3539279) (lf 12348489764) (lf 11476787339)) (node (lf 11745419407) (lf 1008923977362178134) (lf 11745419407) (lf 11745419407)) (node (lf 1728709) (lf 1080976068271767596) (lf 1728709) (lf 1728709)) (node (lf 16846332147) (lf 1004413778987139114) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893651) (lf 3441021) (lf 6936804527508742930474) (lf 1677893651)) (node (lf 9076653869361651925158) (lf 1134986279256588304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057741) (lf 9298059835337991585850) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 819744752848519196) (lf 129754720993336) (lf 14698373275)) (node (lf 16912982202) (lf 900803493190172696) (lf 16912982202) (lf 16912982202)) (node (lf 15906676933) (lf 8855419052257054507084) (lf 15906676933) (lf 15906676933)) (node (lf 1958111) (lf 7231889363602151653384) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630814725) (lf 3359023) (lf 8707709960891962720276) (lf 4630814725)) (node (lf 15503581351) (lf 112155286855744) (lf 15503581351) (lf 15503581351)) (node (lf 129206375243915) (lf 9298077833243826683932) (lf 129206375243915) (lf 129206375243915)) (node (lf 1135039063399416036) (lf 1099000914557960212) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112160656146564) (lf 3244381) (lf 1044942872669356068) (lf 112160656146564)) (node (lf 92487031319406406267060242) (lf 1135030262339436640) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14430134471) (lf 1135043453861691436) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 12819251250) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838921751) (lf 107212047745040) (lf 8560172049193664806954) (lf 5838921751)) (node (lf 16711622839) (lf 9150666003643397701648) (lf 16711622839) (lf 16711622839)) (node (lf 1827023) (lf 1117004865827602496) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 14093639762) (lf 2072701) (lf 2072701))) (node (node (lf 12684861589) (lf 95668450738220) (lf 12617220156) (lf 12684861589)) (node (lf 11806492703664705568800) (lf 7600977376260437671960) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911015) (lf 9298140915524447191126) (lf 16040911015) (lf 16040911015)) (node (lf 17249050865) (lf 103363220307976) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 127553281785876) (lf 11208351879)) (node (lf 58827831877675) (lf 136347495432227) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980293) (lf 927837185984806956) (lf 13758980293) (lf 13758980293)) (node (lf 16040943823) (lf 122609103093796) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3178857) (lf 127550328897572) (lf 11745222795)) (node (lf 7852236851) (lf 7895891089861657165840) (lf 7852236851) (lf 7852236851)) (node (lf 16711868569) (lf 900819985864589366) (lf 16711868569) (lf 16711868569)) (node (lf 16577781975) (lf 14966784056) (lf 16577781975) (lf 16577781975))) (node (node (lf 31338296188937) (lf 1116999919636250640) (lf 8560118010396182773810) (lf 31338296188937)) (node (lf 138001394393259) (lf 918817891967926296) (lf 138001394393259) (lf 138001394393259)) (node (lf 942147) (lf 1135039055815114816) (lf 942147) (lf 942147)) (node (lf 139105067180221) (lf 1099000918718709842) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564833) (lf 123158389325868) (lf 111063962566726) (lf 1564833)) (node (lf 13758963909) (lf 9298122867041077215256) (lf 13758963909) (lf 13758963909)) (node (lf 16175145191) (lf 666607518017028104) (lf 16175145191) (lf 16175145191)) (node (lf 3350935) (lf 115457848393736) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3375389) (lf 1098959680723779604) (lf 548869)) (node (lf 4362346513) (lf 1080971124630487086) (lf 1098993765584699474) (lf 4362346513)) (node (lf 7896134315035445444742) (lf 7527055294175667142684) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 1062972116733624328) (lf 15906726091) (lf 15906726091))) (node (node (lf 10268844169) (lf 3162443) (lf 828760191729549348) (lf 10268844169)) (node (lf 1351139264859291684) (lf 1008918477656555596) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 12470404365078690807826) (lf 138546787123244) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 17248952553) (lf 12819152934) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570256915) (lf 3252619) (lf 8707709970787567370278) (lf 5570256915)) (node (lf 65424633258023) (lf 7896026197850478526480) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410684874907) (lf 9150593966940080570422) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018101) (lf 1098983325056270396) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107144219) (lf 1008889885857439768) (lf 103366441533496) (lf 6107144219)) (node (lf 4362575917) (lf 8043600154838469885976) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 9150593976835685220424) (lf 7047258181) (lf 7047258181)) (node (lf 2105595) (lf 882780298319003656) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1204363) (lf 3326245) (lf 8707664924895688933396) (lf 1204363)) (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 1044945627757707400) (lf 7600959364060951412764) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 1004411578487455764) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3277139) (lf 1062950674377408548) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 1135024766928781398) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14161584277) (lf 1117005965339246636) (lf 14161584277) (lf 14161584277)) (node (lf 16577880243) (lf 105014769713194) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 3383707) (lf 7748461266753439596586) (lf 86321931657363)) (node (lf 1515577) (lf 8855337954478412857360) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861196) (lf 918844280247222336) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8255266875) (lf 1004418178912763974) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521685) (lf 900809546141335580) (lf 9003074058645175894072) (lf 51129505521685)) (node (lf 1564735) (lf 981868287690801176) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 9150593979034708475980) (lf 7449944167) (lf 7449944167)) (node (lf 2105473) (lf 8707628889501600137224) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1220741) (lf 3506479) (lf 8560172037099036901396) (lf 1220741)) (node (lf 1515687) (lf 113254932701248) (lf 1515687) (lf 1515687)) (node (lf 8634004080183119200394) (lf 8265105201110486532124) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1135039063399366860) (lf 122606955348004) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1140973575) (lf 3408225) (lf 108857825738788) (lf 1140973575)) (node (lf 133603213598867) (lf 1135039058432458864) (lf 133603213598867) (lf 133603213598867)) (node (lf 16577650839) (lf 918829986595995694) (lf 16577650839) (lf 16577650839)) (node (lf 8121147507) (lf 1044932977064927282) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429659287) (lf 79169132453904) (lf 8560181056392919564330) (lf 14429659287)) (node (lf 1531963) (lf 702645109048705048) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 1117005965339246656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 1826908) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270351) (lf 102265520603180) (lf 1098981670956793916) (lf 270351)) (node (lf 614467) (lf 8855355973274968883224) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 9150593986731289870426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 17248952545) (lf 7305793433487435923464) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 1062930883168403476) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 138551552344128) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 1135002771930857516) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1826852) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3178861) (lf 1099005860212703268) (lf 13892968591)) (node (lf 4094107685) (lf 9150269686876188377104) (lf 4094107685) (lf 4094107685)) (node (lf 2040009) (lf 1008906378532094006) (lf 2040009) (lf 2040009)) (node (lf 2039929) (lf 1062972119954849848) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 878287699444989976) (lf 103366038880306) (lf 101715094462613)) (node (lf 7010609527555859234970) (lf 1008889885857513496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 8043699260418551283784) (lf 1990885) (lf 1990885)) (node (lf 139104664527037) (lf 1099008066416705644) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564827) (lf 136352529055788) (lf 134153707094086) (lf 1564827)) (node (lf 47834058006599) (lf 9298140881439586730008) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388489) (lf 860285394489851912) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 134149546344456) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3490077) (lf 91269397528596) (lf 155659)) (node (lf 10805813393) (lf 1135014320159031342) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 7379535384781250838556) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 122605478903828) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3293515) (lf 11945787428) (lf 1138699)) (node (lf 25841409253391) (lf 1008919577168183374) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309215443) (lf 981894675969933356) (lf 16309215443) (lf 16309215443)) (node (lf 7852679251) (lf 122606687322150) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013707411) (lf 3449251) (lf 108862791794726) (lf 12013707411)) (node (lf 101717107957911) (lf 9150422809263519252496) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331803290) (lf 918836583665762362) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16712114361) (lf 13154902084) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361555) (lf 1080953530968047640) (lf 9002857885863061717048) (lf 10537361555)) (node (lf 68723839311917) (lf 9297978751853001097240) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 9298276015816687157320) (lf 7315693605) (lf 7315693605)) (node (lf 2105535) (lf 74772964999176) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3326247) (lf 7305739396888977145876) (lf 1597587)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150485866255372320796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091627) (lf 9932890132) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10537279621) (lf 3424599) (lf 103360267517988) (lf 10537279621)) (node (lf 1974417) (lf 1117012567442522202) (lf 1974417) (lf 1974417)) (node (lf 2007189) (lf 1008926169741606956) (lf 2007189) (lf 2007189)) (node (lf 9224480056519836713138) (lf 1004403883919212594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537345173) (lf 3506559) (lf 7231970447087142141994) (lf 10537345173)) (node (lf 35737953558553) (lf 8265060158517142978576) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826911) (lf 1080973869248479296) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 13557555274) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 1008895937198424092) (lf 882808887232200764) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1134990677303099416) (lf 516143) (lf 516143)) (node (lf 7449927719) (lf 9298276018015710412876) (lf 7449927719) (lf 7449927719)) (node (lf 8658067521) (lf 8707664918298619166728) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3408183) (lf 108861583835156) (lf 1543577607)) (node (lf 15637733513) (lf 119857706909760) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 9298140883638609985564) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 122607894986788) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723147) (lf 3514795) (lf 111056849027108) (lf 5301723147)) (node (lf 1089973376418857106) (lf 5756068777307456864272) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1761481) (lf 8265042160611307880494) (lf 1761481) (lf 1761481)) (node (lf 7986896951) (lf 860290895269298232) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 927848735286345744) (lf 127554758180906) (lf 14429642887)) (node (lf 67623924883483) (lf 8855139800492854706200) (lf 67623924883483) (lf 67623924883483)) (node (lf 140752589668512) (lf 1008926169741606976) (lf 140752589668512) (lf 140752589668512)) (node (lf 114852675792889672658419804) (lf 15839256684) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 109962102112300) (lf 8707755023276515573828) (lf 221199)) (node (lf 1663171) (lf 8265069170114444247064) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 9298240000213807661152) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195139) (lf 9002893888271801679880) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271621) (lf 3522881) (lf 765703198936973348) (lf 13745036271621)) (node (lf 129204361715851) (lf 981894683016511560) (lf 129204361715851) (lf 129204361715851)) (node (lf 12322920488879339913230) (lf 1116992771199516716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 127556167467044) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 3342701) (lf 93469628776486) (lf 1224996691971784712)) (node (lf 7852204069) (lf 8264843985735028801552) (lf 7852204069) (lf 7852204069)) (node (lf 16711753881) (lf 8265042165009354391606) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515496) (lf 1004410481660166204) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 783715955561054232) (lf 9002857882564526833714) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 6715398552731947221016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 9298077857433082495048) (lf 1990887) (lf 1990887)) (node (lf 1153060609606910140) (lf 7231790284410349322248) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1826967) (lf 837765199141748782) (lf 129755928952906) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 9150666008041444212760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081641) (lf 860290892048072712) (lf 16712081641) (lf 16712081641)) (node (lf 3326217) (lf 9003056017858387312648) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 765693306687799316) (lf 1138821)) (node (lf 15100813457) (lf 981884785264377910) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 918820090991345692) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1004396185324437524) (lf 1941613) (lf 1941613))) (node (node (lf 1171595) (lf 3408207) (lf 846777889042399268) (lf 1171595)) (node (lf 11142328850567594819598) (lf 1080977173353726030) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 1135017065582231596) (lf 16309182611) (lf 16309182611)) (node (lf 8255332435) (lf 1004406082405629994) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161240211) (lf 3219847) (lf 134151559610406) (lf 14161240211)) (node (lf 135801968418983) (lf 981863889644290064) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555816989) (lf 7527172404258653405242) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 1044942878508122180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 1134996726496591896) (lf 108863999754296) (lf 12550627475)) (node (lf 8389107741) (lf 8264979098121896673304) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 8043744298613848326220) (lf 15906709733) (lf 15906709733)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 9002839851673342902292) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 109962102112320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 8043699236229295472668) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057823949) (lf 1044916484390510612) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 85771571773572) (lf 3359067) (lf 891820483057057828) (lf 85771571773572)) (node (lf 7717969971) (lf 1080987068958376032) (lf 7717969971) (lf 7717969971)) (node (lf 65426781003847) (lf 1117015860944044076) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936103172250681444) (lf 1004410480989077554) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 878285499884830736) (lf 8707709972986590625834) (lf 1237015)) (node (lf 8120705081) (lf 8265105194513416765456) (lf 8120705081) (lf 8120705081)) (node (lf 778319) (lf 963882476215304256) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 122609103241290) (lf 16846250203) (lf 16846250203))) (node (node (lf 12684861595) (lf 1116982328255512604) (lf 108864268189756) (lf 12684861595)) (node (lf 11806208975238779568160) (lf 8265042148516679974936) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577798375) (lf 9298140911126400680014) (lf 16577798375) (lf 16577798375)) (node (lf 8657969249) (lf 8707691939896383438856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3359035) (lf 111060607123476) (lf 9597689991)) (node (lf 127555698213000) (lf 131948912050211) (lf 127555698213000) (lf 127555698213000)) (node (lf 1495254455082893380) (lf 9298239962830412316700) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16175194347) (lf 122608700391460) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3228003) (lf 15570108452) (lf 9731956875)) (node (lf 3825623061) (lf 684626312492679184) (lf 3825623061) (lf 3825623061)) (node (lf 16711950551) (lf 8265060175009817395246) (lf 16711950551) (lf 16711950551)) (node (lf 16712130775) (lf 909832140437930040) (lf 16712130775) (lf 16712130775))) (node (node (lf 13745439023113) (lf 1008885487810928656) (lf 1062942977796309034) (lf 13745439023113)) (node (lf 103916399648939) (lf 819738698689380376) (lf 103916399648939) (lf 103916399648939)) (node (lf 942183) (lf 1080987063388209216) (lf 942183) (lf 942183)) (node (lf 114852565098911132447113276) (lf 16375513183) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 86441664369572614215221262) (lf 117658683621420) (lf 129755526299716) (lf 86441664369572614215221262)) (node (lf 11953832472922519257092) (lf 8043744270026546003992) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282196226605860044872) (lf 12818571300) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3285391) (lf 891787499184635912) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3227973) (lf 1062940778772611108) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 1080973869248479267) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 1135009369000722476) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200723052) (lf 134155384815652) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 149535729000456) (lf 3441009) (lf 97867675353126) (lf 149535729000456)) (node (lf 7852236821) (lf 900799095143497744) (lf 7852236821) (lf 7852236821)) (node (lf 67626206978123) (lf 8043699250522946633782) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 12819333180) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10268876937) (lf 107212584779800) (lf 9002893911361545863218) (lf 10268876937)) (node (lf 35738222026781) (lf 8264925054926368129048) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 9298086864632337252424) (lf 1925315) (lf 1925315)) (node (lf 1056887) (lf 666607517815701512) (lf 1056887) (lf 1056887))) (node (node (lf 1318945) (lf 900827139535339566) (lf 129756465823826) (lf 1318945)) (node (lf 127007486189767) (lf 85766202294300) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 891817738707189768) (lf 1925227) (lf 1925227)) (node (lf 3522833) (lf 828743699055018004) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 90117) (lf 3490073) (lf 81370034765844) (lf 90117)) (node (lf 2214797329) (lf 1008901984982138926) (lf 129757942218856) (lf 2214797329)) (node (lf 118211393151111) (lf 1116978477548273692) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 9127583752) (lf 7181262891) (lf 7181262891))) (node (node (lf 13490004103) (lf 3211591) (lf 11408850980) (lf 13490004103)) (node (lf 59927477723179) (lf 1135017065582231619) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 123151745286188) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1004410480183771174) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 3178869) (lf 7231970444888118886438) (lf 1204243)) (node (lf 31339772796967) (lf 1134986279256424464) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357895706) (lf 8855401025763917086774) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130793) (lf 1044940129527726140) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 963859940656201752) (lf 9003056040948131495986) (lf 6789122479188201341064)) (node (lf 33539064438813) (lf 7379517368183718068248) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 9150566955237920948296) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 801715503818375176) (lf 974959) (lf 974959)))) (node (node (node (lf 1204359) (lf 3195173) (lf 7305712375291212873748) (lf 1204359)) (node (lf 352291) (lf 102265520652346) (lf 352291) (lf 352291)) (node (lf 15638012101) (lf 1116978477548437532) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930605) (lf 1004406080929234964) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3162451) (lf 945857082320945188) (lf 13624270987)) (node (lf 16040452263) (lf 1080981569252753494) (lf 16040452263) (lf 16040452263)) (node (lf 2007251) (lf 1117004865827602476) (lf 2007251) (lf 2007251)) (node (lf 16443662547) (lf 12819185706) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 3506557) (lf 7231952432688632627242) (lf 1946361877)) (node (lf 9076653869361651925142) (lf 7527172381168909221904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555702301) (lf 8043699252721969889338) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 13289119814) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 837759151358033948) (lf 134152767569976) (lf 8043618171440365453450)) (node (lf 138551150198940) (lf 918817891968090136) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443547845) (lf 9150566957436944203852) (lf 16443547845) (lf 16443547845)) (node (lf 1958079) (lf 7305676339897124077576) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1122437) (lf 3408175) (lf 9002857866071852417044) (lf 1122437)) (node (lf 12282290311) (lf 112163272884288) (lf 12282290311) (lf 12282290311)) (node (lf 129207314800843) (lf 8265069172313467502620) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152652) (lf 91263693275172) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 112160656195716) (lf 3277149) (lf 1062957271447273508) (lf 112160656195716)) (node (lf 102816619585683) (lf 1135030264486920288) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577650899) (lf 819750793988456494) (lf 16577650899) (lf 16577650899)) (node (lf 16980549861) (lf 1004418177570586674) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 783715955024183312) (lf 8707746001783609655338) (lf 10268893331)) (node (lf 136901614297241) (lf 9298275985030361579536) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 1135019264605519936) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 14966997074) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 846764701413228692) (lf 107214061027372) (lf 127555966140476) (lf 846764701413228692)) (node (lf 1597507) (lf 7896125281440327368728) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 8855446079352376918102) (lf 16577781959) (lf 16577781959)) (node (lf 17249050849) (lf 8560136001704948105224) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 129752305074196) (lf 13355835527)) (node (lf 58827831894059) (lf 136350381572160) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480331) (lf 963865983540641836) (lf 15906480331) (lf 15906480331)) (node (lf 16040943791) (lf 516132) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3211625) (lf 129749620588580) (lf 13892706443)) (node (lf 3422855189) (lf 8043465042451602014224) (lf 3422855189) (lf 3422855189)) (node (lf 1843401) (lf 918834384642506806) (lf 1843401) (lf 1843401)) (node (lf 16577781943) (lf 1004418177973239864) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 1134996725959720976) (lf 8707691962986127622194) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 927825091356885016) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1135043453861691456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 134155384815708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 131952334995500) (lf 115462009143366) (lf 1826977)) (node (lf 13490495621) (lf 8265123213309972791320) (lf 13490495621) (lf 13490495621)) (node (lf 16712016103) (lf 105012487553032) (lf 16712016103) (lf 16712016103)) (node (lf 3416479) (lf 9127559176) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 90119) (lf 3391773) (lf 6567788569145960087572) (lf 90119)) (node (lf 6509830161) (lf 1116988376039227438) (lf 1062977062656868444) (lf 6509830161)) (node (lf 8486430125394151096454) (lf 819740898383806492) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 1098983321566609416) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490069641) (lf 3195211) (lf 846774590507466788) (lf 13490069641)) (node (lf 1351139265865949226) (lf 1008918473160097859) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512451469747699730) (lf 918844280247222316) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1153054011731837160) (lf 11140849702) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5570453523) (lf 3375481) (lf 9002857875967457067046) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8264961079325340647440) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126021967331868874) (lf 9150666024534118629430) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141303956283577) (lf 1099000917242314812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959644179) (lf 1008895936929988632) (lf 846777891189915704) (lf 3959644179)) (node (lf 4362575901) (lf 8264961083723387158552) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 9298167929425630068808) (lf 7047258149) (lf 7047258149)) (node (lf 2105591) (lf 891787497707962376) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335435) (lf 3162407) (lf 9002812830075578630164) (lf 1335435)) (node (lf 1466531) (lf 918836589504331834) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 8043681221830785957916) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 909832138022010900) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537279627) (lf 3293523) (lf 1098979471933243428) (lf 10537279627)) (node (lf 1433745) (lf 1008926174237950042) (lf 1433745) (lf 1433745)) (node (lf 16443400341) (lf 1135020364117164076) (lf 16443400341) (lf 16443400341)) (node (lf 16846315731) (lf 1098983323848310826) (lf 16846315731) (lf 16846315731))) (node (node (lf 10268876947) (lf 3408255) (lf 828755796099006506) (lf 10268876947)) (node (lf 4362543159) (lf 9150485859658302554128) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441861148) (lf 927851479636181056) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8255135803) (lf 122608834805830) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 900827138327379996) (lf 7305793462074738245692) (lf 51131384569877)) (node (lf 532543) (lf 1008889885857677336) (lf 532543) (lf 532543)) (node (lf 7986815079) (lf 9298167931624653324364) (lf 7986815079) (lf 7986815079)) (node (lf 8658067577) (lf 9002776794681489833992) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1613957) (lf 3277107) (lf 8707745989688981749780) (lf 1613957)) (node (lf 1368201) (lf 113262784528448) (lf 1368201) (lf 1368201)) (node (lf 8634058123378647646346) (lf 9298122869240100470812) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 105015306240036) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3440993) (lf 1044943972181000228) (lf 3154255887)) (node (lf 837769598262853778) (lf 1135039060579942512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116066455) (lf 1008901980485582894) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147495) (lf 1062954527366152242) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 89619861864464) (lf 8707773023381373927466) (lf 12282159251)) (node (lf 33539064487979) (lf 7526974227183351070744) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450695200) (lf 981902372551442496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 15570821224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 516129) (lf 10939269164) (lf 9003056046445689634876) (lf 516129)) (node (lf 680003) (lf 9150503878454858579992) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 9298167939321234718810) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281824) (lf 107761266884616) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 8707908119275567382548) (lf 7305658333200028598407)) (node (lf 90068884532267569981440010) (lf 927851487487967304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028197556295) (lf 100059853537324) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 122609640030244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3195245) (lf 1099008059235991588) (lf 7600842263877932630150)) (node (lf 4094107669) (lf 9297843639466133225488) (lf 4094107669) (lf 4094107669)) (node (lf 1646745) (lf 1080963973643763766) (lf 1646745) (lf 1646745)) (node (lf 66528440393833) (lf 1098983324787834936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268893333) (lf 83565836787736) (lf 846774592655032370) (lf 10268893333)) (node (lf 9224227824150620029098) (lf 1080947480969183256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 8265060189303468556360) (lf 1876163) (lf 1876163)) (node (lf 1153060609606975724) (lf 666607514057605128) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1826971) (lf 138549404860460) (lf 8707908146763358076998) (lf 1826971)) (node (lf 56630687948871) (lf 8855446045267516456984) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175145189) (lf 1004400582565707784) (lf 16175145189) (lf 16175145189)) (node (lf 3178761) (lf 945830694713180168) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3522845) (lf 8707610881700160389140) (lf 548875)) (node (lf 15100813469) (lf 100066497396790) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 7527109337371195686940) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 747678908379611156) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3342667) (lf 1044932977064558628) (lf 2885804043)) (node (lf 61026049810471) (lf 1008919572671742019) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 1008916274136809516) (lf 14430134419) (lf 14430134419)) (node (lf 7852679219) (lf 1099000915765919782) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013723795) (lf 3506553) (lf 111061815083046) (lf 12013723795)) (node (lf 135802102669491) (lf 900799095143661584) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 1008908577555349562) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018089) (lf 13154115652) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 1080971123154092056) (lf 107764488110136) (lf 10537361547)) (node (lf 68723839311901) (lf 837753097870065688) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 8043708269816829296716) (lf 7852564549) (lf 7852564549)) (node (lf 2056439) (lf 1044909887320260616) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 101165002326036) (lf 7158066364012550996100)) (node (lf 30239724199943) (lf 1080966176089964602) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 9298059818845317169180) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507057873101) (lf 14966489108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13758505093) (lf 3473751) (lf 1044938474622779428) (lf 13758505093)) (node (lf 16107552912) (lf 1135026963804553306) (lf 16107552912) (lf 16107552912)) (node (lf 16443285653) (lf 1080983764853276716) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 860290894866645042) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 3539327) (lf 103365502009386) (lf 10268876933)) (node (lf 66524816023607) (lf 8043708236831480463376) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1117002666804314176) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 13556768842) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164998020239958042) (lf 1008892084880957468) (lf 8560172059089269456956) (lf 10478164998020239958042)) (node (lf 1564859) (lf 7527172385566955733016) (lf 1564859) (lf 1564859)) (node (lf 7986798631) (lf 8265105228598277226574) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 9002812823478508863496) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 891794096254402580) (lf 2617319431)) (node (lf 1515657) (lf 119859854393408) (lf 1515657) (lf 1515657)) (node (lf 59928551710789) (lf 8855446047466539712540) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 105015977410596) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154239495) (lf 3539297) (lf 1062960569982205988) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 684626311150501904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2040023) (lf 9150485876150976970798) (lf 2040023) (lf 2040023)) (node (lf 7986667575) (lf 1004406083345154104) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963877532305375248) (lf 129753781469226) (lf 14429905047)) (node (lf 94902964506261946789871642) (lf 9150287705672744402968) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 843877) (lf 1080983764853276736) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 15838576735) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 109964249595948) (lf 111063828348996) (lf 188431)) (node (lf 1728707) (lf 8855364980474223640600) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 9298276029010826690656) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3219847) (lf 7453376393276635529224) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 846767993437601828) (lf 40133315338245)) (node (lf 129205167022219) (lf 1008916278633300040) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 102258876825644) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242088) (lf 129755190755364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149534722342920) (lf 3285391) (lf 8707628905994274553894) (lf 149534722342920)) (node (lf 7852204053) (lf 9150287701274697891856) (lf 7852204053) (lf 7852204053)) (node (lf 1117015867253129368) (lf 8855337975369133785142) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 113643749955258445950943288) (lf 891817742196850748) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349909) (lf 819744752580083736) (lf 107764085456946) (lf 101715631349909)) (node (lf 1548349) (lf 783709902341521432) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8265069196502723313736) (lf 1892547) (lf 1892547)) (node (lf 1139548161054703804) (lf 7305577260705321746440) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564815) (lf 95668450885678) (lf 134153975529546) (lf 1564815)) (node (lf 98531217821732469624815622) (lf 9298239960631389061144) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 1004406080123928584) (lf 16175145161) (lf 16175145161)) (node (lf 3375377) (lf 747678904554389524) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 8707628896098669903892) (lf 1204357)) (node (lf 1008894837687255184) (lf 1008913531129298998) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13490512069) (lf 963856087936139292) (lf 13490512069) (lf 13490512069)) (node (lf 62129722712109) (lf 860285395295158292) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 1269899) (lf 3440975) (lf 882806686598234148) (lf 1269899)) (node (lf 11745452199) (lf 1117005970372755534) (lf 11745452199) (lf 11745452199)) (node (lf 133605092909203) (lf 963882476215304236) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255332403) (lf 1004410480452206634) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 3375485) (lf 9003074048749571244070) (lf 14161436819)) (node (lf 135801968418967) (lf 1008885487811166224) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725718605901) (lf 8265042167208377647162) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 1062972120760156228) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 1135014318682636312) (lf 111063023042616) (lf 14698111123)) (node (lf 68723570745373) (lf 8855274908481676066840) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 8265105227498765598796) (lf 16443580645) (lf 16443580645)) (node (lf 2023663) (lf 8707610875103090622472) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 7231970434992514236436) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 109964249595968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813212455051) (lf 8265060165114212745244) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104396091597) (lf 1062954525352886292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918820095555354756) (lf 3391835) (lf 909834881834975268) (lf 918820095555354756)) (node (lf 7718002739) (lf 1117015863829921888) (lf 7718002739) (lf 7718002739)) (node (lf 12618104422856248672278) (lf 1135030259721961516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 891817741525762098) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910035) (lf 734172510832263184) (lf 9002857878166480322602) (lf 1677910035)) (node (lf 8120639513) (lf 8265123208911926280208) (lf 8120639513) (lf 8120639513)) (node (lf 1843423) (lf 981896874993221696) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 1062972121162809418) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805813397) (lf 1116999920441557020) (lf 8560181066288524214332) (lf 10805813397)) (node (lf 11806492703664705601592) (lf 8855337958876459368472) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638257863) (lf 8855446074954330406990) (lf 15638257863) (lf 15638257863)) (node (lf 8657969217) (lf 9002839845076273135624) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3391803) (lf 909808494763917332) (lf 10134560903)) (node (lf 1400875) (lf 131952334995520) (lf 1400875) (lf 1400875)) (node (lf 1495254456089550922) (lf 9298275991627431346204) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16175194343) (lf 108864469516324) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3260771) (lf 15838576676) (lf 9731956871)) (node (lf 7852204083) (lf 7379382255796850196496) (lf 7852204083) (lf 7852204083)) (node (lf 15101255833) (lf 9298077843139431333934) (lf 15101255833) (lf 15101255833)) (node (lf 16712130743) (lf 1004413779926663224) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 1008895936393117712) (lf 8707908131370195288106) (lf 31337759301641)) (node (lf 103916399648923) (lf 837753097467297816) (lf 103916399648923) (lf 103916399648923)) (node (lf 843843) (lf 1117015860944044096) (lf 843843) (lf 843843)) (node (lf 114852675792886373586534460) (lf 16376389748) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 117660831105068) (lf 134153572876356) (lf 1319067)) (node (lf 97926681079912863791333380) (lf 8265105198911463276568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196226605860028488) (lf 122606687084582) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293443) (lf 8707754990291166740488) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143286557491204) (lf 3260741) (lf 828755793682972708) (lf 9740205143286557491204)) (node (lf 1053944578863022218) (lf 1080973869248479299) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 109955995140140) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723048) (lf 1004396186532397094) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1187983) (lf 3457393) (lf 8707664934791293583398) (lf 1187983)) (node (lf 7852040213) (lf 927820693310373904) (lf 7852040213) (lf 7852040213)) (node (lf 51133398212635) (lf 8265060179407863906358) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 12617244732) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12416393365) (lf 900827138058944536) (lf 9002902918560800620594) (lf 12416393365)) (node (lf 68723839311931) (lf 8855220865286147522584) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 8265105225299742343240) (lf 1925283) (lf 1925283)) (node (lf 1056879) (lf 8559955857719852957704) (lf 1056879) (lf 1056879))) (node (node (lf 2214830105) (lf 927837191689322542) (lf 134154512400466) (lf 2214830105)) (node (lf 113812943986823) (lf 900805692213264412) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 1004411577682149384) (lf 7315742795) (lf 7315742795)) (node (lf 3326229) (lf 846758097832935444) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 1044916484390027284) (lf 155653)) (node (lf 4362346521) (lf 1008913530592428078) (lf 134155988795496) (lf 4362346521)) (node (lf 127007486173319) (lf 1134992876326191132) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040960235) (lf 14966390792) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268778629) (lf 3293511) (lf 93464662720548) (lf 10268778629)) (node (lf 59927477723173) (lf 1135017070347386952) (lf 59927477723173) (lf 59927477723173)) (node (lf 63228026183699) (lf 131948912050220) (lf 63228026183699) (lf 63228026183699)) (node (lf 16175177961) (lf 1004411579695415334) (lf 16175177961) (lf 16175177961))) (node (node (lf 3422724115) (lf 3195253) (lf 103365233573926) (lf 3422724115)) (node (lf 31339772698647) (lf 819734301314039824) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825607806998102042) (lf 9150566945342316298294) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16712130745) (lf 1062954528037240892) (lf 16712130745) (lf 16712130745))) (node (node (lf 1269787) (lf 963877532842246168) (lf 9003074055346641010738) (lf 1269787)) (node (lf 68723570860077) (lf 7527091320773662916632) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 9298140907827865796680) (lf 7315726437) (lf 7315726437)) (node (lf 909407) (lf 828737101985251336) (lf 909407) (lf 909407)))) (node (node (node (lf 1335431) (lf 3227941) (lf 97866467393556) (lf 1335431)) (node (lf 417827) (lf 107214866481210) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 1134992876326354972) (lf 13490495625) (lf 13490495625)) (node (lf 62129722466349) (lf 882810540257738772) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476885643) (lf 3195219) (lf 101161244229668) (lf 11476885643)) (node (lf 16040452239) (lf 1080981571400237142) (lf 16040452239) (lf 16040452239)) (node (lf 1728661) (lf 1135019264605519916) (lf 1728661) (lf 1728661)) (node (lf 16443662515) (lf 11409285162) (lf 16443662515) (lf 16443662515))) (node (node (lf 1677893637) (lf 3539325) (lf 7453313361573549899818) (lf 1677893637)) (node (lf 9076653869361651826838) (lf 7600959357463881646096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057693) (lf 8265060181606887161914) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332443) (lf 13288333382) (lf 8255332443) (lf 8255332443))) (node (node (lf 1286173) (lf 89620667170844) (lf 1062950674377703480) (lf 1286173)) (node (lf 138551150198940) (lf 927825091357048856) (lf 138551150198940) (lf 138551150198940)) (node (lf 1099008067021611204) (lf 9298140910026889052236) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 1827007) (lf 93467615510536) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10000343173) (lf 3440943) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 15503646887) (lf 113254932676643) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456770) (lf 9298086840443081441308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416012) (lf 122606686879780) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 3318163) (lf 1098986069003108388) (lf 1171471)) (node (lf 133603213631667) (lf 1117024659922944112) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577650887) (lf 9150404811357684154414) (lf 16577650887) (lf 16577650887)) (node (lf 1135043461982863588) (lf 105015306584114) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 108863060230186) (lf 10268893319)) (node (lf 16711622809) (lf 702645107706527768) (lf 16711622809) (lf 16711622809)) (node (lf 1585337444088922204) (lf 963883575726948416) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 68727732084829) (lf 1564764) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 270363) (lf 100066497314860) (lf 129754989428796) (lf 270363)) (node (lf 565315) (lf 8043699234030272217112) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 9150593984532266614870) (lf 16577781927) (lf 16577781927)) (node (lf 17249018097) (lf 8707709954294892953608) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 134150351650836) (lf 11208417415)) (node (lf 90068884532267570048622626) (lf 136352529055808) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15906480325) (lf 1008901980485435436) (lf 15906480325) (lf 15906480325)) (node (lf 16040911055) (lf 1564708) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3309929) (lf 134148203970596) (lf 11745222791)) (node (lf 7852154917) (lf 8264825971336519286800) (lf 7852154917) (lf 7852154917)) (node (lf 2040033) (lf 927841584031465526) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 101161445851192) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428900450345598984) (lf 1135014318145765392) (lf 9002839868166017318962) (lf 10330428900450345598984)) (node (lf 138001260109995) (lf 963853888912719896) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 7600977402648716738632) (lf 1892581) (lf 1892581)) (node (lf 141304224719037) (lf 1099005865245966440) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 131954482479148) (lf 127556637229126) (lf 1269911)) (node (lf 8412634141899923931268) (lf 8855419023669752184856) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1004393985495842824) (lf 15638257865) (lf 15638257865)) (node (lf 3449251) (lf 127552476479496) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155655) (lf 3440925) (lf 6936723450620822208532) (lf 155655)) (node (lf 6510092321) (lf 1116999921649516590) (lf 9003074085033454960744) (lf 6510092321)) (node (lf 8486466154191170060422) (lf 9150404801462079504412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1099000913752653832) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490135177) (lf 3244363) (lf 882803388063301668) (lf 13490135177)) (node (lf 1351139265865949220) (lf 1008918479804039244) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 12470512453668770955282) (lf 927851479636181036) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1990771) (lf 14966636582) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3408249) (lf 107763280150566) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 8855256889685120040976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999919527894007962) (lf 9298276005921082507318) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16712114409) (lf 1004411581708681284) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107389979) (lf 1008889885857701912) (lf 8560136028093227171896) (lf 6107389979)) (node (lf 8389140541) (lf 8855256894083166552088) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 9150666034429723279432) (lf 7852630117) (lf 7852630117)) (node (lf 2105583) (lf 909801896485879816) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3211559) (lf 6936804515414115024916) (lf 1597579)) (node (lf 6778363941) (lf 927843788759089210) (lf 6778363941) (lf 6778363941)) (node (lf 50033081294923) (lf 8265042150715703230492) (lf 50033081294923) (lf 50033081294923)) (node (lf 110016382146554406048989228) (lf 1004413777510744084) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758505099) (lf 3342675) (lf 882808885621522468) (lf 13758505099)) (node (lf 1974447) (lf 1008926176385433690) (lf 1974447) (lf 1974447)) (node (lf 2007237) (lf 1008923970718318636) (lf 2007237) (lf 2007237)) (node (lf 16846315699) (lf 1099000916034355242) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537312403) (lf 3441023) (lf 8707691958588081111082) (lf 10537312403)) (node (lf 3825655833) (lf 9298059812248247402512) (lf 3825655833) (lf 3825655833)) (node (lf 12839492372788972978204) (lf 981894675969933376) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599027) (lf 1098987173548294214) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478020867438799962132) (lf 981874339434151964) (lf 7453367414664683094076) (lf 10478020867438799962132)) (node (lf 516155) (lf 1080947480969347096) (lf 516155) (lf 516155)) (node (lf 7047274567) (lf 9150666036628746534988) (lf 7047274567) (lf 7047274567)) (node (lf 8658067569) (lf 6936777487219280986120) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3424565) (lf 9002893894868871446548) (lf 1105927)) (node (lf 1908903) (lf 117653516058659) (lf 1908903) (lf 1908903)) (node (lf 8634058124478159274122) (lf 8265123215508996046876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 122607492284452) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3473761) (lf 1098987168514752548) (lf 5301739535)) (node (lf 1089973376620322978) (lf 1135043456478969976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 1116988373153087534) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 1098983324385181746) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 79169334018064) (lf 9002920928561263624234) (lf 14429642899)) (node (lf 67624059232299) (lf 8043483061248158040088) (lf 67624059232299) (lf 67624059232299)) (node (lf 1585337444088922144) (lf 1008923970718318656) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329235005) (lf 15570108511) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 4496818220) (lf 9003074060844199149628) (lf 778273)) (node (lf 1614019) (lf 9298077831044803428376) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 9298239996915272777818) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 882780299929878536) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3473729) (lf 9003056024455457079316) (lf 1122313)) (node (lf 102816082649227) (lf 963880284506996808) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339946054) (lf 900819985864507436) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1974385) (lf 12818546724) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3244397) (lf 6789167522324991524902) (lf 1187857)) (node (lf 7852236857) (lf 702640711002193936) (lf 7852236857) (lf 7852236857)) (node (lf 2039961) (lf 1116992771199598646) (lf 2039961) (lf 2039961)) (node (lf 70926621122665) (lf 1099000916973879352) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10268893321) (lf 89620398571544) (lf 8560136024794692288562) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 1116976278525018136) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 8855355999663247949896) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131196) (lf 6567707497755597504520) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1237135) (lf 138551552344108) (lf 13556744266) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 9150593950447406153752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16712016101) (lf 860288693024784392) (lf 16712016101) (lf 16712016101)) (node (lf 3211529) (lf 1098953083654471688) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 7305676346494193844244) (lf 77978150488493595035746308)) (node (lf 10805780625) (lf 107214598045750) (lf 10805780625) (lf 10805780625)) (node (lf 40136939708425) (lf 9297996768450533867548) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 1004393986301149204) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3391821) (lf 1062947375842476068) (lf 2885902347)) (node (lf 11142328850567594852390) (lf 1008919579315667022) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 1080973869248479276) (lf 16309248211) (lf 16309248211)) (node (lf 7986896979) (lf 860285396771553322) (lf 7986896979) (lf 7986896979))) (node (node (lf 14161207443) (lf 3539321) (lf 127554489745446) (lf 14161207443)) (node (lf 135802102669463) (lf 918813493921579024) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817037) (lf 1116994970222854202) (lf 53332555817037) (lf 53332555817037)) (node (lf 17249018041) (lf 14966882372) (lf 17249018041) (lf 17249018041))) (node (node (lf 12550643867) (lf 1116982327987077144) (lf 882806688208945208) (lf 12550643867)) (node (lf 4094009373) (lf 7379535382582227583000) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 8265069198701746569292) (lf 7852564517) (lf 7852564517)) (node (lf 2056431) (lf 1062924286098178056) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8560117993903508357140) (lf 1089541)) (node (lf 10846928735012479320070) (lf 1116994973108994106) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 7600977378459460927516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 139104127639757) (lf 1004418175557320724) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758603409) (lf 3490135) (lf 1062952873400696868) (lf 13758603409)) (node (lf 1466419) (lf 1135026965952036954) (lf 1466419) (lf 1466419)) (node (lf 134154513055892) (lf 1135026961187029036) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727597867123) (lf 1004406082942500914) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 89620667195420) (lf 846770194608521258) (lf 10537312389)) (node (lf 66524279136281) (lf 8265069165716397735952) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 1135017065582231616) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 14966931530) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361557) (lf 1008913529384468508) (lf 8707746011679214305340) (lf 10537361557)) (node (lf 1564855) (lf 7600959361861928157208) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 8265123242996786741326) (lf 6912794663) (lf 6912794663)) (node (lf 8658034785) (lf 7231952413996934955016) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3506487) (lf 8560181044298291658772) (lf 4764803079)) (node (lf 1908921) (lf 123156241842240) (lf 1908921) (lf 1908921)) (node (lf 59929625469003) (lf 9150593952646429409308) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449960527) (lf 122608163455012) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 3162467) (lf 14093533220) (lf 5301723143)) (node (lf 4094107699) (lf 6715299469142098378768) (lf 4094107699) (lf 4094107699)) (node (lf 1761433) (lf 9298059828740921819182) (lf 1761433) (lf 1761433)) (node (lf 16712130803) (lf 1004410481391730744) (lf 16712130803) (lf 16712130803))) (node (node (lf 7896026202252887867526) (lf 981874338628845584) (lf 134151828045866) (lf 7896026202252887867526)) (node (lf 94905178124558541550665754) (lf 9297861658262689251352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1117012562409111616) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 15839518828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 516111) (lf 112161125400620) (lf 13154091076) (lf 516111)) (node (lf 1613893) (lf 9150512885654113337368) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 9298276037806919712880) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3227907) (lf 108860778528776) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 11140382756) (lf 40133852274697)) (node (lf 837765199679471754) (lf 1008916274136809539) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 113813078204559) (lf 900822184887795756) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323242088) (lf 129757338239012) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 149535729000462) (lf 3375473) (lf 6936777503711955402790) (lf 149535729000462)) (node (lf 4093943829) (lf 783705503087034384) (lf 4093943829) (lf 4093943829)) (node (lf 51133398278219) (lf 9150485880549023481910) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 1004411581171810364) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805780629) (lf 878301993096364056) (lf 8560172053591711318066) (lf 10805780629)) (node (lf 4362575931) (lf 7527055291976643887128) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 8855365006862502707272) (lf 1892515) (lf 1892515)) (node (lf 1153060609204256956) (lf 7453151213295266594824) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1826959) (lf 107214061174830) (lf 1062960569982353482) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 9298275989428408090648) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016073) (lf 882810539452432392) (lf 16712016073) (lf 16712016073)) (node (lf 3457297) (lf 765693303332306964) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 6789203541226405904404) (lf 1335429)) (node (lf 1335331) (lf 1116992774085738550) (lf 1335331) (lf 1335331)) (node (lf 110514274869385) (lf 981870486714056732) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478765) (lf 1004400583371014164) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1400971) (lf 3457359) (lf 891813885987192868) (lf 1400971)) (node (lf 11745452175) (lf 1135020368882270286) (lf 11745452175) (lf 11745452175)) (node (lf 133605361344659) (lf 981896874993221676) (lf 133605361344659) (lf 133605361344659)) (node (lf 7718199347) (lf 891817740988891178) (lf 7718199347) (lf 7718199347))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 6789203553321033809962) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1080943082922835984) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398229021) (lf 8855337977568157040698) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615731) (lf 1098986074036666436) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 89620667007004) (lf 12348784696) (lf 12550627467)) (node (lf 139100906021021) (lf 9150422813661565763608) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 9298122895628379537484) (lf 15638241477) (lf 15638241477)) (node (lf 2023647) (lf 6789167505832317108232) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2483200005) (lf 3506477) (lf 103364025614356) (lf 2483200005)) (node (lf 12282355879) (lf 112155286831139) (lf 12282355879) (lf 12282355879)) (node (lf 129207314784459) (lf 8855355975473992138780) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127590605) (lf 1062972117538930708) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112159850840196) (lf 3490139) (lf 13153894436) (lf 112159850840196)) (node (lf 32439284424723) (lf 1117015860944044099) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 1117024657037197356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549875) (lf 1004411580500721714) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691192343) (lf 878287698908119056) (lf 7305793452179133595690) (lf 3691192343)) (node (lf 66524816023577) (lf 8855446040869469945872) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1008918473160097856) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 1099000918181838922) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 1134996726765027356) (lf 111063291478076) (lf 103914654638229)) (node (lf 96718788228421268288241696) (lf 9150485864056349065240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 9150593980134220103758) (lf 15638257831) (lf 15638257831)) (node (lf 8657838145) (lf 7231970428395444469768) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3440955) (lf 115458653700116) (lf 11208302727)) (node (lf 32438747504683) (lf 131948912074816) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495254456089550916) (lf 95661806960684) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16175194319) (lf 122608834625572) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3309923) (lf 16375513124) (lf 11745239183)) (node (lf 4094058533) (lf 7526956208386795044880) (lf 4094058533) (lf 4094058533)) (node (lf 16711868617) (lf 9150593962542034059310) (lf 16711868617) (lf 16711868617)) (node (lf 16577880279) (lf 12819300408) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 1008913528579162128) (lf 6936804531906789441586) (lf 18143619751945)) (node (lf 138001394393267) (lf 83567179038744) (lf 138001394393267) (lf 138001394393267)) (node (lf 843811) (lf 1135030259721961536) (lf 843811) (lf 843811)) (node (lf 139105067245805) (lf 1062972121699680338) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319063) (lf 119857706909740) (lf 8707908145663846449220) (lf 1319063)) (node (lf 11953940559313576148996) (lf 8855401009271242670104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 122608834625599) (lf 136905372803303) (lf 136905372803303)) (node (lf 3318163) (lf 111059801817096) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277830) (lf 3293509) (lf 846770192460890148) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 1080973874818842696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 112155286831148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200706664) (lf 1004400584578973734) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10805715081) (lf 3482023) (lf 6936804525309719674918) (lf 10805715081)) (node (lf 11363716799950966112276) (lf 1008885487811002384) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 67626072694859) (lf 9150503894947532996662) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 14966816828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805780617) (lf 918823944382414872) (lf 11946131506) (lf 10805780617)) (node (lf 4094124077) (lf 9150368770466037219352) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 8855401035659521736776) (lf 1990851) (lf 1990851)) (node (lf 1056863) (lf 8707529810309797806088) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 927848737299611694) (lf 15570108508) (lf 2214830097)) (node (lf 127008023060679) (lf 918820090991181852) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 909832137216704520) (lf 7315742763) (lf 7315742763)) (node (lf 3375385) (lf 882786895388770324) (lf 3375385) (lf 3375385)))))) (node (node (node (node (node (lf 286725) (lf 3244315) (lf 1062930883167944724) (lf 286725)) (node (lf 6509830169) (lf 1080959579020197934) (lf 134156257230956) (lf 6509830169)) (node (lf 8486466157489772093634) (lf 7379481341585722294300) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1062954524547579912) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3342663) (lf 1044928579017981988) (lf 13490004101)) (node (lf 1351112876580225060) (lf 1008918473160097827) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12470512453668972421186) (lf 136347495432236) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952557) (lf 1004413778718703654) (lf 17248952557) (lf 17248952557))) (node (node (lf 5570207763) (lf 3277173) (lf 846767995585265702) (lf 5570207763)) (node (lf 30239992635415) (lf 7600878292670588829712) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855819) (lf 8855446061760190873654) (lf 138003407855819) (lf 138003407855819)) (node (lf 141303956283625) (lf 1062972120223285308) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3959660571) (lf 981891931351760920) (lf 7231970454783723536440) (lf 3959660571)) (node (lf 68723570860061) (lf 7600878297068635340824) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 8855446071655795523656) (lf 7852597349) (lf 7852597349)) (node (lf 115457138689183988937637950) (lf 846751500763168776) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1597575) (lf 3309861) (lf 8560090972305744085012) (lf 1597575)) (node (lf 1368227) (lf 900822190994817082) (lf 1368227) (lf 1368227)) (node (lf 15638012041) (lf 7527172387765978988572) (lf 15638012041) (lf 15638012041)) (node (lf 68726792233005) (lf 891817739512496148) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624369291) (lf 3227987) (lf 1044936275599491108) (lf 13624369291)) (node (lf 131403384971407) (lf 1117010368419266646) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443400389) (lf 1008919572671741996) (lf 16443400389) (lf 16443400389)) (node (lf 16577880275) (lf 1004418177033715754) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 101166478721066) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 8265042144118633463824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 8265069188806141919290) (lf 68725718491165) (lf 68725718491165)) (node (lf 8255332411) (lf 14966898758) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069845) (lf 107212853215260) (lf 1098979471933538360) (lf 51129237069845)) (node (lf 16912982172) (lf 963853888912883736) (lf 16912982172) (lf 16912982172)) (node (lf 1892455) (lf 8855446073854818779212) (lf 1892455) (lf 1892455)) (node (lf 9445859000902036996286) (lf 8560054936911655288840) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13221568645) (lf 3457327) (lf 107762072190996) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 113260637044800) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8043708269824413548682) (lf 8043744272225569259548) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135037413930598604) (lf 105014769303588) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1140973579) (lf 3375457) (lf 13288128548) (lf 1140973579)) (node (lf 133602945163411) (lf 1117024662070427760) (lf 133602945163411) (lf 133602945163411)) (node (lf 14430036119) (lf 900815587818078254) (lf 14430036119) (lf 14430036119)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 837759150552727568) (lf 891806190882308138) (lf 12282175639)) (node (lf 136351858475160) (lf 6715317487938654404632) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348640) (lf 1008919572671742016) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 70926889558125) (lf 778332) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270359) (lf 107214597963820) (lf 134153036005436) (lf 270359)) (node (lf 581699) (lf 8265060162915189489688) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 8855446081551400173658) (lf 15503777959) (lf 15503777959)) (node (lf 17249018081) (lf 9002857859474782650376) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 945837291782946836) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 138549404860480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131049668) (lf 1116988373152940076) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040911023) (lf 778276) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3342697) (lf 1062977062656868388) (lf 13892706439)) (node (lf 7852154901) (lf 8855121781696298680336) (lf 7852154901) (lf 7852154901)) (node (lf 1843353) (lf 981884780365217846) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 1044940129259290680) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84122774184073) (lf 734172511369134104) (lf 7231970451485188653106) (lf 84122774184073)) (node (lf 138001260109979) (lf 981868287690637336) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 7896125307828606435400) (lf 1925349) (lf 1925349)) (node (lf 141304224653501) (lf 1099008064269221996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269903) (lf 136350381572140) (lf 129755660517446) (lf 1269903)) (node (lf 1630279) (lf 9150566928849641881624) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 860280996443275272) (lf 136905372803301) (lf 136905372803301)) (node (lf 3482023) (lf 129751499767816) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548871) (lf 3473693) (lf 7231871355800711905300) (lf 548871)) (node (lf 10805813401) (lf 1135002774548742190) (lf 10805813401) (lf 10805813401)) (node (lf 8486466157489704943750) (lf 837755296893321244) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 105013292859412) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379382255801213173892) (lf 3260747) (lf 891810587452260388) (lf 7379382255801213173892)) (node (lf 1433647) (lf 1008919572671741987) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 963880277192015916) (lf 14698602707) (lf 14698602707)) (node (lf 8255348851) (lf 1004418176765280294) (lf 8255348851) (lf 8255348851))) (node (node (lf 10403094675) (lf 3424633) (lf 9002893904764476096550) (lf 10403094675)) (node (lf 101717107957927) (lf 9150404794865009737744) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868826) (lf 900822184887844922) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 136905641238713) (lf 13153894463) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 85232590957988797898440714) (lf 1008913529116033048) (lf 8707709980683172020280) (lf 85232590957988797898440714)) (node (lf 35738221912093) (lf 9150404799263056248856) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 9298239987019668127816) (lf 7315693637) (lf 7315693637)) (node (lf 2105567) (lf 9127100424) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3309863) (lf 7231952420594004721684) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1008908582051905594) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 8855337961075482624028) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824868412175078228012) (lf 12819005460) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13758603403) (lf 3359063) (lf 12616957988) (lf 13758603403)) (node (lf 16174669969) (lf 1080983768276009050) (lf 16174669969) (lf 16174669969)) (node (lf 1613973) (lf 1080981565829988396) (lf 1613973) (lf 1613973)) (node (lf 16309182643) (lf 860288695843356722) (lf 16309182643) (lf 16309182643))) (node (node (lf 86321931657349) (lf 3473791) (lf 9002839863767970807850) (lf 86321931657349)) (node (lf 8120639543) (lf 7600977371862391160848) (lf 8120639543) (lf 8120639543)) (node (lf 12839492374438441746460) (lf 1008916274136809536) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16980599019) (lf 1099000917913403462) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 981891931620196380) (lf 107764756545596) (lf 10478164982626875818004)) (node (lf 516151) (lf 1116976278525181976) (lf 516151) (lf 516151)) (node (lf 7047274535) (lf 9298239989218691383372) (lf 7047274535) (lf 7047274535)) (node (lf 8658067553) (lf 97865662087176) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 7453376399873705295892) (lf 1006706695)) (node (lf 12416508041) (lf 117660831105088) (lf 12416508041) (lf 12416508041)) (node (lf 1679437) (lf 8855419025868775440412) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 105015708942372) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239499) (lf 3490145) (lf 13556596772) (lf 3154239499)) (node (lf 1089971177395601554) (lf 1135043458626453624) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1843415) (lf 7527172397661583638574) (lf 1843415) (lf 1843415)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 107212047908880) (lf 11409260586) (lf 12282159239)) (node (lf 67623924949035) (lf 8264843990133075312664) (lf 67623924949035) (lf 67623924949035)) (node (lf 17248821409) (lf 1080981565829988416) (lf 17248821409) (lf 17248821409)) (node (lf 68726792364093) (lf 15571083368) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221207) (lf 13086752812) (lf 108864805060676) (lf 221207)) (node (lf 1630403) (lf 8043708241229526974488) (lf 1630403) (lf 1630403)) (node (lf 66528037642341) (lf 9150666047623862812768) (lf 66528037642341) (lf 66528037642341)) (node (lf 3187075) (lf 8707745983091911983112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 3506497) (lf 9003074038853966594068) (lf 13745036271623)) (node (lf 129205167055019) (lf 981894680869027912) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339945998) (lf 1008906378532012076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 14966030372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784712) (lf 3309933) (lf 6936741474914936373286) (lf 1224996691971784712)) (node (lf 3825508373) (lf 7526974222785304559632) (lf 3825508373) (lf 3825508373)) (node (lf 16711950489) (lf 1135007169977516086) (lf 16711950489) (lf 16711950489)) (node (lf 66528306077753) (lf 882810542942093372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416393367) (lf 107212584615960) (lf 8707709977384637136946) (lf 12416393367)) (node (lf 9224227824150619963546) (lf 1134990677302935576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 9150503904843137646664) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975676) (lf 6789068426640514777096) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564823) (lf 819750800632234030) (lf 127556905664586) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 9298167903037351002136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241481) (lf 1004403881100640264) (lf 15638241481) (lf 15638241481)) (node (lf 3293449) (lf 8707908112678497615880) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 93468420816916) (lf 1106053)) (node (lf 15100813465) (lf 900827140072210486) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 900805692213428252) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 860280997248581652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3359055) (lf 1098976173398310948) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 1080977171206242382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 1117002666804314156) (lf 14698569875) (lf 14698569875)) (node (lf 7986896947) (lf 1004403883382341674) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013756563) (lf 3187075) (lf 129753513033766) (lf 12013756563)) (node (lf 100617327796375) (lf 963849490866372624) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057755) (lf 1135009369000771642) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712016057) (lf 1004418178778546244) (lf 16712016057) (lf 16712016057))) (node (node (lf 14698127515) (lf 1116999920173121560) (lf 8707746009480191049784) (lf 14698127515)) (node (lf 8389107757) (lf 7527109335172172431384) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 9298086866831360507980) (lf 6778560549) (lf 6778560549)) (node (lf 2056415) (lf 1098953083654012936) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 8707691946493453205524) (lf 1409359877)) (node (lf 10847144912193109418018) (lf 1135009371618508858) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410416455883) (lf 7896125283639350624284) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091621) (lf 105013293318164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758603397) (lf 3539287) (lf 1098981670956531748) (lf 13758603397)) (node (lf 3959873587) (lf 1080987066810892384) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1080987063388209196) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 882810542271004722) (lf 8389599349) (lf 8389599349))) (node (node (lf 702645114753925252) (lf 10939293740) (lf 8560136020396645777450) (lf 702645114753925252)) (node (lf 4362543129) (lf 9150512881256066826256) (lf 4362543129) (lf 4362543129)) (node (lf 778327) (lf 927853678659469376) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 1004418179181199434) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914386186389) (lf 1080953531236483100) (lf 9002893916859104002108) (lf 103914386186389)) (node (lf 1564847) (lf 7896107267041817853976) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 8855419053356566134862) (lf 16040927463) (lf 16040927463)) (node (lf 8658034753) (lf 101164197019656) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3522871) (lf 9002902902068126203924) (lf 4765048839)) (node (lf 1908873) (lf 123158389325888) (lf 1908873) (lf 1908873)) (node (lf 59929625468997) (lf 9298167905236374257692) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 107764957872164) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3195235) (lf 753700) (lf 5301985295)) (node (lf 3825623077) (lf 6862873421732043227152) (lf 3825623077) (lf 3825623077)) (node (lf 15101255881) (lf 8043699246124900122670) (lf 15101255881) (lf 15101255881)) (node (lf 16712130791) (lf 1004411580903374904) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 981891930814890000) (lf 1044928579018391594) (lf 1253401)) (node (lf 94905178124558541550600218) (lf 783709901133545496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1135026961187029056) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 16376127604) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778255) (lf 113262784528428) (lf 127556503011396) (lf 778255)) (node (lf 11953940561512800755778) (lf 9298086838244058185752) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196222757368004680) (lf 14965792804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3252619) (lf 7748524298456525225992) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 3195205) (lf 1044926379994693668) (lf 9739988966106397196292)) (node (lf 1053944579064422562) (lf 1008916280780783688) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 918836583665713196) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657386792662171752) (lf 134153237332004) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971784712) (lf 3408241) (lf 7231925408891845099558) (lf 1224996691971784712)) (node (lf 7852236837) (lf 79169132527632) (lf 7852236837) (lf 7852236837)) (node (lf 51133398278171) (lf 9298059833138968330294) (lf 51133398278171) (lf 51133398278171)) (node (lf 13872496543863466164280) (lf 1004413780195098684) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 101715094446217) (lf 89620398735384) (lf 8707746006181656166450) (lf 101715094446217)) (node (lf 35738222026797) (lf 8043564126041450856472) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 9150512912042392404040) (lf 1990891) (lf 1990891)) (node (lf 1056891) (lf 81372987424776) (lf 1056891) (lf 1056891))) (node (node (lf 8191210140627507527822) (lf 900815593925050414) (lf 127557442535506) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 837755296490553372) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052579048063176) (lf 1004410478170505224) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490065) (lf 801722100888141844) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 6936777493816350752788) (lf 1597573)) (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 1008892084880932892) (lf 15638012103) (lf 15638012103)) (node (lf 62129722662957) (lf 1004403881905946644) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1663115) (lf 3490127) (lf 909828284765110308) (lf 1663115)) (node (lf 16040452267) (lf 1008923970718318659) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 1008918473160097836) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577896691) (lf 1004411579963850794) (lf 16577896691) (lf 16577896691))) (node (node (lf 1220629) (lf 3416479) (lf 6936777505910978658346) (lf 1220629)) (node (lf 7010591510958326464662) (lf 1116971880478670864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 9150485882748046737466) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615723) (lf 1099000917779185732) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 783715955829489692) (lf 127555697705016) (lf 14698111115)) (node (lf 12685099164) (lf 9297996766251510611992) (lf 12685099164) (lf 12685099164)) (node (lf 16443613413) (lf 8265123241897275113548) (lf 16443613413) (lf 16443613413)) (node (lf 2023615) (lf 6936741458422261956616) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4630683653) (lf 3522861) (lf 8560136008302017871892) (lf 4630683653)) (node (lf 11745419399) (lf 112161125400640) (lf 11745419399) (lf 11745419399)) (node (lf 120410282221707) (lf 9150503880653881835548) (lf 120410282221707) (lf 120410282221707)) (node (lf 9298240007368016167116) (lf 1098983322371915796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 112160656195722) (lf 3178845) (lf 107758314094628) (lf 112160656195722)) (node (lf 63225878437907) (lf 1117015865977405536) (lf 63225878437907) (lf 63225878437907)) (node (lf 103367511432038389123694614) (lf 1135039055815114796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 1004413779524010034) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838675991) (lf 89619861700624) (lf 107763548586026) (lf 5838675991)) (node (lf 12416639129) (lf 9150593946049359642640) (lf 12416639129) (lf 12416639129)) (node (lf 1827031) (lf 1080976068271767616) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 14094426194) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684894365) (lf 1135014318951071772) (lf 909830484996472892) (lf 12684894365)) (node (lf 11806492703664705601568) (lf 9298059816646293913624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911047) (lf 9298276019115222040654) (lf 16040911047) (lf 16040911047)) (node (lf 17249050873) (lf 7305757404690416893960) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3473723) (lf 9932865556) (lf 13355786375)) (node (lf 25841543503883) (lf 131954482479168) (lf 25841543503883) (lf 25841543503883)) (node (lf 130305886871749) (lf 900815587817930796) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194287) (lf 111063492804644) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3342691) (lf 115454895603748) (lf 13892722831)) (node (lf 4094058517) (lf 7600743184681767469072) (lf 4094058517) (lf 4094058517)) (node (lf 14430052505) (lf 7527109351664846848054) (lf 14430052505) (lf 14430052505)) (node (lf 16577880247) (lf 12348809272) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759285257) (lf 1080971122617221136) (lf 101167015591986) (lf 31337759285257)) (node (lf 103916399583387) (lf 900803493190008856) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 1117024657037197376) (lf 942187) (lf 942187)) (node (lf 139105067245757) (lf 1098993770618060882) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 123156241842220) (lf 9003056050843736145988) (lf 1319055)) (node (lf 11953940561512599404548) (lf 9150548914451132366872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 122609103093823) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326211) (lf 9002920909869565952008) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9740205143287027277828) (lf 3342661) (lf 882798990016725028) (lf 9740205143287027277828)) (node (lf 33538124898341) (lf 1117002671837872200) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 113254932676652) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 132507192107241) (lf 1004403883113906214) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187977) (lf 3506545) (lf 101166210285606) (lf 1187977)) (node (lf 11363716799950965997588) (lf 1080943082922672144) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 67626072694811) (lf 8265069186607118663734) (lf 67626072694811) (lf 67626072694811)) (node (lf 16712130805) (lf 1004418178241675324) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416458905) (lf 927848735823216664) (lf 127555295051826) (lf 12416458905)) (node (lf 4094124061) (lf 9297942723055982067736) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 9298122893429356281928) (lf 1990819) (lf 1990819)) (node (lf 1007735) (lf 9002677715489687502856) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 963865988708352046) (lf 15838576732) (lf 4362346525)) (node (lf 127007083520135) (lf 963856087935975452) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449960491) (lf 1004413776705437704) (lf 7449960491) (lf 7449960491)) (node (lf 3408153) (lf 891794094777729044) (lf 3408153) (lf 3408153)))))))
set_option maxRecDepth 524288 in
private def p35693 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499e33d87478e8e225a932c72f0e5a1602931cbfd0187146464e40bf817e00640615261813e11227eecfe708a63f7292fc7310ee149760c4850288fb1504074847ca4b7027c22552598e6a125428752578b321824321525590de233e46888cea4a708341e0525180920434019524f8e5606341aa524d87661cec925c6590f4d492629e83b30e7a1e9a923c6c10edd4916357811b059d490e117924180f2246641187ed92321fb291fc87507b948f639987a6a46b1f043b552339152209290fc6ed10e90f5e1e283d6a10317ec3164c07808603fc05e4bcf878a0f7a5bbc0b9036a06ec0fb48ed87b618bc471c8791153242447640fd837e03f405c47dd90fa1f74413822e91171b940a983229113222448b887482e305c40b381f691071ab439e82d0910308040ec8549102a24a446348378dfa1c1c3d3483580960f92416c80311a2244a415c84f1252242a3f2c7310a1d1f4e04e80b88eeb1c0c38987a688b30f4422c45ff8bf6115431744598c2a02a422441af813a0a6c13c410f826e00a4086810101710436087810d03ed000e06280ed019a01c40658003106e00e40ea8037006a400405e809f0136030c25481311cd2433c86b90d50a1a13d45e7847d16ed01ce2d785ff0013175c003c4591055000e0d780cb00e601c406680ed018a00e401b9001000e20dc1e68039006a00240018775089e11848678e691cca17ec218888b0fa620b444185ff106a41d4863822700d21f940da81bb015e22023f2c03908c239a41f08c29180e11f6334847c8eeb00d42598619018602f40e0809d013e1dcc86b90dd210642bc3ba90ce8faf150433484808aab0a0c8424007807200dc8008837007200d445480390012000c2278461219e436486b85fb0862222c44687d30fae20b445387e50012001c002800104721564254855521a922a606180bd0382027404f90cf21ae42bc841813108aa0a0c5b047758e960a0c22a8ca48ee71dcc3c487749123019c01948858456487a440c1f7021a00ca418c54108f91f863f08830906720bc3f4c8c511091f3e3c3867b124e1d1e49488f48e87245c44446ed8f9e22022ffc007000216bc11c4459922e23820d7c0ed007200d40d28837035e030c0eac46521b506be41b8039006e400422c8747089e00e441b8461219e17ec0018009019a10c444687d711b222243e788e921ae00dc0d78585034a01cc07681d1039200d43a4862f0c5217fc14181ad10121fa449381d50e851bae2fe85fb21011a3e48b883283ab1bac376858503ae075400480070cde17343c3868f0ac520de01d803921791d1e07681a5006a030a3a1c58503ae075447088370bae1d1c3a185a90b561e1a425c14903ed20de47089030fcd1f663ec88a8906b0024000880f8b5a0fc2406c7d311c51f9e2eb85590d7106be0d7803921b21f9612690748fc71f6442546018fa6220a0d7c1a501da00e401a81af0bff02e404e9082835f06bc0d280cb019a03b401c80350012001c001880d0186180c22782670b6310c491f88368abf222448b88e88aab13d42464505923220b222cc4b321b906be065807303ae07540e881c9007600dc00380010fca16c42d78239105620b43e787d3117e238441a88a511ae203c2aa855f0bfa17fc30086030baa175c3d9867911ea23dc47d87e90fc61f9c45c8927101622544668787035a06bc22c86cd073648cc2a685050a51203e06581d503a2072401c80370012001c001826b070606b4404880f0fd21f9c42c883b06aa0a3439385850ac516c60d280cb019a03b401c80350012001c00180010b6208e441687d31116030c05c844f013e433c30184308b63069406580cd01da00e401a8009000e000c2ab85b1070609ac41b87dd112248d22d8c5b10aae154c3f281a50196033407681d503a2072401c8037006a00240038003035a2024405880f0fd21f8c3f3885911ee20ec91e828ca47f1f74448523d818602e4227809f219e10c444488910f9e1f74474883704d60d543bb87230cf618a291dc7b30de948e60bd8136a46f245c41547e583a2072401c8037072a06b440787e710760a342fe87e50002032c0038235105a1f4c44580ed019a069401c80350012000c91ac0c3089e10c4406523380120014245480d8172027c86747e580720e5401b81d1039206b440787e710760a342fe880d0fca213440587e311ee20243f489270196001c001800106120c0c15c82b705fe09ac2c68833106a1f3c3e988e9120620b411c85af0b6248cc91a86290cf61ecc35c523583ae07543a387430f0d48ce0d280ed006a113c061523181f248be46687f591fa1fd2324c14d02a200ca322c6490ace1912916c14f029600ca915c145028600ca914c731032e143a913c0cb01ed489629e843708f9488e1d583be99db04441674b8f971e33b419d832f170133b65c78ced065a2eba5c7c33906560cdc5c7522188ae3f8a90fc1110d4a0b3a90ec193032e112a90dd1a705ee429290cc30f068d08be10f822ea42f089c2b882c5048d45968b29219242d484e909921b05aa0ba4848521ba2d20b5c8575219a43242dc16b9170a2cb459417682d505d2425a90cc2db05e2422a90bd21722cb459417082f72111459685582dd22c9485e84c915d05ca464290ac3370672265a909d15f21420b748c4521180c201940fb43d9878a0f62907c20d0779) (ReplayFast.packedGroup 6 0x84c2a852ef900621ba976c8cf11fd497692e80f6a5d7225c3f952e98cae0a62973c7d910f54b962a4875725c7241c46452a5814202a44185231841648c42a4529d80b2016c0fb528f8fb6206a941d23125c14a060ec88dca4e303d433c925d8ff22402925c0af0065491e32e868aa487033407b523f8f5e14942a4520f827e22025bbc8fb0cf1218e43188d29267096c1ab493182361abc168492f8b2648fa087c049021d24b60248b76858f0ed416348818a662202476c3c511d91f9e2c387e68b6708842d9492b882e4a92494c0392485247e3d69282923b00ec94749178e5e492a2d8c0970b6124461d8929c92130eac94043df878a0f7a47ec3c524e1234629a925c901f0f1c40740fd808603f2462c7bf248d06be11481ae87830eac1e0429787620a5a132c22304c909a6111826884d7088c13542678446099a21ac3c9086922f6104922687db0f1c1f643f3878e0fca186c3af061908ee110823a846f088411b4239844208e211ac22104690a661d8829888630f24218429587620a52160c225058121ce1d5920e877b0eac1de43bb87560eea1dcc3ab07710f6e1e283da89170f2c24543ef878e0fba1f8c3c707e10fd61e383f4890f0f2c243448987961222281c5350a0511be29c846e902b21cc40a487190e621c2431c87310c5215e4398856907f21cc41f480590e620123fcc8730ff1076646881d890232344408489f91a2227a432c8d111791fde46887f690072344401401590ca0052414c86510511fc643287f08fb723143ed48ab918a22aa47dc8fd11f5227647e889c908f23f4423483b91fa20ea426c911109922c648888b0920f247c48e48bb923e22ea44ac91f1129216e48f885a9073247c41c48d9925223623efc9290fbd22e649488b8915f24a445748979252225a42cc92910b1213e494884e91e723cc48348c391e6230a0c7c909031d230648488c0911b2424446481f922e207a3e6c9170f99228e48b88a28f0f24bc3c3492792661e1a46fc92b0f0d2376498878691b724b43c348d9924e1e1a2b1c8db0ac5235e46c856291ab235c2b1481f91aa158a40ec8df0ac5206e46e856283b320740ec48199036076240ac81f03b1201e40c81d88fbf20540ec418f900e063a00ac7df00291f6e3ed80148fab1f5400a47d18fa200523e6c7cd00290d4e1d6835286ab0eb41aa4357875a0d5a280c5350a0112ee29b84ba897f14dc25f44bd8a6e12f2236c53908d911c629c847088670f24219448d879612322a4c5330a91151629985448a8f14cc2a352d384524b4a964c20d25914b0e1d992c28fcb14f43f252b384524aca953c3b3254d4b86105854aa4a71ef4929526b87a249aa936c3d124d949d63579274a4b70f4492d48838456220a927c3ad249d49861e89260906b0f3441a52598a7a4962154c3b7055112062a0848084eb08a413a4279845209e213bc22904ed0f961e683e48a1714f4285444d87a21132223c3d1088d11161e8844499db08ac676447b8a8211ea23cc54108f111fe2a0847e86430ed41904325876a0c92193c3b5064d0dc61d9837086d70ecc1b5436987660da2123c227048d09ee114827a859708ac16542cf84560b3a24fc3d3093d10361e7840c899b14fc266431f876a0c7a191c3b506450b4e11582d2859b08ac16642d184560b4213ec22904f9103e1e7840e88170f3c2054407879e101a204c3cf081111261e8844888970f4422552258cba4892289c53d0a25143e29e850e8a1b14f428645118a7a144290ec3d12439154629d8550a59b0f3c966529984524a62922c22b2489222e1da888aa5bf166c36252dd82c64b6e46588019222200240bc81703b14b6601f83dca5af15c436252d590aa22d646888b490a7244442952d3853a028413c52d18b8a16f438c52cf8c6218dc2c052cd80d2171c20752cb81ca038401943dd878a0f72964c5330f7a1522963c7310edd204e4398812a56f083495b52c5842a060a961c73306d51536299854ca583196c32c8580a57f0ed40a3831ea57b1bc495dc8cb121f244448752b98f161e4c3b54b9d975e2e741bb8b6ca56f14cc3de8549256b495491152b387a218542c052b180921f4a1b6c3b306d94abe0ed81e503054ab60f181f103054aae954820f03ca070a2e0c5c50b821e9a954c20f03054a9e399836ca4971f0492552a58b5a01542eb92a380f64a8647287ef918a1fba94fc3cf083e16ec205529d81960a622d9c5b30d2e0c242b1823b0fc2237a1b7c3b306dd4a6e1d9873306dd4a6630a80a904f54a5e3d586b70ea94a562c485d6a527199c3318580a51f10642c483dc9b5f36846d785171b4d16c61e486030b624a3a948c3b30d421a941b5528f8446025c13443df8b1e0f7a43ec8c510f94a3634486830f4d4a2e2cf87690d894a2643f87fb90ca1fea943c56f0ae21cfa942c6530762032c14b48f78f5a1c84310851b0eae19e448e891f11ed0efe3d783ab041a0e441df52838ca6188c33c52818f620ef22a5c5330f72152a93fd2650f7e1e9a93ec3cf0a8214fc207527ba4f6188c3128daaa4f7327c3108cbaa4f349dc8ec8593240d49de2c6858f23b549d608d849e86170ebc18552738fda21da929c3ab24a549c601d83daa4df0f3c03180e9081d0b1e019922d058e0c8a936c09f088d49ae0cb8193088d21064948840a4d32324405c91f1015)) (q (ReplayFast.packedGroup 6 0x3a52a59c79903d212842874ed984923b641778e5ea9630ed41db94af8b8e01a412354ad876a0edc2228447295715bc0108246a953182492d54a7804202ea1f6c5ad07d9529602f840ca947025c30184329987330c19a8b72a9430ecc1da949f82361abc169549d808e0f92a4dc59d084620d2a4cc8a90c55525e23283e4a92b357c19a8ceaa9270ecc1db9484a923321c1988c70a7030ecc1db9380a91f07041cf548d8d4a0b32a45c3b502f652263888346a90f0ecc1d05485813a09d2a41c6e9068d520602a83f2a8ff12b438c547d882616b494a547b808250faa3cc5bb081951de3b483a0a8eb48bca285473871a2422a38c3ad0e462362a37c381071a343aa36c7bb268551ae02087dd07ad126e2b8840b09361332354c6ad0d5151a681991a305f64282a33c6bd0d864a4aa32c6cd0de14e6606b9398a8c71b3409f84bc8ea31d444918545919e1512971d2e30ea14fc610580cd27e215321ecc053007601ec93983d8912307dc08a8890a8c3068439e850e81b3036406d8032a8bf4c541e0545d8dc60c9aa2dc7af0a2e1522a2cc515085a47b2a2bc7bd28a1515610593b8a8a70f8425a545184161532a27c6d302820c329c3c39b04ba4e1aa26c5250365512e09f86cd09755126429885ca88f207c497544590b6237aa21c829103950fe2cb83dca4a302741149250a4f750fc93d8cb6a5fb08040c4851925f9510619a813d0d9e0c32a1fd27b1ba2189c6d3543d82a61332a1dc51716a950e639092e4a86f081c0b241198d9a1bd208ac119022a07daa1ac6250c423302a19c5210a461454628543196de18845b5542f8c4a2fcaa16c7b525b7081c96d542b840a0e343d88337077950a63d887210a364de2a13c3b3032a07daa12c19506dd4ec603a93b0a75f485c9d75423847a0aa29e3c2790cc24f1aa10c66901d211fa9f0c14127c1507e1bb941d84ba4ce2a0dc5f704b150669f49164a82f0d5ca0a9222a613083412e83770e5606349848357282b216c4345413813a50429e9d3d307b550463058278a7570e749d5540f841a4c22a06c195254d502e1958b0ea813082494287bb1082219c1e0523f83ce4b4c1b74b778a4e18843d68201247e2ddc972531f8f724c7aa03c12b026600ca40cc81901e95016105935f01ed500e02180b8a7eb4fd40cd82caa803167c36253ff80a608ea9fec07502c94fd692293f505994fee309827a8363048c0fd81b0a7f31c843ab53f785a2220c357850ea7eb1ab428753f3808a023a92ec14b063d247e065925d123d4fc623793ef913a23329f6c191025a0e840e153eb856e493a9f4c11105954f9e24f84b4a76f080c9db52e58f5e4b929f2c3d307a214329f1c1950385492e0a28143016e492a9f0c6d3061510fe21f819f0a214f7e0118136a6df10dc9ef47ff8ffe06b244dd36f11354f7e3c4878d0a22079c418533ba67606ca9eec801100d2dde466878116ed4f6e02480b8a7b30eb442c87df06aa04e415a8322a7af203446a53d583160d529e9c5d727a3203443b5357a6ae0f029cbc3b3272d4f3e022929d00654b8e9718548a79b0e3c9de53cb90024f2643583c0a78f185441843bf841a0efa9e2c7c30aa14f0e1588644a78322c446552eba5d611ba9dfc8bb11914ef691181b32777204443753b9819a03d29b0d36107b94ede32880cd24e14e36310938ca76b22bc463854ca767233c2a44387830e0e1a9c2c191032600ca1c3c38727094ec609e8164a75f0c5c16748198fea20629d6c8bb11314eae0ca929aa753064409681c2911322241ee53a78f72082c2a693a581964d369a688cca7471e2c3c98770a7431ec41c89342a73f1f0c3998770877f1ef41df539d8dba1e9a9cdc42d2733195c23753978e6e0db4354c6a90f4d4e5632b8296877f4c3c1df53938bae4e464068822a71f1cec1b7538d8196194c938532b87264caa975d2eb01e94e2e06580f4a7131e6c1545387830e4e163918356a7071f242a853818c1609da425c53f10954dfe3d89378a6fb0f84233537b8f924bc29bcd2230eae4dde4838868a68708249a15375825e04a4019537384ba0d5a9b8d225086e039c071850d092e00ca9b7c8b109794db63e192f0a6d701d407b5369841601d496dc54d25b605929b3c4a30ed54d96329933f8f764cfa9b1c7c325e94d86414887ea6bf48bc2a6535d90821fca9adc1ed03054d66395842d0a054d5e9778164a6ab48b4192535381ae11c29a8c62324e14d3e39e8512a60f08049709307119a07449a6c7f501e94d2e1f493498da6050425e53058ca24c129a3c0cd08e2105c33d534581964d0e9119341a62a03d299fd31b267b4bdc33c533b9026249299cc18d0e560d5a99bc6bd0ed54cd6161831ea667051c19253318f924bd2997d31524454cb609f8164a6571ec49115329832e1442993c65108dd4c962e3840ca6471c842815233a46618ba983c201260d4c8621b847ca63f082c32892f3a5e619e298ec4370cfb068439e85108cef19f43bd8676a63707fc98cc7bb24454c5e12e8296a62b1fdc4375313841a4c463de9223261f21bc986c8cf0a994c2e911828d107621b2984c7bd24454c1e970926903654c16066846ea6071fd407b530191f619ea97fc09f01814bf60d992690a914bee3988510a5f319441f48470a5ef21c448052f5843215423ffc80b0ffd4bce976854ca5e3) (q (ReplayFast.packedGroup 6 0x38fa791c7691e45042e0858f2c9e63165c020822e9d8b165c0208ec508ae1f763ee8bce9e5b1a742464f238b3e118c78ec6090c8d3c6643889149e0b1edc37a8f03922a21c41e04ef38f6e0f02777c45707bd3bae27a848c9d8f1f8443f4ec1834a030275dd23704713aae00d802901793a8e2fe862c9d3b008405e4e89979e238c3164e77803600a40604e73897a39c61f3847e96e30ccc19e8b709c0315a42bb86469beb014c03d4cf987660ed49f494a107660ed416686a50969089623194a880bb3a2402e8df51d8101767328e710b16087c02e8e73044a33e42308e01078e16b41178821104a22a473b8f311e8a17ec2ff881f0e921a747ab84a71e7d39de112805d08ca3d42478c62d297a23c2700ce8929623c8a6fcc3b7056533e673282251d1211ac02e84651ea20a0475143f380f24a842ea42259e2208947398e651ce2162c1178e651ce2162c02e844f1d1252c4413887d07e60f6a112ce89049639cc7888e891cca39c42c5805d089e52c46fc83db1c023a242358e651ce2162c67c94b128863a7411282811e0939ce744824b1cca00e47004e7199f23d2a72fc591007208ba72dc5ad0ba90176744824d00b9395e67083351a65391e38685f69c4f49cc1ee4e0f80760f7493980789c1721d41ee4e07807621fc43b87f1101a01ec19a92949bfb0cd419e8c6a9bf3104c20c8df89be315bc323446b87660ed41db8277295609d202ec46b00ba37c42c585891cad37c678c85971ce101762358e89044a01726f4c56f0c7d378e33686429bb315942b78642905b04fc08c882d02c51a5e30492608577015403d427d8aee1b12112c3b31bea089472b8eb704fa0b7478e94771ddd08966fa94b1076a08947388e5b1c96104c15d8e4f049e378c01d80550d2e39dc34982e11ca6521c3a083dd10fe21ec3f888f300f61ae466fc15729051a5e1128df51c960aec727948b1c1e0b7c72983a98ed2521a15dc3b305b60b5473b94771ca5089615d822505ba0b5c1d48cdf290e0104a58869699bf0104a5887690d2f3c0c7798ed108260f74a21824f1be10ea602094b11e5a3d9477585ad0826093c70580551ece0f72112cdf529623b3466f8ec707520104112822e87530ecc9c08e9504fe51dc759422588264d8202ec05d1bea09f41128f5f1ce108966fa94b10576396c7398e4b0d26089215dcdf505ca0bc41248eae84fb395c1728eb6844b092c6f18dd90b5a08941e283a90d2e397c13e8e470bfa52b440d405d857601747a54de780aa057c03d405da9620ecc1db8cdf1bce37d47258ecb008201742b78de9045e0a04a5a4de9a5d6092c6f4405d80820ecc1da83b7048e008402e8de925d608bc14094b69beb0ecc1da83b7059a0b2c2b88023048d379e1d983b51e3a523475b4cdf87660ed475d948d1e590fce209841919bd0aee15d8e7104920b5c77342bb87e6389c15d824b1be90aee15d824b1c0d0aee15d8de7049637f26f3c27d008252c41258df91bce104c75542bb80820f14a5982250856114c2fd93d705762074a5ec829045d52cea5883b5076e169c2d6824700ba37e29ebc79907661e8c1da83b727ae15bc30b8247004209d266fc24b1bf10aee1d983b505760ae466f53d787660edc14082770496379a713c3f30496378a1f9d4b107660fcc72d82e305ba389ca478ef29d570a04736d361045d0fce1d493d71cae3764739869707e6397a34bc03b0b5a105c02a83c7044a114c2fd83db10ea21fc43b86ed103e1fc475543f3807637642d6841700aa0f1c11283a904fa391c2fe94ad11ca206c2ea85d70d3a1a6c34b87b30cde237445a8e6d07b621d443f86ed0fe20fcca25807a9cdb115c73654ad8076105c43e83dca5d700ec20b882710fa23f422992eaa7af3c44a21841727ae23f2a21c0390b5a105c02a83b710fe21dc3f8880d00f21754076866d05654f5e01c85ad082e01541e3891d10ea21fc43b86ed0fe220a4406880f00f601e411785d50bae080c06687b30c4a194493852eb8b5a105c02a8821104e208c37687ef101a203c03d80790baa080c066866f25d53c161d982e305ba38eca478f0484fb0ecc1db8615015209f27b3c3b510fe21dc3f8880d00f6175c0ab833b0dd20d1c7754eab901a203c1f9869d0d361a5c03d85d50bae1944a2587b3116a2372235ce89296211ac2c1859d0b4616841db83b50aca091c02e83b30ace00842b4802305a64f5c7b38eab1cb63aec1728f2c9ecf39c47b28f5f85ca3b1a755c3b3076e09f47af8e471d560b9474a4f5f9ebe39dc72584af05ce383a7afc2230b5a0f1c01c94ad1d9a3d9c25085fd05023d7c117869d288552b617284af05f6386a9ebce0b1bc60b946f4530da7ae175a715c5fd103d33e61268e888863180c21848ad915a33f2235ce8929621e8c0f9847f08d652cca56446b906a11ac74484a1095e13aca5984e909c638ac1da94bd1a762f146cf8da319f21edc1028ed9a8824c3442a4e2b9db238aaa5ecf4509ea3cfa456c331066a3502235ce8900960f9412594b11e46380402a81f30f4611fc2088423094212bc25694b31e963cfc7178f451eae49b42d681070d2200dc2c38f3109ea115424688ad114a1fc4300880d00f601e440785d50bae0574066846b0f6649c248cc919045d52ee29c80d703b152e630087d095ab2b541998ad8a96f09d474a54b584ee) (ReplayFast.packedGroup 6 0x201c25e4e938b5a16bc2b08e8f1e56542c2d685af0ac20bbc91c4e8f85e248e2740cddd0b5a16bc74084ad1e553a0617d92389bbb12bc7194ddb8a7e15046ee92cd1bb539fe36083a69cfb093c7424e5d8f421e3c3454e4590f222a43144de59d7a4b3473e492f8a7e150474792cd1e5122ae29f85411bf64b346f2468d809214fc2a092cd080e3a040e084eb026d158629f85411dae4b3473f40059e9e00142d7950b0b5a3cac7228e33022201242b08e5d0f2e07ac1b793e9061e24ba2b0cf4f0b5e16b4795860b1e72027413d8359125d00167a78e450b1638cc08894c52a161e5c3c7853d0ac23d8402482251e7a511c74994f1026e07047b1876f09ea00143059413051e1a346768301046e20bc91b887d11c2175433686410c8a168422783d71e3d1a362b49294800b3c2ca628f610796087c3cb81eb1d5a0dbc301827f05a21a3440f881b104222ac1178005091953c629e82251e7a53147b083cb0b16087c0ab81771c1a00e4029807b0fd648dc11c8e37051e0c0467694130d1a53c475654478a7a089479e94c51ec20f2c0248f4f0b16087c088879703d608c41878f391e5633b49f48ead06de1a3430181c1049e207c09b8e0d0fd6055c01c82ba8ac309242b04f39861e33b42bb81ae8ac338cc0bd85609e0348dc3f545619c8a158471981111e9e542ca098f01022253143cb878f03d614f40248225026e07041b7876f05a21a342bb85690c8e119417b8eff0796162c10f8ef71de2180c02094469e03012409b81c105ee3a622b0ce451c6604443d081f50552096ca678561009204dc0e0892f85ee3a022b0c28f1c8a38cca8586190222531419487970f1e012409b81c10ede3c042b0868d0d2233b418084af046e3c5c91b8041125d3c06a8a8f3907920bdc7808eff09ea12bc7788041125e48dc4518239001a123279ccf390e9a3bdaa8ad51505ee3bdaa8ac53b0a7e14f417b8f011dfe13d465a8dc11b962fa4a8a828a9c8b38cca6283292a1618647a787970f1e14ec29f853d1cf239ac1128e612472391412d860b013a09ec1ac8e5502f639bc3b784f50e9a32d46e08dcb17d20a24a8ac13f040e058c401883ca9df014c2eb8007047148e629f854129dd391629e82251cc2392430182230b0e5314735869107960124088881d0fc2391472ec1c124713916088879703d60dbc9f482d106020c3c2b88e450476013402b927d1cb9544e04e8278aa23182c0d7550f83820e9aa86c53f0a8252a2a85c4b11c65542618782cca92f16840259496aa0f14f42a0809f0899541629e854108c249b2a81ce9f07ad54062fd881ea507082c9414e2b8446161471553d1866e3d760b192ef07793cee79d84f51eb937366e68c58a52b0ab432048139026249a74fd3d1252939ee74f92cd1cf553fe2588f2aa9fb014c4944dcd9b9a14646e854fb8566092415454bd8b1652f2a7cc111026d53de20c88fc9c0f106470354f58c1609eaa79c41908263c9ca5f8e04a9e3180c40f54ef8b5e16b472292cd1cb953b610687bd0782495496444858f9a121440f4e158a7e15042d785ad1c2a4b3471454eb986214646c454e98c0238fa743c53f0a8216bc2d68e87259a3c82a5fc53f0a8252faa73c5890832175aa72c0cd28093a0e29f85410b5e16b474192cd1e1913ee1f3842889f313ec27c92809e5714fc2a08e93259a3cba748c53f0a8216bc2d68e91259a3caa976d2ed0a8d538e3058640a9c31ee497952eda5da19e2a6fc4f50215537635294db82220b42a6cc90f11b5535e02b85b507e1535695d86f8900f22c440352dd827e081c3d792dd0a91534e10381631002232c2a654d180be49f26f8c5651be1533e29e8541299b02a430a844ca9971a9416840d5804202e2068c0d101aa1f32a64d3770ea5531e1ac83a0a98b14fc29e9274a9870d641cf54c18a322f123eec0410fb92d365a694c117c614945f454c18a32147c5f7539581ae4e526cec53f0a7a366428b8d9ca97f1084a545289a512049aa5bc1070d224a3a980d301078152d6976867aa88b1caca2293eaa9671eec1dd5301a60221b2a56c91900fd4ede43f87f1276e0aea93ac3d324e952ae1808346a76f21dc406887f0fe221d437685ad1c7e01542ea93b700f111163048444a953017c20454a18d9a04fc3db833d078221ac40088b1121e059425e84170df150ee39e81a106dd4de63d8872126f13a262c78e88a64b01a49924b4d969a50ec5a7523d8f8248f2a45c33f0649521e9e885d4a8871f1c97a53d780ae08e29dec2ad04f13e0e7c182e505ce3daa7c1cf6d05f63e0a9c8c57704f54d861ac9298a5d71e6c3454f6786b209ea7b2c7310a153d7e30586469ea3182c3214f4b8b1608ba7a2c60908913b3630a844a9d974e441174ec582fe05bc0fb4eb78b5e014c11c4ea986b20b4274ac39d05a138fe2d6841700aa0fc271bc5af27fd38962d684170bad388628287d09c371b94a1e4e17a5ce2f3a1d4ce6519f20ea470b82dd05c6388270bce1b05ea3aca1d4ce651c4a33e470b83a91c6d38ee78c86f49c6f38fc70d82fb1d99385ea498e171c760b8c7654e178b2e010471b8bcf10fe20a474a8e1705023cc274ac2e31d6e3a5271bce371d520b8c7624eb785023b1271bce3708ae38ea754c28108ae3aa2712ce6519f23adc1718e249e7f02d43224f2d83fe4ef271fc2e505c6)))) (q (q (ReplayFast.packedGroup 6 0x434e0d08370a17742ec86990c308a2438aad0d27300fd4ede9db8e92ab3f014caaf559d800e1752acdcf831f2d1f563ea83bcaafb3e3cabe90bc8fab3c6437c418f831e1f52accc067098e1032acbc35b05a156563de92fcab272004429890f2a5e058c17386f4ab231fac03c558f8f561adc37a558d8d860e9aac5c7b52b13081c2a640d5802e0352abcd0dd05b64242638d57918e20cac643509da13642747c255879d8e3a4aac2c1b90171560e22988fcaacf0124ab35581813606e406055578032555aabfcf97082a4332abec415218d427620a909c96b30ccc5ac557b806e3e22ab5c2052ad555e6197833918d555de3108c88aaeb0fa425e557382c6073c0d65571841a55aaab7c10d026d474620b841923a155b6964925510e555ae3de930f10e555a69508078aacf070409b80290171559608a849ea3eb146c21691f4a9ab53542a65563847a0c92ab0c23d291542eeab090bf08aa42eaab0c45308ae4342aafc03b00f2557693988fcaab74aec2a64673919a23ec3394c79aab60e341ba8c78aab731cc1c08c88aab3027405e55578042023aaaac113059d554e1b79425033a0302aa8cf0100f1553e02180bcaa9b017c2055487a90e0f6aaa5d237060208daaa4c90b0de9551e0528278aa47064408e491980722462163c57d058d23b62c788eca873145ca1c53af80ca4ebaa26c20128994ec610193b0a68b08249a255198b6e548a8f2d1e52a3126161008984a88f082ca234f298a323ca2aa2c0ff28053a4e2c48e92a47b0ecc91e54bb876252ea9cdc0d727354d660c69358aa8708249c5553d8b2e54f2a8ec14f2a3950f6372943caa830e3c98d553f80723d2aa45c14729154cae0ff932a923b0f1448e48738f7a21ca914c53d245154f602083daaa7716b42d79110aa7308ac1149537874254d61d3819506e153de2c494f6a5ff012c23092feaa6716dc2dc87a6aa63167441a552f8d9e0c2aa96c1970a1d54ae17782f31f2d54a62268466aa4f15cc2b585f68937019c204414d8046053424d55258c1a1132a91c6050b321602a90c5bf0815547e03181f6aa3b090c192551b8422036c0fb4fc99f92546c8f2841723ad546ea8c8fca9f93546ca8c8fc8aa3747948e751838826431a8bdc5af0471415e82b82e305f6460282bd06505ca4092811d02305ca0b8c82b5023a0460bec8bd506da0da460c17d9026a0db0b94171906ca3cb106420a91e4aa333f942098fd49233246403b55178d520b42a8ac54101be07daa7fc20502c550f6251943c930b14642a44983930626142c054f183fe08241028ad0a37f14b48d8c8c1114d46b68d6845708a646fa8d6d1b108aa46b29a3c651019a21bc43687f7113e23ec9a380f6a9a3417c86b82fb24014dbe3308580886f10dc9b7855103b6077c28887951061511e065934d25c14f3610087bd27994ed631187ad0cf14b66066865108e14a5604e827aa4731e343ca876a9ec714549704f39a456060a794c1891e4f08040d94eeb86660cc45f64ebd8f6a0462756c7b5040e4ed4a254e4d85f60b9c7264e9388264b62748c53f0a7a148c28c8d98988f14ec29f853d186e311c28a8c489d1f145c5e64e8789ea3cd2742c1071dd53a0e29f853d0d46127a737c6a50d89093e12784ad1e2937ce0e092b08ab30464457890a849f128c127950b0ab20bbc7354559849e3a3425182491dc5093ea858559007e1574209858907ba21dc406887b11863a34245853d0bae1754374866d0f663a0c112859f1d02385435286c50e8239bc17782f5276e3b4c1278df29d071574209848b0b1200fc1ee8877101a175c2ea87b31d1a39d417793b71dd2093c7044e6f9cc239bc73d84f508a214b2740c59f25161da42bb86409cfb207c2fc95069bcf1ed497e45598ab2379a73dce6f0356395270ace151c9a0bd475a4e1585c60b7c72a4de78aba104c2c48e8d096238cc01f83dd10fe20a4734822f05ea0bbc17182811d623a5c7698359013a0a6c13a4de58052006c05c4ddb84a63b82497c3e1017922ae01b8de6900f533c3cb878f03d614f42a0877106de1824168802908991a361ce876e8abb14fc2a08e8d259a3c9a2adc41b09e515661248e8c89ef07049ed448b8b4e16bc2d6848b1156534427b8e330ab2158474794fe8ab3534473e44f78b5e16b424588ab1d0a48e4177824f0ac1122e2d685af0b4e3a4c70a8f2b091638cc91c817b00920b9417b855d022204dc0e0868d1de9122e2d685af1c2a3cac7408e83083200ec6ed85ab0aa6156429882e707ba21d443f88a30ff61fc42ae94c5125e13dc083848b024e12340c4880689ef16bc2d68e151e560b9c2ae94c5125e3a0474184190076154c1ee887511461564090848d02ba16b42d78e811d06385479581210ab6376c0ac85310b56156420c803b0aa60f7443a88a305ce1574a62892f091612f445b881509ee3a422aec53f0a8237922adc4190076154c1ee88750ab6157402787cd018e383a70ac5ad0b5e3a0474184190076376c2d585530ab2156c2ae853f0a6215042588e1509460f74748892f10ea041c451848b091a13d427b8e87299e3ab40ae8159097a22dc40a804f0f9a024c73d4ead8b5e16b4251892f1d2215642588e15020e3a0474184190076154c1ee88751146123427b848b10fe1fc43fd8ddb0b5614c4093880780fe01ec0fe8051009e) (ReplayFast.packedGroup 6 0x1f560ff87d496b30cd46724b539bfa2d645b64b47968e2d4a979c7b925e55956102833d2d61592eb2a964a98ef0de41c78c76ad770e0c6884b47867a2d1ab5cc333067a2e32b5bc01d00560302979c62525e55ad6ae885d129695a7e2e8867a93170834102898a9dd73bacb4f833d17155ace4db8519155d5ac63dd83c0a8d7165ca35530fa61e494ab57c25d05295ab6113825892e70cf419989728ceb1eec33a96aba5ee4c62b54c0ad016648b2b53c7bb0cf15a961c7837916b55a8e3c692f4ad43595410281ff169d30363ca81992b860dc25a9cc0d06622d4ab4fceeb1a1134365fa83311a195a762cf8e6ead371ed4aad8ebcad3354bc0e78354ad2f3c64ac7569580ae08eab49c37f07023092b39c7b72ce55a4635b87ab04120ce4a39968f9e320462b46c2f520c95a2e10281fb15d90c3609c830c983b145c60e5689a05a45741719098ad0f08342a65685ab8600ca078c0f10a915a0e3da86cd29a95a060df821aacff0cec5d05501aa022082b3ed67d163e0cec56c567d866e0ce457455af867659f2a05d57d05e2476c8f484151fd12c3e58795af163d2c3e19c940a8fab1b3c19987d487eb015c1fa4b058086023a56acb0f15aa0cf419a8b04961f2c7c5748331161d100e201806aaae707ec0919572acfb1ed403a9369280b074ca02567983fe59e2b3dc1cf2c852c263668b08acf30e2c3ea567787f601aaa53c017294d4cde3ca878d266d59d62098e5a968f2d241998b46ace71eac6ae502f882640bab38c37f1a1d570e3d187a10226570ab37d4bb10dd59b615b8cfaacd715d42bd866aacd31edc1de56678a3234eab32d18105ba4372b31d0af22d20b948e356618b7e103a84ad00705ce4252b2fc6a5059d597606f847aacb71ed43db8d58acb314646aa502985ca40a23eac7b70fa9036e06d806aacaf1b3471d5495971a0ccc5d64d0b9a165252681c6cd0d9e340ab2ac20d0402081c5a456538b7e101ab28c0db029e01aab27c0250042005c121922d00d5593682c906308a6411a6abcc250a32355a163d51d058d485690a8a65067625e260ac37507160e3460a564b975607ec60f4f5d827e3d72b24d3e1056e344ab23c33919e95916293851f1b3d590e0ff838b2c2a59069dd81acac7f026c04c81f6ac7b012c05c563b802e00640755639822e0d6c165563780c6102aae6c6cd07d2573425e5635890612eab19c60f04f158c615b93e0ac5f02940fb562d836a0302b15c2d1064d58a600b80210181589e35784b4ac4b1eacb11c5210a91588609c8326910314640c48880ac3f22d44374863885a47c21a9c201030e57444318352ac3b10942335593827a1b3cac9561b84560c9ab0cc32d18d5585e1f4854d27de4d4ab0ac1ff07160ef2ab6c3392ad9584e2b885770cd52fde1c5837517ed58463629164aa8f0dacaa3836cac1b58341934e3b867a50ac35b8e3aac1f18ec3b5560d83ca0dc2b05c049026d58263028640ac0f089c1158320ac0b183ca8956038f2a1e343b756018b6e17daaffc6050c854dbe332936eabfb007c01680c0abf70cdc7ae55f987322fe2afbc4952a5952461b987709ebb08147ae49c787a60f3c4ed8e1b138d3d76091838b1eb937f66fe94908d5f08ac1e986af0b01432e4b6896f0b0127a64f389e90b0127864ef89e10b01226e44f92f88ef3432c20a90c08df7033444d46f78df61de437b55f581d607daaf9c20115d949a61ac959a8a8f49a42a353ad814209e29acd359275a4e6aaf8c0d71137050444d51cf87d2473a40bc85b102d57be1c8957089f701b427d55e1921e241caf0556b867a55aaaf0c6b72bc1226e1f486d3113557a6af484f2abdb467c8cc8413232557ae19c833b16b957a62478e1aa11f14d484755e78f6a1532af2d151083244faaf1c153064d408e8369023082e3dfaa22c1410975423e1d79444a0db41b4847918321d1566e82b90dd20020b9c8485269a4d23c9a7bfcf7f2b3557863a9877f0de9577e0918162a3070b9c17d90929137226c2384d0b867a0cc468548b7a3064362459c11f0969227609e83e90da612f445988b7113a201497c81c902c9460e8c190bcabbb079419355db827a54baaecc0790fdb1fb43e855d7871255c276cc7b51db11ffe09187feabab0fa436684bcaba7241c4864ed9840e3b62ae8c7b90a99423e8369004a047408c84747ff83f61ffc0b155cfa59a10a2ae6c1d308e130861ca8c20a173106420b90b8ab973e3c85e841921b157260208bceaad30154ab48e5aab2f565c7f355c7821a0552ae2c7b90ce61532a56c03929594f769ee8162ab87045c0fb55c181be026c04f95152b3211ea8d3c74f0e96469aadfc48f09e555b61c5956c9e7315b42b58f3887eb16d41fa5241807254fc20b8055248156f60a983249d773aec41055bb8046023aadcc1a5074d56de7f39203082e479aadac09d1f4947ae7f791dd082a47aaad9c39d0ee15266a4c8824ab2f476420a91e681e348bc07853d78b6a4f5aa26d1931f6e10548cc5145a27e451420a8fa49f67045cacb4f8383124cec9fc4f7f9f063dfc1718fb2902714cc409944cab632ecc694833d1add56be1978b04ab5b2eb419d8d5e9aa730846f38d52a19b439c7ca84192185423e8668fff05ce423aac2c09b2b0956ae23380bcab53016c26655a78f6a5352ad2c6231a85568e31186251ae1)) (q (ReplayFast.packedGroup 6 0x3cc0e480f88cf71ecc435886d121e23ec33d86f8875f0ebc09e8814a8db1ec40c4851f1e594efe066946c8a0715249df8502af5b014cb4cc5890832383a1c0c3812d314ece3dc93b2aed3118cbb4562f84ea0284b1757ab8f7252d4b8f4a3f948628fc01957a984a6092cade57a786720cdc5e553cb840a4f2a8d6d1ad23895e96304844aaf472e8c1968ce2af43178c2f68580ab8f571c0fb579f8af615b43234dfd8aea15b42fb4b5396a637f2bced13d22f20b8c82656c78b125b1aa1ad435197a189c6ea579b8af615b431f57998af215ac31f57978ade159c2fb571384525c4a710ce2104715e562d785d4af2703fc5825791840a082457255f18f6a5ccaaf0c6572be118be2fe862e92131ec419c890910d65784434578f8d22123275dcebb045d5a6619782b70d9e1c8cb4c890b2b1d5a6642788592d314956b8f92552d615e361db86670f4d5e162dd8406833f067cbc2576180865d82bc4c7690c8d4ceebc4875299cf4cec3aa4b8999ce0cf41998b8899cf2ea419a8ce6af035e0423f4443aefe160422185108d471a84351952caf17068439e836caf1324944389222af0f1994200847eaef30f442cf9778af0b066c019578387f2199423f578183da1332289c7310a254d3e0d0934eaeff1cd439c8580aefb1974418560f8f82583abbdc0df08fd4b9e2c992e6aef318242c057778d021e9a301c5390a6a025c3018434aeeb1f143455773813e301abb8c4752c6d5dbe210976d808a05e4047576b81da02faba7c0492e9d5da604f9767809202f2bb2c4632ec7027c05e52e787ba4b9c243c6910a6a14dc24351b18a6a14dc348975d2362121abaec5350a665d72bb0c09f00655d7e04e8032aebb1d24294575b8132027c41843ed8a7214dc1f65759a5ce5d5e29a8537020e1222baac743117d5d4e23280beaea31f24923574f8382478a0c5c68f012a09a40c587ccae9b17ec2194e078b5e014c43a8e07246e4ffa9e0d5d1278212f2952c65d254a50429ccc0d727315d2e1da86db0f4d3b360548eccae9301a4ba457478db21c62ba1c7c90cba15440ef847ea423007401580bca2834844123513dae860bec1729020a17344f48a084171f411de6ba390b90ef15d262e3840aae8f3e4c7c484131f155d1664c86b7192d4fee1b093faae873ff4173908c8d571aa416646a78d561a9c3d357418b420f92b9fc6a10d3e1e9ab47c2090f6e5a3c1e0573d83fa0e6c0d9573b8e660dc2b9cc2092e6f0e449115735825a04d496552e981ae4ba22f3c7bd0bcd5cce43788cf28a15cc63c186f8ae5f16642fb572d8dae1b542c0572b8782074c435880127f95ca61f39420ae4f182c94a57258ca219e2a2fc20928bd5c8e36686f886870d0c999545fa8be03dab90c2b32e2303a4334971108f94ff610193fca5df4bbcb58571f8f725142781c7b506723c0c75e571d8f7e1daab8dc3f728415c663d994511196233448788fb0de219ee3c1867a80ff0cf4929407d8cae0ec429a886b10de219c45894bb11b213fc25d400180fe000403e57178c121132b8ac4072ca65bce2e187a6a8df54cc2fb4193a8de5bca097c12f02520edc96581f703264dd2b89c22705515c4694c82a8a7134e24193570f80c61022b86c20924455bce69a83751a414d1e10487bb268e488ab4fc7b32d3d4e6632b93992de60a62997c6510f66174433d88f911fe22c4997482b90564f82b85d45f01e95c260a38182addb5bb4830541b844e15d42b6941aa65f227cae640ef84124cbc077570787a20f342bc856b0c82119ab82c5d10df13c6678c83baae075c0c63d838d19315c0e1c483971a695c0632896d093a704c40e149d193a2274c01956ff8aca15bc32056fd819a0e24a3656fb850642ca37dc6510df55be630386408bd31e543c4868a8bbf177c2f49264ad6b1eccb5a56f784920c9aa0bc7b70bcf083498745dd8bce177493241c586ee09743dd8653038a0a5c0e481d1282d0716421884110b6219c1ab81c526315bd69ca93992de7227c42456f18bc217ac93256ef849e3d3a99ec7bb267a0eeab76d04708264142b75c7b90f5e3582b74cc1f1aba147c6a856e79b8e374428f8c52a75f044c9d756c58b2e5b12b39c7b52ce55a2e101968aacb71eccb2d55db866a576a9a9c65726a5053636e814cabef1cd4afb56e58e624ca2adec6e52b7950361ce940c89f314d427c448587961212448c3cf11214dc69f29370ab53017cad456bdad7a5742b71c6292dc3238c1eb4c7798fa31dc5fe56df814a0d8c08b81a2adbb017ca9056db8b6e19aab6cc5191a595b5e01f80412001478e04f846301813f868fb91e3082e3f82976c7b925d95b2eb6596b08ce71ee43398548adab128435856d389820472b68d6cb2631528610294a0ad9f134c20356cda9c234bab65d2f72d4d10c604b8430aaa3014caa856c9a4564b12b63c59321d15b162c7858921cd5b0e2c585910b2e47722a3c2010a8d33961bc8ce4ad83198492d965cad7f464c7db8419233d5796af28fa4ad433f048e18419235d2e1e1998b86ad0b430c8a1827f2369568647e803b2b4159c61159684a24700f47b84f9d9f3a0a047c2509ba2460a0484d511180aa014c8884c11982259c460b564bad42592a6fecdfd16b95af63dc94b498eb4514acb82812af93046608838f06f231d2608cbfb06ee3042672c1871e59) (q (ReplayFast.packedGroup 6 0x269c1008864910312045348027003e00c401680bb10c6211c51f980114a61d4452b8519016a269a432d80708cd218e1e783d12cb9211e2408a6920561d445258a57090229a40e589f50a2a10b49cd93591132225c51288bb118e211c4d393ab04b65bd2423c8d10eee26123a8c48114d24d8c05dc1cb056612045348027003e00c401680bb147e16c631d88f68a270f441e985128177113c2408a693002294c43180bb14ad151610580f4890315142d88a570902269c28b97fc8a8b16c452b87af039627d42a28847129d15162a28481134e02d45218627139d15162d88a570f5e12044d38f272fda294c28b8751039627d41d88f270b62295c4408481134e5fb452985170a8a5ffc53284d3149e0f341e986b3096a047c0988979040e4b7417692e48a8b1ebc299854511b9218e1e8891b28b2292a423c0cb102b082c2a4d34d0a911e1e10592ec8b6312044d387412e0e12044d397ed14a6290c28d874126f6297cbcc862123fd120679381cb13ea0ec455a848114ca5ffc3d588811bc6295c2d8878711be216c9c389ce8f0f14d429c8a53086e292a2d8cde314ae1e1c0fd89790b62136c52745b18f0e071c2d8848114ca1eac44081cb13ea0ec479397ff07a60f44512934f14a614d446d88b11bc6295caea84e314751e1e79383d307a228949a78a530312120453287ab2ffe072c4fa83b1110214d44938de314ae218c40a8787149e04fcbfa4787879e0f4c70d84db142a04f44bc45b187a60f44512934f14a6147c0c48f27090229943d597ff039627d41d88ab5110214d446e886526461e1c42388d91012113c1e78a4b1236297cb2e894f2e7a16c49424f2787a20f4c39197f29bc722042408a650f565ffc0e589f507620f441e98533040214942a488c7119e2374a3897f29103072c4fa83cf07a2192c32b84791495120643184e514ae1ebc2408a5309a6293c0e589f50762220409f84ed12f1218e0e589f5079e0f4406580d710c6253a240c4d3149e139452b85250f5e072c4fa83b1079e0f441e9934f144a142c9f281870f2a079c2408a4b01ae13b49078978956b0694afe491b879e0f44bf74863acba292a0e5cde310c629a40e591f5156a297c2b58579139e0e9432086232389072e8fa8de310c629a455a8a5f0f5a5fc452586510a72269c1e883d3269e294c0c487210a3e273c31193f91246246c4088f271f06295c0e581fb11b225e4bff84ef14c947d64318de314d2269c1cd89ce956b0abc97c49af935e2ad44df4de39bc640aec008a529bc740ac43189a723ea295c28c82012fe2292c97c98071bc60abc52f4de3a05615ac2bc8de2b00f186431d8a5f0ca24bb28fad36325f140ae431802d003e030447bc3cd07a2119a431d2f9055e4be44e7886314d2297c31197f1149615ac2bc864107a20f4c47b934f2056294a47bc9cf14d2297c3288a25070a02d452188f72ff9218e97c83d12dca294c4e797f114960abc52f91f5016a290c3128862a3eb15ac2bc80b50c8540ae1e880b523ea290a80fd01f205560161e783d3027a04fc4abca1b1c362a8249ec93d2fda255ac01d803157e1ee456358038f661ed455c51ed88a647b255acac30a322ad2c00c3d107a63d92a70c65129c126be4d7851f0a4a2ab24d7c9b50a2e26babffc3cf07a61b3c3668a151c36293a97cc2ad25f15ff6bf68a52aff34dec016801f017102ee016801f26da02ea97cca5f2fe2292c4a783cd079e4be403697f914ae5ff451d807527de3f244bc8a4f09c2549abfec4e909d6299452b89792b165fee46687f528a95fe627197f11496297c51d807512f2136c2778a4f265e299297cc94f14be5fc452580cd25f2295c07bc20b01ee5fde3fa88cd2e3d4be6bf88a4b0ca20334bfb80f709c61fcc3fb8a3b112e23fc97c969f149e136453257f784065fd62738978afe319a4bf857f3944a1c849a78a52afe30f3c1e880e9090145660f281dd0385438e1e783d10cba12022aad1590aaa438a8acc27f050a4562bf7c65d08f15fb60cb93e4ae0f4decb8347d781d21f5abf5d4cb1262045c3f257e98c424bb2bf3c20f284d5f968d190dd05d2471abf1c59f0c855f8638487caafbf410485a82fb2399425e84b82f72055425e84b900905c23fda84bc2df05f2425abeec4c109695f6e2e186e529495f663b08df0afaf149410092e48a0f141c25a57d58cba5b72bced13d2f395f4e30286070f4d57d6b1f95f49cdb165c736427d8ace09f2be8c453233533ae675832d2fa15b0eb6196c52186161486046bf8d761afc2c04e6d808239b2be8c32b175933ae5c6833719d55d7e114805f079e010cbaf57cf8382582abe6c40f212715bc226469788c61a5a802d00505be424abe5c5890b5e521abe4c65d2cc15f1e06f977ca7df033497c93ef2e3d5f16312852325d9579e10595e6abc71b94af157c388323a7ca7b579daf3a4312be0c2b727d651249f057bf8b8e09244458246af7b02a430a8278a2e315c42b485f6a03f0b9417b82fb203d40ae81582e305ea45c2815d04305ba40aa1a1c6db06854c5698a80f2ae0b1b34b8256938a3e3e0a60acc152d26303abddc2b11d55523e1d9948ea68303349a057b9856e45729cec53f27395ede35482d28c7f15a431f57b582a61b9411e83268337066c24b850c8997132c20757b38c4a5a9abd8c21103855ebe6858bf081e7) (ReplayFast.packedGroup 6 0x4ec05d89690fda16c449c895f12ba138448d820d0f7a254c4a88a69055a25122d8c0f90fda16c415889928b630ac409d84e110c603e405d896915722a641558aa5041a1ef45348a08877b200c05d820901f216c44f283bd157116c62d8898681f325044018969017608241e683cf132e515c46687f511f6261c47b86190cee172c07c806d1f9126d6bf882b2930f03b4016801f0179250640180bb0f7625a43f6813b0afa15ac2bc8573130e250486589e109c20aac10689db138629a443189d6935f13bc09d4987930e265e3f68957131d261e0e580ba92f71fb44bac13b09da25ba41fc83f11a525a63f6880912c325ec4abc4ed0275236e3e285f10e3122f61bb9310916722f49ae8910910310648a4485789ca29da426d22f11792026274813a9007139409d47ed866e02ea3f1c6db06491f7e3ef880903591dfe13c836e8e3f00ec46d44fd8e3e1c7446a44818f261dba216c7ed00f50f0e10296b085ff1324373416384164e94af3413b8176058c2be856b0af215cc09d838913d104ee0b182ff132e0f0c4b0820302762a6cbf88a0d085a2afc48d84e3158e29fc98c807510de1fdc45e413b82c604ec2168abe8277058c1e1896105fe265c09d98011562009c00f83cf07a2133c2718aa714fe023c03a83e914ae3f4a216c2ff242a55c21e1c163085a0f0c55f442da6c604ea1e1c1630afa15ac2bc857313d2058c17f8997040e02ec1dec7bd2d0e0e2495a42ff8176058c2be856b0af215cc4f4816309ce2afc0e5c7bd2d0e234c438820d0712488a0b1c1630efe072a17ec3cd079e17cc214416382c64cc4bfc416382c604ec27384cf09c629b4a9393c5004e0f3400f83cf04320b020e5c16302760f3c1e989571542386c26a8a1b131e0cd41de82fd30062ae451f81cb136a0bfc40189130df2174421642ff89aa263c0fd83cf07a6386c50d813d079a059403684d1078629da0e5ca1b30022ab429a81cb12ae15f401882cf281a28c439582b7124e215caed42fd94be0f44be38a95066a04f4c008aad0a6a072c17e82af140a035c3ef8189031a26d42408a3085fb255c43382ff146202ec1ba82fc85ff15f42b585790ae60bfc4da8a2501750bfe1ce82fe877b13544c783cf07a6386c50d8335027a6004556895d04060ef43fe93b1085b134453b43bd92ba28ec29a81cb109e1f7c1de952f031a0ad4a068a3082c704ecc0083cf07a2058c273877f155a13f42d8891b151a2a5421691e107d213ac53b44fd8276058c273877f157228fcc0181cb30022ab4366853707a20f4c2758a772a4e17448f791f709fa1f3a3bfc0bb0d971ed4b4388d310e2083419c83c08c3b083478143bd936a072c4ae818914761f7a0b1d21502c60ef44c7857d0ad615e42b980bb2bae432a1dec3bd26da04ea1dec163027625a41de898f09c625ec01383cd003e0f3c9b197f9011e0f0ea938fc8877b60044c385192ada02ea0b1c13f06761b3405d87b7040a0bf40b193c885ff1f04016801f0e6606543b78771096218ecbd880bc82c70cec400890f02c60be437a42fd840a1edc19d83cd07a60ef49e8886b023e243c53286f48583023c7e441cf85f255aa09dc13b13da04ec56781cf133622042be856b0d8a0f341e980bb0f6e08141c488b327a1073e09d8acf01760ce43db84d515521b341e683cf09ce13ac5618a85041a55c4b43969b29aa0e2c46582f905c226fc42993e10262288419f902f206104ee4d780bb138e485470b856b0afa1b1409d8997285621ac4378801119e0b044dd81cf2fda2afc558851725910b0601883cd003e0f4c0d281370969073e1e683d3096a133c08f8aa7027e53fa09dc7b10276073c78c958e839f15f42b585790ae60f3c1e986cd0d9e260c70d897482771adc3d883c3079a0f4ca1582051c7621ac43389090efe1b2436586cf1002213442c861d24ee12d408f94ff05fe0bf40e7813b043e0a042b183570fc60b024e3c7b10afa15ac2bc857312de27a44e38e3a9e4f081cb1249af935e385e1c680ba935f26bc05d4e07848e09624d7c57d0ad61b14273803107a20f4c4d7934f2fda0b441d19165079a0f4c0bd84b4935f15f42b586c5079a0f4c70389af026212d2703d2b7157e2ab44ab83390d6e1d54ae9958e9bc71ebcb999738953b0e4495b85170a4a29c4bf689aa94232a74bf88a10956b02249624a698cae585a532c6b30969255e1e783d30d9a1b3c4ab4a5f840a02ea4bcc3ab076225e252bc3cf07a63f6427a8fd6947703340658a3a91030f3c1e9813f027a22024e3c6cd0d9e271a529d3b311fd293e3de87b11585292e1c9946c94871ec4a2f41cb87560ec40e58a04947f19443298a3b952a5fc450246738ca219ca405c80b10d2503a0d8c39303624eeca154a25acd20e3c4f047558e421ec43aa4a1583d61e9a4fec0410b2e114470b94de93eb1b6c19049cf832a0da24d3d7fb2e3d1f762cb87dc930b0b3c180823a9107220c28548f1807216444784979839627e2229c5fb08a618b24a7ce0729ed24f60e080b891bf163cac148dbaaba01ea468c7b92e3e1944a5a48bb8b6a5a5244cc20b0f7a153446687f512360ab4a2a954313f922065108e1b1551219695b88478a4a145c49e47518ca64bca240c02d0af209e49d540bb8ea2295c05d848114d200c4013802d079a007c1e888631496211c51f8881016a))))) (q (q (q (ReplayFast.packedGroup 6 0x374b51971290cb21944db8ac928da2aba432c7bb10ca26f455981891e592196311899d28da27721bcc865133a0de44e4486586ee0e3c4d1480984125ac210bc3431136085c3e3886509c6139c4048347283525064e58a67070a288a49cc5d10cf5085e1a184e3042d246e115822906d20dac0f387952e25085e44d856d0aea085c27285f6842f08ac11382290aa207740ef82172712202412c84e5068d226e11382290cbe1f24154889983be1542432c22b044e08a43c5878d064e07b4154486384125c02426c37b2e191dde07486692e250d0e43183432d6e1ddc4268a0325e21e24a9c4863909a280c3e1834325e25ada426c84d10c64c444f9480b8ca25a9a1a1c84d0eee0d0c405891b01760e92405c01d00560d0c05c886313e64d8c501880b003a00ac1a180b926c6280c4cf877710c621921a1c89906864db4501434393e602d44a18863109a22641a183b910de1fdc467889b28aa27ec49c971f140d24e64f987c10cba1a2c2f89417141522664e089f3016a250c4268863141e246c3d8973910de1fdc49c8a0328aa27ec1598899244924e64268863138227cc9bd8437140e27ec3119700909b27cc102820d109a25c248dca0f140227cc43189c11236188c503893928da267a49cca0113e6218c9bd8a030a2e4ada48dc9f30f62218cb49899f016a4de428b8a03113b4dec159489b8eee218c4f98619113a283c3d8889b133e0e940ff80bb2d26280244dc9f3113a283c3d8856d0af619042318863016a4dec4a18a032e1a21bc3fb945513f6197444d489d8eee08ac3b4889d133e0704acd489d938227cc31d8a070eee1d9c431802b003a0694aa080b910de4bd44088a0310cb3ca450080bb073d1dde43189c113e600ac00e88650c3222744cf81ff0172478c48d89390eee280c5008a0f281e1cc41a1886b10de21a4288850b118a243c4088839030a123c505828d035a27fc17d8ebc9273246c501886313e6503c4378811113a3ca44cf491b90ca15b42bd93632662190244ec89d10ca15b42bd80b511ef0ac4321489d90ca0acc44e863b242122764e089f3141e1ec44a1973910de1fdc15988652f3e4dec501868110c6118ca2a89fb113720c444cc0c5268521964318865215d1dde43189f30f6251b450080bb13e233943bb85251405219643189c110ca0a048e24865845244cc431c9c1071227ca1a1c9f3044e0cdc19c832b12e2282c1a189ee8eab147c3aa485f898a103242bc7ad0c461d4a426c4e7140502ee0d080ba8eef510c50584e7099e138c4b889ff294227da3adc66305511d663ad87770eb1211e1f48897115e11c43c1957490130074012808e90072134a2b47ed803e02c49c24357831a1cac1ab828b1076217a2d8c4c1264915f61b683690af3184ca8945738dfe1c243d3456b8aae39121e9d7db26650f461ce81c2879f16bc2c585d6858300fc16043cd8dae172217ec03f020e0b0694483dc827717f401d88ec81f308040ff81fd163502ee11582290e7a0dc2018c7bb260100b60168fbd082e46ca016c41508263f0a013c20525de53fa00fc13b09da200c00f856b131d007e40180bb003e0b0407c813b079a0f4c3dd95d70712081451f980527a25b4408f862315861b0425a401f92ea00b417e813b09a61394550815708220b0407c8027003e0f3c1e880310af2023cb2e8a9507d222742b9919885fb00b416080f902761ee4103854d11962004018943709a604fc4ed403181f204ec1e683cf00da3f2438b82fd082a464a016c13b0062009c016801f09d227422b9c341143515ae2b580ba858304ec2b985f1058203e41e683cf2bda144e1298fc8858320244b0880914fa16c44fc82c1018a035c8718a6a858320244018a770a6600b40188027003e27441608a170afa0b3c09e82070fda2a1428989ab281a211c1be8a288a2725e407c812327ba06140c4851314e1211e40482c1142e25e42be8031059e0f4ca069229145229c40c6881727d51fb6404880314ee00b40188027003e274454e80ba8b6320241568a7c8af303e409d83cd079e3f2438b8fb68ad703e42f342c182760d0416042fd81f20f3c8cc42c18176255c2b982b1058204ec36d88db05fa13944ae42fd81f204eca7688470d822592160c0f904120b042b5813b0be20f3c07c83cd05fa57b442b42c18276009c00f82c08ae702ec4ab8993040a03e44018ab90ad71ef498743bd9f3a3ee2160c4e9011d03e605d89690fda15ac2bc83cd079e03e416083bd0c8225ec2b985b10722218c4c78ab90112188cacb4863a62602ea2d8c7ed027613b44cd457392f60ef405d80f90582293c4b4813b0ae613842d88ac312ca2aa456593ef274e28422d8c0bb072216c4989895c8b6302ecb9c886f10da233c47d9457157228fc9da43bd8fda0ac44ba82c101f202ec1de8ac3113225921dec2c101760e441de886512b90ef609d83bd09c202ec07c82c1149e25a4b9c886f119e227ca2b8aa112362a541f49353055a28121dec2c101f202ec3f6896f131e0efc4cd42c192d2104409d8027079a007c1e783bd0b6217c44d782c08b630ef407c813b09de15ce05d87ed127225bc4cd899304120e443119701136a25fa1dec13b09b203e405d89690fda15f42b585790ae6218c4d7896f12fe260c4cd83910562264c3288623276a5b4447f81c9113503e640183bd01f2) (ReplayFast.packedGroup 6 0xdf44e54297805e4db40674263845608a401792c304c6288a148d36d145d098e1c489c8836325cc0d88a1c819f00ac00e80b9019e4d8c01742338f86497a0c5c2dd2015061e95f8976819f062c067822b045200bc96183791395033e0c589df133a08041158229005e4b0c4e48187019e08cc1158229005e4b0c4e4908b069e085c113907305220a4c13189c5139614cc10b83b10456089c3de940f10de219c0ec891b11b1098e10b8291052614cc1d882628467062c4ef899d040208ac114802f258627240c380cf102608cc1139104846703b4299822b045200bc96189c9042e0ec42bf856d0af615d41498291052e271411989cb0f7a503c4af886f03b204f418290cb22ba022412a8fad22da162c48c4297842e0a4411582272bc627642998217076215fc2b6857b0aea272ca07886f03b204e409f831f067e432a131c95f0f7a272a0c5c0cf042e00ac00e825d03160a5c14080b9056208ac114802f2586268c10b822b045200bc9618a330ca6098a14bc18b215d098e99f8a22831708ac114802f2586085c12e89a3071e288a067c0cf045608a401792c30316272a10ec217051e0aca067c22b045200bc96180cf04c6288a067c0cf04520e0c89941c581160962067c8131362033c1bb89a4819f0af41148217056226dc11390ef0ca624d412989a51f3e503c0e2805310ce1ca4393821d1082033c14b42bd845241f4115911f05ae448210ec22920fa08ac88f822721de087412a8253226e3e7c2d7858b0072206c46a87db0a0a0af49ff4263845608a401792c303170de4899402f805600741aa80b906aa0c0c131802f0316085c1a1933128860e1c12e8a23134628cc51a81ff0ca6188c33a84e30ba2289a1c3c56d0af6062c32083550606098c01782292272188c51989b714b60e1ca0a932a86870d541a18303005e062c10b875704ba0ac43aa475793461494517475586aa0c0c131802f031615b42bd82290c8244e43118945156d0d5610b82290316098c18382630eae0d5410b8303144600bc3d882630ea91d5e017830314461ec4131818b042e189c5158755816a4d144a34355af3e47121a1c26323810c1e12e91328607098c017822b045202ec1b48343032a0c0c1838a1928da2682183c307045608a41b5878906d2065405d802f0eae4bd43aa852506a91d5e115822906d206541838303005e1ec40c2836b0e3602ec1318f2d0eae0ac443247578f624dfc3ab820d040a24944d8896710e213bc1dd83331371204e015801d01711d564d6851713610d5628f8aaa86130ac452d4303845608a41b48195134a00bc05d8a510a3e0d0c50981db030a0dac3c4871b04c6085c1d882270aa245ac89a910714aa0c2414987af1025098e017818b045608a41c8839b1282273c4d2402f831608ac1148a67005e0ddc1c78a37139e26f2017c18b042e15fc115856d045200bc51b825d223e41f415b82e5143e44ec4aa86c4805f098c1948a67045608a41b48195030a26f40ff83b910de2044017911f20fa0b8c0d6402f84c60ca45338217045608a41b48195137a07fc1dc886710de02ec55985350686287c0c2836b0e360d544b183b1005e0d1456687b70d9e236432982b1159100be53389bd03fe085c1d8802f044e00744cc8137027a048c0ec82912019098e0c5821714ce08ac114830304ba28dc05d8369068606545598185143e26f429a81ff0656098c43783b88607299c1158227045243bc88f91210606287c4aa92bf159a0cf44cc4355842e062c1148a6706aa28dc1bb825d0eaa287c4aa907d0456447c2bf856d0d8a0b9489d4755842e062c1148a6706aa28dc1bb825d04560adc88f435581da0c1e115802b045200741b481950171098e10b83b10456089c114832b22ba43f48908307052207620d8c331066626520c5c9cb13d6226c131899d03164cac43489070456089c8b289610d6627d43aa89c513ba25c405d89c883174cac434890710ce21642bf822b0ada15ec2ba822904a609540c589c901760dac1b489dd0e36061428f81b1252e432c27689e884c727ac44d89cb0f6225bc4e489750652094c12a83bb10ce21640c5c7230f6224dc115822703162714af18955067e27644f3965712d9062e10b822b043a089c11482b7223e422c87a916d06aa3eb413182332a7e00e40c5882092eb25bc4e489eb1136272c115822712c225c44fa89c492e30cacbdc496f845608a44e7489b939608ac114889b07260da40ca899c92c315fc115856d2c2125561158227068227d249dc98b14aa081c4bb489b9136272a48dc6c72c411dde10789d2868708ac113822906d60da43c995dc842f085c1a18777055608ac4a58961128e02ec48d895506e64adc28c8517127650344b14961927e22f610688bc8eef258410b83430eee0ab452d89a7148d25a68998281215d259610597f701e9258610b896506ea25824b2c20b2621258610b834312c225941b9891b055a28ca4b2c343042e25844b280cd0f7a4d0a4b2c777055a2a5a4b0c20b26221ddc1b9891b145a2724114931f05060a148414217842e0d0c3bb8a91055a2adc1558a5512b6277c9df837306ee246c517495f869e0c1c184928092bb47fc86b8281229d255eb9d839e92a71ec4b9c4951a122428416c9000928b296c3de8ac9146626dc2928ce492875acc55b489b86f6272210bc343042e)) (q (ReplayFast.packedGroup 6 0x30ea30ec9e91882145c61c425d84ba14ec30e89e713d649ec7aa49eb8a7614f44ec825d0c3a279c6d7853d13b2278c251853d13b227a44f585170c463da43a693131a7527ae0f181eb1882070c1b993131a8527a628c85251b49279e3cb878f26cd187630e853d0a8249b479a461d84ba3d0c4ec853d09ea368464e861d1b4a188c7aa461d8a7614f44ec8d9f0a7e36643cb878f0ed61acc3608da30c3a34ea4f2c9d90a7614f41cf82e31d860d64753828124c6327a4f1cc9d0a2e32924efc34d1c8238441728e1c869b393476782e31cf1097612e834c897315dc2b48642869b277c719425d8c8a186429e854124da27643d0879703ea14fc0f181eb0b3e1da432181c30ade15dc3058e772c520dbc24f927d069a38ccb778231055212e477b8ea10356097225cc4b90f2e07ac1b789d90f9e13d428c8ea704bb304c5fe825d181112e63cb81eb06de276429e8c39193a348c66b81ab04ba3a621a6c53d0a8249b42e584b9069927864ec853b0a7a15046c98d950a3230d225cce3303c607ac0e184b90f9f276429d853d1b3e30ec27a81ab1dfd12e62e58f4313b214f42a084f51b4230e46c98651035257121a6c79703d60dbc0f181c313b214ec29885411bbe38b477b8ea11e6e3c840d58c47182630ec61a8c3d09720d343dc86510f9d27664ec8f3508a23c542568ddd13bf3d6c17d8e6893bb005c74e49db8b0e162c73c49d98a7a150493649d79d22311a4eac52129d9274e3d793688da71b4ca2249d18d0e5dda4e7d09505f640a24e5c6330c7216024e4c6350c7a260a4adc1bf0fa5252e07180e712c524f608897ce8ceb194c33a48d582463fca44ec22b044e0cfc95f4813881a3f220c3c521256d02ee05d822b030e566a39ac2fb20391c3ea9f80391042209c41192370fde08764068e370602204a0c3c02f0056007449e40bb805e15fc115856d045202ec362889d030e23544a54187805e08742b6857f01761b143b2928b06e61c3c9898a630e6a1974017802b003a1a2c05c82550be6070451c95af12b60cbc0c3470f845208ac017856d0afe1b1444e8a550ada15fc362802f06e6085c1158229113a2aec3db9344817708742f887c50e6a1974359802f0d1618643b483a726f61c3c05d820b041a252a05dc5f10e6a19743e2868b0c3200bc1d3937b0e1e0e8405d8373262600bc1b98a67287229424adc22b22be428417190328e1f00bc1b9857f0ada15ec2ba895b13c22b0452a870f0f62254c38d94c8913b4db49e281db12ad210e463971e8abf18bc2af94a29027175c66f807a8e6b204c39a802f06e6210c4ad93131295210e01782171392272c44e8ac115220e7451789df04ba5bd49ca842b10865b9442d941f1555272e0178373042e291c533839d1446272c12e96f5272a10ac42196e510b6507452849c9805e0dcc10b89c914aa1ec49a249c9805e0dcc989820b148e272451180bb14a25feca2d49c986921d041d0802e913b00bc1b993128e6b204c10b828f1139127639a849d2a59271e2cc8640938b019ca8f47538f5a1adc19c875326ee52ca1e8c19507a1270e11885c10b7a5bba4e0c055251d26fe88f908b050245ba4ded0b705ce422a242c4851c1526ee07380329373074c0b249b7871e4ada4dac0ab0162246a3bbc1970eed23de04f804b08c202f42d0860911ed26c6140859110f222a4317874104f91236083848c935f15d42de85bb00d600ca4d6cd47199633a4af08d4c9357026cb1649a384025f124d0c79b0f1a1c624cfc581122e17da2edc5212fd117662ed85530bb116fe2df96f2906720cc9eb499d849a0aa24cdc397252d26660cb80b726e11afe19c969728e5007e00f86be932f007cbd04995803e5d82221c01f0885264e00f977e833f007c0cf498f803e5cd24c5c01f2709261e00f96f08bbb007c2ee4983803e5cb2097c01f025d25fe00f93548bbf007c2ef497b803e5b224bcc01f2ce125d600f96a892e7007cb274971803e4dba4b7c01f2a3125b600f946681b3007c06c4967803e4dd24b1c01f280d258600f925092bf007c9494947803e492a4a2c01f279d250600f92ce927f007c9604937803e49fa49ac01f24c9249600f922c9237007c9154649803e1922019c01f0065160600f858092331744a3241878456089c0c38a1291ab00bc1b9931312b50e8e3f283a2913714649e6486583d22852426c7ad2719206e3d8884c8fb70dcc84b475780d25efa3aac7b32e091ca61069254860b1edc18242c78afe0b1a387d539005d152e3de96868997170c26545058b2e5b1a1c3c20d2f210de63de96ea86ab02749fd434f803e0a3c10b92ca81e3082c0784343865e564a183d6c12ef50c1619e8f5c86070ce4b3c42c78dbe0b1a14bc7b11c750a46073967684c71c3c36240cf8b1e18a2017c217052200bc12e822904c644ca017c29704c6033c01782b126da277c49f820b2622272a14bc0cf043a02d4182821d13c6098c4e5829713be503c43788cf041a15b42bd864313aa152c28a830313b90c161318229042e0c1c1484303819e00bc91481970ee612acbd84291842e0a3c14882b3005e033c148822904564b0c131937b145e251c10b8a230f7a4d12148c0cf016a08ac114802f2586033c1488217045608a401792c3056228cc51186531456098c10696d10c4a272215ec0df1061098e131837504c6) (q (ReplayFast.packedGroup 6 0x37aca7b8eb884bb3d3c4a796ee824b0334328935081af083436686be80fb14f429f812524ea035c29d89d900fa367c64f825d0a8249b479d818d05020a1414b84f51dee098c75042978a7a14fc93a8eff1d4e098e1ac809d055a09d2092c53d0a82098c936812484c7097413197bb1d05098e13180d70a7614f44ec807d1b3e327c2a0926d1e760634142829709ea3bfc76181c105c638d214bcef71d7e07041718e2c84c714ec03e89d913ce1b046d4879701ae1e3c3b881eb052e098ca678371073d0a5e73b8e8284c714ec29e89d900fa367c0c6853b0a7a276403e8d9f01ae3cec61d81890f2e1e3c4f387711a7a0ce43db964305c6279427a8ebe81af276403e825d01ae167c14b82af06f2098c2bb86bd0c8d098e29d8a8904c60d3467d43798f2e07aca068f5f06e1098e2cf87a50f2e07c43c7879d06460c9c11889c32dde2504131434d8a76327c692837d056e51dc75a42af852e035c29d89d900fa2a2464f825d0f4a1e5c0f8878f03d61e744f38c3b0d7a1da44a083951d6a0db44e18d25064e59b214bc0d7096214f429f9275052e035c29e8541088a14ec4ec807d193e279c61d8769072a388c3e78ef6852f035c352853d0a7e49d42a084450a76276403e8d9f1b2a366c0f181eb03861da49458df1031a1c442748e331ad6101c17783e91dad063673084f51cd5035e29e8541088a14fc06b89e7024a49d40c68131039f12d42759496824b14ec29e89d900fa04946cf418d93b2097403e853b178e14f406b89e7193e36ac1cb8df10a7e366c93a818d096a525c2748da91a7a1b3414b418d823e14ec5e385411b2a14fc6cd818d1b5213cc19d86b7082217cc0028eec831b047c29f879d0a82236c2f884e9000a101c1f481c11de9049609289df094a063427a8f3d05ca3afa0c6cf6105ca3b0a092ce6109ea39aca6284a513bd035e29d89d900fa097406b8d3d065214ec3ce833911b636a206bc53b13b201f429e8d9f0f2e1e3c3b7818d01ae2f1c1b9853f1b3614c43ce812503a6071c0a08cfb039e0e7469e8d2507721cac433833f27b1073e4ec853b00fa14fc6cd8125028233ec3cb878f0ede035c5e3825d0c6e18c454481f10f3a0ab419f948b2a3a09141cf8323242e1602092c53b13b201f429e8d9f0f2e1e3c3b7818d06e6097469e812504120ac4598418d8312063461d839d1a4904961d5853b0a82365429883b910de52ec0ec82af19b1035e3cb878f0ede0dcc3a0853b0a7a276403e8d9f15162a1c2a08d95193e14fc6cd825d0a6204fc0e78c3b073a34f469283ab040a0cdc395818d01ae33641bc812502420d3415a852f249e22fc43080d103b10de629d853d1b3e063410283ab0a7e366c09f85411b2a14c49ee82af819a0abc59841cf8a7e276429d807d1b3604fc29e8d9f031227dc3ff407d8a7a276403e89d706f2073c405865681af0eb406b881726e5202e09f87bd066e57ecaeb8bfc8caf599c60c41cfa9822d2a03ec37913b214f403e81cf13de276429e833713fd073e03e837913b2073c27cd7a71a820cec5d141cf80fa0ca412e87970f1e1e7436081cf0ed501f64ec853d00fa278caeb89fe80fb1e5c3c781e303d601f43b784b1038501f603e825d13b214fc3ce853d06e60e74ab88d391a76350468886c111b60d04be08ce2839f1a1438c407d93b20de43da825d0a7a15040e784f91b3a27bc4ff86cd027e081c1c4829710e636946cb807d055a202a0e7c53f193631f45b0820d0f6a27c40e7969a89f3276429e84f92bae34ea27cc2ad13b21e5c3c789e109f22e8c9848b9727560e74a09877089f3081c1d889d90f6a150415889fb0d9a04fc5008d37162a035c32b84f927e1280609f86cd040e1ed492995f100fa2cba4fdc53f2bae34e24f0d5d71991202e66d851719ad0de6405837904ba27ec4ec89e10cae0ab460449fb93b2078c0f5853d13f604c40e18373140255c44ff4a018a82376c27581e303d604c40e18373255a0cfc29f839d2ae234e469b8d2919c634449a592d52c611576029855c9017202c4fd8ddb03c607ac09881c306e64ab4276833f2ae20dcc4ec853f0a7a34e469d89ff1a82338c1ce87b50d9a423c68849ff9a76145c6a149fb826227e671989f385de39a2405c37913b213b461f880b06723062405c37913b22ff4aeb8c1886f3276429e85191a760de42768da286f314f464e83392bad09764ec853d04ba0de40d289e1101627cc4eb85191b421944100853d09da368cae888cb118e22c444b95cd09d635a24f9c11f0a76327c1ca853b0a7a367c0c48da7193e34f4aa081ff2c81202e12e811f13b214ec4058c9f1b4e27cc69e49f783e21e3c29d879d06520cec1968da919f61b04192824d0e31202e1bc89d90a7a14641008da1193a574446988712a8234ea1bcc25d023e276429e880b13ee04c44fc89e306f227bc4ec8d9d027e14f44fd8d43066e575a4fdc2070a2e0e5c9e88d3a93f3191429d8c9f1a7a49ec6d5839103823c1a4fbc25d0962097440587970f1e07043b749f38a762f1c102853f1b3604fc3dd838927a127c609f94d293df3a3c5e2480b93b227846238c3d10162d2c2768c3f187a4cbc2758c269017276429d8c3b0f72279c4f087970f1e081c2a688cd11f6306440593130c3252424f6c4ed187d27ae103833b2d35279e4ec853b0a7a18746d58d9f0a3e) (ReplayFast.packedGroup 6 0x15c0ab800500fa394477682e505ee1504758407d80ae055c29d817704ba14fc2798411095e0d347a789db091601f4227833b0bae239443e83d704c639620bbc05702ae078c0bb837883c712b40f1834d1e9e38cc02b848b00fa113c177833b1cb20a5ca798e9e83c7001402b815703c60de477694c51d620b9472841e380ae055c29d853f00fa113c1a68e331e9e00142448ed5052e21dc40681e309e6104424585890baa21e445481f10f3a5bbc11883251ca251ac29882e31d621a94166928b06b23ba474b86230c5d078e37484e9000a122476a834d1e9e122ca738def28fa0aea02bc3e9095a00142ae8e69069a3d3c1f496ef0ac20b8c758811f0b1614f429f92751dc6041c298879d03e208c419286a5059a0d6474b83cb007a078c6f7821f00fa113c76a95c9297e21d443f8ed7246e20a402b93d7045e097c00a45618aba00143ce81f1069a0fa4b778231064a3d3c734858b043e122c03e844f1c6612cc25588851daa3b8c75883c52b9227f434e88751cfa3b6a2aec3e913e6542a1f4ce6907d20bbc1f48e6903c638cc17882e905ae38347678f0b02f224f21f4ce6903c600146f78eed07d238cc2ae82e51d6115760028eed02f20bdc2a0c93d1da50fa60028489023e0fa425a94c51d6112260028ee1095e27e21f4c00505b20b9c77642bbaa1a3b5a131c2f11e3d078e1a681e31c663d3c002807d089e12bc15d8ed50832247401d83d910fe098c2b042bb869a078c71984af1e9e122c03e844f05761bbc17897c31cb10aee1a681e31c6612bc2588f4f00fa113c78f8419123a00ec1ec887f1e56098e3f882ba84bb0d34002878f0f3a12c438c41e3869a00143c7879d023e0fa40f1826304ba128c38c4263823e0fa40f194c5000a098c75882e31ca1098e03e83e10822047c1f481e3298a01b41a68f4f089e12243f8887f05b2098a244c03700f622ac2ae425d823e12220f1c1e303e201b40028183069a01f422783791dc609742568f1687d3047c0f181f100da00140c1848307d20de2244c1e303e201b400281830a7614fc27943e9800a0d34b77823104b10de61a6800500fa1e3c29d853f0f3a1c64a2984f2869b01f41a6846504ae0d3425780050a820de43928e0886f30fa41a684af0a8212241bc87970e5638ca3cbc34d04ae54146ff472b800a057c77047259c7a057c7744541869a12b43c787970ed61504244c4890e923d522a0c34d00fa12bc0f181f1000a095c0c1853d08c20fa47438be887d30d342508f4286f30d34256878f0f2e18643b584af00fa0f841bc80050a7e14f42a084f51b7236146e083e91dae3cbc1798e2889130d342568f5a869b39a4244834d09620bc47ad434d800a0d3425a94c50e4a387c72082db1c391c960028ee1298a0bcc16c8ece869b3c543928e690e1a166c002807d089e165cae4887911521cac17782e31d6239bc3a087691dd218bc1a68e968e571c342cd800500fa113c70f82d71c3a39bc3a087691c7a18bc1a68e188c5f0a043174725800a14c629887251c3e0ba4711472585de0bd476945319ca238441758e5489130014770424f865a33a20c6c045026d00161248e69000a09547a74005800a12b42448005049e063403e844f0a7614fc38884f302ae060478a83d91c0912262448005031a14ec29f879d0a821c44279818105c614c43958df70d4a105c78684090046522c16745318b16093c245807d089e14fc2a084132b92106443a8dfb1bd648dc20486a5009a008c4c24489aa1600121a6d4cf08cd07d6a758d82831b0014388818c83d71624a81418d84aa1e8471981f51d1a08847a7807d07c210440028329089e14fc29e81eb0b3e0d3472c8e7b0b120f5c43d88c31c2a49d43528e6f0e82201c0c6852c869b001419482551d1a08840fa87a103d6167c7198f4f08220d342c5848b0d6601f4227853f0a7a0f5c43a887b10ee385417a88a31186203493a86a51cde3bfc2eb8741100e041c77b84f50a5a14a424481a92d350d3603e83e10e4907ae0f181eb038638cc7a7848b00fa0f8420886b30f2e1e3c3b88e5d2d8609f41a685310e4b0bd477845318f2e1e3c3b881e303d6070c245807d0822113c29d853f0a7a0f5ca3588771c2a0bd440692751dfe3c1c2ea862309d62d34a8381231dee13d4628434d8f2e1e3c3b8807d089e14ec29f85310a7a15046eb8e591caa39ec73a83c507ae1d3c1a6887518ae312c6228c5118b6316440f87b91d7a1b34328872529b11e8625880048e1f162c029870e8e5739641718eb883eb001403e83e103e21e740fa846725161a94193865789d60d1a0fac25500fa0f840fa8253085107d604f82551d1a3d3c002950b084213ac3d081f5299e0aa4245807d07c21044227853f0a7a1504b8b97cd1cba01341a382b3060203b411d8657105e21f414b46bf8bca160232bce591e3637dc74d8591050224a21d6d74d00225e3a1bcc53f0a82107cbc2434d8bf617f473094cf1c91001612a8e69000a0bec7ad4177a98a277a002cf4f1d1a39a403e844f0f2e1e3c7198379000a3c2c0e0950f0ed611941a68f1f29e6055c0bb83d91c19001673483791c661e5c3c780050ed6543c77e40059e9e01f423282e5000a53cc78a40059c66001475a81c102f60d321bcc2f71eb50d361cf80490f2e07acab394f906e20abe1559412852f162401f8bce84c7)))) (q (q (ReplayFast.packedGroup 6 0x282650482f120c90b6e16d82f32049385e1ac82cd0aee4a5270ac7b5257a5142708c4d50dce1a9e3d286a69c1b185c2c04e0b83c207bc0c14e098b3237aa702c5990c851be63d986f89ba31ed43d58dd09bff02cc056897a988f0dc439b8c469bf7166c3d286c49bef1664b9796ff0ece1d843e749ab809226aa6e6c15f20c5313e6e685250a2e313a39dc7370e76265a6fac3b30912336e2458cda9bbb1e4c6ee4ab9957220da6f7ca212aad30762928c1c9bd722fc3204ddfa5a21c6436d82469bbb185c5fe4ddba93e12d26ebc11313f5370639e90d29b7322fc39f44c3898613ca567c1bf159d36be2cf827d0c8136a63d380c09b4b18f431a8bfc9b4706640fb811306e136863d294009b3f15ec2b686409b3b0c441674d9b887620c26ccc6b71ab5365e2b2879c9b2711d448b4d83800a10326a9c79306ba0c9a69dc53d0f393496268840e8caf13a432b4d238c621f0431b87611a232ff42444d0b8f260d741914d01a15642241738ff899fb0d6444540dd851e085c0dc80b101b92b2e8548acb206d33ee3df879699df354c6af4ce79cee582a672c11d0065093e1278baa99bf181c66dc7370b0133669ce86e10b0125de4bb8d5a99af2c2c1998b1a999745dc171904a8987130c25a4a7f94fe358a662cf0100f52a966748aa51ab5326e5ca8381170531661038ad898a31ac408a849102a91a9e35384b49897007c4d04c478e7616021dbc3b70b7e49ba4f9c9f3066a338a622c627285d3106a1094cc987316fc2054c35986a41247bd841520a930d661a841908263dca61acf71082e4112604cfb7233e105c8cc4bfd8dc61b7c2c04be9833e1442497c04b125d2d3626292cc965f09ec2bb82d2959f3aac05e81550f4d18463088488959b1f1c2a84acb85c6458a564c7b30f6a361a385c7010e161222563d79d1efe10648364ac38c161602264c4c909e52b0624483710d3a1b9a55fc35f073d2aee1af80a529e92ae61af81f695670a3c10b83b70ece18d431e86a70b012ac60f381ed069e5b4c9374aaf8ec21d9c2444aad90e60d1c555c7050e2a1222554cce1065e34ca06ec3b712360372553c9870ee12a9619a8baa95430e6c5d84a9dab7a13ca54dccc506622df254cc2132fba13ca54bd1af2386104c8dc4a95a3d647447e784131fb5220685c8a9511023e8a54ac413082a3e9a548c6470e5a1602546c4c108112a2e4c18718946f05ac0ba81f6805b00b451b91aa951320c4ba48fc8950f1dbc3c985c912692a1626384288afb02742be827494ff33bc19a8bb094fb00ec5114a778462017434e8319117e1602518ca31235d29c6118805d03ee24943ce4a6d8f7e1db2535c4d3264929a60f38a6783be070a52fc7930f121c622e2c4c90b8a0c740aa84f10dcd28ee04e8a3b27b5296e504900094af027430a929928c21132527d6d9182d291e617838f1a6128fe10d81f6947702742a081bb00ca170251bd1bb08323efa425c20f109528d68c882fb205928ce2d68a2293fb27f48e34a31a38211448de4a2fa3723f0420a91ae945b260c29d4a2b80862c14a018a2992362242513c7630f49289602584650179288e2c4948687e7014c2d783f2944305b40be81f6943f0bcc85b4a1d8f4e02f250dc53d048d28664c581f6942f04440194a15820203ec0fb4a1383121c846734a1183ce07b408e4a0f8f7e283649a876a9327264c46b4273858609cc0194977865e33a20d8c1b114c625dc19a8a129417264c2854a0985de0bcc86e4a079a165254bd74a059a920cc46804a038fc60c942dc85f68e9f1d3c3a6920694031e6428849ffa4b211324fec2fb207927ee34e82ce91af184422647d98d223a122b1c9310cfa49d21d6c58d0bf60f2427a869111ae158c44687d9075927e64fc82ef05ae40924fcd03305c6457a4fbc19d033200ca053c0a7089527ce198833d19f91e3e3c7962893df077c9ad49e7876a051c0fb49e58ca65aba4f1d53506d52786108861c825f0edc0a4820f025e212c0c180851315037610a80dd03ed26f680f89bd1ff5277e20d85b093b7165cae449d9869e0aa24ebc29b2f792746032806103ed27160f3926b243a198423f49c3a8ba052c24f499f836a07da4c2cf0905ca3aca4b0d4af0682222a4a2c0a503ed25064a08c951916188464c4941ab4635b43138d8e888f112422386110a1d001600289c48b7f00142df4937800a267a496c00513a115ce00285728d5700143554917800a57d245fc0052fa5224600297e690f30014ae34775800a1dd2439c0051d8920de002962e902f0014bdb480b800a5e32403c0052a2d1f3e002946e825f001409747a7800a58fa353c0050d4d1e96002973e8f430014b8a479d800a45023cbc0052e9505c600281708f1f0014a8d472b800a54ca392c00525191aa6002923c8d3b0014354462f800a224230ec005284d17060028960822b001408a45b5800a25122b0c005272d1576002929c8a830014496453f800a245a29ec0050b8114ee00289368a63001441b448b800a4932086c0050219043e002810e891300143d341f7800a07da1f4c0050d4e55921bcc005036a55ba1a6c47d278d0aee00282270eba1d8c31a85c10b01098ea19861c84bf0cf42f3425d8d4a3aa20f8c5b5103d078eac388ba82ef00e4a1f9273007237d203ec02904f5015e00b93de800b3d240bb84b102ee) (q (ReplayFast.packedGroup 6 0x46228b0c1c119cd043e07d810ea06f46a485482fb05ca40dc6769162a2bb02748a9c29f2c65294e5298676a293449c8d08281214145068d182e5214144ee4b882bc91cb0c5c4f0423980720f3c02985af11c2239491b87ef04724e9c03c51398c4619da89bc11706dd28d651a9098a26b3cac168512d8ac65ef4a1d51218c1a1124284847703ed43be4b88478873343bc69a8399182d447eb4d8c80947f0c5451f510785c6459a87ec90f0ea93ea62bb8fa8a1ef35c46948393184d43ce8bf82e321b143be1c6838b186542e685c840ca1c745a4171903ca1a71ebca7250cb85ee5a324fec9fd215d0d861b083a0a11b5f2434549bd86220d6c0fb42e185c20bdc16e917885c34314170908c8fb71f6c4de50b3989e42ca85cd2870b7d42de3b1875d1a21429e3349660a12f3b3423e50958f565a4a843c3f90872160283ec47d259941560df81b903ed412e1da8f2b24b937763cd8ddca08b159496b4f2b82263caa820cfa10c8940fe4e5865b0b9140e69598466a06b1e7c3c88718a06340d485382e322c140be2cf88bf0eba1902816c58b272608ba815c67d126140a6b2f86a51d33045c0898e990599407e306844aa03b1efc38c4a0b9e921a944fc4611941654f2306c60d0c211e5e46b95250f2d40364b8977aa0170b8417b90909d970f3c2c58eca9fb314ec557802e9faf184c307870a9fa70ed436d88be9bd315946f44fb99f725ef27e2c52318653f0e3c0937e95171efc5454fbf8f7e1dba688c3b51a213ee6a1084589f5b328c5b08c7d04be327a358c79b0f2a1ac44b84a0ba43e535a24ac49514153ea62b486409f4f25c423f4fa38f261e542e44fa18b3e1d8c45f86429c432ff44bf463f8aee18fa627cc4f05ea0b748134c4fa2da0b8c81f4105820a388251dc543189d171603285c488d711ac51d4273845209ca15dc63d05753e7e1c7934297ef0e245fb4f9d984a301273ac4171ce9375e0f78dd681bb02ac06e49e98a4627a24cec669133924663d989189e171ab47854dd18f6637427c4c14b2669272e7c389ca8997019c2654f87856202ea7c1c0870106022c05d80329ed318dc31882b10176160229ec2310a7938861108e209ec308149e84f5f927e17227aec2f505ee40e27adccc1190d3d56be891a09e9f403c17190f69c1b0ac405d8e0c9e93296ca344f43ace61ebc6b14f3d8646581c4924f3b9742048c60b4f37a14239b48c94f359b3235724bfd60712fd2ef619b8bbc95532aa419596469dd746848c9845723392e4619e833317212a967758aa4849f093c797c33706562e2a5c1c32b066e2e0a249c5b90b7613cc32484cd092626ba795c11703ed3c663e287188fab1f54697414d8596053416649ad935a34ba4c3c02f130e3c62794c6c3127d3c862bb86131c5a1222706c93f1c193c7e3d792e29e3b3f8c8ea841923f93c6e63d8339192d31b664b8c7b066631b278cc7c10ee13c5eaf58b6d066e321a78ac2c70b013c367f1815f20bd3c0663d8f011dc138a63e0823100ba089c7144cd999b212221bdc37b16b9301660295f9191124261c68908986b570c165402d8ef230d417a802c9927324c2f38c7a9e170d7416649ff93fe1602784c0ab016200ca783c5990c8d386e27984a51c353c0e1ae88069deb3bd45ae4db9832e36e24f0c3a713c20e82780c38b17f53306601839319813bfe2f38cb89dfb1e543b84b5b96de14845b0437b96de0dec5ad4ef7827e4d5a77acb6f07262d126dcc1e910ca06546dc4c05871a0e2c6024ef193ce3ecc95f495792ae0e9a776c0b5074d3ba62c796e10c593b8e63d9313192514f602e853c9dc331ecab88c929db715bc92d4ed798de32b4af08ca69dab06e450a4ed38b7e360a525cc9918f62fec5258c909d9f117c78e4ec58ade4f1c2074ec3882e3e3a75fc19f0a1928060f48a008fdb00bc3f681c298270ddc1c78c129d7b5d6c2074eb9ad42572c13f95e49d6b26ac51b4eb38c6e18c4343868513062a2c3ae892c9d63141c1124ea986de06644fd836a9d4f0ed4492803303ee045c1934ea188420f3274fc2cf2a6d3a7695294110042103a74dc6e10b913a661d981f69d2f1b04b8e4e7b9cf60a1473d8281226d39ae7358f949d231e443d1868a9c9b393483c4e8f8b5e567471b4e579cae0a0414290ee9cd739ac7d44e599cb20a0414291329d1b448484c8281231d3a1e3c592ea9d0b0104be54e8387224c2a73ac58b1ce939f673e8f8105063e1a73ec281050a3e7a73dd6fb210d39e625684289ceb00e4ab44e6b84fe3f12734c5972b3d39868a9827f2389397617d90629cb3420c14190ae85730ae445d4e57a0e20a0c8394e558b1e1d24b714e51a25a09fc8c74e4da1e609fc884406b80d6067a724d0a10502449a722d13f217a0a048ec4e419f4a0a047c74e3d9f420a047c44e3b8c26122271aca5f2e8e1e82719d1cd20820b9c8b74d219a42362c45e8d349ad721fc1ee4c159ad635c461385251ad64adc694438387063052716c5b90dcd0e0e1c7839b0706345a714c2451c4533d667a8bbd17060ccc5d04c2587120e541cb8c249c4718c431b89351a2134663b086070c8d1f566c48cf10faa30b2667cd69199e35ac69493091a3133d672b8331067a33d270fc23100ba091cbec8a1a9c3b2e8c6a094631a71386669485e71ad527ce9898bae915b27cc4564a5b94b6) (ReplayFast.packedGroup 6 0x1202790c4011d35394e93782a8930b26147294c139826598a75dc2f505ee4132759c53d0cd53a662d78eba9d1b24d43b74e4ba15a459c17291b69c674fa46768e0d8d5a50921b3c1f706ce44d2705c925064d37ee33d83c29baf14142ca858b23bd31d6b0f9462982b3054b584c47832e143260ad2f70ced304e8059664980b1e4c3cd879f19b1029e30480a6949f3a6416749ff8b7e16024fec9fd2196437417c9000930f43dc60a497782624aa24a2c967255124de666833b16e5184e0dd8a1c89930b541748e4a80fb184c1b2807d102d018e03184ed09911db660996bb18311bc66c483391a5d1a269898a4e8bab014c2d785d480c7018c12c45e18f6a556c3da86f0888324d43b643bd92ee0cac19c8d0887072ff499940638992139c031430381422512031c383056202fc2648131056202ec26486830d12018c2f98183255e5c2470581491bae0c0c2f585e1188e484c1d086a71c2224da181c6890d060c0a1c1c06309920ac405d8eb3099217cc03183830d0a0ef41588440877b060c95797091c160524638922f232646647db84151e010e0e2648063056202ec75984c90d061a140318689056202ec1de844103064abcb848dd70bd617841c18c47073d11068bb93da870717842f586890d060ac405d83a903064abcb848dd720f60e0a1dec0630d121a0c26482b129264ac40c1970902920c0e79082ad2a25018e26482b1041e02fc34485e10d0617ac15880bb0992083c031839f1bea1b1c2f985cb077a0c0c1d38733055a07840ed868524fe311c34e85811c1a17e42208439089e1d0434282b10cda035405c840b006a565cabe88f1019e3f2a1dec2b10992083c05f84c9041e018c1d3839f0e6617ac2f086830d0a17cc1568689056202ec93f81e103b6311c34e8e0d0b0210e422085f9089e05d43a080b9130e00d463a84c902ae19b41de8f2f12d30bbc83183d98502405a1dec3bd1d1a0f64067910080c7132410782b1017e0ac405d86830d12076c2f585e11f6a41ec264820f0be625a44ff8c0518f23c6c6388063145d27fe15880bb0d061a240ed85eb0bc23ed483d84c902ea083c0f08de5100e0e0a4b4c6890d0a27fa1c1c6851bf61dcc1c189691c6541ee2b0920e9bf71a24342868313fe37ea031d5bd2666018c5fe4fb5855a1324107868505625ef423380be9e5f436c06790bc980b30148c44eb38262251c0c14e8982d639ae3d393da9c7b04444034aa1954239ac5a44aa1871e2a82553c35b063d17c626291f48993096434285f1099127fe15880bb154d264e63e833d1945132675985e10bd613243e4855103c207740ed8467013e133c271937b089e172c15880bb0cda035483d80b9081a00d434182ad2e861a9cbde899313fe48f439285f9087a0c7c3639275096a39bc3a08e892cfa3c5c5de9597019e38f403a8f2f06722f7c8e78bd49e5f2e9c8e78ba49d133cbc18191a1213a3a244788fb4860731ec5fd8303192d3cbe74680cf23413ace2648eaf85622a569bd80be91034c4c7974779952a220414087789c9f3acc360903499c30e0c63c4b838dae4852196cb8317420cb467046598cb21aa2625ce4f05ba3aba32cc2b10176196432d8c4aa34f02fc567c0bd00422b3a264c4c904b132ee64485e719751d368d391a90e9a469273ec7b1267539ae1c88b548e7f0d9439f44039cfa39aa0a8c151080513262f884c89d0b134c35393e6977b3a1419c8bbc9c771ebc53f4c0b96d22db45a28de716cd033e06783de8807039c20148339066535a035c1e503ce01aa5a3d4931c764a5219acb4718162d2419a8c229d0b59fc6994d2195ee179c57e4a9d8e923482264d1f7153a2e3c2644987ab324a7cb1b802101aa415427b83a88993132412c48e3a33e43fc74290a089931a1477591f70d061a2434282ad0bd6178447182b12d02132433691271f6e42848d085fd050223c2264c4f3056202eca499485013a5ef46fa84c9098a2ae423c963b2b55238e2f085eb0d0a1a2434192851ca2261c8c48c0511c631e2942c5e10bd60ab434286890d0647dc15880bb290a5ef46fa8f5509e6131493f9281a89a386293fd7bd08cd49f6142946a8147028c0fb5277944e1d742df8f68a32f49dc8cb8baaa4ef0cec19b8d5aa4cb1ccc1cf52638b9237d28fbc5f304b1465e19c8beca13704b40da80050065288e24b952c8ad70f6c2b58a2291c70ac405d8df50f265092067c8e3019d41ee0ef81dd22ee1502746d09b232d3946728907b1d190e168fb8bb1070a2e4a2ead2a30ba93eee35e86c30b013dbe7dd82fb1edd497e034897e80c71034bc28063087220c292cd499045d3d567aa9192a133461ca3590988e7f184c39f449bae92126a92acf2b059d49467369186a28345048af524da8ea5152925c22900920274a49891b0a8148f62c08e2d0c1948be2dd8d829a3f347c69988bd1b1109c613882a8876f4b341db875aa45b1cac2c0522b838202fa912cbfd0649126eade84070936170c19252179ea257fc15452118cd2484290ac6d90819484607482a8a41f4e3c2c051f787220ddc5cf51f5891216fc37351eb97fa0c8283dc283050a41ea8e8cbc90c462f328dec62317e9394672890a8a3772eec3118bbea373569469f51ab9e560b4a8bcc09d018145de04f8466a2df10ac22d4747ae4a1d1c96c516d90da23ec89c516385ee))) (q (ReplayFast.packedGroup 6 0x1d8c1a383b50d7a4bdc1db82b2826b138c275812d068e37e412a8429026a4d343b387610b7e0acc12480bb09a249bc1ff840f002e008401186af00ae2b0c0de898e8d5f1abc25a43ff856637e41ff97208d5f04b46fc825508521d9c3b085bf0492103c010814f15661e6c30283270d5e158c31e844895670954214812d1bf21d9c3b085bf081e008c01082b30492394c3538ab31576127c7a292fa826b04b432296ff0176134427592cb0f96195c1d083a7026a160c2cc842904920acc1478b5924224b0405783592646566a5acc195076a0c042278411081e013400281bd147e08d4417887d07ae485485e4a3fa23241d417d901085c30b8472546419bb21b9c7d043ff8cd248441ce8aaf157628fa09ac12d1b5e538c32096f9025a4b2c1a392932a6d04b609686370c621a0405d8657076a42dc5ac8d2317fa15c4354900a825b13a434386810be6195c1da80bb1aa618cc31c8bfd09a210a41248ebd07fe15c434e86a7064e04d4096814f1b36103a1ffcebd049217cc6a9865701761a1c34083b51b4210a426889cb07fe4a140579322a50b18cc31c8bfd250a0c9c0ee81ed015e02dc7534ebd9aa6195c3438681076a368427584d1074e4c4497c84b49aa713a46f885f308521a04156824909a2195c6a980bb017e277475e93229aa737c474e86870d02354a942c4b5076a0c4c2b192750a0e24b26a9ce0128024a141d0934f096a49d424f89e30296354a942ce01280227f2585cb0b26922ce262cc20b18b1388e05d80331c4602e24fdd28513f5184e05f80490c2527fe45f89fea6b345cc85e935785c6411a561c1b7026d0ede405859f12be5de42c08ac3091211f437283b6a6ab5df42075353813203aa984d30909694b961cd92e48be3181c2f888be90171b8c40553519262514a9a7cdc10626492290dd4f1169145f64fc917d20012e1e5c38ba4a2fb0b648484f2f8a6614dc29c8db299cb417c86b82e322f9315e3c58f2e81e303340784c4d931633924f4cd510a3634f2131c9e904c630ec62b851b189945aea4f82450d5d28461548a1113b142c6858916b05ae462a51ad21b146a0bb417490e49f0f312c666916507661a72711c98b023936ae50f94db22c92d661da8e228f1f1e3c4ee43ad88aa0eb2502cb5914090de60f48378824b1eb40924c4ba832287a4f4c9e91b5513262648c4a9e071e2478149999f0e266268bcd1718f13c863328f209ba3150c6e8499d8f625cda138c0e104e1183e074899c854f183c1534a178456285a561c22915852b1605d82b115892ade05d82b1156d0c2618480ba954702ec1588aa2932302ec15889909c231e2c7084c5183da3142249c57509252b061d98ac09533083c54c4a8988222a22515c0bb145540d62dd96ce9c6b40d471a4e238f82388a3f6c2110fd9284e28f8a1294e3089c5384a77845629da1bcc1db06f11d4e1c687529e071e547814e5588ae39529a6c4eb25954d2e326864f103d4d168a9807c8d7f166435f50098cd2366e99f8d9a999b402450f4b59867a2d6254dca9b19994cfe1fd9286a677580cb04530198ba179c6324e5384a60acc7298428a5974c049659310981f0e545fb837d181d4cd6ab1933383da508a965d2cb26014c3e12492110565263e1a38925131e07da965d2cb015e458c1a381bb076a06d402480bb261d4cc68a984889a2f0e241be83971a2d4c8e09a812d00654c466f2960aa61f24940fb930b931e0aca89bc2cf226e0b32984c1c30322065c24f5301a596514c26892f98fb6118c2b14c7798ee0e541c58c8298ef30041c48c1e98433084642476d8eda31da97bc25508514bae23e82b2a5c74a8c83e8258a5bb147460052d796ba179c5b44c6b98d6179c63742d39d5602fc9d582d280fb01f42445097a12e484296ac17b22c54b4616782cd022e4a6a967c23d05650a9e15393ac814f0a9415940a3814e028cbd252cb93fa12bc4fe80492ab2191402484d1017a580c755975b05663fe44ec51c993b20aca821c33f2e11402667691649ff708f4ade4ff984960934ae74a35a1620bc48e44a1f946a410c7fc8a1f1ff53fe617682eb201128d651a8f5d9eba42ac17c8ff8980b1e2c6025163a2c65f9417682f1215d458ebf2916321414b060418243029e0a4295ec20b2be5486e90d918a99bf337c1b7504385de0ba41789042a56b0934ade52ad848a0c92951c429295e096294fcf2b059536aeb228daaa53b1e0499e41f383e61e8c418529787f2199423c5293876a0c4c45f528f906211ec332840ca51b25c441845598d9a04fc2ac84bc9297252c418528b837a06dc2ae50c1889e1f726ebc01b2b7514166eb8505218a161c860528986260d742445287937611fa81dd03b05f646da942c3b3059549fe8d787dd215d366e01989bb1b3545d682482e322e90f361e68fd8a47b411c83084191eed01ae035850ea42b411c17d91daa13725cc7534dcb8376426a6d5cdab0a3a372a907c75d0ec61f3a533c47f138a299a871d0e305ea0b7481251f78f024bb28e7c931096941f683e8428938715c493a89c2a2ef00ec01f8f6aa2cf3b1c71b510183ca0d6c19350f785be400284ed0471cda400246ec65311b937466e887af0f723752759ceb3091126ee07189baa0f7018423f504da40a476c20c8fe8a01727f4a6d8c129f6b11fc07197a49e5f1e342e444818f16) (q (ReplayFast.packedGroup 6 0x12d4260856286ff2fdc607837e8e7f1a7439f8488999f0f1c02a95d898e708841d64c6d84460eb211dc5af0475316e3b386448eff4a7c67686ad0aee1dfa608c5bf08192cbeaf1945d081d1be695d86f88def174437b4ab5aa2615f42bb8a4e94e70ac4bcb82ab2a25273e4e7918521d60b8c8374a6f844e01a4019412ba256429414091a481b7036c09549c3a1c20a048ab49b5a2aa0a0486e494fa35e470c7e09105129e46224bdc02f19bd258e69893131b0d252e6c593131a692276118805d2e124abc3ce46898462017445f87670ec22abc1518eb2842b0854616464198da324a10ad313182d05160528f2b06c62cba099c0a506c64e4489a40dd980a133206ccf2b18e5022604484ed09d6036405580b102620ac406e941b12f5037606c80dd02620ea407d8873032e064427680b509aa0ac419f81330972127c25a8641278504ce06c813101f603741d4816f20aa1fb410a833f11224a7c155804d10e6065c275825509ce02d40768133028a3724b618ce526b2115c70789c2828b333c645413381b204c406e82151369036607f80d88257586c75340d9828a0ed410a889d028e0cfc55a8133025603643d3896312e600141638243257e536c1b184b11de25474240879b09d6126c02680dd02ae36a4227894b23c610e41c185831f3a03b4899927f08061a2485682812369051607f8144947309fc1429142946f26bc5fd838b18f5060e88390ac828b05140c184b125a926d6b5095cb13fa0bd416e819d2049060e06e84ed09d605140178215030637fc4f7962907520ac415589b524aa25424d7c389072a305a0c1c21501ba051426a84eb09ce05bc0c183a9055628544d78f9d146e37224d7c329135e28de0ce89fc935f26bc6088dc8935f4b0ca0997bd08ce4d648718b591c32115c86d418387521e9c12a80fb05562854b5095cb1f3a060c94f90e283073f2439981991982597c1b59547278e33720a2c0ff09d605120b5d2b719dd051607d8145073e0ecc0958133030603740ab82b109da28dc75a816b0962506c04d9639157e113c4b1804d01f60e7c1d982b101da29bc6fb89af0bee160c51c91931c8a31c251cc689147129be1558259295e3f245549140828b03fc0c1821513de4b14957814509d613b41cf83b305620aac4da925512ae544c2b797970f3a09620c1c17b030528e67f48f8f05ca3eba0c1c18101ba060c1d4816f1429060e15884ed03d2060c06e84eb1bee13540ab80ed074e0e7cb1c87690332068425a8505093e12e42278d96935300ec713418381f603fc0c1809d013603744ab8cf910e51a2601d8bcf24e601da0c1c17b09aa0e7c1d984e7068a03740ab84eb02de21cc1cf81a1157e0dcc12a824905561a240c18575004a10347e48a7314de26a4aca8a388d130ac400b80b30d120c1c9478edb08191a262048fc918b61a244ae4183ad860e7c0cc81a12c7203b401980c101b6113c23384070306365e563979d2b423dfa203d093080d355e4a091c498e74954b0989fa98b731c462d495193f22542627cc4f200a42ca1bfcc7306fe2fe2635d32505524844b29419d83d2079c635418383d20e7c1d3875f0332067435e86c30eca00cc4b88182998312d4922959a99631e4c3c4902e98d73cacb2f4c5b9e0231ac9808d570bce31fcaf08c80830747d406d40dd830602ac05a80b10262037410a84eb106a03fc79c41838112060a4f3c4d52951060e275804b042a03740c1814703de079415589e7123602b4a9888351b2e09624f3c2290456255c01743a3a8c20e8a0c1c4af030526d62b885690bee381a3ead32504b11a2655486890fa904766608391071e316a06eccb10262085405a80dd045626d427588350ad203ec448811d038607a489a411d8372279c16640dd996202d409884ad09d605bc2509497106a159c2b4856d0fb602c410a81b901ba0474a8980d920aa279c3c887990ed63a7a6c9cd9321ce16348744d938b16161c2c290ea996305ec6c94c9fac523afa39cccb125ba327a285d461253209ec39c850a9b2705bc256833f1b2627f26e4d03d215e0b8c8b44d93873e0ecc50a96392b352c6690290d905f641823eaccf10faa35ec6c381411631355e76b93009aa719146ec8e8c99bb15bc20349a38ca6268a668d0d924060a048a84c59874e0e7c399971c983b438c84890f7215d2d668e0905f05ea435a590cc8b1922146c64c4b199642356c6e48c5519ba36f4a59818916312c86b2d85d11b0230b46688d2f1ae60624b0a8b1983fe59ba584d659184513ee40088b1265a13eca314387870e31624c7c387131e080c58d4ac38d9e2c222f9cdf51c79177e2ef84eb2ace17cc09682530852195c74885df09d602ec609811106220124b0581bb0f4e372a4e1cfb105ba3e522efc12d0176270c3e0876b0bbe17a24e1c4d1025a02ec2f9825304920ab47438e910cae10a44e18ac3074e0e8488080b7015e12d423381bf124a18bc0028d929587134415684b515761f6a4e1ce910bd23a1c56183a70742440425a89c326525ef44f183111631270e4e192752a6e0c9cbde81ed029e4d5258cc9dd037e364c82a4ac39d0e12d455d832722b202fa55dd275225a24c2559d24906265e2a4c7c38718b22eaa357c7af0a990ffe58c8b1b0a2e2c821dbcc1d1aad04d61409130825b094c27484eb017604b409a8daf0eba) (ReplayFast.packedGroup 6 0x144405580b12136312a288c0891cee127c67384b482d714444d58a1e822b17d412a8115076a02245c78edc822b09340b58599056257fc0458e05117e12e42bd8d5324ae107c26884231c5a59446ff84b501f6040408a83e91e1219f41cf416b87c218d40b580b508c6107c2bf86750e5a1afa33ad65d0b320224158876f0e56160483782ab2db61a9a198c08905622a9450383350f724bf45c48d051aaa0cc45f3457f83d21e649c08cf912ae1dba0b5c02f0ec209340b58463016a085c147802f0afe15d411482b1083e13442748e2d2cba59ac4328ac1073d05ae27185cb0c320224158912d005e0dcc89881e5016a118c97d84e92c96269433a8ab7128605aa4d2c02f06e6298c5288a551bce2692898c22b04aa0c7a896c6350b3225d4912808b22570ed43bf4e2d89a213a4716473785621cda883c08b0efd440608394b88ac300bc4fb8560a1ef27dc94d43b7876e5ba2874c58112be09c2750c7951d4142563d3809d062238ca7dacd351a5a425460b44459f6a1112548c607152142ce29292e4a14b00a400c826d13b11d5e3ab93249c8f166c72350938b3e5be4b04870b1b5d3a260d29544883b017c20e808e82eb05d4744507b821e4c4280ec6db203941be0e0810f2acd3a260448e8886f3015c02c801706f206ec2ae41738bfa17ec8a64169aace07040b981691cd52df698a8808926f24dc19c833716f940ee3e0868a888300bc3df85e30bda1102817c0f50a8a263a094c1292a45299e53392609d773aec1ad45558aaa46b2802c59124b13f6675582d09f8f1cccad94fa19a522c8c6b3968f1add3b4e2628ed2947309041544555a17628e42aa827f050a11448a5423f847e0aca7a2c973068d300e15982a104b130063b5848d0e5e2ffe396899697f75bdc1a3448d94be1daa237c79b0f46580c7d08eb4885f323463d8af910c63252068c107006e16b437688a32696207c71f848d085e03442374bf9a8461b9a5a2c1a11b824ebc0fb438b87160e240b24a278f221e643b746d584aa1b524e9c7c10b361d74318867f144e48b236bd24528c24fd2365c24b212d05960b28b4509ce1b2c60046d5849a018a365c6cb1e8a300a365c6cb17f113fe3d7940513a50d4646681d3260505965fc81651e7230020ecc2050d9a0cf4782418f8e321a2c36a86d7139505962718bfb02ca13946014165899e2ffca508bf882130cf43d986cd0ca6032c10183b1027e14dcb2a940910d621bc43388011162076446c81652896025427f810906a201bc038818e9bf70cf46fd4fb1840601d43db833d2e56517a7a2cf4509ca3002423c0cd2486211c3f94f458a863d142768b449e8b3d146004f618a8a1fd446695e69e8b2fe479cc3370bcd3c0630497e29dff581c19086a50b013bf69fd93309de334f419b8bc69db7022450f9165016a53e233ac02f06e619d410b4ed7a14a1f748ca4ec5867a322275fd1d923a611548ea4ebd88ae47b275ac78d1df91f56a3c87d4814711e423f81ed01453ace24483130d553a9e9d688309d3f131c6e44247a95e41ec1234e9b80b203aa746c4c11d35389e619851b184d35868dc86271ac1355e08889fa98573f1c8db841923951dfe7138e8d06820364158877f1bfe12e46768c128eff095406c8c2b036a02ac10882ab1aae3a341a080fb0efe304a6abcc2b03820362615ce8d185613a462c877305623e74b508d569c4b01e49508e249d1b31e4713c0b501b2043e044810e985712bc06c451b8a4e146c6154c799c4e00bc06c80490112339c4d580ab011231e450a4e53895e10a2713c0d91bff02248b04cc19f5e45fc20c917281b3095406c4c79924a0d1a55dc7832b4d2ad62ce83e492f30b44498801b2e8212d239bc6430c1244ea2add67b1ec1064655d84b481b3022406c855b04921cdc4bc83470f7e4b1c55a97b10322580c7424ab5816a0ac43b984812c0637642d08fd892f300bc07d80ab016202d410882b1124a285430e81910ee6120425c962a8e6f03ec06c855b04220e7476a8e2706824a7cacd455b81b2092415589790ab60d0410880fb0e6e1f6a4f0d6a11d7231e239bd29f149e065439b8ab506dd156e01780fb016a02ac058821101120d1c4928a150c3a262cb28855b239e0844af183270dbe4c222adc55b1bfe44d22adc0892bc60c9c3c592f50ab525e606c89e10682330407d80b50422566c527856912f1278607d89e11c4f02241a38d638622566a4bcc4e91069036606c89fc86b740ec85640d99c0e0ac46b183410f7e0e7c39982ab01f60404acd835b1e56293c06c89fb1c4e02b40598979000a597423193369c4f1efc15884b90ed5358e703808904920aac07d8101073e0d1c39989bd2bc6358c3b3941326c658346e0879b07d20d1caf1839f09e6514c25a804b1c4d358e04483472bc60e7c399936309e6358c1f092b908ce5ef4b064d63abc60e7c39996291c4e006402584291ac64ae4b064e27ab02389a725c09d278d389e060809d2e75381e1d389fc9ac73b14a89411d823a358c1cd8c229bff106c2b488348c5f068c3174df59fd2481420b91e89387270c9054dc980ce05526b0c6251ac136b61888dac9b63578c0a98dad826607da6cbceff190d33bea1a8db10c4636b2622c0890562311404482b123a1337e6338c87194632f4601943526c9337610f85ad0759303e291873897ef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d615880dd0c7602fc3e0817503461da41ce89792b35068e0d182b10f8218ec05f8175292e03744ee8eab0c6e18c434280bb038648740ca898b032e010c15682e1079a1acc85b875d24ee205c50d8cd904b20ca47e48fa126b2339422890e3219d0f360e181950176160425a93091d1a45ac3ed42e18d823a120d1d4970562037431d80bf1d561f040df81a30d824b1c74241a3856218ec05f820f037e02ec31886370f8205d42c0949701ba4db434284f30dc23364354875d096a2a64543916b2b35030e0b28739181e030a0bad49701ba1a9a0a8c88b14ee56f20a7c59f00d2171c20684c5081652c41138709117e160435086a5273a19a44b04137a64a4844b878c6a81bb064c02480dd1bca05d409b40dd8962129405d8193009206d40e081bb026215540578dcb264627440d1814f0ee6580c24086350c7618f40a880dd09e623145ff83cc829f068c0c981bb036a02ec2aa80af264627440248dcb03824ea42da8131096212bc252814f00c6177c17084670afe1f1438b924705221a2a170c4b1095e053c0c981bb036a02ec2aa80af264627440e093a90b6a018c2ef81a30092372c09884a50c6618e406e84f30e2e0b8206ec64901b90b8625786390962018c05d8705063a15c434087c50dd23f24282866d089e02ec2f9926305c20f5c43b8d17101a17648e1431d8c723d7c4e5414f8346064c0dd80bb0aaa02bc0248dcb03824ea409884b1029e3ea40a8831d1826458c1a08cec863b12c470d82cf1825054627492ca829f064c0dd81b501761554057932313a201246e581c1275216d425884af094a119c0a88429029e295c8e482918f2a54b4a92414f832606ec0da80bb015e4c8c4e885b5038201241488d9b2012053cb028e330bde1ac20a8c555095e119c0c981bb036a02ec057932313a201246e581c1275216d422784b1094a054418e9421250e1324bde87950a8250940a78c350d6217b42d2431d863a5184afb900a863b549446b877515563f24b81894e82a3155425784670346064c0dd81b5017602bc99189d10092372c0e093a90b6a04c425884a509e6386c0a8864914ae133418e86dd2015068e0c981bb036a02ec2aa80af264627440248dcb03824ea42da84af094a139427192f126da4dec3c4878d2a5a4a1c2889797034654a2288c51104b115562aa867526da4dec32246758aaa01240c99559038212c433a93ab0cfe12e4805467f8962580c9d587c11c7a304a33ac555009255640e084b11c0219d418e900a8ceb19d40c98613009202f42aa86451be2566409881bb038212c470d86db0f8a3f4c783867f1e31155602480bd026219d4aab81930c2655640dd81c1096212bc2aa8c131c66425418b80628aab12c40e080492ab2064c309855502a638cc60945558962070402480bd013e064c30981ed2ab206ec09884af0d1213942a885550f1a53ea344c4b10382458c33a813109e627740dd8193036a184c0f6834110f119d60dd8193026213a402480bd013e55640e084b1095e19d42aa867fa12a304a33ac1c1096212bc09691628c5f28ecb7345558ee618bc78b855509f118be7aa84991ca232922bfce1b068d144609880bb26163d12264c0bb0326077c0f6809901ce4c8c7354385829e0c7a1bdc38506f5087643a887f10ee48dc3f8821c892f14843ee4193895e33e428884b1095e33e43cc87910ede15fa0c8c05d0462064412a8257095e018a0c8c3b3076a4fa40c9805d0462096415884b1032205e426441938562064c24b457f8766345c4c241938f220ac4258879902f6559c3b7825329260ac41d984af025a27840c98ef889930ed42888b8f09923b42288d49303d207044ab45098dd20f3a24cc74d2322462c3a4918e892f3a446fc4009801238da24ad22926da354215fc727057e4f521c1c24507050fa62cf89d3241d068e2cc96ff034617da198c7a30f1a1e6c33f8e08863b06547198368854f11e4153847a838b0a6c12c41a38e261c0c70441918f3e236c6fc416b83ca07a455c4115822a022c8958656822b06441f082b102d612e42d086430af61cdc1f19581022a022c27484d1056212e46ec82590ece0ac4118868900ba1b9c18e8a14832306440b5808b0efe523c1d4419189a204540b5876703220ecc0e282270ec2022c04482b101f60404837951105564a8c25a8da3168a0fa424f92750f3612e44ba832283230454045825909a2045404584290462017411382b102d6064425c8dd92e4e13a43b3876100d24b340d1974f044a11cc25a8aaf23ea142424b83191e12255a0d1d2cd01be11f41cf8101015602c40dc8a70832305ac3b38761022a022c31a863d015a02cc231842909a20644113853d20fa3c54a574191822a022c21484d1016a118c05980ad0c7a18d4274816b0ece138c3b083732d5a38840c880ed00ba3c4450083311dce5eb46f641918b7e040407d80b5016602b42c08e21092a0644a2984990c5d05ae0b58a27022a580c0d184d1005e1444bbd82bd2eb6287c0248dcb23c5144604592cd1ca6287a0d1c16b022a07120c8c0fb020204340458e530112372450a87a7034612947b2416b944e441a08ac11502d602cc04587670f221dfc76d416b883e04543c587890f221efc3b3808b18f21344211859905623d4492b84b91bb2093407d8101055605ac288897b258626ac0c84511805e) (ReplayFast.packedGroup 6 0x199e3338a3882b7056c0af87de8dbb03bca5297ee8327064c36e46bf83261afa358c1930d611e460c987909883064c8d54c39832637ba1f4c19307d130d60c9928a9827064c837430383260c0a608c1931da5303e0c98efc81b3064c06c410f8326043a051c19301452ffe0c98eb297cf064c6084b89832636b24dec19313792e1e0c98db0828b064c0a24133832604ca39fc1930e7d2e160c9929e968b064c94449ff832627fa2f8c1930be12c3e0c98d229617064c8d34b0383264d1203ec19300f928760c98a1c8c0b064c3024b01832647d257bc19322692b3e0c9922e9587064c80f4ac183263caa55dc1931bd52ae60c98cb0956f064c7eb4aaf83264152306c1930c192ab60c990409557064c5574aa783262ae2550c1931da92a660c98d828d4f064c353464983261922543c1931b41298e0c98da89443064c5104a55832637da528c193155928ee0c98c38945b064c69d470b83261c2a513c1931555212e0c9884a9437064c51649d1832627423c7c1930f1d28560c98a148577064c15d4005832600122dfc1930b7d24b60c9892c8ae7064c2b946ab83261aaa48bc193122d22fe0c988be8eeb064c3ba4873832621ca41bc193106d201e0c988068f9f064c3e747a783261e9a3d2c1930f491e860c987a08f3b064c3ce4a1983265702502c1932a2905c60c981708e57064c395472583261c9234ec1930d3915760c9855c8a7f064c29f453b832614ea298c1930a6104360c9810c8913064c24441f7832607da44dc1891135280606681f293c3106c23349d396da17445b549a584064daa4cfd2d12585266604482b2931f1e4c66d4985ad6a174455d49798b163a62195c32b1709259e19b97a292c3064c1078a18929f3d24a468950925f006c1618f3c91bb064c84948dba10e4a32383c1a505811bf615780be803f064c2cc87070dfa178c45f801f1bd5204e2088812918b3afc75e91f108a247fa153d4212f7a0a9a449c4612ec5222e1408e6c90f30a04751415182a252ba3bfc1930efd0b5617482d505d63fda432c1e5154d20c610192ef27f9205e4b789a090070ec446e40098b5e00220c9c803095a064a401cf571cca0bec0c984af1c5d1e8e9e594fe8f3f28145c38bd483ff07fcb45921a8f3302040428032875316249e9419383260ea23c8c59f127e15ca3a6c7bb2c290a0e141828504fe406a141d00705063fd209ac1352d09112e2bb844a8e7345fc20c8fae8e6f1064be54727882e01547124717a5325ef4bc58c4083e30f1c0f843f380a600ec20c83f30c4a557a09ac717050a04d238bd07f050642b2373ce6121b50f6683183d920011b862009001006e3e3a36ec0ab036a249450a46d58ca60a6235fc3411e162aaa358c581126a22fc3b846ada3de11548fe46a9889e311404482b128611a2601790f6805700ac874416b83ce05aa1bcc19306f105a60c9816888a7163c22946138b1259d22f9c1930c25009601285f286cf1e641b345c18112492a20ec1930b81011e023841c8253050c094467f84ae1b520cec1db03390e1e4c78543070d198e3cc8f0284e3198c1384675809202e4335c1bb0326267a332c19320f5083610685432c96022495e464989da38420f7c1ef18a118163cd91208ad716142b543b387663aa22f9c017267d0d9e35683668bd72a8477a45df8cba17ac34545d9816e26ea2dac37d26710d461a8942c83ff07ec0fe81ff15b1165e86c8ec3218d15fe08a84f28aeb30144c184f28a83181433545278b423b3a23cc9b5240d10162288296880300e401e8f76879b0f343da87b71a5d0f366c487bd1a6507ce105935f205d064601a80b8825704ac86c8589217904ae2c5859723ad03be07784ed252e199415e8479080a20c412993f31bae15942b785c703da15d49128571079903be129847d0a4e150403686651062038c0f680c508f2100420285bb0b8e0f9c15e92970aea15c42b78565244a301c0f98b052806010c01989670336119c53484ad09420dcc159908d20761ea40778b0f02560eec435886f1162243c4678b0b25922c3c2d38571206e16d42bf8b0103222b0cac745b5a24a43b48948c73225d15fe1118281213e428c1d690aa81df03bc2a283bc81df03bc2a28c831e6a0ffe81b90ab050244ba095caf707fe04aa2a2d4750a8907ce332847d057a0acc2b285710aea199423c81f3252e0af420285c3080220c40718c070c7624b43438b052806259c534899921720d74362959a8abf0bec8ef45558ae215949e286c48a83199441881df2706199415e92ea8a7b139c58245278cca15bcbde8ea68a23010c07f97648a0b10549eb84cd9d8e23f2264c64509723aac74a80be876b13d422a855e85c352f4449424780865d8a0f4c2d7230107860f085270a4230b20f0cfc51b1506466448c6910062c0a0bac53d048d017634281750f3e1e8c02e819104620ea4a4b81e1083617220f0c17503220ac431d80bf03d207840e183a90f461f041da8eab13f61da43cc879f2daa3da20bac681056218ec05f86370f821a1405d80dd02ea13ac26882e1125e106c256804b0136133454381c304921322266c2b10c7602fc05d8d23159d13260df8a1e85c305d426882b101ba18ec05f89dd1d5618dc31887c101761a9c096858105c2127c25a90b7079b0b3c4a842e18f820ac405d87312dca14f40d1c99500c5)) (q (ReplayFast.packedGroup 6 0x4db4352822b0c024eac7e38733032a0274aac87a9180e006c02580490566456453483d1053609bc44881f90b020b3cab1832904aa315c1f3868d07f20ff422488c51f5a1a8469e8d9516625bf46d346a18a9a575c46588b11c391a36251850f1d9a231470c866ba47a572c301c2f52d4118063528fd88957032c0f942d38eba1d8c15d8489125a167caff80b50ed200bc4b682b2857712c43b4879b0b3e017415d8f5127561d743b182d317fe3072169c76905a61fb4011879b0b3e017415d8f5127561d8c403921285a7017415d859f1ea21da4534869f0566485c11e82d318390aee3b48a690956017434f879b005e167c31a8da5057602d405b8c050b02180430183d118824a5450882b28c071da40178da5041e1b041a38b8f0c06428417a90328c071da48c44601a4ea503494a8c4a89571a7c3cd8769005e5b9491497790c12170c255846314cd169ebbd8ce48a730a3c10b895e82d34aac8ac8a6919b1056e0b4815a8a6f05a440143af82d20eba29ac169103114ce0b489268a5305a446c45078eca1d7c24444a98e661a32247c7bf1801087602985af0439104e3428412890f016c9f94413af2e3812202ca5f1f7d0fb60e08772863b0ac412381d78562149c3048f07085204b40318e0103ae02fc1128697037e3aacbb481b908ea07dc2e285071259075e2cf9788831f0ac405d818f0d0a075c35d875d0f21075e1f6818f0b3e1f1415880bb0dfe22fc0eb8647089e118c20289cb0f220ab4209831d0496171c9518fc90b4e1ba427684b12e060cb44a88f0b230e07ac8c6431d87da0ac405d818f0dfe1e444e5846304b20c7475080ef2952017c2708b048827272c15880bb048a56f412c831d1d421b74a544405831e1bfc1fac6a112590fb6388818e83af167c23286c10c8d063e0c784e9292d063e34086850f8a0ac405d83ed03ae1a741fa84630c66063c31c89cb0682355c4c18bf70b910fd634e8eab07ea0d044fd43f58e321b6c16743ed855a1f1415882491bbe063c4ee41d785620374acd41cd8b361e942c0416982d2121c1ea81d7039a107c0b4859b0b761c3433f85f683af123c0eb81691e9a0fd471883ed0951075e0eb8edf1cce0fd41778e3087df094405e43edaeb224720e6c1cd1e490b9e173876907da00bc4b742e7af3637a417343ed87d21d7429842e792de166cb9783ed0b01094604c809b187107360b484a908263c4c0e697570a5107364528601039a1014173816907de3d3412884b11c250fbe1f783f51bc10736452860107de380c0e688a50c020b9c74582511e9914ae2cf87630c6a16fc2c0452987ea38c2254c4a31e81123e0b48487895a3c4a209c4ad02d10fd62588168839b104c0e68e9287db181c298434d80b6016433541699eb205a47a98f47069a3c4c22b975d118621ec37e434d9eb235540258f4702d23d4c7ac87490a6a14cc2548f412362121c2278455114e3ccc460809f1d8214aa173c5390a6e0fd20ebc2531c05073690f83ec82d33d641a6816903ae073408a82e708c6495c11285290a6e14cc78993631e9a399c02080ff1c0610649738d7b091e3d02173c34d02d2075c0e685291e660b9c7894529822a525a173c34d1d4a180c44788c302d2075c3a08f470a6a14cc228852883af1914227846308ca3a94799877d1e2507360b4834d0c3214d429982e703ae1e143a081cd017e113c7528f471e66180cbaa85288f0b19142278ea51e661df6301874310ea1bf64ed8e6683af18640eb81cd0c8a119478941d7aea63c4a0e6c7850a6a07340eb877d0a664db4b728dc724e22cea173c169069a3d6447b86970a225da423192570c8a12e405f8741034a0acc908823d04920b4c89e8f591efe1bf471c82e71d911bf629a85330832247443d887711e6230c406852b0fce1bbc772440588260fb20b4c2b10d0205a4a4b8a2509c65d6c2688f2e82d3399c78986851e9a0d3475282b11eb21bf454a8f330c061d0c43a82f705e23bec76f81691e8e10147184a958562118c54a46fd8d020d3475282b10a7214d429b85330dfa2cd457e8b39167609fc77d848f2eb613dc25a46fd83ae3c4c3428f4d05621df429986fd1dbe336c129812d1c06106469746fd85e23d621a6d413055a3d6430c82af0dfa2ccc04e860b25a60d34bb48d559c620bec7334b338f0a14e40e681d70efa14cc59a92711b751bf6a0982af0c321e1429c8535039a075c3be8d650dfa118c23e8d55166649c46db4d65855a504a37ec6fd26da19126aac67d2e4d354e2c783dc87df14e429b8055082a0fba23dc59f0f361e342cc877f0e32022406f95e9044a11ea69dc61d15ed348e04482b119d65af41274d05aafe4312680c6ad240533e62f4923499cb5084159489d913a018a66dc2092e152c8e6b28d291ae22c8c64580cd2741336604480bb010a32c604089609427001420441fd83fa284a652d16d12a531e6560803293e3188c9764119840e04fc36687b32ba24f0496d88cb118e01544878897027e1b3410393c11d5a1ecc08c968313e24b6c34885cf006e0344ac843e98ed200bc1f44c738b2248cc1174c6b81760acc4af94fa98a30a8c1594a39895a28e2622cc450ee5226644c8fa69897199c1594a3988ca28e239acd010e6a419417191808e6b0b9439a4c45a4ca1daa51cc7c30ed61ccc3b9936d073d1f7e12984af1e91) (q (ReplayFast.packedGroup 6 0x465cb3e8f1703220ab449b938b0fea21b4a07838727161fcc42080cb0956058c3bd93171a29064619481f904560e745c782b3259e064491496e512624a64190831f0f364cca0c8c1f906e64db4194822b232e2e3c27c8f1703220acc7fd92cf057612e49b695671d56127c25a84f30566168421284231806485a15dc1f906e64db4194822b232e2e3c1ce84f91e2e064496782b32572558c19081dd03da2bdc2bb9337252a4cd20c8c2b31ff64b3c9b683870d660b4c0538321063e1e6c0f6942304b64c4c0c886252ba2091641f828a83f308ac5c7832903f20acc237824527460aec2404245aa3a0e120fcc0bb0f8201743b8877327461cbc0fc8fbb048a0c821c2d563266a07740f6841d22b108ae23d8b8f065213e42bf822b04860e141138540870b0ca45c78243055624dc78b936d232e49749b68f0912761d444c883370611090e12183848aff1f9c9d1951c845708ac01592b92a3a1506550814b1e1111ee0588b8f06520ac46ec84b905a611ec372936d0afd11ee15582d310061d9c3b082af27560844158936d2c0e2aaca8e854112e2262c06f8a05022a2bdc0a9832117ce092c23d4803890254743f3c211275200bc78447cf95362dc4661479184a61dfa3bec13f040601d442341fb83f60cecaef44df8aba017481d44db9832137c26d85e71875136e60c84db09ce2d2a26dc79109b630dca5084e3184d137e60c83390f21136e3c88c1909b60cf43be8b4a89b71e4426d8c3b282e306226dc7cf05622bbc26f8c270f22306426d8fb116951f3e60c879109b62d2c19e87b7040a0f0426f8c27127230f226fc79109c630ec60c84df04be2d2a3c8c9ed16961e4479c8c188f2f0ca42f347919876139461f47858f025b423bec4e1067230fa0b8c0cd19b502660228c1301fe13dcac2809902e11c9628383610e151c661f387d68dfb093cae28cea8d7732dc9898c848d63008492f467f816e02bc33f468d855a22720d1d4a700b6068a341d26b088d018603093528cff24bc01946758f6e336a32dd557090e4fcc02c86748c1b1d24802455d87de19fa297c45721ad122e01c9122887b471c17d90ae87df09541efc4af095a3d221b3c2b101760e844c795368637228c3ec42c19fd21d247f342a393f62d14403425d9f3a07aea128d1681fb555c0218b052b0a03f42ae41a380b22aba0d0c98b122d03ae02183ee81b70274a0140c3971240a204dc6c101120d1c18880eb142a026c07d810106264864256825504a60ac4076802b01b62ab4b6180c3026a3ae42018e0f00a6395c72640c381121b041a3825304aa12b490c810101f60c4450a809b01d6036c3528af70c3a4d8c560960b034200ac0618b5881b7022418886a515ee1874560960b06ce0c4c076802b0456113c059868901b6013429581a302ca19acb6181eb04ba51ac7c7425d9f7a3f340d58f7083d7383c49490bf1ffa06ac85641a3ad8604d475c955f0805044e3e1877081d7040407d8133142900ae3528fb30eca1da43af80eb0056022497a81130346054c50a41a39d2e13ca089c02b011203ac3528fb30eca1da43af822b0116285449e8317022625d4188831b04ba096404484110d4a08ac2cd872b095a1c342c0860d03463d5485d82ef2c99068e27c82c08323353c6af89eb175900ae3b4802a81d71a94aaa8fb30ed2285401540cf898a2c02015c7650ebe029c3528de5059e068c96782b31016033c2d1802b2c79033e35280a71bca0b3c3b2875f03460acc40592cf019e500c361802a819f07ac35280a71bca0b3c0d192cf06b20acc90887650ebe202c05f844f01aa08ac3a086c30d823eec4b6802b0bf21d6c5a2861727b6064406281df13de10f42a880eb019e0a8c160c6011c923cda151d1972cfa1ee40f940cf8bc2033c30041a383d61d9411581a30a0e122c32d8fba8347029c3af876503d603546f28e870d4a0b3c1ac822b0b361a0c3928b450632377497f81a283d71a940538de505a103ae208844d0f2e28ecbcb8fc8814f1a9435981a526da1b040fc83730ebe1d941ce97eb29ba0b4416681030052008c0a5830101d64a647558aaf08c2113c06280a70a0e2ffc36386e506321b8c15182b32e4249bc22685f90ace07ac27987cf02ae5b0c16095ed2dda0bbc45b42c187be0b048c98e451e3507ae159828f26da06943a0841109d61a342f081eb007e0f7e1ec909c83d75b0c297953b0c0207ac47683df07b221d41609237067608dc87f452fa3ae14bc901468d8b96095c37086010a5e17868c98e451e2d14be1c388ed07be033c4ae887b118614bc98985e10f7207cc58f4601a1b646842efc2ef20c50a8e33f8e8681d707e4352839d05a20b3401180290eca1d7c075831317fe303c05382a30d8631aa151c6a504563ca2053c2a50c02029a075c6a503f20e7416682d10296008c0148765155e1ac428383250d1a0a8c05385df01d51ac60fc839d0d4a0b4401482cd02962abc350822b0d863772350c29d04e91a36352822b0a0e0c9449f8c5083f31b0c0fc46018cba03aa0fcc1f90f823f1ca4681f90f823f1ca6e91590d4a08ac9d186b1127e4ab412a903a83f312b40fc43fd9b0216d468d41f983f2119c15980b7015e3ad4360936d0d4a08ac30093ab053a4acc51483fd28425e1c1fc84f28c031a94a6e9299059a29a4a1143fd8946295a0fcd3a30d82) (ReplayFast.packedGroup 6 0x144440594210b4e11dc0f281dd0a1e15444cc82b301b2205cadf44778d2e11dc3b388f72e9e3c8c1128463013e2abc05f81010c0a12d2405c69708c65dc4acc8473155e2aacb14885e89bb1bfc3848aba83fb1eb40fe440b8816137420748078db625fa401c4190076163c417923710fa23841ed86252f291fce0918c0a893f1c4c24f8703168d15f68b892de887b3ac449641bb895e40f4256843c836b00bc958809d036a06ec50b80330afa0a7408647e7a07a5a2417782d92115066e0cd88828f6f459c48e478f809e014429a457b8af615b4321447b8eba11ea3a6c1472aa91d2e90896368e7700a485282d08bef16642fb471d8bea4072375c20d01f2307a176c2ed05d64192350c46324ad06f6364871d0d6a1eac2949548836f06dc0de81f68b3b01048bb4583807e00f4abd4565ab622ecc6b68d6f1a52359c3a6813f0d9a076443586b3116258d425a451b8ade159c2fb44798e5617da224c7b70f6237521f2cbf11b1a01d45a043b58f1215421d6c0ab124a2aba18bc9bd15ed0b2e38a87ca812f12b41d68047859612b4129877f0096025c1f282cb04a6011c0b781c1095a13446b18b0a859712b4165809703823d22165c4ad22c505561658e0d059d025e04b80be818310941284097895e012c8bc949b011203fc0808047095a134404b95812c5239dc53180c102a90b86244835d100d03064ab877f062e096204bca1f0efe02fa023c01d106a12842b38047012e311ca96809f08921e54bbd857e812f12b425794d1106a159c92d801d095a12bc25080470182146ca4b949b0096025c534915905c211e415881011282187494a83b488f3556450e83b5042625042f489b5284a2a7204bc8350ace496c00e84ad095e128402380c10a3615a4a4b949b00960f9417080971282408c00d83b4812f0ac47558096876b165c6fa82fb07b10b865908fe10b2e37d43a48cb505f613d482c40c1906a15a4a4b804b0ee60e740df83e503da11e2023c8350ad2525c25784ad0096011c3b980bf2b0239dc50a8097ab3636747a44047a5fe20d42b684a10096327c025851b106a160c2509497095e12b4a4d801d05c2011c04b8feb0aca3fb417d8f90812f45e402383b5012e419483390530d42400c82d8691079616b4a9f821f2a01025e0239179012e030417d9208876b1ab44e18c8a8183041c01b804722f203048a382811495030610f80c101225dac6674097806e437c87290e121a2421437590c90796041c34885ad012e088c4e042e18a3620d42c184a1292e12bc256949b009600747f09179076a15941708f911f263e5c7c68f811f1616b463642e1807a0bec7f68fdf1fe23eac04b845509ea0a04170974c8acb41947b58f791eea3dec66e8f72876b45e42cb8df505f60f6428e904f20a640543a483b48a3b105c830451ba92e12bc256906321b6143617d920688f32bdcacd43e5954206fc50e4047808e389c28f851d1ae1011e6b4851b1b09007620d80470b420f9400b801d08f23464286868718b514365f384c5125a12e44ff4479895a0eb625789fc85f3128486a4047808e436c39d804785f203fc02342f9895a0eb486e841b106a1594acc804b08f20eb4257900105f242ba23cd5810f1e285420580bd017e038c55743ad883620d42b295990b3a12bc25084ad075a1d2c82e43ada9a20eb483282ef234620d42b4804b0c3227f482b8fb30fce47cc286845509ea1dfcaac847919391f9e41a85650fcd0eb641a94d1043e159417d906105e240cc4fe8249147e16bc1d690590fcf5dc455792fe8ef702a42858ecc8e970bec8fd40478836011c26a949d0aca52922cec41b0b3a16ec55a85f7002e134ca3c473b895a481c2578e5c866b1f3c5a98335140e268c55246fd99fe513c6d941e985e207a208ec11d1eb51b66159824d0eb517de2ae85f68d434064801828120d118fe2ae82b28aff012c449454180723f9a29dc7492381127e39d877485cf0b9c35e863e890316ec220447b8ec612221c1c089017615942b7838288831574723440586b21cd21c2ce810ed2052e3408687150d006e1ac9295013a385c2bb86a105a23ecc57b801b029628544ad4321864228247b743219f0a54ac7b5431f883e391a15dc20904062d72127c7bd1c7508ae8ff874b2401058e0fc855d0652058c36081f9056202ec727819083f3058c274822b0576058c19481f90db654744aa854083f308ac15581f905760c7c0b185cb0d824db46758329091e085c49d86531a4507e611582bb063e172c1ce837303f2058c3df936d0c32495c70296e51fa622fc1278ceb0d8e1ee433b88ff1202233c4389589281e2dcc5d48b811726194c847431f82c61b043df8329203a297c18f80ff04b10c7e1558211037228b215dc1f902c60ca415d422b83f2058c194822b05771b043df82bb0bda1c0c22088bf0c850aee3608404845707e40b186c101760ca44ee8b050322376425c8761292e205c67d8aab0eea0cb436c881283f3058c360832926da08ac30c863b0c6a18f405a80bb070e2a2c4e485e30b9614ec32581f90df908ae0b186c1065202d40c8c0bb091d058e1948b8f02c602dc05780b5017624940c881f90f161e6c9d192b900560c7c126868b259d07e605b80af016a06444bf8f3d049a4b3c0538cf8832302ec31d8da5259e25fa0b1d36d04560e1c0fc8373073a)))) (q (q (ReplayFast.packedGroup 6 0x95495a42ed93aa328216dc38b19090b662768cbc83d345040f495788593046ca2942b78e6a0b6c16c41c797e246f45b641c3a86a1b9a0c8c6c103221a1472741498e1a110482285b90b6e141a0a1c96f0ee9050604e8c0e8273139c09c806d01122c6c0988141056a050c0a48253143e0bb41ce8d131262125492788610fee03ca0a4c14309da139c79a8c830282022405d8139008602044c5808d144206041288033023604c410784e714d24fb40e794c705860b241de83fe8287050415a84e70272020402184ed1ab6083c04480bb0d66029c35296730e9a1e9c01993ed058633a41de84d50d9e1bd44158d4c828304e412984ed09ce050479a813105b204e404680810262010c044816d04a2128c711414189ce320c09c808d1a5e13b46ad8131281a094c12b824b1a264afc67483bd056e40c439a90890ba20b4c6ac8acb055a0a04a42911c8273139c641813904b6139c2768d5b041e04c48218ce90d9e071c1de814104aa050ca068d132532521415b837d2dca0ab46a88d592cb616d41ab908f10ba19bc487902723061bca0a1c1331c2e070a0a0c4e709da083c09890430272071c1de8d5b19d21b3c9548143029235340a0940d2cbe10120a0cd1306fa05020e3c4e709aa35346ae8139013a13b46ad820f0262410c67486cf065e563c6ae83971ab61adc197825b12162434427883927c20a1c14582e30c4641946ac815584fa4ef209cc4d509ce05549d58d5d026204e44f7820f20860ca42768d5b19d21b3cac7890b109e320c1cb890d120e244c45a8f35011202ec6a693e10da6513c15a84830462278c6e081290e36266c42b89e91ab202dc2ec865f09d626b20aac4e71906139c098813913de13b46ad820f208633a468983811aba0ca4367837d028213546a641419a260504b24885510a222d442d84bb27d6120c24a41398112139c58d87ab1a7a083c098904309da356c09c93ab032a22446ae814319060e5c0e3815506d104e627384ed041e04c482183bd0f5633a46ad8d1307020adc6ae888310f6027c3d396e5190604e46a8837d2a5e5124927488389ce083c098904319d2344c15b8b8509d634bc0258cc104aa254243dc08901791eae273820f0262410c67484ed1ab6022405d80af016e251c6418a29155e1f3c689838106fa0adc6ae89bf05a61f6a3acc097085117762419228834302ec0d0428d8d8248d42ee8cf8838f21ec31387ab089e1d041d384e7041e04c46cc81c70eb22484491890f0fee03cc0369043077a33a436786f4838f1d041d384e71b320e8409887ab13d21354a308d4d09061b340e3883d12260a3437a84a31411071e45a87f70976074c0e380f490f7139c64140738b5e01cc1d4479181ba12c43c84879af6a0d1a42fd7810ecd211e8d991031f7a1c3e2d7870e907f491467684b48d7f1afcacd480b818a074449982a88f9f18745c2465f8cbe2762255c7bd1e85093e3e78aa515aa093c25541eb86e607aa38ec3410e391cde2c888788d6300ec39b41f1844207c2243c79310150bb61768f5c8033006424341a381fe068a245c02b1cdd0c7e2dd831e814f0b4c05341f9856207e200bc0170d6105ae020848a828b076c0b5413383ce0512012c1e70265008e011802487070cfc1c14835817602244c840d187960342418c11d19bd07be0ee81ee903710844f348199cfe31622f8c5770be1202e3c58c10891b1efc2464201840242ca3b6c32922f905160ed81448267076c0994405880a287a170c9fb06320b8216cd06523020b6439a43f58d3e0fd23b3c9ef09e51d563d297788e43070cbad97668dcf33bc65146599f865b42305c7af2c45181603a8a4303a620c21dfcba30a6e2f1c3058bcd077e2d82292c39b0402149431189f10f025f5a29bc6050657182c5e6832b179214dc56e8ba316c232942e884e5179514de3058bcd06562f242728bcb0ba22e8c29b84db265621b447d913916c114de208832b179213945e58ba30dce08644be84cf25ea2f0c3c4878d265e2f0406f847f07ce4c9432c85368dcf182c3738bcc8cb3065c51180051e1114de5e586cd07560cac5e4860b179a1eb45e290970e422dd429b8653116a14a425e8867038e102a305cb6117460cac5e4860b26da136caa0886b121e19645d984e5099e2f2c5e184f90ea91966271860b8c16136c5e38b61174619261c793128c172e8c9b681630bce2f1a1bac37526250cae7578bc71746179c194864905622b747578bc70aba2e8ca2b931311a621c430586e7179a196436d832a8dcf0e445b046499d5e2f1c5d18bcb09f2505a305cba3172e1db440d8163179918162718bb28a3b147482845c5a4de508a261c09d2c79121e014809d13b111de72c86e688eb0cdc19c8bf488e70bbc174903c869b0bcc178900681b7010c06d8df3069a06d213bc60b2a8e09da224d5ad066e0ce45f8443d8412080c5d6440ba4464c6422443d1867230c2195d7a312ce0caa0f4c1e922810a8e034840a82cf059c243422584c642c2077c0e708ea03bc20641d78546566a06cc46301b20ac405f81bf00ba37c454a851103ae1a040c788f72e9e3c8c21e84c32086192206cc8f708c6144492b80d90852118c06c84b90c8a5d3c791869708ea11cc55581151d5602fc0df83d1155e1714b9040d988c61824321856d0c8a1d843b384b91bb25d3c7918697044a) (ReplayFast.packedGroup 6 0xa96152836a86df014c4bc436b86d612b41b7436b84a609241b5836f003e572c258923d0e223a04301436b86de007c146812b06fe113c46e879105a61da43708a3706d50dfe32282d3017d0dbe146836f05660dfc14782550492094c20a84a905f611ec3c88f76895344649028fe91d6e20bc43e94970992476c22794f688f7105412482fb08f61e44808447b88f609543c88b1888f70a34159828f1d6e20bc43e841505f624743c89497208d105614682b3051e0954124825320ea43647c78eb7105e21f448e949721790dfe3c8959a86df1e444fe436b9f82470c8828415235d0da64fb836e851b005c129877f1572007ca4b82af0112237416987690ec6026c087802f06d60dfcb5084a9051a11ec1a386e30dca36943aa8a3106d112a6129877f11ba1da404d8089005e09242cf879b2bfe02cc0568e0b2911105610e88fc87ff133c09b4321a2de11f2152c3e102590a3655c870a839f0dfc3998f9c83230ca41908a091a0a0bcc7ff84151ff9050e0a18253068a09541a08191039e0a3436082b30e0a0a94b018a270e66402a152d36d070e0ca430c8373073a2aac166864b0a720ffc2d08cc1209a0b94ae54191839e0a3436082b30f7e02ec2b885770ad2286c99d82a5095206421ffc963267a5b320c8c791037e2e14acd4143851a073c36080bb05823efc0c882b3051e050c2bb856909722a2c126844f04ae13b40b191a3233243fc8508fb70b2a1414a4b91928287073c36080bb05823efc159828f051a06443df84a90dd2205c67d86ab028613b43a08163233e468c8af91990b0e1a4c2d686b91206241491b880d27ae175c87f824b1811050e14686c10176050c160c72f0e5a265c52f428d8d820fb436092390ee602ec35f848e839f1b043df80bb09520a3434083ff1f7e1cb48054109860a04220a5c2c11fc5028e0e784bb041e1a04265814b2fde028c06c8776829712ec0e7814b0d02083c26a8a9909be37c2265c4bb039e0ab40a5820f011205bc439963b1439052e0a584bb041e0cfc0bd81e503ce1f3cacd41cf82f6052c26a8463039e158cacd414b89760d14169814a89770174343834509761a0454344bb82f6381a1f4cb0f074d07360be83030f31007e2ae81cd003e1c342be401f8aba0fa43b4802f003d0b666389098839b15742fa80171d0236bc16987630176179425d847b039a0b6405f44bb8aba17d400b8daf056602ec4b6449593ba14f2237c2f523110ffe31b863113062aaa1c0c20518ea3bca198c4e70a6d0c8e2b385770c1243ba108c4111f92063416482112dd90b260bc865a842322dc0c68fc9082208441778a972bda060407e421185ea22da02bd76d02f2015a0c6c0ff1f9104b600b812c822b375c9f98c350319033e13a8cfd295d005e1ff821108c60f8404584d106624b8c08a82b1019e367c1ff80ad0166084404583e108520cc44ba83810f360c94191801714de285c164438187fe022c231821107c210a426882bd259a0844045833104b1045627482b11b5e033e108808b07fe0f8421484e90562045455c87630ed20e0435e802f0f36369406743ff87fe0ac42378211011610a42cf86451bb212e42bd8aad1e020b4c89d84c52c52103a237c4ad07ff0ac408a86448663022c198877e87c70dbc7d1897a866312b4198876905620f8c780846f057a2ab42cf86430e22026c16987630422022c21485f1169a132cb148b2e87c70cc43b4802f0eba1d8c108808b0c6a12b421485bf1f750cc615888dc84230954198811506621d8c3ae872b042202249b182d32c960ac4350802f08220abc2748fbb0c6a0aac73b962919ce0ffc1bf868907c6103478b84f90892465c3a88936881b449c850827f1e6d0ffe1ff868907c628c427c918887ff532c3f3421184220cc619882b11dda1912198c3310562271c8b186070aee14c4a0042118ed204520c8c1910f7e1d842df83ff042210340dc8a98881b037c2638aae832312541ce80bb0f7e1d842df84d303221034159802129ea04da24ac7bf0ec216fc26980d508190ffe1ff87bf206a38d21ffc4952dba55342e18aab07fd125624a974904b10ffe1ff9162892b16ec2fb43ff8ec61d743d084c507031d8c36186bd0ed21d7401789fe86d3159426d42eda6c613ca16dcd8d067a34c216cc6352745081e0448b8e80ff125403f81a5040e328465b852305b501fe64282d900fe0cdc5b5407f80fe32f41b482ed197d0da60b2936d06d10bb617684e5196d0bb610382ec80ff05941c08caf05b22dac03f8cb7190a528425d407f990a0b641ff8cbf02c6081c6508b6b070232bc03f94ed10d614544588cb30bba512a1ffc2d916d6081c6508f2711a621c403f8c84840f321424a8cb707fe1ed416c8b6b040e0e0465794a1067a01fc64a886b07c2243c27d85cb2e450ffe65e8c85092a32dc16c8b6b07fe0cdca7643ff8b6a0dcc64283ff1966145c1c68cbe8a2f1efc36092c687ff0ffc24a8cb7190a0b6428b8cbf0b6f058c2f345b5892a1aea1ffc49507fd0b6e64282db256d125624a84bb89c6325224ac2d916d60e046578c852942139465e42d989ce0b62202c8db1f4d0b6665b8405190a503c43788cf01122bfcaf382d8880b32dc642879706e610140b482da880b04c41ffcc8507161aea1c0c38109aa2daa1c0cc85099e32dc269825f19790da62f38cb686af)) (q (ReplayFast.packedGroup 6 0x3b40ad8076852742f4132c1bd05d2464a0dec791002742f4823834b09523f2c17285fd217a0a042c88f0f065209548eb953f10422094411868f246e22a4406826904ca004c1478249221a38dc14985af060238ac0de866d0566266425cd4890efd06f631581bd0ba512a61298493a17a411c1a5c2ef23250b961a582e523b50d2e1a58349217a0a042c8801f29ba1a948eb9047007a124c8c99509059a4434180822f104248dc71b84a8892742f41a5834929ba12e21a5d0bd22e64d5c1a591af03820d241cf42e5869242f41408493208e0b948b984bb27d20c04187910d04a63f2c72f8821246e38dc12a91d6897742f4178919285cb0b9485e44a984a63f2a249c2fb2179056e0b0815a81830304a0144818246307a23ccd971926261464196b11272365a223c0890d520efa0e1c9410ba2070a220c2b11e7d109e17d90588847028c7a443f585f640ca1dacd89186234cc3248c96870750041fa8dae86d7107c153407d853e01f219ac6150eb50cce8a48f36863f06dc033932285cf544c23b42d99fce3e3c14095b485073cdc0f8c09d229106c688f8c8682930a0c81e401f8b361c3412a801f1cde01ae2588950803f01ac0a4859b0e1a06c400f81f104aa17942138411095a157418f80bb089e1d0425884eb1f761b8430085e10bf223b423b914909160934254836a83e3128c256855d063e007c0f881b08293128c256855d063e007c0d8870d0b36110428d96010b7a052416c942108ce006422682e714ae0aa2173c1e703be0ed428742d980d618fa0a4c4410aba0c7c386806b0a3612b400f81b10b361acc2e5814908d2119c215809f089a0e0c17382d90666373c59f8d09260a033437d88a11b8a1fe426a89a517d90cce2e583330f52374439884788667493419a8b4085b312b42ae870d00d605242348257063e172c359801f0362119c21584410a36027c226838305ce0954a2682d90f6a0cd4926832f16190b66256855d0e1a01ac0a4846904ae0c7c2e586b3003e06c4233842b0882146c04f844d07060b9c12a944d088e108c16c8d0706663562223c0cd19ad0b9e1738ac9088e361c59380cd05b1111e19a8cf316521b3c70a43358ca20b640e496bc85cf363459588d11b1105262cd870d0aba0c7c25184410b7212c412a825705ce5804256801f02920cd46bb86012afa28bc1428ca8866b217c23f42e78aba0c7c386806b095a1acc2e582e7018a095412b833509e650f422384810f3e513219ac2e7018a0954251855d0e1a12c428d8335255e111c04f844d0fca15f2240cd73164a5c646ba44478b361c342ae9601063e11fa211c55d2cb50b9e1738335895a007c23381b085cf11042dc84a30aba0c7c38684b100d602ec2cd82e704aa1574b0091711f4e5e0412b876685cf11042ae831f0e1a16f4035851b095a06c4227825504ae027c226833507060cbc1734383870657a219ad44d08290b9e5838f6119fd0b663289267264d0b1e2c18ffc83e3119c0d5c2a714ad01ae16381f10d7a12b40d882550e1a166c00f81ab00d602cc05682d9274609344bf42d98b36122c1cf8957049a2192163c0b5036106ae53985e5207101ae00f81ab082201aa0d5c4a3095a09540f8870d01122e3c258903303624d8c22782c702ca3b5c0d582d9073e51843f942c784aa1c340448b8f003e45220f8c25505620c7c04481b1089e1c342cd84ad0d8a36bc2be8e6f082202d423383a7013e1c5c0598f9d058e0b645c78e5080d706c405680b3095a0ac418f859b0e1a5804bbd84410b7a37f428d8257011203ec2338493089a4bd4251878900d506c612a81b103e20ac4173870d0882095c2409045011212b49b184f3287a2e3c775928083e306c40a480bf0362110438684b1208a029c60e41b1836207c419a84a30aba191420f84230c7e02fca1088c5013e271422343358aba06c431f81b1084607c400f8427083e50844629261013e116405d82550db23bac05f89dd03da25140b14307a4c223120d8c4e304aa17940f8841f08461c342cd84bb2ef60c1c3cd8661049a3bfca10801701120ac477581b1066a1a8c80644bb8e1a108c21381f1002e09540448eeb0976231422c84b10bc2005c21384df0996417c22b906289bf48847f344cb807e005c076841100021fc443f8d53082251ec86d44bb89623c3425d8457099337347f344bb9f96057c82341f1896207c4234870d003e109c20f84230822166c12a824d082a12a485e84b985de411a254c4a921b63e3c800858f2222057c38f44a98eda122c2394415a3264664850861121fd0ae67c790c7115640020f8c70d057207c21b5d0bd05ae45ca15cc4eb09f107c6386801f084e107c21184110b36105412a8fb72326466401d858f07b60dac43a919b0bf612a48c4848b22be093491b90ff057207c2254d19324fa428220ac25523410dae211919308b2449c208870d0b1e23f493089b121410a965578772825b0e049968055025909c63d785210a9104b63d883ab2e46518c0ec86cd0b0e396c2d686b511c22034376881f09fa203c32a8532814709c402e836b054a09c4146812d014609243408687082a13cc23dc34707422d14af14415854a09c49bd83a686d7063c13842a584e20a943408687031e1e4454389fc854b0174138428d88ca025a138c36b025a0a342d08249054a190c15982711449) (q (ReplayFast.packedGroup 6 0x9248d042d78832004c256850c84ef00a401b866d05de175474782fb2342093e0ab83012912481a112c5a30915085ebe5907483c7162c16b418f8bbe436a0c3c7c528fd05d6bde90ce82a3200c75b40e180ba03820a3c69f0a0e0e82073c0290c89038e5d08adb17762ed48dd886281c32ef427386f080bb085c02e8aa90652150c1e680e3047a2ef404492bf056a038451b83b501ce484412d9313162634c460b930706a64bf42918d0f1a5a4c7469440e786722c4c69889a71a5503865548543177a3c6cab086df047a0ca495f8147041e038469d82c3018a347c19c808901ce2c4a070c97719b203843cc405d80ba0ab4071ccc70672334a02ec0e300ba0f345de832901963c6c07382091f3e054403692270fea2334436922306e605d40b4c13102d105d62a58c2c82a3038c02e83cd1e36032c1948bbd1552051c0738f9f12ee0f42073c3cd0a8a34ba071c2b116260ce4595405d89ce2ef2022c391030d00a6342818f02a25fbc23186870052063c0a897ef0cba1114022815128420ac405d83230cba18dc3988d1102e901160c781510cba1a1c01482b101760c8c05186470b3e09da014c0a302a2063c32e847f03da0ac405d83232fde11a4022844f0c72117c9128211082a00a455484ed0659011602e818f0146054432e847f01ce038c15880bb06465fbc0f186470a4e167c0318045142e07a20f1c0a303c6167c7a441e382a2063c15880bb0646191a0c7c2250aba0a3400982e100da0544158866d01460c749bd8367031e1a5c075808d055a092c1d98163049e0c0406e81e306e2114482f82ef21ad078e8f091ef2226078c82c43b3a142467c8cc919d233601042288a3286e3238c1df833702c63bc469b8b1521a6350a1b3d37b044a1a1c340824b055a00a43198639051a15740a882b10176010c05782c90d4e3a6c81f857502da32c218ec225056202fc02180b900520942179c3a722c50b860a8855d051a0842112c22502a2157415c8fc90146302425682f31be90ae68f282c10a3a3dda112c28d0d0a028c03186870d02089431d8277031e2a1a13bcf4903d2458c08882e0844b054421482b10d2e02fc11281c100ba2c8cb818a30844b0544214818f056202fc11280a300c654444ee8687055a09dc70f8cf5081a462213bc151002616740c7812b0d02028c0318e291ad6028c3f8826313f25a747a4426385724282112c0a30262083c13b868c82a30544051822502a2028cba482630d0a0962131c1512952017c15884d516090896210841b00c65d2426892cc82a30544125815108420a3411285110db906666eb8199144108961128151056202ec131977d008626ea131c1510aba1a1c79084c10cba0ac402f976f01761d5425a422582a20ac421084d51bad0546051855d04b2089499285b102a218e42d0859f096a171cacc82b10be5089634380a30836018c15694af044a0c7415880bb07f200a4548859f0f260174700865d01460fa46d59249146a138c131431d856200a411280a30cba1e4c20d8063055a52bc02e8e011b720c74bbe81df03da1c8468583a0863b01740148225056202ec1fc8a910b3e028c18e9162844b028c20d8063055a52bc32e92a500ba00a47008489063208942cf83672efa079c1b895371b550d9e02e802901460c748b242258146106c03182ad295e19742448319254a01740148e0107f20ac405d86470c125df40f381df06e2138c221836706e20e9c670822486cf0e8439042dfaeb6553a13bc05d1be1021e2678d7e805318cc31c82b101761a14343868107c2028c16f806304ee1a740148bfd084240fa014c6390c7618cc1f086850d021a1c15880bb09d22a1c13b82df06ce028c031808701061aac4fd89f700524ef421083e286cf1a7415880bb07420d74688883e84ef028c1f082df00c6021c04186330c720ac405d84e90d0e1a0431d8a87055a47ac13b85810766504c1b343b38ac2152213bc5630c6618e415880bb0d0a13a416f80a323d61a1c340863b150e0ab42e487930aca09dc1d985488acb1a042b1868505be17243c982ad0c76504ca9b456385be028c1f0842100c515261d08f8685bf18e434284e90d0e1a0431d8a8707c20ab4051824b08524a8c0a885c71d3a29dc1b3916482a3171c05186810d0e0ab40a842d58fce0b5481982f505be422229ed0f320c114ee107884b159d14e6bde91508a6f0f5416045338832004a045c08b082203b4a358f8f2b3e41d2298c3d524f2163c2c4801f2405145ea26801f2815143e8fb8f1e890312045d541cf86e6073c53645059f3a065468b44fd99120cdc5b744fb84da303a26fc753071a4a72265c03b07b912eeade901d09e512a6b5586768927189452941e18732261c4a082151296258c0f08b770cb234ba1a5c01f0efd0b960988162845708ac29d91c681b703fc06d422b8e9e08aa16bc58521b5042e8df810a858312bc0094293894e4352134c34f137906f600f8e788027004c89f90bd04d246bc00d917305c60b5c0de4269a17a0ba417a81bda3261e448234013802647640519193217a06f4258801323b2028c2494265ae9211f43ab41bd85e2476a0adc2c11f7d004e85e801304ca46ba009c15b1f960264009415b80260b942fe90bd050216447878039037a464c1178821104e1a3c3f78269001602440498095052646bc0e084f702ca) (ReplayFast.packedGroup 6 0x5ef453982bd1eaa467cb5f82592e9228cc8cc41a1856201fc04480a3002e0abc10b9127214209fc07580ff2312004c52a80d92d7e09641d9838504ca24f47a4415b856201fc04480ed0556056c0d080a3002e0abc2cf80ff04b2085c8d1919f21423edc89382fb1cea09fc8199199231224f43ab42178562022422441a18556159ca8982b100fe0aac2b382e7034203ec07f856d01121dfc1a380b12b190686158807f011211248a4415b856201fc15585670112166412a844902a902c605883ac82ab07c413c9148829700bc0ad40f181fe085a077c209095103ae00b9496813302ec02187d306d101860b68cd880830d8c41b403f807e00a402080610aba33448ae903b2eea1e4458c809d02a90186020803f005201842ae8063a406436414291c280c3010401f80290562157466890d9233e37cc1779060808315741568029007e480c020919f01d60184031803f21b200a4901866d11e20ba41778fe5238602648304061805200fc90180ef0d590106014803f240643642c8866d04a63f9472f8825115201048f797bd22a21cdc03080ef805200fc90182b108ae15fc00940eb807e47f2031c5fb0bfa14e48f74061807e0ac4156863f23f90106014803f240619b42158d01210100fe15680eb008203bc0098061007e018c2e5866d1e62209c43e80f108ae51ec2e58f1c81e33cc441288a928d61cdcaf240eb808203bc009803f0562052c3c680eb21820b7a075c14b0f821f243d4804100da03bc009866d007e3cc4411880d00c620944548453056206840758c6518d22bd424b80f081d700fc031802903c60ac433680ea8343318457d8ca71956032c24b88148297172c020806d01de004c336803f1e62208c406802903c60ac434592470c96052c6308c7f15f622ccbca84112faa08420a5c5cb00521a2c32580ef002619b4020803f1e62208c406861300c62094454845300da078c158846d11421fe40798af501d75bd49cc87372f2a113c20880ea80830ac401485cb00c600fc03080ef008202fc2278de501aa0a0423b8013017619b4233809f132a13dc7d295e507b21ac487882ef04920cca020c28108ee004c02081e30b9607041ec895d08ae276c17791490492094c8788fa52bca0872077c4ad007e052c0d080ef013206d2077c1bb01de432a0d0c14b0342018401f80630cda004c020822b050209da115c013007e00a4158946b089e091c462414b8342018401f80630cda08ac370814b0026222c13b414b84561b84014803f00c619b416b82810bfa40140a582f911e10b5e80b82fb22a908ae160803f0082018c01482b10cda09dc14085fd28d64014227922b045509de8aa914f08ae1d242b541a180c20ac40d0857f04ee0f54160803f00c619b416b82fb136a47cc9008fe902e6115447842f9889e025a16bc6e1007e018c014866d20ca0f6482c905f0bf6183213bc7df034106d61298f488343104401f85cb0052004c1088419034206d4bea903a842f0944a0141b5802610642e58211082200fc15881a100be094c5828f4902620bca0d0d04d05f60bc491e87911f6d05d6256801280c3172c01494851d0e544c8ae97750a7e018406d827d24d227f206dc0db0f220962030c5cb00525214743951322ba5dd429f85672f7a00fc15880bb049206840da84c3042e0a9c030846b02ea00fa10bc0690cfe52ba0dac02908cd0686a8985672ab201240bacf491cde27e2060c175210500fe03180290cda030401f90010342036c84185fd036a11dc16b41b5834200fc04c9000834300fc80080290562068427b82c12456027c1ea8466834300fc80081a1036a09dc10b41b58b96030401f90010f2206847c790a10092018c01481e31d0e0ac433682f9063611dc8ae81b5256254740989775171d0c6e31682c10aae29f217cc8ef10fa53dc10bc4b30025068601f900101df1e448b1403f8182018c01481e30cda0684009803f0a5e03bc86a82f92142085c7c782eb02be15ac85782fd0e8256e210bc66d01820684009803f00c614bc125821685f3068400980630a5e0be41298f8e85f319b4358824920e90b86124979520e903be86b84a301dd068686b84ad01df0304031802903c60ac433690dd0e920684009857f219e17ec22a80ef0c52435418d88e88343437408f8e550bfa27f4acd801b210503be3a485fb08aa3954314801311d6203472d9795218e277c83a40c180c600a42e581e3056219b406080ef1f1e572c20c857f0582433c800801d095a17ec22790d721ba1d24314818791d2228c3ec82f881df030420882b10086017c156808f04a205f40b680b90342336426a80ee8183018c2e580291d0e17a415882110b2e15fc03697ef04a6025c25680c12142061c86e90d72c1e4dec3a486ef1b7e2d0c6e984ab29c90b5e1608ee904ef14bc031c02921b600a413b91a100c6004c256836684ef00a403182770582418c12982d71fcd09de014806304a63f9c2c58249222e09dc160906280c70ce4191832907aa0ac401482e100c6017cbb785de86cf0bc490343398052468486d81e306a6092419c43538832094c7f343398052445c12987911fce09dc83143238052479c1ea90db0b96084402081e3056219b41778a331cb6418c22788e700925564915882908ee3cc2170c02905620b8419180dd20c50c8e014831d8652047c30042e18052))))) (q (q (q (ReplayFast.packedGroup 6 0x40407d823101124ba414c81c9034211dc4f2837326322e945c982bd2cba30340c78a6f0c4a02b41df41a180ca02245ae8b63263259741b9806903261fb40b2419386e60694b5286890bd5055601c8065011205545ae96a7016a05941c5931a816b02240b180b5088d05560758041007201940448477276a0dcc0aa819326325ecc1df80b516aa4d8cb2541939692058c5d84155808203ac29b83d900ca0224aa08bb101d60194044895d26c606a4ae88baa808303fc12c82ab0a6e012c07d8101013a544c2b78a7103ca01044a840b1895a1dca028c0ff099100e607f803908220aac02782592d5a5afc60487570b8e01a4ba480df0202012c50c8c78809f007c044804e8073014487f824d0162014401c919e816342840589189050a09fc8d082af224d02c602890ff020203ec0588f4912a200ac472902881630224609405181fe02241188259003e013e7a48c1322c500e687f81550dd203fc7db82b100fe03b4850924100723d2c2c58929233240b44108827295a002c026804f00a2155c2d485ab0d1e21f415594af0db602c489382670532211442488411162227c4338471078631fc63d83f7097a3202058c0ff1f6e0abc4eb91a12336237c009804b035e521404e80b082ab03fc7db82b100fe03b415590a12482162c49494ad009e05541e1886710821b546338c5f04be0e0463284d718c505566438c5d18f6194c14c8845109222c446794632b16320426b8c82801f0ac403f85d1055603fc04480a30efe0924359800f20ea05540adc4e316bd0556359802f01da081478286cf01b200ec0ba400f856201fc2e8802f0b9a173c076821f007252b47a594fd125208144108829222e003c78286c9103a38ac2fd90f12f7a444a08ec2b100fe02245b683c310de204443588010556319c32982052d96365c271808916da0ac403f9363038602d40b2811d2ae5019e07f82b10822056c0c981a104320aac20991710a360d5ca8980fb00ce55f4acb914505020552033d4790486019c69d962882ab056c1588411032609340d0821901f6412c03280ff0556104c6fe80892ca2565ca268f0902aa4d8c31088311d8a111a0d0c41102b6064c044835709e5064e07f841102b61b6ca8e835728f2145a0adc15b01fe5afc258923d05de572a0adc0ff2d7e413417895ca82ab264c195410faf5213ca017c0ff02aa3e3c3c88f77005e0bd47e0402f805e05541a5877f1f1e1e443708f7704923e647f285a3021e3b2c374848b029f0b8c7d7410f8146043c0a741559f6e00bc29b8f7702270bbc7c7402f805e03fc0898012805f00bc07f80890556053c7db832d040e17d4951414f85560224051877f068e0b640a28ab704f104467f382851f1d00be009802f01fe0444089ce6d1f1d044608980a301120442089c089021e04467db8f8f18260bbc7bb410f85561dfc1a0810101f605540a2402f81fe3f040178f8f003e0bdc7f4402f9f1e3f04017824905d23eda017c02f022209640518fe70026043c7c74111805e004c18080ed0076044488a805300f21fac91b93ff0aa6567c089919f05d24362089c06501da028c901862529fa4362088c03b060203b406c825920ea028c88b810f850a39b2017c013060203b4b508fc1238600ec017910501b3554471b402f8492462485782ef207a484c18c8111005e0224a8e8f090cc9030e04481930cc9019607f8064816309cc79e4065818613a4158807f00ca03640588cd1028a11dc0ad80c3021e106400984ad008e510c230895d091a02d41d2867d0c5d043e158807f08ee0dcc06184e512c503660ad80b104b2043c1b980170562030c075810101f603645668963151208440a789a0821f005c058806502b60ac403f808901d63ae45dd8d31021e0cdc8c4410f8562005c698807f148e0ddc22093ab1a3902c60618065021e1394158807f003e056c8a484770186178c2f6808912ba02c450781f92e3a1cc44a140b1856203ec061808919d6255405883a6821f030c3898703056222fc70280b5003e056c0878f4880cb0aac061915d0af215cc15882ab2a2615bc07d8e4b290a457408082af0452056c0618089093e096415181a100ca25cc553861d022633ac8c441a181f604040ad841d1e91056e061808904a60d0425c41459c823f9a089c1cf1f39030e0d082b100fe051412a82ab04a61dfc08080fb01120d1c061815519a2078c3c883d90492056c245811308221b84256801307ba21dc406979505c20b8c87c4155aa264574553827d062a141a061c145056201fc129877f0f2203ec08081a108ee030c60e4113811205141a382b100fe094c3bf824903420aac0898089028a0d1c129877f0d6609240ad848b02aa578c41a8ac515460764184411381f6040404482e708ee09f42bc8b87022613ca0aac089028a0d1c129877f01f609240ad848b0162578c17683a6828b0ac404484490289033e04e80cf1c963fe20a2c1a1056201fc15580ed234203fc7db8217082207c400982832292055485091532f7a15bc14282bd020203ec7aa91891cd2051455390ff0f3a054c7fc41f1856201fc0d091a105560f540f89149214209d4142918906b20b044fc4217856201fc0d080ff042e468415581f122920554850827514e615bc142810101f6012c12c8a7106be462210bc01303420ac403f82ab1f6e00ec0f8914922a6) (ReplayFast.packedGroup 6 0x2a2a11fc001047d0b5e000842e858300047ec42bd800253ea159c001261d0ac60008386855f026c8f542ad8002375a155c0011bc90a8e04d8fba853300044ee42958002348206ac00101a90a4e04d8d108507000427b412f813604ba13cc001145509de000955881f3000407c4275813626520cfc09b033d09ce0008eaa84cf0004b904265800259f2123c0012b0908ee00095568457026c4a34229813624d2113c0010fa5088604d89248437026c48d40bd800202f205fc001017d086600082b2842f000410d420780022b9a0fcc00112b107c6000894c83c300044a4408f8002023a019c09b0065073e0008ad28393000458841c380022b5a0d9c09b0b0106be0008b368343000456f419380022baa0c7c001167d06360008b1282eb0004596416180022b6a0aac00115f104b60008b24823b0004593411780022ce2089c001167904360008b1c8203000459540ff80022b9207dc00115c103b60008ae881d700045a140df80022bb206cc00115a1034e0008af2819f000457840c380022d02060c00115b102ee0008b168173000458d40b380022c7a056c001162902ae0008ae28137000405d408b9f3a3f02044caaf073e1ccc1d34069ab7a1f8c279406781fe094405c4065807e005a027c3512b15010606281d31ce500e610582031a5e139c5d0402fa81a0e740538772802f34c400b838900fd005e4b184e51b1a005c6178d3109ce2eec26783051af9005e9b68d8f09ce2eec6988c95040a2674435890f116220044388a7914f6133c6be84e51b1a0b6c096400f803e0962000c0ff001e0104000400f802e000405180ff01da3e3c86d834b0efe43640f1824920ea003c1f98174801f005c00080ff0696436403280a3049241d42d790db055600e40f186710cde1dfc0078c870ba231ec017808b18f900be4e6801701fe3e3c83a805304421acc00080a321b6398c194806501da01a404d90910b6600bc25986e100f21fac91d881f12161a6c294402f802e03fc7c7907500a603b47078012801f00043cb80010146005c07f834b21b2078c017824920ea436c7c78065011203b40078b6917da18941f985d1077e004c1f08bb8801f005c00080ff069643641948089009e003c5b6404f8002028c00b80ff0696436486d806501120ac49b181c70ba2138c8dd402f802e0004051806501fe03b41a5877f1f1e436c86c824920ea019c2c280ab0c4a0fcc0178013009e0f2c14940ab800203fc1a5801721b20ca4007800106520472045c08b07c2004a033c0ff00021dfc359834b00ca1eec1d5801701460ca415890db21b20f0c337824910d6219c4298067009e0144017844f0c4a49ec65c8c6f01360764af18cac80cf0f0c437889f078e0f2455e90c7070211b42e88a9f15260fdc53a402f802e000405190db00ca03fc1a58329078621ac429824920ea219c86c866f1f1e1dfc3dd83ab005e43540288e37105e21f4a7b84a70025014609e86d10a521a6c185404f802e000405190db01fe0d2c15580391f1e092483a805321b216bc1108585011220743f094ab047500e62fd85fd018100be34a86990a51005e00b82490001005e00080ff0efe00bc00b804f000203ec080906105ea14f402891c2805f005c07f804f0002022407d8101007200bc7bb84ad29120bd41718fc119821a9418b40398002040407d804f0072404417a82e3220a43e4028c6a5062e40a201cc05301fe013c3708001011203b402880d9007201e2028c41902e9013e3c8800080831c443bf403986021fc41a388e70a11005e00080ff0695000607f8001009e0962000c10101f60aac0008041002600e407f808901da089c126812b00ce00bc0af803b002e10a45de86e900a202ac024810d006601344e8955f089e26aa055c0ed20c21c9c82840518202022401c80410556093403380ff002e10a45de8acd000200bc0b082b1004202ac05681e10f7e1b046ef4017844e0aaca5780170092030a00bc0b3002e00e4000804105560934033802f02be03ec00980ff1e1a4004028845728d611cc06783d881670aac020824d00ce00e40448a6b1779019e08080fb082206340338757015a02cc069407785de48f2034c6252aed000607f804f04b20aac020812b002603b40348067005e26a40004067831a019ca574069820203ec009844f015a02cc0348411031a171c3ab8a6f022e29c2034c0ed2b4200ba020c041007214dc00f8a5a808314dc01c80ff05560964020806901be007403b80ff01da3ddc83090012482414206fc0390a6e03fc1558259008201a407680771eee4184800924120a252bc20d87570936037c0258101015a034e5608a6e80ef03fc03b4069851a014407f804b01f6040404b80ad00d201de0af811280d340041ec82852a26521481e856f06be29c2020c041055614dc01c807700d202d6230809680ef03ac0448b5716e60f6418e80eb01122d5c23b837300ca188c5bf936326262de2034c10101d6012c02080ff04b208c4b56853700720194044865302aa21bc433886d1022210447d92e9052a0a640e481d101a601dc5ae8b632d4e0af4b2e80b50f1a1e540348165032606cc2a88be916d214645b3407781fe1b8403280ed07b2051403b87eb0e86063c17786250862433a0aac0650ca603ac025804101fe096429b80390342212442088cf11ea05520d0c0650ca6)) (q (ReplayFast.packedGroup 6 0x203c8808eac808334f469f87b9015a082c2a6896511a60744020417789d603de0568d2902ee03dc03a84ed077d03de01f8d3f1a7a02b40bb82d71a861ebc10580cf18fa35847f386af29ca03dc4698d3703a20abc0204177858a02b469e8d291a82579c46688fb041600fc69f82192d6a26140bb8cc90c960ca469b80e90b4e0f9c16c80bf053204bc69c42c5815a34f46948d412bce23343fa88cb11621ed410583bf00ea013c4d294e5065222b406280cb1a6e33247fd86691ce23872020c4d31a7202b469e820b1a7e574446688fb119622c43fc83bf04323324162866909d234a44d282d70082350c63e878327690b1637480ad1a7a082c69f95d1118e225c3dc8d37019a1944a7292d907d60ebcb5e97c319c6004c1a083de84330a3c10c42af80da02b407b80c501962884664942100be02140cf86ca815319a4074823d284611f4bc18267066a02a47c48f83036617bc0e241b383660b1415742e9807e0862173d7ab2ba21e0c37c42e18ba21ecc1708901122a5cc4b4f42e18ff220144d281d327f90b6636693c103a6259216bc4e90f7e033c36082d3828631120a5c14b0d82028c3b9414b8d82052a163c2df063d0ae61c58c20854b09dcaa94263867a0e020e6c16d039908ee06782a4841b04c49554039841200e20f9c0cf07d9060606787728003033c000402980525d420b9c54303e5053638087248253157419140b1857a47e200ec07509fd005e208801d04aa060406781310162005c2278128816302c43354129803a05bc2088aaf002e0e7400e8411007e09543a08181019e04c405b833f0492266413386e101ca0a741a7817308122a340a6812882e7144c15c95b70b2e02d425682fb136a05cc639401d807e060410684ed095a095400e84e70f9605bc0988461067e086423e841113fa566c5578f0b01ca28ec11d401d803a08ee6fa859705f60ae2106c25509da0604098823b041a411426a8299102508ee20884ed030205bc06781311f92083423390452ee22abc335420da09a48f417d95ca83d3470c20c8fc082cf2e2418782a881f34a444cf40cf857a019c014821908c611f204cc1890a32151a035c0f9041a033c19540698d4a1d7418c406780d2019c16387690131019e051916300d200a43528ab90132059c035806682cf0c6415e409980522ae42cf96090ae65a72035c0290696119455c801f085213a40418daf05a60aac04c94ca80cf007c014834b08ca04ac009844f00d2028c035821109620f5c43f87f102ce019c131811588e604520b3c0a309ce13945de90a1022b11bc819406b80522ae4352859f0146126c18c94e3226d01a6051806b014607a2033c23b05ae019c08a842280cf0b5c03380291f52108c16b823b0496028c0b3806919990b5e16b80670052167c26e42d780ce00a416c8daf05ad0b6611d837905cd0b5e146823b0496028c27995bd055a12d424880a305d108ee27682d70706019e15e86350c7a092c12b828d0146019c15682f704760b6425d84f305c2129424882e9859e0ada170c4b52b520b9a11dc06704760b4caa24067810a0b5c169806685af05e421142c781460b0606e8f48857b03740518f49049f00a41a540a5814a0ba20cdd02b0335075e82f82fb21ad068e0d282e081ab2abc06a41778ca25a7a067c209019d05ae2ce816b058d050616e9020808f028c05f825305320954124803f002e011c000875904ce05043af87650b7e34920a0c03f049202fc05180470002099c00b825304aa1d6414c87911a4a15c4160959a808f005c01f82190492095414c8253008e1c441d0904509a2128ca308759212e103a023c01709c600fc1658791002e134412a803f043209cc14c82530eb2429c0eb4035955e199c542840e802f011c01f824904aa094c3c880a3002600d400b894120c63f9c86d9203222e0bec0bb824f0f6d00661809488802f00fc12480bf014600041338019006a050c1e6801704a61e44370821904aa0dcc1948ee31c321894462830708b215bc3ad9637057900d601f80130492095414c8253017e06e43c881bf0146084491e95cb090e00d400082672a42284c28397dc806b02fc0df81b9090e006401f825504e60a6412982cb02820acc51d866305c61ce200cc03f0432092412a8253017e06fc1b9936d0aa21e3404b8019017a00d40d180e9053a0b5c1ff821085af028cb61894105ae33440098fe7222e087426542bdad86334400990631fce4edc8f341a3807e02fc0df85510f1a025c56684e726da095413982530f220dcc0518329155e0af412d81a30b4e144c7dc801712820b5c145883b10da52cc4628d288347028cacc8e9f0aaa0c445638941139d00be0d197928003000401740998002026218fc00118950666000819881c70004071409b81360c7a1b3c09b18990d8e0008a00839b026c0e6435781361e621a8c00109290d2e000837e828700040a143398136283208ac0010229015e00080568667026c24f432b80021baa191c0010db10c7600083e48593000416440fd800203f2053c001014d059e00081668637000462842518002094218cc09b0a550c5e04d88988617026c24743098136258217cc09b080907fe00081fe85ef026c2ba42ed80024b3a06ec00101b907ce00081f285d3000461c42e780025db2170c0012c790b7e0008c0285b7026c70542d98136) (q (ReplayFast.packedGroup 6 0x2314011946a806b010c13b842500b65dcc00982bd082211dc462946a804745244b4805a800b04ec0548023000a49ac9d5809f04e649b405e93f702e900160c081c1036a02a49d580cf24724ae405b809f00460ba40028255049a4cd408589d9011e0b32002c0a9275606040e080b5004606fc0dc82e90852001401a9351025504ee011813b013e128c341413b816a02a406787410822113c0a3801328d6016c86d908302763e3a0a3c0b7019e007c05a80a70152008c23b875f0eca07044a881bf03720ba412984290b7e001455880348153000494c4023804617bc0d180a7028e50343af9299056602a20d1c0b5019e1692011c2e90cd20f441fc8229028e107c011414785d219a41e883f92e361b04053940d25320acc2e280a90eca051c58040a9814e12c416a402385d203a411d81dd0cd20f441fc8229013e008c5608f830346059c05441a383ba07940748669170a29440e293aa80470ba433483d107f2033c19c878b01d208ec114809f004605d405e8221043607bc17c41878c1e0ba20bac0b703e6033c3b98047056d04ae17480cf257207b415083270cae042e0f982b6812f03742518366811f15dc24e844c80b7016421090c70216007c025812b002610440c382530496428483a805b089e093c04b405b803e43642d683a907b621d491b832f1175016608584b100b2017cbc98157034e5b5c80083d50216007c095804304a200cc081805b179e21fc3fd817480b7113c6034059a00209440d383d50216094c02181a30352023c02d805901aa428417590ae835340040d383d50216007c095815706ae040c3839544834f012c00941a3803e08420c3c03b1f1e042c25896d682eb3a24093410b81ba06d204bc52f21b5012e256804a8123150486d404b895e3d24124804b20ca0a34903911921ba00f417a91c71e92094c1748fe904aa0a3c029920512f226d400d959a809712bc0eb8175012e1184227804b051a02441ec90592002418c113809d05d20a741428749034a40f455782210942417427a810b1c2e4092048c2fb012e118422781d5219e1d242fd84a121aa1f6427a88a7111a2304219852d0122068a0bac09708c205d40ea900121ae433c2c68749030e17fa0bac28d1cba025c230844f29a21d2421385fb18e606d4200412384422aba090c1bd0581042600b8168810f064c311820680a300243118064806323f443f87f1024606a40d395a10f1e01ea00ac1230f76156a004c009177e0fa42738d8a801300240ab83ea801305d410183e91b1601940048d350f763bdc04340099a6a019400a865302ea20244338841122221ac42994090f760ec41018a83150200c4b6585850b5e17f408486e900120144986410980ca05d400a83e91b162a0c5408d910212021a00ac3e91b1600542728d90802b05d40328d35101221ac3dd8cd500de01c410183e91b162a0c5408dfb0b9a0fb4619821307e65c0c1a18cf7047a336c1f881d3110e1e8c090801487e301943dd817519b64efc0628d7907e248441318b871afd0fce0638cda87db06940ba80651a6a2024437881110d620041cc957287d334d42f383e907d734d419b8bbe87d313b40ba8d912bce234c43883e924a634d21f4c17500ca4e9c02e43c1840a0f0443588011372517a163c33d027e0764a2594b7004d00fe01f82c6815300fc05443e5807e5f82071c03f01c50b2e01f82ca838f00fc0e3407f807e01fa1f1c03f08150f8601f843c87bf00fc22443d7807e33ba18ec03f06390f4601f85a6863700fc18d43cd807e274a176c03f05d90b7e01f82de847f00fc11f42b3807e0aca1e5c03f22e10ae601f82b8879300fc6b043c7807e280a133c03f04cd0ed601f96b8876700fc68143af807e596a1d6c03f0f95081e01f8206870f00fc5cd4385807e2dea1c1c03f1b750e0601f8bd286ff00fc5f84379807e370a1b8c03f18a50da601f8bea822700fc089410d807e04321a6c03f1abd0d2e01f8d58866b00fc5ee4331807e2e32195c03f16a1030e01f80c2864700fc5f2431f807e373a18cc03f14b10c3e01f8a5c860f00fc5d642e1807e353a162c03f17e50abe10993e284bb3e3c86e90830a5e435c3a4813a843328241a690ea82ef12c401640ad86e602b209cc3130e7d04b605f8299008e2abc26387d481ef0dcc1a38f9d0a0a345c12e821306da48fc5c4408b874e022a056c14b1f39010619e82052d62010449c812c80830cf410296b110de20447d880411af202b49b68c29071e03dc0e88123035903de7d880411af202b49b68c290f763e7a056c25f1ae50106311833d09bd00a602081390aba00a469b80f71a7202b4198877d09c634a209cc1771a8201042a180ad1a7e086426d813906620abc69484f905c10abe27180408433069405f417789ca010207bc4cf008300fc0bb8041058a3502020c3bf055e34e469e80ad01ee34fc3dc820b0a9a23343fa88cb1162086420894630082338c76c94551065010610c8cc9047a01040568d3d077e0abc69c8ead090634fc3dc820b0a9a232c458946307ce086466494e11a6e1f5c3bd9210808331f41df80ad1a7a082c05f8d6102c6010402742c589d203da157c4d101ed01060b180ad077e01c40378d3d1a7e1ee407b820b008235044b2836305ce074c06394d309a20efc69e80f71a82562c46588b1082228f45208e1d1a72) (ReplayFast.packedGroup 6 0x41c388bd060d01ee0178045058a00d41b4807b02c653b4183407b805e00d41b4807f065626dc1834045810e00bc01a8369041601fc30585210c4e09c446480cb019a22541c28321070100d622780bf042600bc272837f00fe016c1628627010e0ba41f08307133a0e44a14886b10de21a419188530fee20e40cb93b905160e0412d866901d24844a1184cf03ee08c41d983b5061a0cc2017c0ab008a02c431280c1005e000401a807b1762035c5d085d1227223e448784cf174e1adc48c40d7808a02c4060802f0002138c01a407b86920ba414787b30dd2021c06b886d11f619e433b864d0ba201ea06bc95308ea202203dc20910de21a43fb883901e603d400180c7019201ec3f5868f04d60e2414540358c4a0ac45d58bef07225b443c08752805f02c406087b30c4a021c022802f00b6058c4c4898d05622eac5cc83f316fa2024b658c1519b60ddc00188670ba2173c064807b085a21643f582bf269500be05882e90182021c022844f01ce0dec01a802f17322e4c65285d109c62e52017c04501620304174844f01ce0dec01a86250e4600bc3a98baa805f02c4060844f01ce0dec31280d705da0364194826709c6038c24d91c50ba200bc90195312b2d0366058844f01ce0dec31291c5008e468206bc0b101820ba422780e706f600d431284e301ae326c04385d101de44e42678ba721fa23e206bc6e9171d00d63d986e90c4a021c5d88b9f04124d0cb8696d110ce1e043258859101608f4124803523410306022808701ae0dcc06c80c101da2eac5f787bb2e1a050c1ce86c110ce04ec38e8b9910b22f8c9f58b8a81db011406c84e50181036604380450162035c1b986250f5a03b45f68baf04124e844ce8ca51d065b440e9886b10de162c3c188b10fee133c0798bdf00060362076c4e50f5a021c02280b101ae0dcc31282b117565b449d0899d194a3a0c3c181d310d621bc2c588b10fee03cc269800317b6036649584bc81af02c4312844f01ae1d041cb80e72389035e02280c1029613945f740c197ea016c5f640b1808a2da405884e516d902c6227804516d2016c0738b6f0c4202c402d8b6f16ba0e348e240b18dd201145b4805b16de1884043837316ba0aec25483cd02b5011617480c1016202ac0608045010e113c312931f019e2f5c0b191a10f22011c86d906305ea4712058c625019e14848ff40458182189405581a5089e011433480cf010e11f4a10975b016a02f400980490a62418cb8f88cd098223ec05886010cee0d4c17e4045818202ac043820b01ae01145f0816301b2050c5db898517bd03664c080c10c4a021c98f80ab04161ee4208813b17b214547b18493246220543c388c71192074406380c900061e04327864d11722254281850108ba16240954045808a2e9a06bc0c10c4a021c22780d901ae22bc42140d9819e082c23e942105325e4c05a83e728f24c947f3801305b2480c88b90db083208e206bc087018202ac20880d70a4211f40029729010e082c16c84e917e9035e312931f04161ee49708493246220543c388c903a6031c06480030f06193c3268839112a046c22e845b0b1204ac2158719097d0306043820b089e25ac0608b6f16b61884305884d119623245ab88b1112a117422d842b01ae104406c84690fae0f9c1fb8b6504e2143c2ed81d3018e03242c987830c9e193425f9283000604aa06cc087041603045b7860b119a23ec31087b92e4a2d8a06bc44f01822d6c5b78621010e082c30588c9112a116c215845d118e225c4268b57019e2d7c23e82992f262d8c7ee92d9082e19ca060c0ab010e082c0b180c102862d7c4c28b6c818302ac3dc8087027600145b38515288e20545ab80cd08fa2d8a055c44f017d021e060808701ae036405581930726051c95b80fe8157016c0764087810e02ac06b80d90a32147c07f805b0325021e10380ed01f610dc0d0865101ae03640e7805b03260e6c04380c103fe5b4207dc0d7017d03b607f80d701b2073c1ca93130181035e06b84e902c1035e07681750326051c07f81610182035c26880fa82eb051c07f800103860dd40604161828e0304158816102ea064a0b0c161028e03fc1038163028626140764175828e03fc1c69312828f016c0c9820701820e3427280ed04ca1adca59886b121e138c37b8160821f008c087413b800a5b92095c485111210d208dc21f04460a22082d4412bb637ec2d78104821700149be40899d6e014c66240838f360a7cb0640698f6e41e2033c6bd0d8200ac283895703ce199c5fc405b8f864f140ee81df00b6033c0338083099e138c51c80cf08ce027c02d93c503b61f0c251875f0fca01a42df840708720a8a034c7c300b6020c51c80cf08ce4f140ed84a30fca1af4361802b26da0c5ca66895680cf02243b5405b81064f140ed87c309c6133c085806700b61ccc94d92a70ede01a4153405b80b6019a085c083099e138c51c87c308ce08cc3b8939f013e016c46b4083a6da02fa02dc2e928424c94133403594fe2e44686402380b6020c1298035089e108421284110216118c13a80dd0236004ca35802326c2254208dc09f2a8a118c2278a690276046c38b812a8277027caa281ab04960ba4a108291055104ae009847728d5042e01a80cf2c39023e2af9048806b109400982bd0086104405f977304ee094c02d80350382)))) (q (q (ReplayFast.packedGroup 6 0xf5c065804b2b2e14cc29d9202807f00840038045002e00fa022c37300420164106803e8043001c06080450042012403a80b300e70e440754049975e0e445fa4021819e008400380c1063a011403991c4808b011400380c1063a003406a8267009103565ce807506fa0722022c00700b6030418e802105d2033c00680d504aa0114024921104de13cc79082a30ee5011601080cf0089035601080cf01aa01163b98045007d035606a802123110356003805b018203548cb826500ea27ca06ac163007d032e02c80cf07ae3f9a060c05900423f0404dc0cf0221008602c8021013600347cc82e9051e3f549eb882f10fa033c7f3804b01ba004c7f196d71ddd026e174800706e6008418e9421009301240598087035e081498c865110de5b4446780730a96016c0c7404980ea2ebc9a38bd48043012c17480c1053a008412a8059000e032c279805b009256641d383a1208a531c563826d0135012627982e901820a74010804927f6035c3c580d517cd035e02d94c717f5032e17480c1053a0a7c01084c1098e131426780cb0a0e12d45fd81b72985032e174829f001a0eb423d404980b609b402483028183008412a8059000e01ee0678cd1028a10640d340738c46071c03a80ea80430164006825905d2146c010800d00b2003c5c780dd28d1008600695bd026e1f540108f670485016603d8257000e01cc02c813104a60034025821107a6253a02cc00700e6083c09880c104a60e744a88f49044a095c12982e9001a084402c89511e920f4c505801b149e41143a540c180e601ec084800680e75e4c02f8257000e012c108404d810202145108179033e5b7c16a403f87160e546114007800e0034174803f009a03a41a8847d2842099c21d805f04f1013601f800706a2013401f825705d20a3c003805b00120144032844f00e60e44058c18d1a5600e40924073819e003485a91c3221206ec2c580732369013601f800706e6013427780fc809b0ba4003805b00a2019400681011a6600e41f1886310d235dc41c921104b60a2a01fc00700b60024032803f0b96139406581008093084c1d2403f801a0964003805b00120144067800d04aa00fc1298fef1f363e542d783cf11c248dc174828f22f64f5c11b8397009a3f6c1808fc109ce0e841a387c7170613ec26c8136807f00fc080800700b600240288065019e0034699803907220f8c43688fb2272445c0f1805c807f1394003c0cf001a0124003814300a200fc12a825301623e5483c90e700ba1c446c940b18092001c0a1803f04a60954028822d01821e4405840c1809200fc003814300a2033c17d8711240d02c6067800d1efa41ac02e9012807f0124003814300a2033c01f801f0162050c09880c1019e014485485e30bda0034b81832d216a27d41e383a1298e07b409481b28183007c0a1800900a2033cb8181c109320bc48e6403f8092001c0068259028601440679703059200fc27680fc807f42d48c782ef2079001e02480070d82002402886b307320194035803f0f0a39f201fc03f00c9001e003825300920b5c067805100ae02c610c90a907ea46a202ec2e9051e16bca7740078092033c02e82e9015a0a3c40c80cf001a052c8e18fc100a242d488483cf000e3ada02ec0cf0b96007c12a830b00a200241cc806b00ca033c8ff920709521d146978201182d0126032800d1b120404060804900ba02c461881f50a461cc46b7843f01ae09642e5851b11a235dc0c3931d04f5035e19485e71a6502c605880c080bb04046c4806500da0ba4699828f00ba2df2060c06502023624105800900a2035c060806d123e033c129805d2341035e08080650b96032e6528d328183003412c832900123624af78d328163000468f40499b120404105806525c24e94699805d29d900fe60b85251a5d003606782e905360a8412582490162012c024801f007e030405f8aaf001a2a1483e400dad8603740b5812d0ef2452400988c5001a0f62060c04b007e119a05ec403026a106473d91c322b609fc86640b1819e0ba414d8476809309240249162806702dc057803280930374174829b04820bb418d824d049200fc02580cf056e376c2d282b706ba185cb13403f819e092c01f84610092004a04fc4eb0069012602489d707b200fc230824d2d86113c024816b013e275c17795cb001b0bbc5e7887f0ff605144ae8e6302be1c7c0068031024d027e12489d7229101264eb80cf08ee027c141403f817e0c6c12582490162007c16f80490496092405889d7013e09cc55782ed007e1e4c3c4875f15861cf41d0403f803e00fc05e876509460f9434184e71d3e11fa05ec7a509121bfc17f40498496092406789d70806394404f80bd017e01240a4815f02d200ba058c249013e02f40248a1f05da027c05e804904e6011c15b82cf0dae112a017c02f077d02ae0288c991922055403281fd02c901ee01180f0808b029ca06403580fe00d40228323010e0da4105807b058a516c469887112a60c1a03dc07f006a0114191807b0656058c1b495d7060d01ee1b4889b060d011601a836900fe00bc1df8087060e1ef4022832b071e5c3443787f728aa0e0498e88bd070d0116183807f006a0da402285b7058901160438de306d100d602d82c5010e13941bf8307099e5a4419a402f805e0114162803506d201fc03d85230656) (q (ReplayFast.packedGroup 6 0x1c20881f103c213a426880b301760cec08c402782ae0ac420880b903f21eec27484d1031e045c19e813f1dee098c0ec83c3004e0154435886f006e01e4458890f113e1faca2597230d22161c068403f80620ba4003803f069613a4268831f060a0de201fc3290062055c03582e9000e033c01f84e909a2356c6a683af027e12040fd87ff105a1ff40c281890d663cd445787731aa2512c24183a2807f0ca400a803180d60ba400380610652017c27582e9000e027c01f800d00b2484412d828b050e11f4208802f010e2eac99083b90f762f8c4378189102200c202fc2e9000e027c3dc92fd00c600bc02f931326422ea2031c2e909d6001a030c2e9000e027c028805909d6017e3dc808726260d8c5d2405989d6021c5d593bf17a1014617480070093008c006921106d6071201fc83d1076233c4369319007e5c7c2758baa807f13ac043403d81be097c0694025969e4c4c5a440099d5a0024b4d402180de057401b8d491a8e351452282e712ca3ab416c8e3f018e4402004c48314c9001e01080cf009600fc1298009004a03740038ac700361de4bee803c800f00fc0128021008e001c3748049068e014414e809d003621e4279805b074e02dc0914051800e1ba40108049068e094c01f802500960024067800d24221de401e81532f6a00ac1d390452c6e2aba024c02104a600fc0128009002e022a010c03f004a012c004800d04b203f401092110083206c108403f81ba017a012c025018100f600480cf026e1de201cc0cf00c500c60d68f2d007a0eac312861f16fa02d401880128013001c374803f00ca033c036800900c2063401c82e700b2480a004c049000e1ba401f80650012014402d80410bce35cc08e803926822022020c05b00ca063469589a71a5d002600386e9007e0124032804100b60024058805b00ea00240328391267901d60048065000e194426f8d2a80db172c030800704aa172c03280cf00d9012600386e9007e019406780490b960954030806d831a00e417391a100b301646974061800e019433d85e71bf6202404384e7023901260069211000e1ba401f80610bce0122030c47d001a48440128373000e1ba401f8065031a00e4030854305ce010402886250152386410a9321013234b2030c00d00924842020c5cb051e0034030825300824844012804906e6096c0329313031a0914b8f404180ca001c2e687b30dd2033c00680911fce445c0448eb700a6055c41784f30fd21fbc25b948100f21d1c0204061800e1ba401f80cf234101060208d2a80930094010829f053a0034022804900b60e84a6383a706c209b41af821314a207dc18a82db016e011a024c0071a5e0474104804900a224240044049800e1ba401f80650f660dcc69783bb10ce216412d804909e621e41ac936103360ff2024c37300ea0cfc1ce80a92dca33c468d93eb1b0100fe14780e0804b00fc0ab8021053a0a3c003806110e60cfc0b7817f02f60094627806d002e01242e882b880db0034025816b00da3f0481e808921ea0b8c839406d935e0df41c4861d1a1d0186010804480b3016c028403f8042011419480070dd21e44025803f04de0164030805b00da1b1c3c9831306da03dc3ed8c4f032a3f0481e86b303fe060c78284191e7501b614e8021008a00fc02c806100b6012c3c8829f000e1ba4006806d02ce1f6cbc583270d6641140f29599055e0db40bb8c2503fe02ac38d806500121d4c7da406d80b607742a78bfb249204e2030c29f053a001c374800d09e621e45c386e506ca085c24480010595016601080452906001a02bc15120e900fe00386e9004201141a3809d04f615dc2b3804b053a00840228791000e1ba4006803f00b613cc43c8b8702a6085c053823a807f001c37480cf0d8a345cbef91c31f820d6c20c805080430b2414e803f0332008412982d506ca010cbaf82a50042094c50f805900ae5084a6684a30a15015e25680cf08cd00fe010805904a60a7413d857705920b5401f8a21055a0b4201fc1e503b60084129829d000e1ba400682d502662b04192878b039a15440874021853a008403080fc8043094c14f829d074e530c55f8057073e016c15b8a2104de141c36182f6800f001c2768020800f0084036800704ae00fc1998257019e051201fc2e9019e0a7c0a24007807e003400380fd04b1001e003825300f501b6003800d00da01f412c807b80f6008401f82e9053e02841b08a268143008401f82e9053e053406787bf05a501f601f8c1300bf095400f8f48808b003412c403f8042001c01f82c90086094c16a8a1f003e094402587090dfe084402282e900be04dc2709792807f003401f405981420292022c00d100e2c0a01fc03f001e458a01fc2e90096008400380cf04aa1c4438a8705068202f403e87910fb5008600682e900b2008401f804501820a7400785c1143d03060678476808b00fc022802100b20ba4067800d01ba27bc00780c124720aa2060c03f00b20374006800f056e09641e5851b05d20a7c1ac873b04f500fe003803f0042016412a8017067e0124045c07b00eb0ba414e8abf10e501260248fc0808b00fc0108059000e011412a8017067e022c1d38049a38610640bd903d215e0bec02582ab1856597c0c14045808a012400f82f28093003402c8258808b008402c8007019e25dc0f281ed0456) (ReplayFast.packedGroup 6 0x96400680dd006900de01b8e6d1d7500fe017900f20921c3c7b8403d805e211a01dc033005e19aa01bc02f219607a41ad4035805e11cc7db903305ea461c8e1841924a100ce06e8033005600d401b80090cad00de01a8033002a1c44194802b06e60e9c0058031002e3b8201ac033003e00bc02280131cda00cc00f802f00ee5afa014c411005100ce7a48047089e0dcc00d82b3006a00dc019800128d500de032801502aa32349df8c7a806b3d2412a8047089e028c93c802f02d6104400a822f104e21f40178b19247a0a5c0094033882200cc0008249006a1c3c12a808e806b443c17d900e806700bc7b882fb1fa100c61588026805f008c02582c904a6045407e84e70086091c510837304ae0ba400a80e9103608447714029802a1f72013c47900fd0086010903c804b009417a8182804b050481e402185c643d200ed0c300d2439a00cc143002301fc14a92d7192632ec302801d1905002e02d800909ce0d1a004c311008e0e841d382e9058602dc1a78aae800758645ae40018046003406e803309d20ca4005800909d6016c0108001000600d41ca8b4f0e522d22001c4eb00160024000805b000631da000c05b0012000401880248003002402d8003007e0dc40008c1e8017008c013800b001a008c01482e9051e033c208804b2d8600448e18fc1236a442401e8eb680231044011800d019e0ba414780290016012c008825909d61e44023801920260bec171911b074e0e8487d802f29110066011804b001a09643c8816b0822033c174828f0052002c00896c309d600dc8ee8fef20d6014c17d803d241a006411a4037808e113c174828f019e16bc01b8fcf07b60ea443a86e92a960d1a01bc047089e1e44174828f019e3adc02e882f0dd221f447e8ccb074e0e841a3802f858606fc05b826880235b0c12c90b521ce41e48618f95008e3adc22784cc8017069c01482e9051e003401780370016470c0a8907280170ba4147802f082200340118259006e002c02980cf2d8a011c22788fd10ea48dc11a83010cad002e06796c505d20a3c00690770f22011c7f9844f11fa21d443f868f0ff6012483885fd1c8600ec1d383a1034a0d24135800b002202540499699024e080c0ac853480930ba401c83a6806f00bc006802304b200a4174828f006e470c0a88e5701b640f417d910b0e22457401484eb001a0b8ca44827d21ea138c94a836506260b2c244403d905e21f42654037805e00ec06796c5001a008c12c82e90822011c22788fd074e00e401b821d19a100de140800d21e100be006802304b200bc3c880368073011c05b80af037245741aa829d0246294201bc02300523f0406781451eee006c0a7402f80463e3a014c029019e012c006802304b20dcc174828f0f22004c04d8039005e0a1402b402fa1b60bd483140298046009e20f82550241008601380868013002400ac00705d10026004802100520014067804b118900260e582e9002a04c4003800508fa016c010802f09d2002200ac2e9000e003400a80370042011a01bc0230067003c7a4401580960ba40038023006605ac002847d00b6052c00480150f7600dc268820f20860e247e0803d04aa007c50f403d8f760eec435885305d2001c208828f019e0034b6191c301121bf48849103277e1894ad04037810e05c45e8403385d2001c011805b02c60b94278820f20860ef200ac2e9013e001a004c157004e000c0b18009063e0e0c066867480130e24000c0090002009c0018337078621a441c886b11621eec1748007001a0f041f9801500e201bc908805104b60a2c143861f0c36087c01f89b318aa37ecb8d85cd058e3122010c0cf021500261748009004e000c19b87bb000e0f041f9807100de005409d93bf0786219c42c886b10a622c43dd82e9051e00345498a8f1b7a349c6da8dfb249e4ce42e685cf056a09841638db32bc633fc09e81050f4500560138003066e4efc00a8c4280130034b884003804e00dc00183370e51000e1748003017e002406e805926420edc1d38b588013000c024803d004e00dc3dc815705620ba4003817303a6534c08f802108fa5c6ca1093210872106c1fc82a300122c24a6840098012306c6a5851929a100863dc815702e6074ca69971f119a1fd402a80f28007012401e8027006e1ee40ab82b105d2001c001800508fa3524524804f02e6074c01094d2800700f401380372e3e232441c87b902ae0ac4174800d02e603140e994d3000600a41e492f30c960aa412d828b05ea0a22001c0370f72009c01e815702e6074ca69811f2e3e23343fa80f30006031c06483ad05d2001c20880cf001a113c02c921106d619a423e971b28420f9c20d83fb07f200cc00986a72d86040c1e288fd256621d42d287cd0d6629842ac8a4c80b300dc3dc8027007a055c0b981d329a65c7c46687f501e60124174800700ab2924010c4d10041012601380370f72055c1b1403d806e1ee40138157067600f41b18d48807b0ba40038329009100de0ab83df05d2001c2688f39069a1ed418c830f004e055c15882e1027e579c02794d31d5a5a0c1b18173119601c40378107018e22c43e894e928c5009e1748007004e044c08684e904be030a013c03705d2009c0034037806e01540ab82e9000e016427485b700790166174800709d200dc989825f00e50156324803785d2))) (q (ReplayFast.packedGroup 5 0x2c0fb8309157e0132008c0dd1e9212b4020400f800e3c6c649400989da000e00b8003000b007c1604003800e000c78b80048007033c00484e5000e0b0436086ff002213f40078003071a2202007c2ed2a3a5e4c00740178146000612a8000802b005c00a83ef003e0644a264017826e0ba200ac0210b2d004e90882e8801b04bc174400b81d20ba2004c02300020ba412c800d047a00242748c708013008400090a0800b0084850400184a6000400280090016005419480170032004a00bc02100b642bc06e82af1a2d004e00a803080170014000800b0286002400a832909ca0042005c00b0042012cae5400b8012000400a832900620004004805b068e00541748b5f18f6325cba281d9191e002cbda4009868a0014273801700020cfc00a8640800b00840048005015a42ba002c00500020054194802f004200cc004c00905ae0e9a004c00500020054194803b00610016000832909da139c0358015004d0006129801b01ba195c27182490096000405b80af05d2088421489e1000a0b2c004802d14d2345c015915d1566533409c83fb012e1f6a004c2e90072002415980288003008427584e90492195c180804b003a138c0008fad0a5e004a015d4230f2a07aa00dc00104920ca427584d10cae138c27481ff00361acc015802d18ee0e2c0d8402b874e1d7c3b2802b0d860ba41cf8083052609bc033401b8492012c32b8301003a138c27580dd2d860004208801b0ee600d200dc02102ca00dc00d825d002500de010816b06525e748368f7f07ba087446a92d6806b0084019cf9d215d0076010801d1f2900be02d8030805b00848574029a71203945974025838a0ba2010c0dd004200b44fc40218066092412a8037005200843c88034804300b40108791189d00860128791007e0082012c02d083212c401240298f2200f4023844f0f2200dc12a802d005e45d4022802d005245d2017c2e9051e011c22780370f2209240178043008b001ca354043849200dc3c882e9051e00bc0168f4f007f001c387402f805e05ac0168411083200541b78f4e804300b401082f5031500860168020807b00b4017814f1eed00ee02d83a6806f12b40194035805a00bc7e082f505ba3db2019c0dd20ae00b60258033005a007c12a9162800f001c174402d85d2001c01d8035006e0674a468885007a0924174803310e60a7407c84eb09aa00b201bc03301ba00da01ec0dd006600d401d9489006d00b60178043026e00b201dc2e9006a09241a0833f0076001e0008006807700cc01d84111cda00f417a80dd007d00ee19480330062016c01d80439cda5c0c01e403b81ba00ea01ac033005e) (q (ReplayFast.packedGroup 1 0x3c00180dd001627bc003807f04b20044176823f001a31c403584788023009400a400b80060234129824b04ae0214040817d02da002400780110026) (ReplayFast.packedGroup 0 0xc27380cf0002001400184eb0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35693 : (runProg 6 (evenMask 217) (s35693,get4 s35693 0) p35693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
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
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h70 h82 h84 h86 h88 h96 h104 h106 h108 h110
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u90 := (R u26 Z1288 26)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35693 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3434,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z762 15),Z4350,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u15 Z762 15)⟩,⟨Z1808,(R Z5084 u86 86),Z1808,Z1808⟩,⟨(R u49 Z2718 49),(R (R Z6002 u40 40) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3642,(R Z7194 u82 82),(R u84 Z175 84)⟩,⟨Z1083,Z4585,Z1083,Z1083⟩,⟨Z2029,(R (R Z5367 u86 86) u96 96),Z2029,Z2029⟩,⟨(R u88 Z2889 88),Z6252,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3832,Z7341,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1341,(R Z4797 u86 86),Z1341,Z1341⟩,⟨Z2318,Z5630,Z2318,Z2318⟩,⟨Z3101,(R Z6520 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z611 108),Z4097,(R (R Z7617 u40 40) u104 104),(R u108 Z611 108)⟩,⟨(R u26 Z1507 26),(R Z4980 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2540 113),Z5779,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3238 63),(R Z6749 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3488,Z7097,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4468,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1853 108),(R Z5145 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2767,Z6126,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z232 65),Z3688,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1161 88),Z4680,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5387 u86 86),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2943 113),Z6320,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3876,Z7423,(R u26 Z462 26)⟩,⟨Z1389,(R Z4858 u96 96),Z1389,Z1389⟩,⟨Z2362,Z5671,Z2362,Z2362⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4138,(R (R Z7671 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5002 u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2573 113),Z5808,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3260 127),Z6783,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3536,Z7126,(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z4519 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1907,Z5164,Z1907,Z1907⟩,⟨(R Z2801 u86 86),Z6168,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3745,(R Z7254 u82 82),(R (R u70 Z298 70) u86 86)⟩,⟨Z1261,Z4718,Z1261,Z1261⟩,⟨(R u108 Z2217 108),(R Z5417 u86 86),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u106 Z3003 106),(R (R Z6422 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z531 15),(R Z3988 u86 86),Z7450,(R u15 Z531 15)⟩,⟨(R u84 Z1429 84),Z4901,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5723 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R (R Z6631 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u70 Z714 70),(R Z4254 u86 86),(R (R (R Z7714 u40 40) u104 104) u110 110),(R u70 Z714 70)⟩,⟨(R Z1631 u24 24),Z5021,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2633 113),Z5856,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3292 127),(R (R Z6832 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R (R Z7155 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z1032,(R Z4545 u96 96),Z1032,Z1032⟩,⟨(R u70 Z1957 70),(R Z5319 u86 86),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u127 Z2846 127),(R Z6204 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3793,(R (R Z7287 u82 82) u110 110),(R u79 Z340 79)⟩,⟨(R u26 Z1295 26),Z4745,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u108 Z2278 108),(R Z5598 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3061 127),(R (R Z6468 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z582,Z4044,Z7575,Z582⟩,⟨Z1482,(R Z4943 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2521 49),(R Z5751 u96 96),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3212,Z6672,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z745 79),(R Z4300 u86 86),(R (R Z7769 u40 40) u104 104),(R u79 Z745 79)⟩,⟨(R u106 Z1749 106),Z5046,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u84 Z2680 84),Z5959,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3328,(R (R Z6863 u40 40) u104 104),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3451,(R Z7052 u82 82),(R u1 Z7 1)⟩,⟨(R u15 Z766 15),Z4360,(R Z7839 u110 110),(R u15 Z766 15)⟩,⟨Z1813,Z5093,Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6024,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3661,(R Z7215 u82 82),(R u84 Z184 84)⟩,⟨(R (R Z1099 u6 6) u24 24),Z4606,(R (R Z1099 u6 6) u24 24),(R (R Z1099 u6 6) u24 24)⟩,⟨(R Z2105 u42 42),(R (R Z5372 u86 86) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2903 88),(R (R Z6266 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z424 1),Z3854,Z7351,(R u1 Z424 1)⟩,⟨Z1356,Z4832,Z1356,Z1356⟩,⟨Z2339,Z5648,Z2339,Z2339⟩,⟨(R u108 Z3109 108),Z6530,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4105,(R (R Z7636 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u26 Z1511 26),Z4986,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2544 49),Z5784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3248 127),(R Z6754 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,Z7105,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4476,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1867 u104 104),Z5149,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2774,Z6136,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3703,(R Z7236 u82 82),(R u65 Z239 65)⟩,⟨Z1181,Z4692,Z1181,Z1181⟩,⟨(R u106 Z2171 106),(R Z5395 u86 86),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2953 113),(R Z6334 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z3881,Z7428,Z486⟩,⟨Z1394,Z4865,Z1394,Z1394⟩,⟨(R Z2369 u42 42),(R Z5708 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3139 63),Z6580,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z684,Z4150,Z7687,Z684⟩,⟨Z1553,(R Z5007 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2595 49),Z5812,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3264,Z6791,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3542,Z7134,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4523 u96 96),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1920,Z5179,Z1920,Z1920⟩,⟨(R Z2805 u86 86),(R Z6176 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z305 15),Z3759,(R (R Z7261 u82 82) u110 110),(R u15 Z305 15)⟩,⟨Z1280,Z4726,Z1280,Z1280⟩,⟨(R u108 Z2225 108),(R Z5455 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3019 63),Z6439,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4005 u96 96),Z7458,(R u79 Z545 79)⟩,⟨Z1447,(R Z4910 u96 96),Z1447,Z1447⟩,⟨(R Z2477 u44 44),(R Z5730 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3194,(R (R (R Z6640 u40 40) u104 104) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z728 15),(R Z4266 u86 86),(R Z7729 u110 110),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5026,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,Z5864,Z2645,Z2645⟩,⟨(R u127 Z3298 127),Z6839,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R Z7168 u110 110),(R u65 Z130 65)⟩,⟨Z1048,(R Z4552 u96 96),Z1048,Z1048⟩,⟨Z1977,(R Z5326 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3810,(R Z7291 u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1299 26),Z4749,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5604 u96 96),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3071,Z6488,Z3071,Z3071⟩⟩,⟨⟨Z594,Z4052,(R (R Z7581 u40 40) u104 104),Z594⟩,⟨Z1494,(R Z4948 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z5756,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3221,Z6712,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z749 79),(R Z4308 u86 86),(R (R Z7781 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1770,Z5050,Z1770,Z1770⟩,⟨Z2685,Z5978,Z2685,Z2685⟩,⟨Z3341,(R (R Z6868 u40 40) u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3456,(R (R Z7061 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4368,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1818,Z5128,Z1818,Z1818⟩,⟨(R u113 Z2743 113),(R Z6104 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3668,(R (R (R Z7220 u40 40) u82 82) u104 104),Z194⟩,⟨Z1141,Z4634,Z1141,Z1141⟩,⟨(R u106 Z2112 106),(R Z5377 u86 86),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2920 49),(R Z6280 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3861,(R (R Z7363 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1370,Z4847,Z1370,Z1370⟩,⟨(R Z2345 u110 110),(R Z5654 u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u108 Z3113 108),(R (R Z6542 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4110,Z7642,(R u79 Z645 79)⟩,⟨Z1515,Z4990,Z1515,Z1515⟩,⟨(R u49 Z2548 49),Z5788,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3252 127),(R (R Z6760 u82 82) u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,Z7109,(R u65 Z32 65)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨Z1894,Z5155,Z1894,Z1894⟩,⟨Z2781,(R (R Z6143 u40 40) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u70 Z284 70),Z3719,(R (R Z7244 u82 82) u110 110),(R u70 Z284 70)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4704,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5408 u86 86),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2961,Z6404,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z498 106),Z3885,Z7434,(R u106 Z498 106)⟩,⟨Z1400,Z4872,Z1400,Z1400⟩,⟨Z2401,(R Z5714 u96 96),Z2401,Z2401⟩,⟨(R u127 Z3153 127),(R (R Z6602 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,Z4174,(R Z7693 u110 110),Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2607 49),Z5816,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3268 63),Z6816,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3574,(R (R Z7138 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u84 Z1006 84),(R Z4534 u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,Z5186,Z1929,Z1929⟩,⟨(R u63 Z2814 63),(R Z6188 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3763,(R (R Z7268 u82 82) u110 110),(R u15 Z315 15)⟩,⟨(R Z1286 u90 90),Z4733,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5469,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3031 63),Z6450,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4020,(R (R Z7471 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1467,Z4918,Z1467,Z1467⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z5743 u96 96),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3198,(R (R Z6646 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),(R Z4274 u86 86),Z7739,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5032,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,Z5870,Z2664,Z2664⟩,⟨Z3319,Z6847,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z152,Z3619,(R Z7173 u82 82),Z152⟩,⟨Z1065,Z4572,Z1065,Z1065⟩,⟨(R Z2002 u40 40),(R Z5350 u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,(R Z6222 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),Z3817,(R (R Z7300 u40 40) u104 104),(R (R Z375 u6 6) u40 40)⟩,⟨(R u26 Z1303 26),Z4764,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u108 Z2288 108),Z5613,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3092 u44 44),Z6496,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,Z4062,Z7587,Z602⟩,⟨Z1499,Z4953,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z5760,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3227 u110 110),Z6738,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z753 79),Z4322,(R (R Z7801 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1788,Z5054,Z1788,Z1788⟩,⟨(R u84 Z2691 84),Z5986,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3359,Z6882,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R Z7078 u110 110),(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4450,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,(R Z5139 u96 96),Z1834,Z1834⟩,⟨Z2753,Z6112,Z2753,Z2753⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3682,(R Z7227 u82 82),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1154 u24 24),Z4640,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2119 106),(R Z5381 u86 86),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u49 Z2929 49),Z6308,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R (R Z7382 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1382,(R Z4854 u96 96),Z1382,Z1382⟩,⟨Z2352,Z5663,Z2352,Z2352⟩,⟨Z3119,Z6558,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),Z4118,(R (R Z7653 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),Z4998,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2568 113),Z5802,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3256 127),(R (R Z6772 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7117,(R u1 Z38 1)⟩,⟨(R Z940 u20 20),(R Z4514 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,Z5160,Z1900,Z1900⟩,⟨Z2791,Z6159,Z2791,Z2791⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3733,(R Z7248 u82 82),(R (R u70 Z294 70) u86 86)⟩,⟨(R u26 Z1239 26),Z4712,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2203,(R Z5413 u86 86),Z2203,Z2203⟩,⟨(R Z2986 u42 42),Z6412,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z512,Z3976,Z7442,Z512⟩,⟨(R u26 Z1407 26),Z4890,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5719 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),(R Z6616 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z705 70),Z4182,(R (R Z7698 u40 40) u104 104),(R u70 Z705 70)⟩,⟨(R Z1627 u24 24),Z5017,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2622 113),Z5831,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 Z3272 63),Z6827,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R (R Z7145 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4541 u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z1947 u6 6) u40 40),Z5191,(R (R Z1947 u6 6) u40 40),(R (R Z1947 u6 6) u40 40)⟩,⟨(R u127 Z2834 127),(R Z6196 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u79 Z328 79)⟩,⟨(R u26 Z1291 26),(R Z4740 u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u108 Z2274 108),Z5477,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3050 127),Z6462,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z567,Z4033,(R Z7484 u110 110),Z567⟩,⟨Z1478,(R Z4939 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2515 49),(R Z5747 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3202,(R (R Z6651 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z741 15),(R Z4290 u86 86),(R (R Z7752 u40 40) u104 104),(R u15 Z741 15)⟩,⟨(R Z1734 u42 42),Z5042,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2672 u20 20),(R Z5887 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3324,(R Z6852 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3635,(R Z7186 u82 82),(R Z164 u20 20)⟩,⟨(R Z1072 u86 86),Z4577,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5362 u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6232 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),Z3828,(R (R Z7325 u40 40) u104 104),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1307 26),(R Z4789 u86 86),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2303,Z5620,Z2303,Z2303⟩,⟨(R Z3096 u44 44),(R (R Z6506 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4080 u96 96),Z7596,(R u108 Z606 108)⟩,⟨Z1503,Z4962,Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z5767,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3233 63),(R Z6744 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z758,Z4332,(R (R Z7821 u40 40) u104 104),Z758⟩,⟨Z1797,(R (R Z5077 u86 86) u96 96),Z1797,Z1797⟩,⟨Z2700,Z5994,Z2700,Z2700⟩,⟨Z3399,(R Z7041 u82 82),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3437,(R (R Z7049 u82 82) u110 110),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4354,(R (R Z7830 u40 40) u104 104),(R u15 Z763 15)⟩,⟨Z1809,(R Z5086 u86 86),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R (R Z6003 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3644,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u84 Z177 84)⟩,⟨Z1085,Z4587,Z1085,Z1085⟩,⟨Z2083,(R (R Z5369 u86 86) u96 96),Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6256,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z406,Z3842,Z7343,Z406⟩,⟨Z1343,(R Z4798 u86 86),Z1343,Z1343⟩,⟨Z2319,Z5640,Z2319,Z2319⟩,⟨(R u108 Z3105 108),Z6522,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z612,Z4098,Z7631,Z612⟩,⟨Z1508,Z4981,Z1508,Z1508⟩,⟨Z2541,Z5781,Z2541,Z2541⟩,⟨(R u63 Z3241 63),(R Z6751 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,Z7098,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1858 108),(R Z5146 u96 96),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2768,Z6128,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3697,(R Z7232 u82 82),(R u65 Z233 65)⟩,⟨(R u88 Z1162 88),Z4682,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5388 u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2946 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3878,Z7424,(R u26 Z471 26)⟩,⟨Z1390,Z4859,Z1390,Z1390⟩,⟨Z2363,Z5675,Z2363,Z2363⟩,⟨(R u63 Z3128 63),(R (R Z6574 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,Z4142,(R (R Z7672 u40 40) u104 104),Z669⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5003 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z5809,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3261 127),Z6784,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3538,Z7127,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z951 84),(R Z4520 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1911,Z5168,Z1911,Z1911⟩,⟨(R Z2802 u86 86),(R Z6169 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3746,(R Z7255 u82 82),(R (R u70 Z299 70) u86 86)⟩,⟨Z1273,Z4720,Z1273,Z1273⟩,⟨(R u108 Z2218 108),(R Z5432 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u106 Z3008 106),Z6428,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z539 79),Z3990,Z7451,(R u79 Z539 79)⟩,⟨Z1430,Z4903,Z1430,Z1430⟩,⟨Z2454,(R Z5724 u96 96),Z2454,Z2454⟩,⟨Z3182,(R (R Z6632 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R Z720 u110 110),(R Z4256 u86 86),(R (R Z7715 u40 40) u104 104),(R Z720 u110 110)⟩,⟨Z1659,Z5023,Z1659,Z1659⟩,⟨(R u113 Z2634 113),Z5857,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u127 Z3293 127),Z6836,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z7156 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1038,(R Z4546 u96 96),Z1038,Z1038⟩,⟨(R u70 Z1960 70),(R Z5321 u86 86),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u127 Z2847 127),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R (R Z7288 u82 82) u110 110),(R u79 Z341 79)⟩,⟨(R u26 Z1296 26),Z4746,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R Z5599 u96 96),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3062 127),Z6472,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4046,Z7576,(R Z588 u44 44)⟩,⟨Z1490,(R Z4944 u86 86),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z5752 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3214,(R Z6700 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R Z4302 u86 86),(R (R Z7776 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R u106 Z1753 106),Z5047,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2682 84),(R Z5962 u82 82),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3331,(R (R (R Z6865 u40 40) u104 104) u110 110),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z7055,(R u1 Z8 1)⟩,⟨(R u15 Z767 15),Z4362,(R Z7849 u110 110),(R u15 Z767 15)⟩,⟨Z1814,(R Z5116 u96 96),Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6026,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3663,(R Z7216 u82 82),(R u84 Z186 84)⟩,⟨(R (R Z1100 u6 6) u24 24),Z4607,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2107 u42 42),(R Z5373 u86 86),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2906 u104 104),(R (R Z6267 u40 40) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3858,Z7352,(R u1 Z426 1)⟩,⟨Z1364,Z4834,Z1364,Z1364⟩,⟨(R Z2342 u110 110),Z5650,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3110,Z6532,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z630 15),Z4106,(R Z7639 u110 110),(R u15 Z630 15)⟩,⟨(R u26 Z1512 26),Z4987,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2545 49),Z5785,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3249 127),(R Z6755 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7106,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4478,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5152,Z1871,Z1871⟩,⟨Z2775,Z6138,Z2775,Z2775⟩⟩,⟨⟨(R u70 Z275 70),Z3704,(R Z7237 u82 82),(R u70 Z275 70)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4694,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2172 106),(R Z5396 u86 86),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2955 113),Z6346,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3882,(R Z7430 u110 110),(R u106 Z489 106)⟩,⟨(R u26 Z1395 26),Z4866,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2371 u42 42),(R Z5709 u96 96),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3140 63),(R Z6588 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,Z4152,Z7688,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5008 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2596 49),Z5813,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3265 63),Z6792,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3559,Z7135,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4524 u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1922,Z5182,Z1922,Z1922⟩,⟨Z2806,(R Z6182 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3760,(R Z7262 u82 82),(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),Z4728,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2235,(R Z5460 u96 96),Z2235,Z2235⟩,⟨(R u63 Z3023 63),Z6442,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4006 u96 96),Z7466,(R u79 Z550 79)⟩,⟨Z1452,Z4912,Z1452,Z1452⟩,⟨(R Z2478 u40 40),(R Z5738 u96 96),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3195,(R (R Z6642 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4270 u86 86) u96 96),Z7731,(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5027,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z5865,Z2647,Z2647⟩,⟨(R Z3316 u96 96),(R (R Z6841 u40 40) u104 104),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7170,Z139⟩,⟨Z1049,Z4560,Z1049,Z1049⟩,⟨Z1989,(R (R Z5341 u86 86) u96 96),Z1989,Z1989⟩,⟨Z2855,(R Z6212 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3811,(R Z7292 u82 82),Z349⟩,⟨(R u26 Z1300 26),Z4750,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5605 u96 96),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3073,Z6490,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z595 108),(R Z4057 u86 86),(R Z7584 u110 110),(R u108 Z595 108)⟩,⟨Z1495,(R Z4949 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2528 113),Z5757,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3224 u110 110),(R Z6731 u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4310 u86 86),Z7794,(R u79 Z750 79)⟩,⟨Z1782,Z5051,Z1782,Z1782⟩,⟨(R u84 Z2686 84),Z5980,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3351,(R Z6870 u110 110),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3458,Z7066,(R u1 Z14 1)⟩,⟨(R u79 Z788 79),(R Z4426 u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1821,Z5129,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z6107,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3670,(R Z7224 u82 82),(R u1 Z206 1)⟩,⟨Z1142,Z4635,Z1142,Z1142⟩,⟨(R u106 Z2113 106),(R Z5378 u86 86),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2921 49),Z6292,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,(R (R Z7370 u40 40) u104 104),(R u65 Z446 65)⟩,⟨Z1371,(R Z4849 u96 96),Z1371,Z1371⟩,⟨Z2347,(R Z5659 u96 96),Z2347,Z2347⟩,⟨(R u108 Z3114 108),(R (R Z6543 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4112,(R (R Z7645 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1516,(R Z4991 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2549 49),Z5791,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3253 127),(R Z6761 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R (R Z7111 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z934,Z4502,Z934,Z934⟩,⟨Z1896,Z5156,Z1896,Z1896⟩,⟨Z2782,(R (R Z6144 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u70 Z286 70),Z3721,(R Z7245 u82 82),(R u70 Z286 70)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z4706,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2182 106),(R Z5409 u86 86),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2965,Z6406,Z2965,Z2965⟩⟩,⟨⟨(R u106 Z500 106),Z3886,(R (R Z7437 u40 40) u104 104),(R u106 Z500 106)⟩,⟨Z1401,Z4878,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5715 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),(R (R Z6603 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4175,Z7694,(R Z695 u6 6)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5012,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2609 49),Z5824,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),Z6817,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R Z7141 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4536 u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1930,Z5187,Z1930,Z1930⟩,⟨(R u63 Z2815 63),(R Z6190 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3764,(R Z7270 u82 82),(R u15 Z317 15)⟩,⟨Z1287,(R Z4735 u86 86),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5471,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3037 63),Z6452,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4028,(R (R Z7472 u40 40) u104 104),(R u79 Z557 79)⟩,⟨Z1468,Z4919,Z1468,Z1468⟩,⟨(R u49 Z2509 49),(R Z5744 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,(R (R Z6647 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),(R Z4276 u86 86),(R (R Z7741 u40 40) u104 104),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5033,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z5871,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3320,Z6848,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z154,Z3620,(R Z7177 u82 82),Z154⟩,⟨Z1069,Z4574,Z1069,Z1069⟩,⟨Z2015,(R (R Z5352 u86 86) u96 96),Z2015,Z2015⟩,⟨(R Z2880 u40 40),(R Z6226 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),Z3823,Z7305,(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1304 26),Z4766,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u108 Z2293 108),Z5614,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3093,Z6498,Z3093,Z3093⟩⟩,⟨⟨Z603,Z4070,(R (R Z7590 u40 40) u104 104),Z603⟩,⟨Z1500,(R Z4955 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z5764,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R Z3228 u110 110),Z6739,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4326 u96 96),(R (R Z7802 u40 40) u104 104),(R u79 Z754 79)⟩,⟨Z1789,Z5055,Z1789,Z1789⟩,⟨(R u84 Z2692 84),Z5988,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3392,(R Z7037 u82 82),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,Z7080,(R u65 Z21 65)⟩,⟨(R Z810 u96 96),Z4456,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u108 Z1846 108),(R Z5142 u96 96),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2757,Z6118,Z2757,Z2757⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3683,(R Z7228 u82 82),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u88 Z1156 88),Z4644,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2125,(R Z5384 u86 86),Z2125,Z2125⟩,⟨(R u49 Z2930 49),Z6312,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,Z7397,(R u65 Z452 65)⟩,⟨Z1383,(R Z4855 u96 96),Z1383,Z1383⟩,⟨Z2356,Z5668,Z2356,Z2356⟩,⟨Z3124,Z6564,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4120,(R (R Z7660 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1520,Z4999,Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z5803,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3257 127),Z6777,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,Z7118,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),(R Z4516 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1901,Z5161,Z1901,Z1901⟩,⟨Z2793,Z6162,Z2793,Z2793⟩⟩,⟨⟨(R u70 Z295 70),Z3735,(R Z7249 u82 82),(R u70 Z295 70)⟩,⟨(R u26 Z1242 26),Z4714,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R Z2212 u44 44),(R Z5414 u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,Z6414,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z513 15),Z3978,Z7443,(R u15 Z513 15)⟩,⟨(R u26 Z1410 26),Z4894,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5720 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6624,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z708 70),Z4184,Z7702,(R u70 Z708 70)⟩,⟨(R Z1628 u24 24),Z5018,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2623 113),Z5832,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u63 Z3273 63),Z6828,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R Z7148 u110 110),(R u65 Z116 65)⟩,⟨Z1023,(R Z4542 u96 96),Z1023,Z1023⟩,⟨(R (R Z1948 u6 6) u40 40),Z5192,(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u127 Z2837 127),(R Z6198 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3771,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u79 Z331 79)⟩,⟨(R u26 Z1292 26),Z4741,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u108 Z2275 108),Z5480,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3051 127),Z6464,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,Z4034,Z7486,Z573⟩,⟨Z1479,(R Z4940 u86 86),Z1479,Z1479⟩,⟨(R u49 Z2516 49),(R Z5748 u96 96),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3203,(R (R Z6652 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),(R Z4292 u86 86),(R (R Z7753 u40 40) u104 104),(R u79 Z742 79)⟩,⟨Z1735,Z5043,Z1735,Z1735⟩,⟨(R Z2673 u20 20),Z5890,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3325,Z6854,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3637,(R Z7190 u82 82),(R Z165 u20 20)⟩,⟨(R Z1074 u86 86),Z4579,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z5363 u86 86) u96 96),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6236,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3829,Z7330,(R u88 (R u70 Z382 70) 88)⟩,⟨(R u26 Z1308 26),(R Z4791 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2304,Z5621,Z2304,Z2304⟩,⟨(R Z3097 u44 44),(R (R Z6507 u40 40) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4084,Z7604,(R u108 Z607 108)⟩,⟨Z1504,Z4963,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z5775,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3234 63),Z6745,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4338,(R (R Z7822 u40 40) u104 104),(R u15 Z759 15)⟩,⟨Z1798,(R Z5078 u86 86),Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z5996,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3420,(R Z7042 u82 82),Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R Z7050 u82 82),(R u1 Z5 1)⟩,⟨(R u15 Z764 15),Z4356,(R (R Z7831 u40 40) u104 104),(R u15 Z764 15)⟩,⟨Z1810,(R Z5087 u86 86),Z1810,Z1810⟩,⟨(R u113 Z2727 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3649,(R (R Z7198 u82 82) u110 110),(R u84 Z181 84)⟩,⟨Z1094,Z4588,Z1094,Z1094⟩,⟨Z2102,(R (R Z5370 u86 86) u96 96),Z2102,Z2102⟩,⟨(R u88 Z2898 88),Z6260,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R (R Z7346 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1349,(R Z4827 u96 96),Z1349,Z1349⟩,⟨Z2321,Z5645,Z2321,Z2321⟩,⟨(R u108 Z3107 108),Z6526,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z618,Z4100,Z7632,Z618⟩,⟨Z1509,Z4982,Z1509,Z1509⟩,⟨(R u49 Z2542 49),Z5782,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3244 63),(R Z6752 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R (R Z7100 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4472 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1859 108),(R Z5147 u96 96),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2769,Z6130,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z237 65),Z3699,(R (R Z7234 u82 82) u110 110),(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),Z4684,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5389 u86 86),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u113 Z2947 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u26 Z473 26),Z3879,Z7426,(R u26 Z473 26)⟩,⟨Z1392,Z4860,Z1392,Z1392⟩,⟨Z2364,Z5676,Z2364,Z2364⟩,⟨(R u63 Z3136 63),(R (R Z6575 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z671,(R Z4146 u96 96),(R Z7683 u110 110),Z671⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5004 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R Z2593 u82 82),Z5810,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3262 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,Z7128,(R u65 Z63 65)⟩,⟨(R u84 Z952 84),(R Z4521 u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1918,Z5171,Z1918,Z1918⟩,⟨(R Z2803 u86 86),(R Z6172 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z300,Z3756,(R Z7256 u82 82),Z300⟩,⟨Z1274,Z4722,Z1274,Z1274⟩,⟨(R u108 Z2223 108),Z5441,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3013 u90 90),(R Z6434 u110 110),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R (R Z7454 u40 40) u104 104),(R u79 Z543 79)⟩,⟨(R u84 Z1440 84),(R Z4905 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5726 u96 96),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3183,(R (R (R Z6638 u40 40) u104 104) u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z726 15),(R Z4262 u86 86),(R (R Z7716 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5024,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z5858,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u127 Z3295 127),Z6837,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R (R Z7157 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z1045,(R Z4548 u96 96),Z1045,Z1045⟩,⟨(R u70 Z1969 70),(R Z5323 u86 86),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u127 Z2849 127),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3799,(R (R Z7289 u82 82) u110 110),(R u79 Z343 79)⟩,⟨(R u26 Z1297 26),Z4747,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3063 127),(R Z6479 u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4048,Z7577,(R Z590 u44 44)⟩,⟨Z1491,(R Z4946 u86 86),Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z5753,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3216,Z6706,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),(R Z4304 u86 86),(R (R Z7779 u40 40) u104 104),(R u79 Z747 79)⟩,⟨Z1761,Z5048,Z1761,Z1761⟩,⟨(R u84 Z2683 84),Z5968,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3333,(R (R Z6866 u40 40) u104 104),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3454,Z7057,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4364,Z7852,(R u15 Z768 15)⟩,⟨Z1815,Z5125,Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6028,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3665,(R Z7217 u82 82),(R u84 Z187 84)⟩,⟨(R (R Z1102 u6 6) u24 24),Z4608,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2108 u42 42),(R Z5374 u86 86),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2912,(R (R Z6268 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R (R Z7355 u40 40) u104 104),(R u65 Z434 65)⟩,⟨Z1366,Z4835,Z1366,Z1366⟩,⟨(R Z2343 u110 110),Z5652,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u108 Z3111 108),Z6536,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4107,Z7640,(R u15 Z634 15)⟩,⟨(R u26 Z1513 26),Z4988,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2546 49),Z5786,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3250 127),(R Z6756 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7107,(R u65 Z30 65)⟩,⟨(R u26 Z882 26),Z4482,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1873,Z5153,Z1873,Z1873⟩,⟨Z2776,Z6140,Z2776,Z2776⟩⟩,⟨⟨(R u70 Z277 70),Z3706,(R Z7238 u82 82),(R u70 Z277 70)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4696,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5404 u86 86),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2956 113),Z6348,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z492 106),Z3883,Z7432,(R u106 Z492 106)⟩,⟨(R u26 Z1397 26),Z4867,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R Z2373 u42 42),(R Z5712 u96 96),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3151 127),Z6598,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4170,Z7689,(R Z692 u6 6)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5009 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2597 49),Z5814,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3266 63),Z6807,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7136,Z88⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z4529 u96 96),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1923,Z5183,Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R Z6184 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R Z7264 u82 82),(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),Z4730,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R Z5462 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3024 63),Z6446,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4007 u96 96),Z7467,(R u79 Z551 79)⟩,⟨Z1456,Z4916,Z1456,Z1456⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5739 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3196,(R (R Z6643 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4271 u86 86) u96 96),Z7732,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5028,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,Z5867,Z2652,Z2652⟩,⟨Z3317,(R Z6844 u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7171,Z141⟩,⟨Z1063,Z4568,Z1063,Z1063⟩,⟨(R Z1998 u40 40),(R Z5342 u86 86),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2859,(R (R Z6218 u82 82) u110 110),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3813,Z7295,Z353⟩,⟨(R u26 Z1301 26),(R Z4757 u96 96),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5606 u96 96),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3082,Z6492,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z600 108),(R Z4058 u86 86),Z7585,(R u108 Z600 108)⟩,⟨Z1496,(R Z4950 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z5758,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3225,Z6735,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z751 79),(R Z4312 u86 86),(R (R (R Z7799 u40 40) u104 104) u110 110),(R u79 Z751 79)⟩,⟨Z1786,Z5052,Z1786,Z1786⟩,⟨(R u84 Z2688 84),Z5982,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3352,(R Z6880 u110 110),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,Z7073,(R u1 Z18 1)⟩,⟨(R u79 Z789 79),(R Z4428 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1822,Z5137,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z6108,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3672,(R Z7225 u82 82),(R u1 Z211 1)⟩,⟨(R Z1151 u24 24),Z4636,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),(R Z5379 u86 86),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2926 49),Z6298,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R (R Z7380 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1377,(R Z4850 u96 96),Z1377,Z1377⟩,⟨Z2350,(R Z5661 u96 96),Z2350,Z2350⟩,⟨(R u108 Z3116 108),(R (R Z6544 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4114,(R Z7648 u110 110),(R u79 Z647 79)⟩,⟨(R u26 Z1517 26),Z4992,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2550 49),Z5792,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3254 127),(R Z6762 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7115,Z35⟩,⟨(R Z938 u20 20),Z4506,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5157,Z1897,Z1897⟩,⟨Z2787,Z6148,Z2787,Z2787⟩⟩,⟨⟨(R u70 Z288 70),Z3722,(R Z7246 u82 82),(R u70 Z288 70)⟩,⟨Z1235,Z4708,Z1235,Z1235⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5411 u86 86),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2966,Z6408,Z2966,Z2966⟩⟩,⟨⟨(R u106 Z503 106),Z3903,(R Z7440 u110 110),(R u106 Z503 106)⟩,⟨Z1404,Z4879,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5716 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z6604 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4176,Z7695,(R u70 Z702 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5013,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z5828,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3270 63),Z6819,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3578,Z7142,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4538 u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1932,Z5188,Z1932,Z1932⟩,⟨(R u63 Z2820 63),(R Z6192 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3765,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u15 Z318 15)⟩,⟨(R u26 Z1289 26),Z4738,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5472,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3045 127),Z6456,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z562,Z4030,(R (R Z7473 u40 40) u104 104),Z562⟩,⟨Z1470,Z4920,Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z5745 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R (R Z6648 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z738 15),(R Z4278 u86 86),(R (R (R Z7750 u40 40) u104 104) u110 110),(R u15 Z738 15)⟩,⟨Z1712,Z5034,Z1712,Z1712⟩,⟨(R Z2670 u20 20),Z5872,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3321,(R (R Z6849 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3632,(R (R (R Z7181 u40 40) u82 82) u104 104),Z159⟩,⟨(R Z1070 u86 86),Z4575,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2016,(R Z5353 u86 86),Z2016,Z2016⟩,⟨(R Z2881 u24 24),(R Z6228 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z3826,Z7321,(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R u26 Z1305 26),(R Z4784 u86 86),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2300,Z5615,Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6500,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z604 108),Z4072,Z7594,(R u108 Z604 108)⟩,⟨(R u26 Z1501 26),Z4957,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2533 113),Z5765,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3229 u110 110),Z6740,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4328 u96 96),(R Z7813 u110 110),(R u79 Z755 79)⟩,⟨Z1791,Z5056,Z1791,Z1791⟩,⟨(R u84 Z2693 84),Z5990,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3395,(R Z7038 u82 82),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,Z7095,(R u65 Z22 65)⟩,⟨Z811,Z4462,Z811,Z811⟩,⟨Z1848,(R Z5143 u96 96),Z1848,Z1848⟩,⟨Z2762,Z6120,Z2762,Z2762⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3684,(R Z7229 u82 82),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u88 Z1158 88),Z4648,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2128,(R Z5385 u86 86),Z2128,Z2128⟩,⟨(R u49 Z2932 49),Z6314,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z455,Z3874,Z7411,Z455⟩,⟨Z1387,(R Z4856 u96 96),Z1387,Z1387⟩,⟨Z2357,Z5669,Z2357,Z2357⟩,⟨(R u63 Z3125 63),Z6566,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4126 u86 86),(R (R (R Z7669 u40 40) u104 104) u110 110),(R u79 Z658 79)⟩,⟨Z1536,Z5000,Z1536,Z1536⟩,⟨(R u113 Z2570 113),Z5806,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3258 127),Z6781,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3533,(R (R Z7121 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R Z4517 u96 96),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1905,Z5162,Z1905,Z1905⟩,⟨Z2796,Z6164,Z2796,Z2796⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3739,(R (R (R Z7250 u40 40) u82 82) u104 104),(R (R u70 Z296 70) u86 86)⟩,⟨Z1247,Z4715,Z1247,Z1247⟩,⟨(R Z2214 u44 44),(R Z5415 u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z2997 106),Z6416,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3980,Z7444,(R u15 Z518 15)⟩,⟨Z1413,Z4898,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5721 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6628,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,Z4186,(R (R Z7705 u40 40) u104 104),Z709⟩,⟨Z1629,Z5019,Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z5833,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u63 Z3274 63),Z6829,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3593,(R (R Z7152 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1025,(R Z4543 u96 96),Z1025,Z1025⟩,⟨(R (R Z1950 u6 6) u40 40),(R (R Z5316 u86 86) u96 96),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u127 Z2840 127),(R Z6200 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3773,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u79 Z334 79)⟩,⟨(R u26 Z1293 26),Z4742,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u108 Z2276 108),Z5504,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3056 127),(R (R Z6466 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,Z4036,Z7567,Z576⟩,⟨Z1480,(R (R Z4941 u86 86) u96 96),Z1480,Z1480⟩,⟨(R u49 Z2517 49),(R Z5749 u96 96),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3208,Z6668,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),(R Z4294 u86 86),Z7766,(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),Z5044,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z5918,Z2678,Z2678⟩,⟨Z3326,(R (R Z6856 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3639,(R Z7191 u82 82),(R Z166 u20 20)⟩,⟨Z1075,Z4580,Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R (R Z5364 u86 86) u96 96),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6244,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u70 Z390 70),Z3830,Z7332,(R u70 Z390 70)⟩,⟨(R u26 Z1311 26),(R Z4795 u86 86),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2312,Z5623,Z2312,Z2312⟩,⟨Z3099,(R (R Z6508 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u108 Z609 108),Z4086,(R (R (R Z7614 u40 40) u104 104) u110 110),(R u108 Z609 108)⟩,⟨(R u26 Z1505 26),Z4964,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2537 113),Z5776,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3235 63),Z6746,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4340,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u15 Z760 15)⟩,⟨Z1799,(R Z5079 u86 86),Z1799,Z1799⟩,⟨(R u49 Z2707 49),Z5998,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3432,(R Z7043 u82 82),Z3432,Z3432⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3445,(R Z7051 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z765 15),Z4358,(R (R Z7832 u40 40) u104 104),(R u15 Z765 15)⟩,⟨Z1812,Z5092,Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6022,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3651,(R Z7199 u82 82),(R u84 Z183 84)⟩,⟨(R (R Z1097 u6 6) u24 24),Z4605,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5371 u86 86) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2900 88),Z6264,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R Z7349 u110 110),(R u1 Z415 1)⟩,⟨Z1355,Z4830,Z1355,Z1355⟩,⟨Z2338,Z5647,Z2338,Z2338⟩,⟨Z3108,Z6528,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z621 15),Z4104,Z7633,(R u15 Z621 15)⟩,⟨Z1510,Z4983,Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z5783,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3247 63),(R Z6753 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,Z7104,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4474,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 Z1864 108),Z5148,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2773,Z6134,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z238 65),Z3701,(R Z7235 u82 82),(R u65 Z238 65)⟩,⟨Z1171,Z4688,Z1171,Z1171⟩,⟨(R u106 Z2170 106),(R Z5393 u86 86),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2952 113),Z6328,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z481 u42 42),Z3880,(R (R Z7427 u40 40) u104 104),(R Z481 u42 42)⟩,⟨Z1393,Z4864,Z1393,Z1393⟩,⟨Z2368,Z5683,Z2368,Z2368⟩,⟨(R u63 Z3137 63),(R (R Z6576 u40 40) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z678,(R Z4148 u96 96),(R Z7684 u110 110),Z678⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5006 u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2594,Z5811,Z2594,Z2594⟩,⟨(R u127 Z3263 127),Z6790,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3540,(R (R Z7130 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z969,(R Z4522 u96 96),Z969,Z969⟩,⟨Z1919,Z5178,Z1919,Z1919⟩,⟨(R Z2804 u86 86),(R Z6174 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3758,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u15 Z302 15)⟩,⟨Z1277,Z4724,Z1277,Z1277⟩,⟨(R u108 Z2224 108),(R Z5454 u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),Z4002,(R Z7457 u110 110),(R u79 Z544 79)⟩,⟨(R (R Z1443 u90 90) u96 96),Z4908,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5728 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3188,(R (R (R Z6639 u40 40) u104 104) u110 110),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z727 15),(R Z4264 u86 86),(R (R Z7717 u40 40) u104 104),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5025,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z5863,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u127 Z3296 127),Z6838,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,(R Z7159 u110 110),(R u65 Z129 65)⟩,⟨Z1046,(R Z4550 u96 96),Z1046,Z1046⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5325 u86 86),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u127 Z2850 127),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3800,(R Z7290 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1298 26),Z4748,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5603 u96 96),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3068,Z6482,Z3068,Z3068⟩⟩,⟨⟨Z593,Z4050,Z7578,Z593⟩,⟨Z1492,(R Z4947 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z5755,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3218,Z6710,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z748 79),(R Z4306 u86 86),(R (R Z7780 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1765,Z5049,Z1765,Z1765⟩,⟨Z2684,Z5970,Z2684,Z2684⟩,⟨Z3335,(R (R Z6867 u40 40) u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3455,Z7058,(R u1 Z11 1)⟩,⟨(R u79 Z785 79),Z4366,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1817,(R Z5127 u96 96),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R Z6102 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z189,Z3666,(R Z7218 u82 82),Z189⟩,⟨Z1129,Z4633,Z1129,Z1129⟩,⟨(R u106 Z2110 106),(R Z5376 u86 86),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2917 49),Z6272,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7361,(R u65 Z437 65)⟩,⟨Z1369,Z4836,Z1369,Z1369⟩,⟨(R Z2344 u110 110),(R Z5653 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3112,(R (R Z6541 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨Z643,Z4108,Z7641,Z643⟩,⟨Z1514,Z4989,Z1514,Z1514⟩,⟨(R u49 Z2547 49),Z5787,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,Z7108,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z4498,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,Z5154,Z1885,Z1885⟩,⟨Z2778,(R (R Z6142 u40 40) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u70 Z282 70),Z3716,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u70 Z282 70)⟩,⟨(R u88 Z1218 88),Z4698,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5405 u86 86),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u113 Z2958 113),Z6402,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z496,Z3884,Z7433,Z496⟩,⟨(R u26 Z1398 26),Z4868,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R Z2374 u42 42),(R Z5713 u96 96),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3152 127),Z6600,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4172,(R (R Z7690 u40 40) u104 104),(R Z693 u6 6)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2598 49),Z5815,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3267 63),(R (R Z6811 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7137,(R u1 Z89 1)⟩,⟨(R u84 Z1004 84),(R Z4532 u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1924,Z5184,Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R Z6186 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u15 Z314 15)⟩,⟨(R Z1285 u90 90),Z4732,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5464,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4008 u96 96),(R (R (R Z7470 u40 40) u104 104) u110 110),(R u79 Z555 79)⟩,⟨Z1465,Z4917,Z1465,Z1465⟩,⟨(R u108 Z2499 108),(R Z5740 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3197,(R (R Z6644 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4272 u86 86) u96 96),(R (R Z7734 u40 40) u104 104),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5031,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2658,Z5869,Z2658,Z2658⟩,⟨Z3318,Z6846,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z146,Z3618,Z7172,Z146⟩,⟨Z1064,Z4570,Z1064,Z1064⟩,⟨(R Z2001 u40 40),(R Z5348 u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,(R (R Z6220 u82 82) u110 110),Z2860,Z2860⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3816,Z7296,(R (R Z374 u6 6) u24 24)⟩,⟨(R u26 Z1302 26),Z4759,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u108 Z2287 108),(R Z5607 u96 96),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3086,Z6494,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z601 108),(R Z4060 u86 86),Z7586,(R u108 Z601 108)⟩,⟨Z1497,(R Z4951 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z5759,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3226 u110 110),Z6736,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z752 79),Z4318,(R (R Z7800 u40 40) u104 104),(R u79 Z752 79)⟩,⟨Z1787,Z5053,Z1787,Z1787⟩,⟨(R u84 Z2689 84),Z5984,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3357,Z6881,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R (R Z7075 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z791 79),Z4432,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1828,(R Z5138 u96 96),Z1828,Z1828⟩,⟨Z2750,Z6110,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3680,(R Z7226 u82 82),(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),Z4638,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5380 u86 86),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2927 49),Z6304,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R (R Z7381 u40 40) u104 104),(R u65 Z449 65)⟩,⟨Z1381,(R Z4853 u96 96),Z1381,Z1381⟩,⟨Z2351,(R Z5662 u96 96),Z2351,Z2351⟩,⟨(R u108 Z3117 108),Z6548,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4116,Z7650,(R u79 Z648 79)⟩,⟨(R u26 Z1518 26),Z4993,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2551 49),Z5795,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3255 127),(R Z6763 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z7116,(R u1 Z37 1)⟩,⟨(R Z939 u20 20),Z4510,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1899,Z5159,Z1899,Z1899⟩,⟨Z2790,(R Z6154 u110 110),Z2790,Z2790⟩⟩,⟨⟨(R u70 Z291 70),Z3724,(R Z7247 u82 82),(R u70 Z291 70)⟩,⟨(R u26 Z1236 26),Z4710,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2189,(R Z5412 u86 86),Z2189,Z2189⟩,⟨(R u26 Z2978 26),Z6410,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z506 u90 90),(R Z3911 u86 86),Z7441,(R Z506 u90 90)⟩,⟨(R u26 Z1406 26),Z4881,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5717 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z6608,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z703,Z4178,Z7696,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5015,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z5829,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 Z3271 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3579,Z7144,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4540 u96 96),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1941,Z5189,Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z6194 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3767,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u15 Z320 15)⟩,⟨(R u26 Z1290 26),Z4739,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u108 Z2273 108),Z5476,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3049 127),Z6460,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z565,Z4032,(R Z7483 u110 110),Z565⟩,⟨Z1471,(R Z4937 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z5746 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,(R (R Z6650 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z739 15),(R Z4284 u86 86),(R (R Z7751 u40 40) u104 104),(R u15 Z739 15)⟩,⟨(R Z1733 u42 42),Z5035,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2671 u20 20),(R Z5886 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3322,Z6850,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3633,(R Z7185 u82 82),(R Z162 u20 20)⟩,⟨(R Z1071 u86 86),Z4576,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,(R Z5354 u86 86),Z2019,Z2019⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6230 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3827,Z7322,(R (R Z378 u24 24) u40 40)⟩,⟨(R u26 Z1306 26),(R (R Z4788 u86 86) u96 96),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2302,Z5616,Z2302,Z2302⟩,⟨(R Z3095 u44 44),Z6504,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z605,(R Z4078 u96 96),Z7595,Z605⟩,⟨Z1502,Z4961,Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z5766,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3232 63),(R (R Z6741 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4330,(R (R Z7820 u40 40) u104 104),(R u79 Z757 79)⟩,⟨Z1796,(R Z5076 u86 86),Z1796,Z1796⟩,⟨Z2694,Z5992,Z2694,Z2694⟩,⟨Z3397,(R Z7040 u82 82),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7096,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4466,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 Z1852 108),(R Z5144 u96 96),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2766,Z6124,Z2766,Z2766⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3686,(R Z7230 u82 82),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u88 Z1159 88),Z4679,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5386 u86 86),Z2135,Z2135⟩,⟨(R u113 Z2940 113),Z6316,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z459,Z3875,Z7412,Z459⟩,⟨Z1388,(R Z4857 u96 96),Z1388,Z1388⟩,⟨Z2358,Z5670,Z2358,Z2358⟩,⟨(R u63 Z3126 63),Z6568,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4130,(R (R Z7670 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5001,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2572 113),Z5807,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3259 127),Z6782,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3534,Z7125,(R u1 Z44 1)⟩,⟨(R u84 Z949 84),(R Z4518 u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1906,Z5163,Z1906,Z1906⟩,⟨Z2800,Z6166,Z2800,Z2800⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3742,(R (R Z7253 u82 82) u110 110),(R (R u70 Z297 70) u86 86)⟩,⟨Z1254,Z4716,Z1254,Z1254⟩,⟨Z2215,(R Z5416 u86 86),Z2215,Z2215⟩,⟨Z3002,Z6420,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z519 15),(R Z3986 u86 86),(R (R Z7446 u40 40) u104 104),(R u15 Z519 15)⟩,⟨(R u84 Z1428 84),Z4899,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5722 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R (R Z6630 u40 40) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u70 Z711 70),Z4188,(R Z7708 u110 110),(R u70 Z711 70)⟩,⟨(R Z1630 u24 24),Z5020,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2632 113),Z5837,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3291 127),Z6830,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3594,(R (R (R Z7154 u40 40) u104 104) u110 110),(R u65 Z118 65)⟩,⟨Z1026,(R Z4544 u96 96),Z1026,Z1026⟩,⟨Z1956,(R Z5317 u86 86),Z1956,Z1956⟩,⟨(R u127 Z2841 127),(R Z6202 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R (R Z7279 u82 82) u110 110),(R u79 Z335 79)⟩,⟨(R u26 Z1294 26),Z4743,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u108 Z2277 108),Z5589,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3057 127),(R (R Z6467 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z579,Z4040,(R (R Z7571 u40 40) u104 104),Z579⟩,⟨Z1481,(R Z4942 u86 86),Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R Z5750 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3210,Z6670,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4298 u86 86),Z7767,(R u79 Z744 79)⟩,⟨(R Z1737 u42 42),Z5045,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2679,Z5922,Z2679,Z2679⟩,⟨Z3327,Z6862,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3641,(R Z7192 u82 82),(R Z167 u20 20)⟩,⟨Z1081,Z4584,Z1081,Z1081⟩,⟨(R Z2028 u104 104),(R (R Z5365 u86 86) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2886,Z6248,Z2886,Z2886⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3831,(R (R Z7336 u40 40) u104 104),(R u88 (R u70 Z391 70) 88)⟩,⟨(R u26 Z1314 26),(R Z4796 u86 86),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2314,Z5628,Z2314,Z2314⟩,⟨(R u108 Z3100 108),Z6512,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z610 108),Z4092,(R (R Z7615 u40 40) u104 104),(R u108 Z610 108)⟩,⟨(R u26 Z1506 26),Z4965,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),Z5778,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3237 63),Z6747,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4346,(R (R (R Z7828 u40 40) u104 104) u110 110),(R u15 Z761 15)⟩,⟨Z1801,(R Z5082 u86 86),Z1801,Z1801⟩,⟨(R u49 Z2713 49),Z6000,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3433,(R Z7044 u82 82),Z3433,Z3433⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35693 ok35693)
